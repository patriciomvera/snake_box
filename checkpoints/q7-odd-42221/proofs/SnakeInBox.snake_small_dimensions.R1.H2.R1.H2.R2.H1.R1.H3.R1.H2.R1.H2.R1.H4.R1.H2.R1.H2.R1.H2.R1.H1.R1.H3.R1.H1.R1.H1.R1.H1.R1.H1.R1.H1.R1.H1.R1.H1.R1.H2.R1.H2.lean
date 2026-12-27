import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2472376 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472885) (lf 1076488969238724782) (lf 1695784)) (node (lf 29139004465171) (lf 745539) (lf 141304224751809) (lf 15033172047)) (node (lf 53328528777233) (lf 12765696389844770185242) (lf 3547567) (lf 53328528777233)) (node (lf 103915460059301) (lf 1892455) (lf 3416479) (lf 103915460059301))) (node (node (lf 13221798021) (lf 1441187619047702576) (lf 811059) (lf 15302230116)) (node (lf 1294488) (lf 14832738501) (lf 3547567) (lf 16912449622)) (node (lf 106113677893777) (lf 139103322218653) (lf 3342667) (lf 106113677893777)) (node (lf 1958063) (lf 57731139051561) (lf 12080021511) (lf 1958063))) (node (node (lf 109960827576452) (lf 55530236715013) (lf 68727732019293) (lf 139650057355316)) (node (lf 85835946946058649289785356) (lf 6510223437) (lf 3473689) (lf 139654889193596)) (node (lf 55528894275619) (lf 139652943691934) (lf 3473761) (lf 55528894275619)) (node (lf 33538661720085) (lf 1941613) (lf 10201096216) (lf 33538661720085))) (node (node (lf 1695903) (lf 15436726471) (lf 69826438225983) (lf 15301640259)) (node (lf 4228112411) (lf 1540295950055694406) (lf 3309867) (lf 4228112411)) (node (lf 1892515) (lf 7181475939) (lf 3178861) (lf 1892515)) (node (lf 35738221977629) (lf 1135037413930598604) (lf 109961632350236) (lf 35738221977629)))) (node (node (node (lf 1409359877) (lf 103915996946589) (lf 7449976881) (lf 15435874344)) (node (lf 86321931657349) (lf 1925325) (lf 1157564758855778496) (lf 15435874383)) (node (lf 53330676293657) (lf 68725718605853) (lf 3227975) (lf 53330676293657)) (node (lf 130304812884133) (lf 13208400242012188368966) (lf 3539325) (lf 130304812884133))) (node (node (lf 1122313) (lf 1441187618913386528) (lf 141303956185305) (lf 17047060606)) (node (lf 153933775577108) (lf 1695823) (lf 3244301) (lf 16644833376)) (node (lf 123705863905425) (lf 139103053652125) (lf 3408215) (lf 123705863905425)) (node (lf 4362477615) (lf 136904835915977) (lf 704519) (lf 4362477615))) (node (node (lf 95117487743109) (lf 15369576645) (lf 1711436586065559612) (lf 13893107776)) (node (lf 88521223397517) (lf 6510223377) (lf 3391773) (lf 88521223397517)) (node (lf 55528894275589) (lf 53332555735073) (lf 3375461) (lf 55528894275589)) (node (lf 11363464594523139899412) (lf 8389501029) (lf 10201251864) (lf 11363464594523139899412))) (node (node (lf 2214731785) (lf 12101532530700077023300) (lf 14093884496544365527102) (lf 17046683715)) (node (lf 14966595743) (lf 15101272265) (lf 3473717) (lf 14966595743)) (node (lf 1333122667527872548) (lf 59930162274341) (lf 3408241) (lf 1333122667527872548)) (node (lf 12953559221) (lf 1957999) (lf 123155772080156) (lf 12953559221)))) (node (node (node (lf 4630618117) (lf 69823350956079) (lf 1657385143260479536) (lf 12081004596)) (node (lf 10268876933) (lf 5436448837) (lf 3195139) (lf 16912449615)) (node (lf 106113677910173) (lf 68725718491165) (lf 3424585) (lf 106113677910173)) (node (lf 8707709974640019669132) (lf 7047274597) (lf 3441023) (lf 8707709974640019669132))) (node (node (lf 40133852274697) (lf 140750441906336) (lf 16712007896) (lf 12080242740)) (node (lf 14563877013) (lf 909391) (lf 3244303) (lf 16644866148)) (node (lf 1335331) (lf 69825498701915) (lf 3539287) (lf 1335331)) (node (lf 4362477585) (lf 136355080093896) (lf 2031623) (lf 4362477585))) (node (node (lf 112711552966797) (lf 13758931077) (lf 140754468831452) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 1008921229322190992) (lf 3391779) (lf 8117288054694580748428)) (node (lf 125906229436579) (lf 12986944728738600452128) (lf 3506533) (lf 125906229436579)) (node (lf 12148048020) (lf 13429788191944845590604) (lf 16644243480) (lf 12148048020))) (node (node (lf 11879456905) (lf 8560262142083443769540) (lf 17114710238) (lf 123158724870216)) (node (lf 1318945) (lf 14564270233) (lf 3277119) (lf 1318945)) (node (lf 163834346455083) (lf 13134568226422339960868) (lf 3506545) (lf 163834346455083)) (node (lf 12685058221) (lf 7449927727) (lf 138548935098396) (lf 12685058221)))) (node (node (node (lf 13221568645) (lf 1581121) (lf 974947) (lf 1409103)) (node (lf 12147990677) (lf 7315628109) (lf 3350935) (lf 15033172054)) (node (lf 123708011454623) (lf 16980386013) (lf 3162443) (lf 123708011454623)) (node (lf 1450159) (lf 7047274537) (lf 10200743943) (lf 1450159))) (node (node (lf 84122371432581) (lf 581699) (lf 8389615707) (lf 125356405981236)) (node (lf 1270064574955216914) (lf 1958095) (lf 3457297) (lf 138553901154406)) (node (lf 1400995) (lf 69825364451415) (lf 3318163) (lf 1400995)) (node (lf 105564995960976) (lf 16040960235) (lf 10200875032) (lf 105564995960976))) (node (node (lf 9961593105864873607174) (lf 98530627489893313900199942) (lf 139104060407996) (lf 13422362691)) (node (lf 8117414157133615890572) (lf 1810629) (lf 3424553) (lf 8117414157133615890572)) (node (lf 125906229436549) (lf 141302345375905) (lf 3424615) (lf 125906229436549)) (node (lf 12617859226) (lf 139104127590605) (lf 11544002588) (lf 12617859226))) (node (node (lf 7674638256168252833928) (lf 8560262142083443753096) (lf 141304358969569) (lf 138551887888456)) (node (lf 53330676293663) (lf 136903761928345) (lf 3440961) (lf 53330676293663)) (node (lf 15772000427) (lf 129757943210148) (lf 3187075) (lf 15772000427)) (node (lf 16980091053) (lf 110621361574202983892762670) (lf 12885426216) (lf 16980091053))))) (node (node (node (node (lf 1335429) (lf 106115557073053) (lf 1144045712696787118) (lf 704552)) (node (lf 29139004497941) (lf 876635) (lf 141304224555201) (lf 15034081376)) (node (lf 53330676293661) (lf 1810525) (lf 3178821) (lf 53330676293661)) (node (lf 95119232770189) (lf 108203214782563847118798918) (lf 3441021) (lf 95119232770189))) (node (node (lf 7231862348606289805445) (lf 1441187619047702560) (lf 8523800679) (lf 15436447846)) (node (lf 1253401) (lf 15906480325) (lf 3383707) (lf 17046683734)) (node (lf 123705863938193) (lf 16980353229) (lf 3457357) (lf 123705863938193)) (node (lf 1450033) (lf 7047028777) (lf 12885426183) (lf 1450033))) (node (node (lf 1207006482650996740) (lf 11953832472922519257092) (lf 68726792364093) (lf 12885450816)) (node (lf 85837127537679366701088780) (lf 6510223433) (lf 3490073) (lf 85837127537679366701088780)) (node (lf 29139809902597) (lf 1843297) (lf 3490145) (lf 29139809902597)) (node (lf 1387141674136125476) (lf 7315742821) (lf 109961363914776) (lf 1387141674136125476))) (node (node (lf 1695919) (lf 1646665) (lf 14093884496544902529118) (lf 15435874371)) (node (lf 6375858207) (lf 188024407965783) (lf 3178801) (lf 6375858207)) (node (lf 1892527) (lf 6778806307) (lf 3211631) (lf 1892527)) (node (lf 68723839311925) (lf 1135037413930598572) (lf 10469629980) (lf 68723839311925)))) (node (node (node (lf 2483101701) (lf 139100905971885) (lf 7449747505) (lf 2031656)) (node (lf 99516339658901) (lf 1925327) (lf 1157563659344150720) (lf 15436734566)) (node (lf 53330676293649) (lf 68725987057741) (lf 3342663) (lf 53330676293649)) (node (lf 8707709976289488486564) (lf 16040927463) (lf 3359103) (lf 8707709976289488486564))) (node (node (lf 22541666164741) (lf 141300197630113) (lf 140754200363224) (lf 105565196386356)) (node (lf 153933305774088) (lf 663631) (lf 3326221) (lf 138553498501216)) (node (lf 123708011454609) (lf 1135030266232406172) (lf 3424599) (lf 123708011454609)) (node (lf 35737416572945) (lf 136904835899593) (lf 15033171975) (lf 35737416572945))) (node (node (lf 95118293082253) (lf 13490495621) (lf 14020088513050138345532) (lf 12885606464)) (node (lf 121506840682651) (lf 101553310987325458780586000) (lf 3490077) (lf 121506840682651)) (node (lf 10773348921001831055364) (lf 1585320401457348688) (lf 3391845) (lf 10773348921001831055364)) (node (lf 1387141674136010772) (lf 7315693645) (lf 123155503644696) (lf 1387141674136010772))) (node (node (lf 82209907429036952849055752) (lf 12101532526851584983048) (lf 14093884494345342271550) (lf 13422420040)) (node (lf 1302683) (lf 16711950553) (lf 3506485) (lf 1302683)) (node (lf 1333122667058069512) (lf 13134568226422340206660) (lf 3441009) (lf 1333122667058069512)) (node (lf 12953559213) (lf 7449960551) (lf 125354795368476) (lf 12953559213)))) (node (node (node (lf 4630683653) (lf 69823350956063) (lf 1657385142991847472) (lf 12886310976)) (node (lf 12147957909) (lf 6241787981) (lf 3227907) (lf 16913129596)) (node (lf 123705863954589) (lf 12839366271999406604316) (lf 3457353) (lf 123705863954589)) (node (lf 8707709976289488437388) (lf 57731273498697) (lf 3473791) (lf 8707709976289488437388))) (node (node (lf 40134926016521) (lf 1153027620096835744) (lf 140754200363224) (lf 13893009460)) (node (lf 14563942553) (lf 1712335) (lf 3260687) (lf 138553766936676)) (node (lf 10699552943005631807523) (lf 69825498701911) (lf 3359067) (lf 10699552943005631807523)) (node (lf 11215908654132681310224) (lf 136355080077512) (lf 16912449543) (lf 11215908654132681310224))) (node (node (lf 647185) (lf 15369543813) (lf 140754468831420) (lf 16644571200)) (node (lf 8117414157133615939732) (lf 1810649) (lf 3178789) (lf 8117414157133615939732)) (node (lf 99517413499013) (lf 1585320401457250336) (lf 3539301) (lf 99517413499013)) (node (lf 103366241058964) (lf 139104127639781) (lf 138548666662936) (lf 103366241058964))) (node (node (lf 14026940553) (lf 7969930299079227113608) (lf 141304359002361) (lf 125357748158536)) (node (lf 35736342749213) (lf 16711884953) (lf 3350935) (lf 35736342749213)) (node (lf 11745468587) (lf 130307766132933) (lf 3539313) (lf 11745468587)) (node (lf 12685058205) (lf 8523735087) (lf 139648446742556) (lf 12685058205)))) (node (node (node (lf 10000375941) (lf 35738356260913) (lf 974899) (lf 1695916)) (node (lf 12147925125) (lf 6241755149) (lf 3449251) (lf 15301640278)) (node (lf 88521223381137) (lf 15101304989) (lf 3195211) (lf 88521223381137)) (node (lf 16040468655) (lf 57731273269289) (lf 10469212167) (lf 16040468655))) (node (node (lf 110511187370117) (lf 811075) (lf 8523833451) (lf 126455917625396)) (node (lf 10671595675) (lf 1712209) (lf 3375385) (lf 139653412798566)) (node (lf 1351717) (lf 69825364418591) (lf 3375457) (lf 1351717)) (node (lf 3557187619) (lf 15906726059) (lf 11543969816) (lf 3557187619))) (node (node (lf 1302673) (lf 98531217785703672605851654) (lf 2089087) (lf 1695811)) (node (lf 1302559) (lf 1613973) (lf 3457321) (lf 1302559)) (node (lf 810742502000967812) (lf 8302034753247350751392) (lf 3457383) (lf 810742502000967812)) (node (lf 12617859226) (lf 139104127590573) (lf 98966515908636) (lf 12617859226))) (node (node (lf 1812111379) (lf 647245) (lf 141304358969537) (lf 139651399532616)) (node (lf 35736342732825) (lf 1117015867454455960) (lf 3473729) (lf 35736342732825)) (node (lf 1053937981860438178) (lf 127558718357668) (lf 3219847) (lf 1053937981860438178)) (node (lf 16980091037) (lf 140203773485287) (lf 548904) (lf 16980091037))))) (node (node (node (node (lf 1327236) (lf 139101174472877) (lf 1144045712428351662) (lf 15033172008)) (node (lf 29138736029701) (lf 12175328519692063703106) (lf 141303956119745) (lf 15301640271)) (node (lf 35736342700049) (lf 68725987057755) (lf 3195205) (lf 35736342700049)) (node (lf 130303739125925) (lf 13208400242012188368994) (lf 3473789) (lf 130303739125925))) (node (node (lf 73735) (lf 11806208975238779502624) (lf 8523800663) (lf 2031788)) (node (lf 1261025489527668744) (lf 15906611405) (lf 3211529) (lf 125359358771296)) (node (lf 123708011454621) (lf 14832738461) (lf 3178833) (lf 123708011454621)) (node (lf 35737416622121) (lf 136904835916005) (lf 13422362631) (lf 35737416622121))) (node (node (lf 1207006483456303108) (lf 11953940561512599404548) (lf 1711436586065690716) (lf 109964048269376)) (node (lf 85837127663781805736280084) (lf 53331750363153) (lf 3522841) (lf 85837127663781805736280084)) (node (lf 55528894308389) (lf 53332690051153) (lf 3514795) (lf 55528894308389)) (node (lf 1387141674136125460) (lf 8389501035) (lf 10201194520) (lf 1387141674136125460))) (node (node (lf 113261375897744) (lf 44535120453701) (lf 14093884496544902529086) (lf 2031683)) (node (lf 10805829787) (lf 188024407908422) (lf 3391797) (lf 10805829787)) (node (lf 15436464290) (lf 7181492323) (lf 3285391) (lf 15436464290)) (node (lf 68723839311901) (lf 1067481769849749676) (lf 13892812828) (lf 68723839311901)))) (node (node (node (lf 4630585349) (lf 139100905906333) (lf 7315529777) (lf 16912449576)) (node (lf 10537345173) (lf 15705161932) (lf 3162371) (lf 2031695)) (node (lf 87046200935750735069642768) (lf 53332555702301) (lf 3375433) (lf 87046200935750735069642768)) (node (lf 8707655931444491223180) (lf 130857454854342) (lf 3383707) (lf 8707655931444491223180))) (node (node (lf 40133852209157) (lf 106115489988768) (lf 17181909224) (lf 12080144436)) (node (lf 153933775577096) (lf 647239) (lf 3162383) (lf 139653010145376)) (node (lf 8265006124671624773776) (lf 1826911) (lf 3473751) (lf 8265006124671624773776)) (node (lf 4362477609) (lf 136355080093924) (lf 15301640199) (lf 4362477609))) (node (node (lf 112710479126669) (lf 125907571875973) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 103914386186389) (lf 123709085556937) (lf 3522845) (lf 103914386186389)) (node (lf 99517413499043) (lf 12986944728738600452128) (lf 3424613) (lf 99517413499043)) (node (lf 12617949348) (lf 8389501005) (lf 125354526933016) (lf 12617949348))) (node (node (lf 9731940489) (lf 12101532530700077023240) (lf 17181958382) (lf 13893173320)) (node (lf 14966579355) (lf 15101272217) (lf 3522869) (lf 14966579355)) (node (lf 1333122667527872520) (lf 13134568226422340206628) (lf 3457393) (lf 1333122667527872520)) (node (lf 12953559197) (lf 8523735147) (lf 126454307012636) (lf 12953559197)))) (node (node (node (lf 4630814725) (lf 1432179870104141854) (lf 1657384043480219696) (lf 1409091)) (node (lf 99516339626117) (lf 7315529805) (lf 3252619) (lf 17046683727)) (node (lf 106113677910169) (lf 12839492372788972978204) (lf 3490121) (lf 106113677910169)) (node (lf 7449485359) (lf 57731273498665) (lf 3506559) (lf 7449485359))) (node (node (lf 40134926082057) (lf 140750441808032) (lf 8523849851) (lf 12080300084)) (node (lf 972865490711117960) (lf 1695943) (lf 3293455) (lf 139653278580836)) (node (lf 1351843) (lf 53332690001951) (lf 3490139) (lf 1351843)) (node (lf 106114751783085) (lf 1925227) (lf 17046683655) (lf 106114751783085))) (node (node (lf 647199) (lf 1630279) (lf 140754468700348) (lf 138551351017536)) (node (lf 8117414157133615939724) (lf 1777861) (lf 3375401) (lf 8117414157133615939724)) (node (lf 125906229502117) (lf 1585320401323032608) (lf 3359079) (lf 125906229502117)) (node (lf 1540266) (lf 130307900350637) (lf 139648178307096) (lf 1540266))) (node (node (lf 11879587985) (lf 8560262138234951729288) (lf 141304359002337) (lf 126457259802696)) (node (lf 35736342749209) (lf 136904298930377) (lf 3375425) (lf 35736342749209)) (node (lf 11611234467) (lf 128108474179749) (lf 3252619) (lf 11611234467)) (node (lf 16980091061) (lf 69826438324327) (lf 1409064) (lf 16980091061)))) (node (node (node (lf 13221601413) (lf 35738356260897) (lf 1007715) (lf 1409110)) (node (lf 810733705035423876) (lf 100344827939109294114897932) (lf 3482023) (lf 15435874390)) (node (lf 106113677893785) (lf 139103322218701) (lf 3244363) (lf 106113677893785)) (node (lf 1433771) (lf 7047258185) (lf 327687) (lf 1433771))) (node (node (lf 110511187435657) (lf 1613893) (lf 8523833435) (lf 16644472884)) (node (lf 10604478619) (lf 53331750395977) (lf 3408153) (lf 16913465468)) (node (lf 29139809902627) (lf 140202833862815) (lf 3408225) (lf 29139809902627)) (node (lf 3557187603) (lf 16040943787) (lf 98966247473176) (lf 3557187603))) (node (node (lf 1433745) (lf 98531217821735768159698950) (lf 69826975227999) (lf 704579)) (node (lf 4228128799) (lf 120960776175764) (lf 3506473) (lf 4228128799)) (node (lf 1026915284114751620) (lf 9445746396616225063072) (lf 3506535) (lf 1026915284114751620)) (node (lf 1392794) (lf 130307497500845) (lf 105563585773596) (lf 1392794))) (node (node (lf 1220629) (lf 745551) (lf 141304358772929) (lf 704591)) (node (lf 53328528777241) (lf 6376104027) (lf 3506497) (lf 53328528777241)) (node (lf 97318390292645) (lf 129757741613220) (lf 3375485) (lf 97318390292645)) (node (lf 106115557138605) (lf 140203773452463) (lf 13422362664) (lf 106115557138605))))) (node (node (node (node (lf 872488965) (lf 139101174472861) (lf 7449976913) (lf 15301640232)) (node (lf 29139004465157) (lf 1695949) (lf 1157564759124213952) (lf 15302516836)) (node (lf 53328528744465) (lf 53332555816989) (lf 3227973) (lf 53328528744465)) (node (lf 130303739125901) (lf 13208400238713586335814) (lf 3506557) (lf 130303739125901))) (node (node (lf 581639) (lf 1441187619047604256) (lf 7986798679) (lf 16912842876)) (node (lf 1261025489527668744) (lf 8707854109071898083468) (lf 3178765) (lf 126458870415456)) (node (lf 106113677861009) (lf 16980353181) (lf 3359063) (lf 106113677861009)) (node (lf 3288719401) (lf 128108608659657) (lf 1695751) (lf 3288719401))) (node (node (lf 86321394720901) (lf 125907840344261) (lf 1711436586065690684) (lf 12885549120)) (node (lf 85837127663781805736230924) (lf 5436416017) (lf 3195163) (lf 85837127663781805736230924)) (node (lf 55528088969221) (lf 53332690051105) (lf 3539297) (lf 55528088969221)) (node (lf 1387137825643986964) (lf 68726792478821) (lf 13892780056) (lf 1387137825643986964))) (node (node (lf 1187857) (lf 44535120453641) (lf 14093884496544902398014) (lf 16912449603)) (node (lf 1319071) (lf 1540295950055694406) (lf 3424565) (lf 1319071)) (node (lf 1333091880732491784) (lf 1876069) (lf 3375473) (lf 1333091880732491784)) (node (lf 68723570810909) (lf 1135037413527748780) (lf 10469687324) (lf 68723570810909)))) (node (node (node (lf 2483134469) (lf 9298023808193998979228) (lf 1657385143260479568) (lf 17046683688)) (node (lf 99516071190661) (lf 1679437) (lf 3187075) (lf 2031823)) (node (lf 88521357631641) (lf 68725987057693) (lf 3408201) (lf 88521357631641)) (node (lf 8707709976289488486540) (lf 1908841) (lf 3408255) (lf 8707709976289488486540))) (node (node (lf 22541666230281) (lf 140750441906352) (lf 17181909208) (lf 109963242962996)) (node (lf 1261025489527668744) (lf 778319) (lf 3211535) (lf 126459138850916)) (node (lf 8265006124671624741008) (lf 53332690034775) (lf 3490135) (lf 8265006124671624741008)) (node (lf 3288670225) (lf 128108541542600) (lf 15435874311) (lf 3288670225))) (node (node (lf 95118293049477) (lf 15369609413) (lf 141304224653501) (lf 125357211287616)) (node (lf 6936696433977169445004) (lf 123709085556881) (lf 3178785) (lf 6936696433977169445004)) (node (lf 125905692565667) (lf 1585320401457348640) (lf 3457381) (lf 125905692565667)) (node (lf 12617949332) (lf 68726792429645) (lf 126454038577176) (lf 12617949332))) (node (node (lf 10805715081) (lf 12101532530700077006856) (lf 17181958366) (lf 13422477384)) (node (lf 1826975) (lf 16711885001) (lf 3244351) (lf 1826975)) (node (lf 10920940892388331913224) (lf 13134550210374361710628) (lf 3482023) (lf 10920940892388331913224)) (node (lf 16980123837) (lf 8523735143) (lf 16644276252) (lf 16980123837)))) (node (node (node (lf 11074084997) (lf 1432213954964602910) (lf 1007735) (lf 13423181896)) (node (lf 10537312389) (lf 7315497029) (lf 3285391) (lf 17047347326)) (node (lf 123705863954585) (lf 15101305037) (lf 3539273) (lf 123705863954585)) (node (lf 7449600047) (lf 7047274569) (lf 3539327) (lf 7449600047))) (node (node (lf 79791760605864921497911300) (lf 565315) (lf 8389615723) (lf 123157382692916)) (node (lf 1269787) (lf 1827023) (lf 3326223) (lf 16644882534)) (node (lf 11476967587) (lf 69825498701855) (lf 3277149) (lf 11476967587)) (node (lf 106114751766673) (lf 7449976939) (lf 85772107743256) (lf 106114751766673))) (node (node (lf 647215) (lf 56630687899719) (lf 1153060608667254972) (lf 139650862661696)) (node (lf 8117414155484147122316) (lf 1777813) (lf 3408169) (lf 8117414155484147122316)) (node (lf 125905692565637) (lf 141302345474257) (lf 3408231) (lf 125905692565637)) (node (lf 1540250) (lf 139104127639725) (lf 10469310492) (lf 1540250))) (node (node (lf 14027071633) (lf 8560262142083443769480) (lf 141304359002305) (lf 16644636744)) (node (lf 53328528793625) (lf 136904298930329) (lf 3408193) (lf 53328528793625)) (node (lf 129204227498147) (lf 129757943210180) (lf 3449251) (lf 129204227498147)) (node (lf 12684992669) (lf 69826438324271) (lf 12080021544) (lf 12684992669)))) (node (node (node (lf 11074183301) (lf 35738356162593) (lf 1007667) (lf 15033794656)) (node (lf 1302681) (lf 14832771277) (lf 3514795) (lf 2031702)) (node (lf 123705863938201) (lf 123709890863261) (lf 3260747) (lf 123705863938201)) (node (lf 16040452267) (lf 7047258153) (lf 1409031) (lf 16040452267))) (node (node (lf 83572548509828) (lf 55530505183301) (lf 2072701) (lf 138550545711156)) (node (lf 1286173) (lf 5436448841) (lf 3424537) (lf 17047683198)) (node (lf 55528088969251) (lf 123160269275294) (lf 3440993) (lf 55528088969251)) (node (lf 1482805) (lf 130857723322538) (lf 105563317338136) (lf 1482805))) (node (node (lf 1695889) (lf 13826064583) (lf 69826975096895) (lf 15033172035)) (node (lf 6375612447) (lf 65427317907527) (lf 3522857) (lf 6375612447)) (node (lf 1433763) (lf 6913040483) (lf 3539303) (lf 1433763)) (node (lf 1548349) (lf 139104127393965) (lf 10469531676) (lf 1548349))) (node (node (lf 29138736029715) (lf 876623) (lf 141304224751841) (lf 1695830)) (node (lf 35736342732817) (lf 6241869851) (lf 3522881) (lf 35736342732817)) (node (lf 97318390292621) (lf 1062977070777794724) (lf 3391869) (lf 97318390292621)) (node (lf 106115557138589) (lf 1144045712696983758) (lf 647208) (lf 106115557138589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0e183832f069d 0x1b16160830d06a9 0x1b1e091811300c9 0x138e256857909c5) (w 0x139a364c58109c9 0xc6422846cb8936 0x124c2ba851c8d9b 0xa32367c001050a)) (q (w 0x128427f46d18646 0x1b562b7854e8da7 0x1b661b686d789d2 0x124e00084950925) (w 0x155224ac57709f1 0x1b762a486db8b1a 0x15fa36fc2f3085d 0x1b8e27b86e18b02))) (q (q (w 0x160a372c58109ed 0x4ac03246e78d96 0xc3c1a746e98232 0x16424c84b68dd7) (w 0x64a25bc50b0933 0x2640e9450b8096 0x4a609480648ddb 0x139627285810979)) (q (w 0x13d2276c4a109d9 0xf0422946ef8b1a 0x1bce1ec828c8de3 0x164437ac5770a55) (w 0x1be619384588def 0x13fc23184a10b2d 0x5440ac800489ff 0x1bf607d82288df7)))) (q (q (q (w 0xb8a37fc333069d 0x12251c4a30a4e 0x15dc2c84701803e 0x16342c547038ab2) (w 0x1c1e0fa81ce8e0b 0x1bec0e647098126 0x1c3637d81d08e17 0x7d40e6470f8126)) (q (w 0x15dc2ac47118df6 0x162e377858a8ab3 0x159a377c1550399 0x1b842b447138e0a) (w 0x1c5e16d837c8e2b 0x15fe2bf85810a79 0xbcc2184719869e 0x150e2a285428e37))) (q (q (w 0x1b8c114471d89fa 0x1c861d2842c8e3f 0x1b42391c32708a9 0x1b46229845507ae) (w 0x146a392c2d506f5 0x16414284af0af6 0x1ca61f883eb0e4f 0x1c02395c58d0acd)) (q (w 0x7340e78701826a 0x1cbe07680bc8e5b 0x10aa398c7050a75 0xf4c3794733874a) (w 0x18fc240863c8de7 0x15dc2a647358c56 0x1cde36484f68a9b 0x114a39cc3ab0861))))) (q (q (q (q (w 0x1b942a5473b87b6 0x131e2bd84c68dcb 0x152a39ec49b0a7d 0x1cfe2b4854b8b02) (w 0x13323a0c24906f5 0xad413b44cd8942 0x127427447438566 0x1d1e23b846c8e8b)) (q (w 0xb423a4c56f0b09 0x1d0c13a8277048e 0xa8c1508450848f 0xb4639b81ca84ef) (w 0x1604264474b8452 0x1d360f186268993 0x10aa3a7c1e30ba5 0x1cac2aa475188e6))) (q (q (w 0x1cae1af836e8aab 0x17cc2ec84750da1 0x1152368c5e90be2 0xd72103c327040e) (w 0x7ec22a42cd859a 0x39607281d68ea7 0x11523aac33308cd 0x127c265475788e6)) (q (w 0x146e28d82848997 0x103a3acc47708a5 0x9241bb475b87de 0x1d7e0b981d48ebb) (w 0x1d7c03280bb03ad 0x1d8e20f84488ec3 0x1d9631e81450d61 0x107c1b786d70385)))) (q (q (q (w 0x107c2334767883a 0x105c23447698836 0x67c0ea446988d6 0x160a235c3b90806) (w 0x10d4223476b8aee 0x6c416484148edb 0x1dc61af836c8edf 0x1dce1f7833308d1)) (q (w 0x123e24785190509 0x66e03a819b00c9 0x70a28cc1ef08a9 0x27c03247758276) (w 0x1de61d387408eef 0x1dee0ab814f0009 0x1df6259856509e1 0x149a10bc059042e))) (q (q (w 0x1c7c22345278b1a 0x3ac05e477f8212 0x1074223478183ba 0x5142fa478386da) (w 0x9b23c2c38f06e2 0x4a23c3c3a30586 0x5e40c84117822e 0x10741b6412983f2)) (q (w 0x12742c1854f0896 0x126e27384e90936 0x130a3c4c495097d 0x1440c9478b8a8a) (w 0xa1424b851e8f1b 0xdf228fc537092f 0x120422b478f849e 0xbdc2174791840a)))))) (q (q (q (q (q (w 0x1e5601a80ae8f27 0x1d2a3cbc3ab0855 0x3f43ca4799835a 0x1e7617c84308f37) (w 0x1e7e26d856f0981 0xd40b787a1815e 0x147414247a3835a 0x1e9616183548a3b)) (q (w 0x13623d3c4950a21 0x5bc1138495892a 0x1eae23f86ac8f53 0x130c0b6849f09b9) (w 0x130e2bb84d8893f 0x10b226cc49502dd 0x127426d47ad8902 0x1ebe0288190893b))) (q (q (w 0x73a3d8c3a90855 0x24c0e747b38132 0x1ede1af83828f6b 0x139405747b984ae) (w 0x1ef6364850e8f77 0x1312257c4af00b1 0x15dc25f44a18942 0x13161e48446897f)) (q (w 0x153a3dfc1fd0399 0x138c02c454f8e92 0x6d403241b38366 0x1c5420a44e3836e) (w 0x136a3e0c4470e93 0xf041be44db8e8a 0xd4161826e8e8b 0x1f162a7836c8f87)))) (q (q (q (w 0x112e20f84210896 0xb723e3c2c504d9 0x7123e4c31b05d2 0x8a23e5c0af09ca) (w 0x5ba3e6c0ad0f12 0x10ba3e7c145073e 0x7c40e947d1890e 0xa1629082848fa7)) (q (w 0x195a290c0830f95 0xc3c22447d583c6 0x1f6617d82dc8faf 0x14aa3edc6db09a9) (w 0x149c286452b8e7a 0x9a43eec2e10e7b 0x141e2ba85068fbf 0x12362bc848d0001))) (q (q (w 0x1f86025811b01b1 0xb823f1c43508cd 0xef40bd47e5865e 0x139c3b584488fcf) (w 0x1dae161841489cf 0x139a3f4c23d04e1 0x9543f444e7886a 0x1fae26d81688fd3)) (q (w 0x1882119c0f10465 0x5cc0ec47ed828a 0x12ce2b284b28fdf 0x11222b2c77d00b1) (w 0x15e4267477d886a 0x99417044cf895a 0x133c02c47f18696 0xcec19c8726899f))))) (q (q (q (q (w 0x1fd60ba80048fe7 0x1fde2dc81450b99 0x7dc3fcc17903a9 0x1ff637381ca8ff7) (w 0xa323ffc4bd0151 0x752400c3dd07aa 0x2016002880382ea 0x13c00248078112)) (q (w 0x202e210836c9013 0x11c23b0c1f70ec1 0xfa41c2480d865a 0x62e0bb818a901f) (w 0x10541f681af0e4d 0x12440004811881e 0x6bc2b282148003 0x69c231841101c6))) (q (q (w 0x124a248c4650822 0x15960de81bb0286 0xe12259c4b300b1 0x1f9a409c3ef06be) (w 0xadc19f47e7833e 0xd0615b8340867f 0x100a202c2b90809 0xae41ff44038572)) (q (w 0x100615c840087ff 0xb2a0cdc2b90335 0x9c12c42cb8556 0x96e013825a84b3) (w 0xda12ec02704b9 0x8dc1214037804a 0x91611b82448487 0x4a21fcc2b107f1)))) (q (q (q (w 0xae4235412987ae 0x1e8e1d187a288d7 0x162258c4b100b1 0x12d402c44ad895a) (w 0x1ae25c806a80b3 0xa72099c4d10265 0x14d4180429d8a46 0x16342998300896b)) (q (w 0x12e62b785128603 0x15b2268c56f0ab5 0x15bc03545138ade 0xa762b7829c80d7) (w 0x14ba28ac5450a29 0x151425a45238a8a 0x4ce2c08132896b 0x137a288c5770a21))) (q (q (w 0x15e425644df8a02 0x14062bd8504895b 0x146a000c57b0001 0x15d428445058af6) (w 0x16629c80588a13 0x962255c4f30955 0x8e412d42598472 0x97611c825c84b7)) (q (w 0x96a12cc2ad04b1 0xab412e425b855a 0x97e15a825e84bb 0x1b42130c2b504c1) (w 0x5e414644f38bca 0xf3c0a5451b8c92 0x123424984d30a3a 0x175c0a285ea8297))))))) (q (q (q (q (q (q (w 0xc4421b851c89a7 0x14be22684470612 0x14ce03280bb03b1 0x14ca29ac3c90c0d) (w 0x6d60f581b5036e 0x14ce0dd81bd0925 0x61e0c381850045 0x94c01083e10325)) (q (w 0x8b404f84e28327 0xfec1df43e183d6 0x6a41e287268a73 0x156e3c480ae8a8b) (w 0x12de15684b704b9 0x15b620a84c30ad5 0x15be240847f0c99 0x1c9a2bac0350f0d))) (q (q (w 0x12e426045778582 0x15ee0a681cc8af3 0x122c0c7a704dd 0x15e40574095812a) (w 0x1b4610284548b1b 0x205624084730cad 0x205e01a83a302dd 0x206619883370e4d)) (q (w 0x96a40dc5110ad5 0x119212dc4b10a12 0x1d5240ec42307de 0x9541344755884a) (w 0xfa41bb838d047a 0x144c20a84130782 0xfb4282481f8972 0x8842c5881c9043)))) (q (q (q (w 0x1bde37b82e08b17 0x684201482388c6 0xe941bc4403871a 0x1cfe39f8410904b) (w 0x12ea413c54b06d9 0x12540b448298a4e 0x42407d85e89057 0x20be319828c905b)) (q (w 0x5b2418c3d907a6 0x152c287483389be 0xd7c1ca836c906b 0x1e863d087ce906f) (w 0x20e610882130961 0x20ee27a870508d1 0xa3241ec3e90719 0xfa4236483f8c92))) (q (q (w 0x210e39b81c29083 0x1042422c3d308b1 0x109434f48478e26 0xf0c1b0836c9093) (w 0xfbc21184628787 0x21361d484309097 0x2132427c2f50f2d 0xcdc25b484d85ea)) (q (w 0x214e300828c90a3 0x105420882c11041 0xac415784629043 0x37406f846690ab) (w 0x21661ed845890af 0xd4a42dc6290d6a 0x104a42ec2ab055e 0x2b242fc2ab0562))))) (q (q (q (q (w 0xd40b54861804a 0x208416484ae90c7 0x4ec0b44821882a 0x219e080835490cb) (w 0x184a09fc13f06d9 0x4241114869835a 0x21b6349828c90d7 0x5ba1fcc56307f1)) (q (w 0x12c20a3c02b028e 0x149c1724563820a 0x19842d6872690df 0xd8c09f48718d0a) (w 0xaac158840e827f 0x21d61e6844490e7 0x21de0ff81fd0bb1 0x187a189c51f0625))) (q (q (w 0x8a228fc5e90412 0x1efa43cc1ab020a 0x844110487b82aa 0x84c11141a5834a) (w 0x21f60d2872701ea 0x21fe2cd85df0e4d 0xd8e28e83630925 0x21f2440c0f70159)) (q (w 0x6dc285487d90f2 0x142e0a68004836f 0x22160e6888382a6 0x221e31783a90c75) (w 0x142a444c47b0461 0x11ec216488b803e 0x6bc1f78850911b 0x1054207834b034e)))) (q (q (q (w 0x144428985430f0e 0x11142c185850b0e 0xb8a428c2c30746 0xb04394488f8666) (w 0x1ca620a84110592 0x221237ec1ad0df9 0x206c13648918412 0x224e15582ad10be)) (q (w 0x184244ac479109d 0x10c244bc5db0406 0x73a44cc3ab05ea 0x1b9c0e141ff83fe) (w 0xf240a286e7888e 0x111c38a840e9137 0x10941998462913b 0x1b542c28446913f))) (q (q (w 0x228e28984149143 0x1042452c4bf0a7d 0x103a38ac76d0e2a 0x1132453c4630e26) (w 0x1404252471f8e3e 0x58c3bb44a58486 0x1dde25080a88a03 0x96612c85090a39)) (q (w 0x282454c0350155 0x21bc25d48ab81de 0x22be0d6816c915b 0xdaa458c25705c9) (w 0x4e40bd48b38e7e 0x22de0a481c6916b 0x13ea45ac19d1169 0x89420a88b98a26)))))) (q (q (q (q (q (w 0x22ee07880b4844b 0x9ba45ec0f90445 0x136411448bf806a 0x125624a816c89b3) (w 0x1502460c1ad102d 0x11cc21744b98972 0x5bc3cf80ac9187 0x11523cfc3a1006a)) (q (w 0x11b2462c31908fe 0x148c2ae48c788e6 0xb8c41480a89193 0x89c23083529197) (w 0x144c27c853f0826 0xe8c05784c1097e 0x4240d680350586 0x233e175842e919b))) (q (q (w 0xe0c2ae852305c1 0x14b4268838691a3 0x23562aa838291a7 0x1ec246bc109044d) (w 0x1cdc0e247b185de 0xb0c1d1841291b3 0x237638e822691b7 0x234a46fc8d50825)) (q (w 0x20da469c39306be 0x20c3cd4837828a 0x15de164857691c3 0x9a2471c08b039d) (w 0xccc40c84b7047e 0x239604680b4896f 0x89a473c43d0e4d 0x239a474c2110352)))) (q (q (q (w 0x95c1c448e78876 0x8a438e835291d7 0x2bc0e0816e91db 0xd2a477c4c3097e) (w 0x1c9c41085770532 0x42c1f983ed087a 0x89c234875501f2 0x13e429f856b0b22)) (q (w 0x207420e83829043 0x1b4c477822891e3 0xd4a479c5470a7e 0x138c11748f58586) (w 0x222423d88f78222 0x10941f787b89113 0x5560aa81d08f73 0x1eda409c3911025))) (q (q (w 0x1ede1c8842307de 0xd2a295c52b05c1 0x9b247cc4450afe 0x237a47dc39704ae) (w 0x237e1cb825707e2 0x2074381c7030711 0x104a47ec3ef0422 0xcc16388fb1036)) (q (w 0x240609d88c091ff 0x240e1e4839d0f81 0x2b2482c0fd0dd5 0x1f8a483c2230f12) (w 0x1c6422449098e0a 0x72c2b281c48e33 0xfcc1f687268acb 0x243617784309217))))) (q (q (q (q (w 0x1c9c487c437088d 0x243a488c1a90a8a 0xfc4209490f878a 0x84c39349138732) (w 0x95c41149158422 0x245e19c842507de 0xb7409d807d0395 0x248cc2490ef2)) (q (w 0x12bc0a1813d037a 0xe7c0a281689237 0xdc43b388a0923b 0xf1c28e4767828a) (w 0x248620e8444923f 0x1dc23a4c7490899 0x70a3b8c3c9028a 0x248e2a5880b9016))) (q (q (w 0x2496299807f0389 0x249e25784b10002 0x72c0e180850a65 0x1eee3dd81ca9253) (w 0x13fa495c08301f6 0x23fc47e887d0fe6 0xe8c0d68257122e 0x1c9a27fc42307de)) (q (w 0xd2a43ec335065e 0x1b84294452b8a56 0x24b623d842e8a53 0x8a2497c47b0dbd) (w 0x10c2498c1ab0216 0xc1428e4933874a 0x24d622484470532 0x1e4a49bc4390891)))) (q (q (q (w 0x14a4224493988f2 0x9a2294c4390fca 0x135a41ac36b106a 0x23416e493b8dc2) (w 0x1bb610486ec927b 0x206e20a881b04dd 0x1192459c3c91165 0x12842cb4847908e)) (q (w 0x4243aa893f815a 0x250629382e68eab 0x15124a1c25705cd 0x1db22a2c1b1079a) (w 0x11e421549458a9e 0x25260848228928f 0x1924a5c00d0489 0xdc24a6c1210222))) (q (q (w 0x504249494f828a 0x254e210836e92a3 0x2040e249558386 0x524299800112af) (w 0xbfc05c49598282 0x39c05a40b9818e 0xbfe1fe846c818f 0xff624685030485)) (q (w 0x247a3f8c32f0fe1 0x124c22383090622 0x21c20f81bb0ec6 0x79c0e581c30102) (w 0xc261848936923f 0xd841b149378a3a 0x256e161834a86c7 0x25761838331069d)))))))) (q (q (q (q (q (q (q (w 0xf1e21b83c7088d 0x5140de807f038d 0x5460a881cc92bf 0x208a379c68f0de5) (w 0x109419988d1083a 0x6b4110482384ae 0x119a4b0c1e311a3 0xafc16387050fe6)) (q (w 0xfcc22389030afa 0xf241ce884707da 0x12423c435084a 0x20941bb89638042) (w 0x100c1c681610772 0x17941464965874a 0x1f5e21a87d68bcb 0x259e0f381e10ca9))) (q (q (w 0x2ba4b4c30f0e31 0xb72016c085005a 0x2824b5c08d05e2 0x4243ca496d81d6) (w 0xd7c1c8838492df 0x157429182e292e3 0x25ce19983ef12e2 0x15f44bac6db12e1)) (q (w 0x1114211897787de 0x204e211881292f3 0x25e61e4843512f1 0x150c222840d0695) (w 0x25ee2c785950dc2 0x227c205840911f1 0x102621a833312f6 0x25ee1af839106d9)))) (q (q (q (w 0x11cc216497d8792 0x2606251853a92ff 0x25ca2b7c56f0d55 0x25341164973884a) (w 0x25144be498383da 0x11cc31449458792 0x26041a749858c4e 0x26260f981ce930f)) (q (w 0x227a4c5c3c90e29 0x25d42b34407880e 0xfbc1e483910822 0x155420849758846) (w 0x251e17a89468aab 0x22861e488a112f9 0x25f61c388c905c9 0x263603e813b03a1))) (q (q (w 0x11324c7c96d03b9 0xc3c2bfc3550afe 0x40c2bf499181fa 0x2354207457f861e) (w 0x2646161899091ab 0x89608482c30449 0xd324c9c5230aa1 0x2542f5434d8a7e)) (q (w 0x265e36e8382932b 0x25f24ccc43508c5 0x25f612b839306be 0x1b3a4cdc33305c1) (w 0xd4a4cec23f0482 0x42c1aa499f858a 0xfbc41149a1858a 0x77c11649a3872e))))) (q (q (q (q (w 0x269e4d18634934b 0x7bc4d4c96d03ad 0x23d24d6c0a31357 0xccc47c49af8666) (w 0x214621a82c310a2 0x100c1dc82d506ed 0x229a4d8c25f071a 0xf2418583051216)) (q (w 0x41c25b49b3886a 0x103c1aa83ed07e6 0xcdc28885130a86 0x23e42c185850b0e) (w 0xb0c21a83c9088a 0xf4c22944b7873a 0x26de04b8004936b 0x9624dcc6e10889))) (q (q (w 0x21ba12cc3330662 0x32c05e49bb84ae 0x6140eb8079054e 0x8400b818102fa) (w 0xe4c1b640498092 0xf243b3407986be 0x60627c822682fb 0xa321c9c9a70c5d)) (q (w 0x22b405447678d2e 0x1e2405449bd84ae 0x2706014881a937f 0x270e161839704d1) (w 0x76a4e2c3d708a5 0x137c0b441db82f2 0x22ee01488ba938f 0x135427a81670452)))) (q (q (q (w 0x136e26d81c282cf 0x5a61cc81ad02d1 0x3624e4c13902c9 0x53c0c548099012) (w 0x272e347828c8317 0x225a4e6c61b0519 0x80c0db487790ee 0x62e1ea818a836f)) (q (w 0x244a3dcc3910f71 0x178c43f4897834e 0x244e0fb880490ff 0x222248bc43d122d) (w 0x78449548898406 0xff611b83fc9257 0x15fa3b8c3990ee1 0xabc12c457f83ca))) (q (q (w 0x273e213886e84b3 0x1fca40cc2af1031 0x109c46f47f3855e 0x21f6157887c91bf) (w 0x242a2bbc2ab0aed 0x80c47b490b8562 0x2746212899a91ef 0x5f24cec2371339)) (q (w 0x740c9417d83c6 0x64e1d188fe803b 0x26f247ec42311f9 0x217c39448ff884e) (w 0x204643988108e53 0x1242439c1b11221 0xccc410449190aa 0xf8c14483e69043)))))) (q (q (q (q (q (w 0x96611c825887c7 0x64a00ec2510039 0x203447a4193835e 0x244609a800487cf) (w 0x124a086c4cf0219 0x2622267c143027a 0x584002408b8116 0x26f618287269313)) (q (w 0x24a24e9c30b0899 0x242427a492983c6 0x11c06c490990d6 0xeec0ea40478242) (w 0x119c0cb84628777 0x1cfe1f7873e93ab 0x20624ebc4df02d5 0x14ca4ecc1af034e))) (q (q (w 0xa241954087810e 0x1b843b181c48513 0x268c30747638d92 0x277601987c693b7) (w 0x277e32b84790c99 0x11524f0c417088d 0x11cc4f1c453054a 0x20c07d874a93cb)) (q (w 0x27a602d80a093cf 0x19ca4f5c3c906e1 0x18224f6c39f0746 0x1aba4f7c6070722) (w 0x27be4f7839f0732 0x17f430189db0c11 0x53437649db8c0a 0xf7c1eb828c8ddb)))) (q (q (q (w 0x195c4d1865093e3 0x181a4f9c64d0c8a 0x18124fac9ed073a 0xb0c48149f7835a) (w 0x53c1ee878e93f3 0x27ee0fb88028f1f 0x9824fec1ad0bed 0x9ce13c82730752)) (q (w 0x1af213cc31b06b5 0xa9a4ffc6b10792 0xbdc1ad4a01864a 0xe7c39f88369407) (w 0x10842a6836c940b 0x109431a4a078b06 0x282e27280a89413 0x1b2c36a85830f05))) (q (q (w 0x51431d478389d2 0x1cfc4bd4a0d8d5e 0x1adc1f786be8e7f 0x2846486825e941f) (w 0x284e15c82b50719 0x1db250ac09b0009 0x11c434b46e38dc6 0xadc15c8435142f)) (q (w 0x286e0f1876c9433 0xfa50ec2570cfd 0xbbc13887430496 0x287e15a805f0566) (w 0x2b2510c38d0d15 0x289601a8a238942 0x11c20ffc09903fd 0x1262513c2b70572))))) (q (q (q (q (w 0x15ec00244998216 0x9c400c803e9453 0x28b60f888849457 0xb82517c3330e31) (w 0xccc469c25711a6 0x148607e85209463 0x2472509c3a51425 0x28d627c8a338986)) (q (w 0x7ec3914a378442 0x28ee36f85c69473 0x15ca45cc8b90825 0x1840504a3d9066) (w 0xfa030ca3b0146 0x9361388743049a 0x5723a1c8830f7d 0x5440b247bf826a))) (q (q (w 0x7c3df41519426 0x54444281cd039e 0x7c430d406380c6 0x10f42bb406380c6) (w 0x227c10882130876 0xfbc209867f0ee6 0x1a5c32d85a70732 0x144c27a870508e6)) (q (w 0x40c0d6822909f6 0x18cc0f0847f0d06 0xa1c14585e500c6 0x54603084810c92) (w 0x1a2c509891d0d0d 0x8a427c84c302a2 0x192408181ad03c2 0x18423f84810d06)))) (q (q (q (w 0xa2c2f280630c66 0x281c0e14151850e 0x5141e48783123e 0x196c2d382a9073e) (w 0x17940a8869303ce 0x18c31982870516 0x1a2c26181688aef 0x22162bb86871426)) (q (w 0x280c34b83030ef9 0x3c4081868308f2 0x13e42c182291477 0xadc4f385c7110a) (w 0x1a4c0f380610566 0xa1c14585e502a2 0x22160318633035a 0x1bf41148a3b0b8d))) (q (q (w 0xacc15b84f90b06 0x54434981e700c2 0x6b4143828b0bca 0x19b251dc0630c66) (w 0x10c41d58389143a 0x2876509868b05ee 0x7143708533126d 0x171c37e808309ee)) (q (w 0x1c541e283cd143a 0x116c1f78423090e 0x18432d85a70552 0x17940a8869303ce) (w 0x6b410c82870516 0x1a1c509868b0732 0x18cc44281430aee 0x28ec2ac86cb00c6))))))) (q (q (q (q (q (q (w 0x204267851c9477 0xf3437087630612 0x8a438f84f7078a 0x11e4341830f0206) (w 0x6b44428a3b0d2e 0x18432d85a70552 0x17940a8869303ce 0x18c31982870516)) (q (w 0xfbc44f867e910b 0x15dc3438a130d16 0x1df42be8705086a 0x79c2428683061e) (w 0x1a5c143828b0bca 0x184442864908f6 0x18c31981510d26 0xa1e22581c882a3))) (q (q (w 0x1db42bbc4a30af9 0x221619984250792 0xeac34589a30cd9 0x22143434a3b9426) (w 0x121434184311476 0xfbc50e488580c2 0x284c218868b071e 0x1b6c26f891d0d0e)) (q (w 0xc0c3be857d0b12 0x121c0d6811f1406 0xacc15b88850c92 0x109422d815100c2) (w 0x22160318633087e 0x19b2501ca3b0861 0xa401d830310a2 0x22402780b501b2)))) (q (q (q (w 0x25d43458161000a 0x68c50186870792 0x121408e8683045a 0x77c0f186490c36) (w 0x18cc03085a7110a 0x247230dc15100c6 0x19240d6854709be 0x18403186330902)) (q (w 0x874519882090a3 0x19b4161885106a6 0x169c154868b0752 0x6b4199838f0cb6) (w 0x11fc3418a3b0d0e 0x18cc03084810c92 0x28ec343897300c6 0x2086030847f0d06))) (q (q (w 0x1fd404484a302cd 0x20840fd81d5116a 0xccc0d68687028a 0x10c434186491476) (w 0x186c349847f0902 0x18cc030828b084a 0xae450b815100c6 0x83422c4167856e)) (q (w 0x186e4d18a208517 0x1a0c50b82b50572 0x10a417c82f70cda 0x18415b82b902ce) (w 0x268c177866c82cf 0x1a0a3faca270d2e 0x287a3fac7f505d6 0x78c27f866d0756))))) (q (q (q (q (w 0x192450c83c5079a 0x11e424286930d2e 0x196c2d382a908fe 0x18cc0b385c700c2) (w 0x13fe509868b00c6 0x28ec126c24d0cd9 0x1a0c51386971346 0x284c34587f509fe)) (q (w 0x59c15a805f0566 0x1094199898689ff 0x1a0c32486970212 0x1a4c23f848108e6) (w 0x18427f86870792 0x151a27fc1670b8e 0x6b4084834f138e 0xccc03084810c92))) (q (q (w 0x59c2e38a270d2e 0x18c3198145073e 0x11144e385889043 0x20843498a190812) (w 0x18c319839f028a 0x1026513869709fe 0x1a2c3fa89a30499 0x10243438a131476)) (q (w 0x17c1598a270d2e 0x9e2126c167056a 0x78c38f80f105d6 0x12143498649035a) (w 0x13fc126868308fe 0x54403082b3056e 0xc4a126c0630c66 0x284c345884b0672)))) (q (q (q (w 0x1db414c83c90d0e 0x13dc38286e1121e 0xd6c078822909ea 0x196c15482b3056e) (w 0x1a5c1818151017e 0x19240f181ad08f2 0x1a0c23f8693090a 0xbac031863300c2)) (q (w 0x1a0c23f86931432 0x23d20a8c24d00c2 0x6b41d1803511e6 0x186c33642798212) (w 0xad415c8429143e 0x10260a8816700c2 0x205c0d78881095d 0x169c15484a109be))) (q (q (w 0x215c40844ff806a 0x151c2b9859706a6 0xfcc1f6850509fe 0xc1418583c9114e) (w 0x1a1c34981451432 0x1a2c3248a130902 0xe8c16189a304f2 0x18432d85a70552)) (q (w 0x171c12680630c66 0x544199842502ce 0x28ec515824680c3 0xd0c15a805f0566) (w 0xea44b9868a80bf 0x19b402f8687143e 0x59c0a8840900c2 0xadc15c8a170cfe)))))) (q (q (q (q (q (w 0x18604381ca80bf 0x1a3a031c0a31351 0x79437e405f80be 0xf34188844c810f) (w 0x220c37d87be82a3 0x238a0b3c1cd003e 0xf344e942478412 0x17e02f8600849b)) (q (w 0x8a2154c2c910cd 0x42e08582b38362 0x116215ac2571385 0x11fc21742b783f2) (w 0x10260f784528573 0x22e411344ff8902 0x1af439185ee8b4f 0x171e0ef81e303c2))) (q (q (w 0xa0c00081710265 0x14dc27083150502 0x106c2598059095e 0x84408488610832) (w 0x179202cc2930426 0x21b2099c3270646 0x71a0b8c5f1064a 0xa4c1a942819416)) (q (w 0x106c1404283869e 0x17bc19386bc8503 0x2bc27281c68527 0xae20d802b010a) (w 0xb72140c1090501 0x139617784e18492 0x230434f866f0d36 0xd4c16480588c03)))) (q (q (q (w 0x89c0f1845f069e 0x150c27c81c310ba 0x137426186c90f16 0xac0d6841b09ae) (w 0xa0403f80830212 0x109448e86008057 0x106c0f1889a80b3 0x210c1144601882e)) (q (w 0xc9c2f3461b8836 0x109401580590d42 0x78c140808300fa 0xae08481ad0c36) (w 0xf6c02cc3d31399 0xdec15186a10503 0x1a6c09d83a5104a 0x1a740158145084a))) (q (q (w 0x169a319c4250846 0xe8c161845f08ba 0x1ac43bc867704f2 0x4ec08484230d6e) (w 0x11760d6802b028a 0xf0434d88250d39 0x117431981e30efe 0xac09d8145035a)) (q (w 0xae2128423082e 0x106c0e181450d35 0x78446c86fc88bb 0x1a6222fc41b0106) (w 0x5ba2d3c02b084a 0x189226dc41b09b6 0x19260ef863390b2 0x1c8a32dc2eb0d31))))) (q (q (q (q (w 0x19bc01a84db03be 0xe3c1d485e7028a 0x1ccc215845f0d36 0x109434c847f035a) (w 0xac212865b0056 0x109421188490d3a 0x180432dc4250d42 0xf042c18a1a8cdb)) (q (w 0xc6c48c875d0d96 0xea417a845f0bce 0x19b434c866f0d36 0x196c0f1802b084a) (w 0xae21284230d3a 0x19b621284230d39 0x1174274849d115d 0xd432d81e3084a))) (q (q (w 0xae015826313da 0x11762d382eb0861 0x1a7422e83a50055 0x109434f84250846) (w 0x117602f84e28057 0x192a271c39f06d9 0xae01585a7884a 0xe7c1e486d9038d)) (q (w 0x196e20c841b028a 0x19fe09d83c11049 0xf241b689d70aa5 0x8ba341c1450832) (w 0x26c2343c1df0346 0x1a2e1d28933121a 0x1094211845b0d3a 0x1a4e24e816a8d1f)))) (q (q (q (w 0x70a347c68f1091 0x8f409d826f0f7a 0x1a5e20d837706f2 0x1ef633783a91219) (w 0xac21289ab0d41 0xd43de402b8146 0x1a7434d839f0d06 0x1094347802b0846)) (q (w 0x139e27381c28057 0xae212802b0d3d 0x180a347c3a90bf9 0x2272015c02b084a) (w 0x272a3dec39d0792 0x7e431247bf8646 0x19e03388388feb 0x1762408c23d05b9))) (q (q (w 0x2086193813302f2 0x26141eb83df0ecd 0x10fc22a845908e6 0x279419485f29087) (w 0x17c3fc828c90a3 0x1f9c236862890cf 0x210c4288867130a 0x10fc0ef81e103aa)) (q (w 0xa323f3c1df1006 0x1f54360428d80be 0x17c40f185dc8fab 0x94416e484392ce) (w 0x1d343094851812e 0x5141e4836c90cf 0x1ae40f186509103 0x1b6636c81c2910b))))))))) (q (q (q (q (q (q (q (q (w 0xf0435a8145073e 0x106420d84530e76 0x834193885a915f 0x117c30d85f3028a) (w 0x11fc3568109035a 0x17c363485b8056 0x19602f80648d8f 0x1ba23b0c05f0ec1)) (q (w 0x17c08b46e980be 0xf8602f83e0822f 0x14020dac05f0369 0x17c4a6450180be) (w 0x222602f8888916b 0x260a45cc05f11ed 0x17c40048d980be 0x17e02f89f09003))) (q (q (w 0x24d2457c205115d 0x25241e284f70dc2 0x133c479c1ad0efe 0x105c33585a50cb2) (w 0x198424988f291ef 0x51409e86850b5a 0x7140e1808500fe 0x23d2479c4170836)) (q (w 0x1d7443985fd01c6 0x11241e083cd060a 0x160c1148223088e 0x13ac365854309f2) (w 0x16742fd85ff082e 0xb641be48738212 0x253619688f49233 0x1ae24c1c7ed0be9)))) (q (q (q (w 0x109c3114987884e 0x261c35049c78c3a 0x1a6c21386ae930f 0x275e213869893a7) (w 0x109c30149f18d4e 0x8f43e14a038c12 0x1fc48c82dd11ee 0x1b2428881c500fa)) (q (w 0xf0427b84f90276 0x4243bf89490c36 0x1f0e0d684170836 0x632420c8410825) (w 0xd43e6418d82ee 0x18040d6867311ef 0x280c30089d29427 0x1dfc33f861a942f))) (q (q (w 0x1a9233fc4170212 0x284e3008a130212 0x286633a84270cdd 0x28762f384270bd9) (w 0x287e275878b0159 0x1b32510c30305b9 0x8143ac4a278782 0x19cc1b686170782)) (q (w 0x1b5c20c86790c8a 0x106c33981450386 0x144407e834c8daf 0x19421a6c2c30aea) (w 0x20fa3acc64b084e 0xbd44f84a2b8646 0x105c20d889a9467 0x1aec21386a29477))))) (q (q (q (q (w 0x261a520c02b147f 0x24341d48a4108e6 0x78c213864a9487 0x274a522c43f110a) (w 0x105c20d8a031136 0xea4520847b148a 0x274e521890d0756 0x205431487e710b5)) (q (w 0x1f9e015860f0d82 0x1d8242dc1df1351 0x11e435549e993d2 0x1eac3604a4388e6) (w 0x15e42ba47ab9486 0x15e601a82df015a 0x19e408482790d42 0x11cc23d86550c1a))) (q (q (w 0x274c01587ab0fce 0x26c434186b48fcf 0x10c433d80350746 0xac35184270d76) (w 0xc9442880049363 0x27ec3fd87671487 0x29160f386290be6 0x28fa523c23d04dd)) (q (w 0x291444d86b50d16 0x105c20d89b10852 0x274c015860f0056 0x291c1bf49b18fce) (w 0x144401a83a30586 0x13e450c83c10276 0x252433f877f0c36 0xd0c20b8a13035a)))) (q (q (q (w 0x4ec392467f8212 0x1f9c20d88730386 0x20f444e48738862 0xb0c43989f50a6a) (w 0x284433f8a030bfa 0x1f9c42d89d3082e 0xf0444e467f8146 0x1d641c6869707d2)) (q (w 0xd41d182c30c9e 0x19142fc889b1422 0x105c20d885b0cfe 0x26c423d87e713a6) (w 0x1cdc479467f8146 0xe3c0d687c31292 0xfa42a183e68d2f 0x14d44f0889d0b0e))) (q (q (w 0x17f41618a03074a 0xe3c20b81090d2e 0x193c499875887cf 0x216c1f385f91136) (w 0x105c20d867f0852 0x26c423d87e713a6 0x24ec4f043e78146 0x27c441283c102da)) (q (w 0x105c20d889b0d4a 0xe8c0f184db0276 0x18144fb8671006a 0x26c423d847913be) (w 0xac4e987e707ce 0x121423d86ac87cf 0x1a5e11e8a208cff 0x1a8a33fc67f13bd)))))) (q (q (q (q (q (w 0x183c33d82790af2 0x11b239bc1090056 0xea439b87c38716 0x236a39bc3e7085a) (w 0x11b447783e90ad6 0x1f9e08481ad006a 0x1f3241ec7371481 0x6b401a87e78fce)) (q (w 0x20f40848a031432 0xf9c216838f0756 0xbbc217483d8e6e 0x20f41d783e710e7) (w 0x1cde39b83e7085a 0x233c27987230d55 0x20f61eb828c89e7 0x77c0f181e109e5))) (q (q (w 0x13ce01583e70e6e 0x10b41d488cf0ce1 0x2862479c73707ce 0xf9c21788f31466) (w 0x51426d48f38e6e 0x18144fb86a5006a 0x10b41c78721119e 0x23cc279873707ce)) (q (w 0x23ce46789f089e7 0x13ce1f3873709e6 0x19e43478a3b0ce5 0xd434147378752) (w 0xac360860f0d6a 0xf9c390842d071e 0x216e051885a8d07 0x19ec339889b0dad)))) (q (q (q (w 0xac20b841b0d1e 0xea439084f3071e 0x1b5e42d83e7085a 0x195c30788af0c51) (w 0x1a0a457c7c30056 0x216c36b88af0f86 0x1a0e1f3842d09e6 0x13cc05189ab0eb1)) (q (w 0x22e411846d78d06 0x18a40f385f3115f 0x22e60ef86570d82 0x11bc1188111067d) (w 0x1d644c381e7143a 0xac36b88b903be 0x1a0c1a184f307ce 0x22e61778a188daf))) (q (q (w 0x271a290c41b0a41 0xd42908a1d1112 0xf9c21786d71172 0xac51f84f30eb2) (w 0x13ce3418a030d06 0xf9c279868311e5 0x13ce1d4894687cf 0x261a341c4170989)) (q (w 0xf9c35f46d7942e 0x1bcc3ae48898056 0xf5c4e548b9874e 0x251e31288f387be) (w 0x186c14981df08b2 0x10fc1f381ad08be 0x1adc45c87650212 0x194c354869f084e))))) (q (q (q (q (w 0xf9c30583e7037e 0x1a7c2bc827888bf 0x15e61f386770212 0x10fc0f082930c91) (w 0x194c2bc86a88527 0xf9c305845f07ce 0x4ec1e086e688bf 0x106c1d387790eba)) (q (w 0x109c34f4649882e 0x26c632486e78d6e 0x106c4d8889b0d61 0x274e0f183e7082e) (w 0x15e24efc13b06f9 0x1af41f3865313a6 0x117e22f83e70d52 0x182a2bcc24b05b9))) (q (q (w 0x272a22fc3e708be 0x1bcc36649d38ff2 0x22241f38a1388ea 0x1b542714a1788be) (w 0x1b340e183c109d2 0x288620c841b0b8e 0x1ac2519c1df08a9 0x6fc50b87651442)) (q (w 0x194c22f888908ea 0x272a22fc3e70c16 0xf9c50bc3dd07aa 0x13ac3c580aa9483) (w 0x2622522c41b038a 0x29261be8a4784a6 0x6b401a84db0276 0x78c4d886770746)))) (q (q (q (w 0x189452086e707ce 0x117c35e860b07ce 0x19da520c3e70ca6 0xe840b548a99152) (w 0x28ec3584a4b806a 0x78c3058a41149b 0xf9c329845f0d7a 0x1e0e3c181c288bf)) (q (w 0x1892520c9e31395 0x11b41fd8a41040a 0x117c21386b708ee 0x293e01583e70d7e) (w 0x1d74312818503a9 0x26c43bc83a703be 0xc0c0238064830b 0x1d7c22280bb000a))) (q (q (w 0x18942c189fb03ae 0x79c03e854d0bde 0x196c1cf836d03be 0x1ac43b289ff1136) (w 0x106420b841b030a 0x1adc1f386bd037e 0x11e1f3869f084e 0x272a1d3c32510a1)) (q (w 0x196e4fd87fb1486 0x26c62f788518c4a 0xd452249ff83ce 0x1f6412789ca9487) (w 0x1f6419289ca8fb3 0x34c0c189188fb3 0xcfc07480ed019e 0xf541fd853908e2))))))) (q (q (q (q (q (q (w 0x80c521807d0fb2 0x27fc29085ef0c4a 0x1afc34f84270d6e 0xd405182fb0056) (w 0x29341f386770d52 0x28c1f382fb13fe 0x1a7c52786bd008e 0x1892015c3e708be)) (q (w 0x2202023c1df0e76 0xf6422840cf8832 0x93c14640e98646 0x60e2bc800481db) (w 0x272c18e86d10c49 0x109c35b846d07f6 0x1af434f847d07ce 0xac22f888907ce))) (q (q (w 0xc5c17482cc849f 0xd741678064859b 0x7b406c42cf862e 0xb3c16b8065009a) (w 0x22a2026c317024a 0x13ac3c586e9059a 0x17bc04181e7038a 0xfec19e89cb009a)) (q (w 0x106c23682ff08de 0x11f41f384270d6e 0x222412783e70d3e 0xf9c305845f0056) (w 0x13619187668057 0xa32127c1fb03ad 0xb3e1e982cd87b2 0xa3217fc13302e1)))) (q (q (q (w 0xca44e5433d8646 0xf7c194845886bb 0x117e3fc828d07cf 0x78c2db85d30b76) (w 0x14862df81df03c2 0x14e62ea84250b91 0x19b451f46d18056 0x1482345c68b0cdb)) (q (w 0x1f843b045218056 0x1f6604683270dd3 0x192c0f085e70c3a 0x1f64314488183be) (w 0x77c32b81e10be6 0x1f6421288808fb3 0x23942f345218a42 0x136c07881030052))) (q (q (w 0x1a6c0d681450c36 0x222630186990c96 0x40c01488e50be5 0x51430d84db01e2) (w 0x183c35686b5035a 0xe3c44484250cae 0x2472454c2f30862 0x23960e184e9093a)) (q (w 0x1a2c29088a90da1 0x1a2e3a785be8a43 0x114a290c521090d 0x77c2dd89e3107a) (w 0x169e2d386568e9f 0x1484454c6df0da1 0xae417b85388a43 0x1a824ffc5210056))))) (q (q (q (q (w 0x1f540f18a3f884a 0x24cc51d869a9487 0x109433686a10c06 0x27fc3688a4305ee) (w 0x24cc3364a458a42 0x183c3d58a3b0d6a 0xbdc1a18a43148a 0x169c29089ff0da2)) (q (w 0x148436882f7085e 0x169e42486be8a43 0x40c30d45218a42 0x1a2c32446d183c2) (w 0x24ca324c02b0ba6 0x1732324c64905f2 0x16e42e9868b1476 0x19243ce88498056))) (q (q (w 0x13a43ba88248c93 0xb0c44e881f0782 0x1a2c2e181ad0746 0x106c2dc85cb0ba6) (w 0xe341f4802b082e 0x6b446d468b84be 0x192438d868a8eeb 0x1c6c424464992fe)) (q (w 0x1926290897f0c92 0x192345c11b0169 0xf4345481f807a 0x27fe01c80b4807b) (w 0x1924015871b0b7d 0x148423987c28c93 0xe43454a3b8c92 0x244c28080890d17)))) (q (q (q (w 0x17aa521c84310ce 0x105404685f10792 0xa40788513016a 0x1b4426d861b09d2) (w 0x136e0d6841b0386 0x11240cb80dd1379 0x1dd4468810b0452 0x144c27c85830c37)) (q (w 0x6b420b84e90d96 0x1c7638e8228937b 0xa405a80f111ea 0xb0c134826f05be) (w 0x1ec25a858685bf 0x123c2468935065e 0xb7428185070606 0x1f420b823d048a))) (q (q (w 0x1b842b5861a80f7 0x145c28785110da6 0x71403e807b05be 0x1f041e683c5137a) (w 0x1acc34285ad0cc2 0x136c0a28143027a 0x105c20d81ad0586 0x1a9444d86aa80f7)) (q (w 0x105c20d873700f6 0x1ee21483a5071e 0xd2c42983b510f9 0x8fc16e8303064a) (w 0x150c046836b047a 0x175c0d881a90a9a 0x15fc48185830b0e 0x17f429a82c30d06)))))) (q (q (q (q (q (w 0x1674302860d0c0e 0x290c444807b0bf6 0xe3c20c84170852 0xe9451d88490752) (w 0x192429087c30c92 0x4f623986de80f7 0x1216fc02b0b7e 0x1fec04682dd003a)) (q (w 0x219c18181a313f6 0x111420a81df1086 0xbcc2c1856b13c2 0x195406783c90a9a) (w 0x193c32282c305be 0x1ec2df85f90c9a 0x19241c783a50752 0x76290802b082e))) (q (q (w 0x1ee2e484270b9d 0x1ea067c02b027a 0xcfa16fc02b0e36 0xfa423884b5813e) (w 0x1ec27485130eea 0x244a26dc9f10056 0xc3c16e8a1d04a6 0x22ec0b645038606)) (q (w 0x162436984df0452 0x6b428184490c37 0x71403e8417138e 0xe3c0f1841b09b6) (w 0x1ec16f83ab1432 0x1ec17989f10056 0x33c4c386d70056 0x148400e8a030eb2)))) (q (q (q (w 0x33e23c8720803b 0x170c1d08a2706d9 0x70c27486d509e6 0xac20c841b0e9e) (w 0x33c2e687f708f2 0x230a16fc02b0b72 0x212216fc2df05ee 0x7449c82df019e)) (q (w 0x1e4c03d40cf8a42 0x7423c802b019e 0x1ba4312401d8a42 0x22400240cf83be) (w 0x1d841ae87e105bf 0x77c31289fb0ff2 0xac2e8841b11ca 0x6b436885ef0d62))) (q (q (w 0x1aa41aec1bf0eca 0x7dc374441988ea 0x13ce30086bc89b7 0x70a20cc6b10832) (w 0x106e0d6841b0fd6 0x285c1be450383c6 0x19dc1d1841a8c03 0x192637382931172)) (q (w 0xdea341c01d0915 0x1a0c324813b148e 0x1b9c29086530832 0x743058343003a) (w 0x18941ed8a488c93 0x122c149841b0276 0x10641a18649071e 0x1b9c29086530c16))))) (q (q (q (q (w 0x1804312448b803a 0x140c523813b0c93 0x1b9c0c286770746 0x1aa423a85038d7a) (w 0x182c29084190916 0xdf220cc01d0ca6 0x4ec312848b87b6 0x19dc52383a30836)) (q (w 0x1a0e2e386e71172 0x106c3e0813b0e89 0x291c0d683a30586 0x1a0c35e81850cee) (w 0x61637384170b8e 0x6143548a130a05 0x182c1ae81858c16 0xd7451086a886bb))) (q (q (w 0x182c0c287650d62 0x61435884f3037e 0x194c30585210832 0xc9c49e401d803a) (w 0xd761618834830b 0x1b0220cc1f908a5 0x109430e441b947e 0x140409383e10c52)) (q (w 0x7423d802b0a72 0x13ce00e847b0cda 0x22a43e1888d1151 0x1ee015807b0a07) (w 0x1ec33684b508dd 0x1e4c00e84f30a06 0x1ee00e84f300f6 0x12d6129815706f9)))) (q (q (q (w 0x174400e83e10c49 0x1402279c02b00f6 0xac2e884f3024e 0x111a00ec01d00f6) (w 0x74373402b8f8a 0xc9c145401d80f6 0x189c10185f080f7 0x7450486408517)) (q (w 0x140e192882e89e7 0x189402782d301b1 0x2ce0b080050166 0x2ca169c4890e45) (w 0x10d44b440b18162 0x14860d682288167 0x148427e854311e9 0x78408182f10cee))) (q (q (w 0x194c30580b10bde 0x1afc34f83330c7a 0x7dc31240b18d52 0x2cc3fa86bc8b8f) (w 0x77c2e385ef0206 0x1afc34f83330162 0x189a058c6a90ca6 0xbcc05845c783ee)) (q (w 0xc3c0f287188163 0xccc08184350cdb 0x1b460f881cc8d07 0x2c236ac1df039d) (w 0x260437546d78116 0x1a7c19981f50d7a 0x40c35f8093039e 0x1aa432986d70bde)))))))) (q (q (q (q (q (q (q (w 0x1832058c0b105e6 0x184236bc5f703c6 0xb7c40446e78e9a 0x122422a471993f6) (w 0x18603081c28e6f 0x96a3a2c1f90c21 0x84c45e425b855a 0x1d3e0fc88588e9b)) (q (w 0x133c03047598c3e 0x3cc07f84b08f87 0x1f860d5883881e7 0x1762080c101133d) (w 0x40c33647eb861e 0x82e10586288cdb 0x178241ac02705cd 0x1a4086484984ae))) (q (q (w 0x117e106845e80d3 0x1c62444c7fb0519 0x95c4e8471983ee 0x432454c6a10cf2) (w 0x5e41df48b98356 0x1ac43788a049177 0x77c24481ad008e 0x6744e440478d6e)) (q (w 0x7ec378c1d5033b 0x2396179869e917b 0x187449cc1f90de1 0x261e17985ee927b) (w 0x1a7a4cfc2f30d7d 0xbc433b86b71346 0x2c6058899f05e6 0x2c605882f30d51)))) (q (q (q (w 0x189a4cfc9f30c95 0x95c13549bd83e2 0x239c1fa889e938f 0x40414182110e4e) (w 0x14ec111874d12ba 0xccc29885270da6 0xccc12b82e70206 0x40619982570dee)) (q (w 0x1c1429387e31151 0x1bde3f9884a85cf 0x22a608d87610c39 0x182a473c0390009) (w 0x7ec1694047808e 0x1ac43b2872a85a7 0xc0c16e823d0492 0x1a34080834f0cee))) (q (q (w 0x40c19985b10cca 0x70c20f884a8203 0xb7437989190276 0xa5c1fe472b8492) (w 0x406080869e92bb 0xe5433b872b0d61 0xccc31e81010736 0xccc42541018d3e)) (q (w 0x250c33b472b886a 0xe541b749438492 0x250c358876506be 0x1df418182dd047a) (w 0x16542a586e10a46 0x200a4a1c3330b1e 0x246a401c62503f2 0x246e0e581c50356))))) (q (q (q (q (w 0x18743b089fb11cd 0x244a454c8a9016a 0x180a345c7610d16 0x27ec31248e7911e) (w 0x150c08049c9800a 0x13f438286c90a96 0x40c29084f509ee 0xb4c31e85ef008e)) (q (w 0x2c430583810e0e 0x182c4a1872a808f 0x40634f863d03c6 0x40c1878435145d) (w 0x73c04581df0bde 0x1a7c02386bd0202 0x1d3448d40478162 0x13dc2768229034a))) (q (q (w 0xc3c3eb87630b12 0x40c0f088030d7a 0x182c31e85ef000a 0x24434686650b62) (w 0x11c03e8093011a 0x4060ef86f0808f 0x1d8a023c0470ca5 0x1f8411442d3861e)) (q (w 0x3ce0d280f30446 0x1cae3e181bd12ad 0x73a3a6c1e101e6 0x11c35447c383e2) (w 0x1f86293888e808f 0x16bc33186890e99 0x1d32401c4ed0da6 0x223e33e85a90cba)))) (q (q (q (w 0x274a48dc3e908d1 0x2c4428494383ee 0x1fe42448a4090a3 0x1d32244c62503f2) (w 0x16244abc6d309da 0x274e0f087d713a3 0x17bc4e984890d79 0x1994346863d10a2)) (q (w 0x1e02428c60b0b62 0x8416e828902f6 0x7c40b18161000a 0x73c0fa81d10116) (w 0x2c435b88510126 0x11e3548653008e 0x22e30e89a30c2d 0x13b4369888f0bcd))) (q (q (w 0xa262a388f482f7 0x27e2428c1ad12e9 0x7ec2f3488f835a 0x1b4c11481030de2) (w 0x6b41f787750ae6 0x274e34e88810cde 0xc9c0c2837308b1 0x17b44d185e093c3)) (q (w 0x77c0f089e113e3 0x27860fd89e093e7 0x17b408188030511 0x20e2144c3331346) (w 0x1dcc39584130592 0x13ec38286c90a26 0x40c11484f509ee 0x19640d683ef0ee7)))))) (q (q (q (q (q (w 0x19d42d2866b0bc2 0x40c47642898512 0x278414448ed8586 0xebc4e9838f13e6) (w 0x1dcc2f542898e36 0x6b434285ad0cc2 0x1f6c4b8477387de 0xfbc3b9814502d2)) (q (w 0x4b403387688ee7 0x2d4063872b0386 0x13dc03e80290d92 0x8a43a584d90b2e) (w 0x28342f681031006 0x1dcc2d786630d12 0x70a033c333035a 0x13dc38286c90ed2))) (q (q (w 0x19a063c22309ea 0xe3c49e88bd0202 0x19e38d82890756 0x19e03387450de1) (w 0x31a080c08d1151 0x1b2440c80611072 0x13dc01983f30796 0x13641e18413082a)) (q (w 0x40c2a985730452 0xb0c08085e702f6 0x22043378145035a 0x19f42d4865d0d36) (w 0xa32063c71b071e 0x61422c82a30776 0x27c05e4101864e 0x77c08080bd83ae)))) (q (q (q (w 0x4060fd8100825b 0x61633988ed0bd5 0xccc48e84a309a9 0x6b40968185035a) (w 0x1c6c1d480c70666 0x2c402381011266 0x2f60fc80bc818f 0x11c05880c700cd)) (q (w 0xc8c45d882e818f 0xf0430881f908b2 0x144c3ba841507d2 0x176c08188f50a82) (w 0x221c161838f0202 0x27f419983810e36 0x11c03380c70c6a 0x24e42fa40678162))) (q (q (w 0x260447a40c780ce 0x4042eb8103025b 0x180c199871b0d1e 0x19c06380b1008e) (w 0x19e02386df090e 0x31e19187f9107d 0x31c22c41858c26 0x20fa063c61303f2)) (q (w 0xa2630983df07ae 0x1a2a033c067018e 0x121c36f40c7811a 0x121c384804700ce) (w 0x19e02380b1085e 0x1b62151c7db0711 0x187a251c41f083a 0x19c0588101017a))))) (q (q (q (q (w 0x11c05887d080cf 0x24c3e1404780ce 0x2f61c9863a80cf 0x1432345c0910009) (w 0x107442546d990de 0x1da636d8705070a 0x1afa3b9c9130c51 0x1cf44e14803808e)) (q (w 0x31c314473d85ca 0x21f2063c0b1008e 0x225c47a86c5076e 0x150c4ee88db082a) (w 0x13ec27e85110a26 0x6b4161822909f2 0x19ec35182570206 0x1c6c1c786690b6a))) (q (q (w 0x17cc0f086ad0d76 0xff2437c0470cae 0x25ec1b781bb0796 0x204364854b0386) (w 0x13643a584f70012 0x6b41af81450452 0x21bc13183ab0d6a 0x31c2f9810303c2)) (q (w 0x195c30785b50d76 0x200c38d838f0d5a 0x1f42004c0470c82 0x1b1428e40c78202) (w 0x150c39583c30d86 0x13dc27e86c90a96 0x31c2f981030452 0x1a8c3ec8145035a)))) (q (q (q (w 0x2449987d10d6a 0x1904401871b071e 0x1a5433485b50162 0x11c30786570d5a) (w 0x73c0f886288013 0x2602380090126 0x19da023c3db0831 0x1262058c6b70736)) (q (w 0x237447a40c781f2 0x4a414640f9835a 0x2164194804f02ae 0xea43ce410183f6) (w 0x27ec08080048933 0x1b0e15d87e88203 0x6b41f7883b044d 0x119c21e890a8d8b))) (q (q (w 0xfbc3b447d988d2 0x40c0f282228ed3 0x1d761d5875c8fd3 0x5e422c83df0bc9) (w 0x17960fc81d51042 0x7541d381790519 0xe9e4fd81f7000a 0x11a2401c33312b5)) (q (w 0x182234c2b1055e 0x208625784b112b2 0x23c241dc9f10bcd 0x21be1f786db0e0a) (w 0xcc621e833108cd 0x119419b83f70965 0x14dc24b843b08ce 0x182a18ac331062a))))))) (q (q (q (q (q (q (w 0x17c22c43318eca 0xfde1ef845880bf 0x90a21dca0b0395 0xc541a742438a0e) (w 0x150c27a87050506 0x1344260428389fa 0x24d449284ce862b 0x13dc1e286c90dc2)) (q (w 0x6b40a189490efe 0x118c1a2806a887b 0x24d418583b7008a 0x1dfc38286e10efa) (w 0xbc27a84f709f6 0x20e404288790356 0x42449481cb0952 0xf6422c4045886a))) (q (q (w 0x7d40b3870680d7 0x12a6199863488c7 0x17d404ac9fb0129 0x12fc0c044b38bae) (w 0xb9441480aa8303 0x1ae194806a8a6f 0x16dc36a80950b75 0x12cc36a432983ca)) (q (w 0x7c437744b383ca 0x73c44586268ddf 0x2542f74707839a 0x7d44de40958c4a) (w 0x22062a1885c8eff 0x187a445c4870859 0x220c2fa48a983e2 0x237623185d2917b)))) (q (q (q (w 0x5741d7802104e5 0xb9446483888043 0x58c01048c984ae 0x5c05a8359022e) (w 0x4d4002808f02b2 0x8617b87930862 0x140acc1610de1 0xb1c1b2872686b3)) (q (w 0x104c2088383052a 0x95c1f78397122e 0x23c637785ba91db 0x242e11c823b0705) (w 0xae4492c9330d71 0x11fc3c9493985ee 0x24f617b89328f27 0x1ba24acc3af0861))) (q (q (w 0x2d2374c9fb05be 0x58408b815d002e 0x21442e6495b82c6 0x1762428c5d30b9e) (w 0x7c431049818dde 0x162e0d6858a937b 0x1f6e4b887db1239 0x43218fc31f01b1)) (q (w 0x69446882290426 0x26540e7410d835a 0x17ac31081f313f6 0x270e0f9870a932b) (w 0x274e4ca86ef0bb2 0x87610e849f0159 0x5b224fc8bd0399 0xa8e01380250546))))) (q (q (q (q (w 0x1c4e42a871310bd 0x156a45ec1730371 0x27860828879005e 0x5f24f8c1f112b5) (w 0x8dc330817d873e 0x27e61e6871e93e7 0x2022432c8651049 0x22442f5480993f6)) (q (w 0x8dc11d836a9407 0x20260fb8808940b 0x17c2010ca2d0041 0x13e405a874d0112) (w 0x135c26180390d92 0x247408b800500ca 0x58c0b086b3013e 0x1a4433385b3127a))) (q (q (w 0x5b2504c2f7035a 0x3d42b14a0b8986 0x1f4e0a987d28ac7 0x145a509c4d702d5) (w 0xc843a94a199066 0x114c4f180588643 0x43401987ce80b3 0x6b436984df12ae)) (q (w 0x6b424a8220821b 0xc741ef8456943b 0x1660ef805888af 0x1624e6c3d91399) (w 0x1d1202cc1df0e76 0xeec1f2474583ea 0x28861eb885287cb 0x17d40fc841908ae)))) (q (q (q (w 0x1312513c47f08af 0x1db2517c5d30652 0xaca4bbc3c912ee 0xace29989270ac6) (w 0x20ba51dc80106f1 0x1762417c3dd07aa 0x238c0e6808f0a16 0x7940ef8329039e)) (q (w 0x189404a81548a17 0x28fe0f288e38c7a 0xc7a034c02500d1 0x1436389cb009e) (w 0x27ec0ea817302f2 0x7142108384863f 0xace0dd82b29483 0x1892521c3c10821))) (q (q (w 0x201c312474f8e9e 0x3c29940cf819e 0x133403081c50182 0x3fc114406189da) (w 0x104c14a82ca900f 0x14941f788ed0822 0x6f40e24295895a 0x12b613189f48597)) (q (w 0xf9a12dc02704b5 0xe6447e420d841a 0x149621389ba87cf 0x234a476c1e113cd) (w 0x8ec1b148fd884e 0x21be211886e86c7 0x23223b4c4230ed1 0x79c05948c9884e)))))) (q (q (q (q (q (w 0x1cfe1c8873e8167 0x14a23edc01d0fb5 0x7dc18f4529860a 0x12602d8048863f) (w 0x10f202dc14f0915 0x7e42ec443d83c6 0x1fe4312448b83f6 0x7e437e85f493cf)) (q (w 0x7cc2ec49f583be 0x9c1c34a4583e2 0x1a6034816e948f 0xe0421f88f110a1) (w 0x7ce0f987b282df 0x6b44c587c30c41 0x7941c089ef07de 0x24c386816f0126))) (q (q (w 0x25d44ca485182de 0x24c3868851035a 0x153c224416f82de 0x153e1ca835f06de) (w 0xb82386c09b1311 0x172429c82650fe6 0x1c340e8813b13d6 0x15f42c185270a9a)) (q (w 0xfb41f982bf058e 0x17344c58903145e 0xbac2e189330746 0x10d421f845b109a) (w 0x6b419485c10b32 0x170c44785cc8a73 0x172c24382ef0e42 0x116c10c85390fa2)))) (q (q (q (w 0x173c1948435087e 0xefa194c16f0ba2 0x4dc146814d07c6 0xb7401d8317000a) (w 0x15341b8823d04e6 0x111c1f482bb0b06 0x6b41e4898b0f82 0xe3c21a843f12b2)) (q (w 0x74409d82f70862 0x7440e789f10126 0x1aba0a6c2f70126 0x73c0e8814d13e2) (w 0x53617b850b0126 0x24c176895b03a1 0x5bc0a686b700ce 0x536194870f0652))) (q (q (w 0x10942d388e5085d 0x8640a68009090e 0x536194843f08b6 0x5be2c984d11025) (w 0x742194c14d11b9 0x108c00480930042 0x121a010c45b0432 0x1c3c0e781d113e2)) (q (w 0x1ae404986df05e6 0xca4010845b0432 0x861948709029a 0xca401087090d79) (w 0x108c4bb4021829a 0xca601085b8829b 0x121c0a689f10c11 0x73c0e8870f0c0e))))) (q (q (q (q (w 0x12cc04986df05e6 0x8422d8219087e 0x1c2430643e38652 0x182c194802107c6) (w 0x6405a40218042 0x78c21a888e8653 0x1b2427c874c87c7 0x93c26b84c30b6e)) (q (w 0x17042cc896d123a 0xf8c2e981ad0b8a 0x172c2e682ef0b86 0x39c05043e385d6) (w 0xddc129815a8143 0x7744b2819c82b7 0xbbc12f845b12da 0x286a1f1c5bd07c6))) (q (q (w 0x6b41e4891d1276 0x157c4ab85b68a17 0x95c378838903ee 0x170c1f785bb0b92) (w 0x173449983ab0b9e 0x17142e085990a16 0x741f18431071e 0x1f1450d45398b7a)) (q (w 0xe7c44d83c90842 0x24522c9c43503c6 0x16242098309058e 0xf141e689570ae6) (w 0x1c260f181ad0e2a 0x170c3a6c3c10eb9 0x11540fc85ba8f83 0xada3e2c47f0632)))) (q (q (q (w 0x21362dd87d18782 0x17343fb81ad0e7e 0x255c2af88128e7f 0x173c39f83270b6e) (w 0x17342e285c10b32 0x15cc42684148e7f 0x17142e0859912ae 0x172c161839f035a)) (q (w 0x15a42768922909b 0x11641e084150ae6 0xb0c42685b703f6 0x21361cf81ad0b96) (w 0xb740e1823d12a5 0x154c27b807d0d92 0x40c4ab82290e96 0x5844db818290a3))) (w 0x21342e188510b6e 0x172c2e285c10b32 0x1cfc1cf81ad0f8a 0xc1c5cd0fee))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1144037463540572278),(14,974901),(16,99514325671960),(21,309521886043808464729033637924),(22,10330505473189352775685),(27,9740205152083120300036),(30,7969898749689559416977),(34,15467557277274425719076854547795096889281889906485424864567302),(35,140754468774061),(36,62871706564247692854304901),(38,1144053409278304382),(44,140754468773949),(45,1139536612960870563),(47,139102986404013),(48,71952517551897442362540282866691112966),(49,1540121),(50,11678236816),(51,12148121753),(52,3300651862799489431572310304444638127974481944),(53,1139536613564973213),(60,13134568225872584187940),(61,139104060022941),(67,11806479192864413949977),(69,900814491997757537),(74,136351589769244),(80,1319064),(88,1117019164847710249),(89,38388006895683748143300637),(92,47193313638435220486882517442623586316),(94,8486403092796437962804),(99,123616244075262640916799494),(103,9150575955842589466685),(114,12617785503),(116,140754468774093),(118,15705350341),(121,8032626523057476888865985815355398),(124,29319919442339125969362976),(128,139103590260893),(133,1441205211435073553),(134,39553304295077695472673974813413238681653974597638),(139,123706736386201),(148,1139539909952176268),(150,4353868502242194694176),(153,139103926198300),(158,140204713123993),(159,13134568226422339739683),(163,89464348029139843910148101),(165,1393944955634238029669111270132103687922827268),(166,572025879065829436),(168,1711436583045398557),(170,125906229502100),(172,1540259),(173,71335183677936604798034082),(179,12617949333),(180,1333122118912909348),(183,210565000388709),(184,1135035763789889564),(189,130871975929439041580605481),(190,4612140919377510178857),(192,1265547233580154912),(193,2821383226739037626932824466046185736889507864),(194,1139532214646046784),(195,71636086715060426458071173),(197,8671001142324062691491),(198,71335294119706417977122956),(201,4058747614811375607825),(205,131403519107230),(206,1884331),(210,11806488200064943906857),(217,193137990749621263749699731462),(218,869292046472790173),(219,8707732492637753811089),(237,129205234147482),(249,1482909),(255,12953493661),(259,140754468479133),(261,1144053406258077822),(262,139101979648157),(267,38084041293688384998473734),(270,257511175540492334158810652680),(274,2190757758041696407941065904357401),(281,1153027620096835617),(289,1787970838340345860),(290,1459221259950268420),(291,99517413433497),(294,1711436584387715132),(295,16979828890),(300,38387305919409498479984711),(301,3763460089245669244944),(302,179227241136199),(303,1638599),(304,1884359),(313,9187451440589568508040),(315,140754468577477),(316,29319919442339125365383193),(320,139104127590604),(321,29322792865071008564380707719526292251432884240390),(322,15053020595190753755202),(323,51177813406346201849208352007910621204),(324,139104127287360),(325,1135013221654036508),(326,1917132),(329,9335169519903064956981),(330,2256101335160689736540117503470330335674896538870195814406),(334,128452353245149422426816524),(337,35667370430758766072111111),(340,1585320401322614801),(345,29233467167557698008840712373685690328740945510404),(346,12101528036447238037572),(347,139104060407981),(348,139104932864216),(357,1387141674135879699),(358,139104127631589),(359,16980484325),(360,1445688469291827220),(361,126035128817725671611801620),(367,89070979195029),(371,8377259148538916701956332290031678),(383,128657692524572),(384,15237560095721850101786),(388,1711436583984922653),(393,262472305979671133941301526556),(394,2941209),(399,1117016414257127572),(400,140754468741277),(404,7969880736940317376645),(408,136354744139813),(414,16980459741),(415,15034212510),(416,17047478430),(422,240188780772654427937049911321),(428,1540228),(430,267426484283635828720778395716),(433,250093812170447533423001124868),(457,7379508347242648707124),(467,14496931997),(477,15906726076),(481,1603340298196131876),(483,1711436585059000380),(496,106114483224729),(497,616559730431345954034641346584),(498,1067478469704122540),(499,38387896242227710316109865),(507,1139531665762648237),(508,14462814868371346866222),(510,22972247214591635689095172),(511,139654017663206),(512,131407344877742),(513,1144042963783704774),(514,139654017630382),(515,115457101795690892843737169),(516,140754468831425),(524,140754468831405),(525,139654889177207),(541,2213847999418753818644),(542,170161456154991821848763976303607365705734),(549,309517654655852345188011106340),(555,140754468741160),(558,106114751766686),(559,16979959965),(561,2072757),(564,210015244378174),(565,139654017687740),(580,1144053410217853120),(581,16980090908),(582,14351864145614343290884),(583,14352044320389790793794),(584,520012603719168191002908200682606433738758),(585,14647012050793696116740),(586,1445712658212134920),(587,14794766178158820032578),(588,136904701452441),(589,765084727195193116863389728804),(590,3481897),(591,12617949224),(592,3547417),(593,37178453918299658996064292),(594,1193495687527440388),(596,810717758425391156),(597,3350797),(598,15301681225),(599,14462598659850004201478),(600,14610172612439680614406),(601,815220256393371688),(602,129757741424773),(603,172884213652326751530160130504031968894982),(604,2892105),(607,3449113),(609,3449129),(610,1711436586065633340),(611,3219739),(612,3416349),(613,3514653),(614,3547421),(615,119988322805682997972582406),(616,3481959),(617,1026906480504512540),(620,257511175429753319072771342344),(621,990887036314656916),(623,3547433),(624,1031445275444060308),(625,13134568224772870971428),(626,1121522216062230676),(627,38388006873147058308923428),(630,3547445),(633,17047126135),(639,139104932954305),(640,15503401104),(641,1053963820920447028),(642,14499618272979467206722),(643,3252549),(644,3252551),(645,4686036000205347135529),(648,3449161),(649,3481969),(650,3514697),(652,140754468700353),(653,918839888711082048),(654,14610298737421724516418),(655,1008910232527306780),(656,1441187618913329184),(657,3514711),(658,227056064061513),(659,3383639),(660,37783285731457754636795964),(661,35666890770370808653676614),(663,980563363679057017564230549533),(665,14647012061241271173124),(666,125352715067432),(667,4353823453047620272136),(668,616548546834384259496844533784),(673,3514721),(674,2535571098588731946571302363709446),(677,3416421),(678,3449189),(679,2535603288959610947528625515470884),(682,1616852746614145072),(684,3449191),(685,1445673074249859080),(689,119686534126683053747281926),(690,983017480915942727563469815814),(694,1337628469936914480),(695,9482747973347549380672),(698,12101501001654193168409),(699,209464884707415),(700,990910678767403141),(701,103366241132707),(703,4612172460518827106333),(704,11843278113668143284232),(709,38387896242224961335820329),(710,1481701871268823048),(713,38388006913682203734253604),(723,17047683191),(739,138551149961340),(754,139099832025116),(768,1117018614824018084),(781,7728132895335131020718142522785833),(793,1139547060536311996),(804,136354811379876),(813,136353938776221),(822,4612235510914549817373),(831,1157562001888378944),(833,4686035998007800373277),(835,140750440865841),(837,10872889493),(839,1121524415822626856),(841,1914087018988863496),(843,118757188673605),(865,8560262138227098968133),(866,38387195225417763726368800),(867,123706736386205),(868,3416373),(869,3449141),(870,140754468831457),(871,2150158270771006118228631549427716),(872,12148121764),(873,3547457),(874,12147916861),(875,1135006066506440744),(876,180877582327878),(877,3383655),(878,2941285),(879,17181909145),(880,3416445),(881,1445725307763785788),(882,2924865),(883,1135006073687121981),(884,990895283725639833),(885,12987070831177568092189),(886,99517413482653),(887,15369412781),(888,1884348),(889,139104865853669),(890,3449175),(891,519972560624343503778400971288052410482694),(892,139104060145821),(893,15369412773),(894,11806208974137992650777),(895,12987079838376689066016),(896,1351829),(897,14130737445697665949766),(898,3383679),(899,138551083049084),(900,11602063192630473068554930452550456467775576842246),(901,15369470133),(902,15503630485),(903,15369412761),(904,16980418741),(905,4686022498754931318832),(906,38388006954238243303292976),(907,129757741351061),(908,990887036516016281),(909,16712007833),(910,1589806406616612896),(911,37782916774043986845630496),(912,140754200355045),(913,140754468438173),(914,127558718529700),(915,2150158270771006118235229424582662),(916,61146678563865986124268795509522808838),(917,983017480915942727563469889542),(918,1540277),(919,14966554779),(920,3137889),(921,1153058409308528856),(922,1157524068602740788),(923,76776124715046117282676924),(924,136904567357641),(925,1153060608197230765),(926,35667112144807742331732036),(928,127558718398628),(929,12953493677),(930,16980090932),(931,140204713033921),(932,37782916828102027123327024),(933,19647258416743740181053460),(934,136904567234669),(935,139104865788124),(936,1148557009912398040),(937,140754468700317),(938,314473645795045035219729195016),(939,1148557009912299708),(940,1139536614840303712),(941,13577375654783514107984),(942,136905037226185),(943,12617900205),(944,11611119760),(945,15385147558008749203476),(946,1117018063993380901),(947,139653681873022),(948,1860056472072544350),(949,13577290084191100805168),(950,1711437685778645052),(951,13577290084191100739601),(952,13134644787066249322537),(953,139648513900670),(954,13577299087540454170665),(955,238046415101972),(956,127008962584740),(957,15369347237),(958,1711437685778513980),(959,12685058172),(960,1392796),(961,309517654655852327595355291684),(962,107602994903118861514080309),(963,12101501001654193168392),(964,2629913),(965,3514649),(966,71334187369106840803901597),(967,125907840114851),(968,9335174027361385980077),(969,139104932864153),(970,10330505466592283009044),(971,1153058409174204617),(972,19647258416739891890356244),(973,84628386370159656615223316),(974,136904768561305),(975,30528070386099472774201369),(976,250079907973828805620891025416),(977,22065294469363942759276564),(978,1585320401322975264),(979,2695489),(980,257511175503540295367609548808),(981,1157562001888608352),(982,139104932921537),(983,71334187369105191335133341),(984,140754200355017),(985,12617949341),(986,12617949337),(987,1612358492500041798),(988,13208440770560342548553),(989,18135842811238431282331656),(990,37783433363962636557426748),(991,139104865829085),(992,9187509956592223715352),(993,12148121748),(994,1139547610023133208),(995,99135754568056224639754248),(996,1013420430231576724),(997,18135842874288826065518600),(998,2398346971950310694920),(999,10920927384338698674184),(1000,139102986281069),(1001,99517413359749),(1002,9372081002112122069045),(1003,14020097521897922068509),(1004,63473212956931658525613687957230845958),(1005,4058747622506614882345),(1006,1481749154899877958),(1007,292185284811039468245077246020),(1008,1860056473012019287),(1009,14093884498194169839678),(1010,12618104424505784590406),(1011,2854842490708110639043657876584510340183826440),(1012,11806479210458210877469),(1013,774704906204094557),(1014,1026915276597567525),(1015,103365838479514),(1016,7140254967139149950700523096711237),(1017,2576128491667288936085706539925510),(1018,16980574397),(1020,15772123309),(1021,15772000413),(1022,1715904446934056980),(1023,228700566265876),(1024,15906676909),(1025,12987079838376689066057),(1026,12617883780),(1027,11806208974138462412817),(1028,990887036516016276),(1029,881506399244266231986502672420),(1030,17114710111),(1031,13208945181965146710114),(1032,120960775782469),(1033,196821105041509),(1034,1157564209166270528),(1035,10920801280799883427865),(1036,2576128492272046993798200480104454),(1037,32644834412690426231652360),(1038,1720444884832018494),(1039,905319193217540233),(1040,419244659132234346855631746457575073382406),(1041,38387453524891685003911241),(1042,1121526065091354788),(1043,15385071003414905503780),(1044,2810137),(1045,1445712658212134948),(1046,1008892082800304153),(1047,1067479017849200692),(1048,1139541013222031412),(1049,1950115816477630472),(1050,1540295950055694343),(1051,13134568225872584024105),(1052,119688341966159519812812806),(1053,8486403079602298429468),(1054,139104127385773),(1055,128656552230976),(1056,13577956699949549355056),(1057,1135012669683114037),(1058,1139539913710731452),(1059,172884213632009673862309795938854754451462),(1060,7379400247656378327068),(1061,1720444884832018526),(1063,1153058409174278345),(1065,15705145384),(1066,1720444884832141391),(1067,14093884496544901898271),(1068,1139536614571606189),(1069,499737),(1070,193520556695584),(1071,202317119479856),(1072,153933775577095),(1073,10920940906132227260441),(1074,732935767597119793612299042857),(1075,1135012670756855861),(1076,105564659392553),(1077,11806353092076257116185),(1078,138554170245244),(1079,15237582619218283118654),(1080,564532698138107373520033136656),(1081,17181909193),(1082,1711436586065559629),(1083,106115556081692),(1084,11806208974137992618001),(1085,125907034874029),(1086,2150175607069896720337866078683142),(1087,386269332112014665571836854288),(1088,235851754364960),(1089,12148121765),(1090,9298194946623871098933),(1091,9187527986383426224180),(1092,13691625629),(1093,9372081033455318335680),(1094,140204444549313),(1096,12148121757),(1097,468417796855169032),(1098,1148554809546907849),(1099,1657381293090267177),(1100,136904567431369),(1102,37783433363966486458794044),(1103,14093884496544365551703),(1104,4612235514213554421796),(1105,1914089222240337968),(1106,2892057),(1107,314473646569911892749279019088),(1108,123157987369056),(1109,1826968),(1110,154489303261254),(1111,1153027620096811165),(1112,1540295950659674185),(1113,37782990615083270971883568),(1114,106114550341789),(1115,11363649242107861958661),(1116,130681390189077229165064913413710123565062),(1117,130857723322541),(1118,864788446845427856),(1119,99135754491495030840434713),(1120,10920801290145732263961),(1121,140204713124056),(1122,139104932864188),(1123,140204713124078),(1124,495453140528324681),(1125,4353854987591330504724),(1126,38386973769913285627551764),(1127,17181909217),(1128,1441187619047702569),(1129,4353895527688719491145),(1130,292187098716354298092433571910),(1131,11806353092076257017881),(1132,106114684666013),(1133,13577299087540454031401),(1135,31133455808772301266485295),(1136,84628386370166254490329113),(1137,136354810200092),(1139,1540300899468714024),(1140,1441221704109383712),(1141,108203214782563847118708809),(1142,2398315446753187569689),(1143,8539151953103598927769204185833480),(1145,139104865853613),(1146,1585320401457192992),(1147,22065294554938933353119769),(1148,37783433354953239219109968),(1149,12101528030949210136584),(1150,463926293265309769),(1151,3800421132486070968340),(1152,10921215625711107514393),(1153,37783433323418694569132080),(1154,12987070831177568067609),(1155,2398355985746635202568),(1156,2576175540340474259265989263196185),(1157,13208400242012188368963),(1158,16712007881),(1159,208915598762044),(1160,1351812),(1161,11611119748),(1162,21103644591356310488466182758950109190),(1163,572013783632502857),(1164,129757741818020),(1165,1720506457818644542),(1166,1333121018596032553),(1167,63144577091456966753701091441725644806),(1168,1711436585126092892),(1170,9298280535365407178854),(1171,3434420939639543337634424304236807586849013764),(1172,8052879221495280078494403244793862),(1173,2398315440155648008200),(1174,140204444418241),(1175,140204444229785),(1176,11806353092076122742801),(1177,136904701681880),(1178,8032775075259351722838073734086716),(1179,8032775075258761300915379784613917),(1180,9187509996727351345254),(1181,3121449),(1182,1121523316178034841),(1183,210558624407560),(1184,1860051523598999622),(1185,136353133469853),(1186,4686036001307274739748),(1187,16980574445),(1188,11806353092076122800153),(1189,1459221259950268425),(1190,1585389670891069472),(1191,107598382910851808959569961),(1192,982954919004746136508650536964),(1194,881506399096678750456002289700),(1195,8782597818727640525625098340900870),(1196,1121522766355038408),(1198,32945885226412326380421124),(1199,11363649242107258019859),(1200,11806479192865823432745),(1201,13221798050),(1202,1144051210053787846),(1203,1135012663307706397),(1204,37783433305411991768399901),(1205,990902432094724249),(1206,1269912),(1207,84628386370172851560062996),(1208,1612353545167495269),(1209,572013784303673431),(1210,572025879065829424),(1211,4686036009553746501692),(1212,572025879065829468),(1213,1603340847884836900),(1214,531481387657257033),(1215,140204713124072),(1216,125906229362716),(1217,125355868725285),(1218,1157562004975632508),(1219,119307481849884),(1220,1892484),(1221,38388006954236044078710832),(1222,12147007509),(1223,1392792),(1224,37782916796566383028838425),(1225,2924887),(1226,125356473090076),(1227,107900983327660189825122374),(1228,14093884498194169970782),(1229,12618144968447705669702),(1230,2150185509078721673959301611405318),(1231,9371981940517473091648),(1232,12986944727637813633041),(1233,572013784035156041),(1234,106114684551229),(1235,6641399880319473623092),(1236,1540248),(1237,16980123800),(1238,16980123673),(1239,12987079838376353407008),(1240,16644767772),(1241,95044101763231819993741817878662295183731043197911046),(1242,1153060608600219836),(1243,10872922261),(1244,1878069772278399068),(1245,1860051524202979401),(1246,125357010624612),(1247,176473763946516),(1248,41409694286939317107982384),(1249,15369412765),(1250,1153060608599883949),(1251,99135754595085519187116040),(1252,16644284548),(1253,16644915404),(1254,1139541013557977260),(1255,227056064061510),(1256,7727912519337753663579841274028038),(1257,12147523612),(1258,14093884496544902397999),(1259,123153289109600),(1260,2576128492272046993798200681635846),(1261,1144040764223324200),(1262,99135754568056224639950865),(1263,129757741613093),(1264,2398346968101550194705),(1265,140754468577468),(1266,1148557009912176828),(1267,16644923580),(1268,11611119768),(1269,13134644787616005259300),(1270,125357748199465),(1271,15436906601),(1273,8412278284402978889769),(1274,11807055721788048908313),(1275,123151745294385),(1276,37782326410679633729421344),(1277,11611168925),(1278,98960409002033),(1279,7969714099905478402181),(1280,8707800064226497896588),(1281,1026920232453439516),(1282,1603340847951945795),(1283,14056905430107817402404),(1284,41875732759212465134880207040755965993),(1285,1896072620949184520),(1286,8486529193584326156325),(1287,139654621610095),(1288,16712007879),(1289,1873554622342529032),(1290,12148031637),(1291,136355348521133),(1292,1481741455231098888),(1293,14020097521898660306997),(1294,3837215535396253147144),(1295,169876694179848),(1296,1139541011544252456),(1297,238046415101960),(1298,1950098773577564185),(1299,139104932864040),(1300,103366241132676),(1301,1139539363417817152),(1302,1482925),(1304,38387748668292165217738825),(1305,140754468700221),(1306,1445711009280294953),(1307,30527775301255134706008105),(1308,17181941917),(1309,127558718169252),(1310,1661885440325918728),(1311,9150616453598444757044),(1312,7261865244838868236781220698431508),(1313,1657454962383061040),(1314,12685058076),(1315,13208400238713586335751),(1317,10920927395333345148953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472376,get4 s2472376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c0ef805f0b75 0x16ec0fc87f88307 0x60e0c18323051a 0x1cfe46d87c10821) (w 0x7ec422806b0519 0x8a408185b700d7 0xfbc39f85730da6 0x16da39fc1ad0732)) (q (w 0x4060f085bb0202 0x172c39f89330b9d 0x1cfe0c181010f8a 0xe8c1f788650b9d) (w 0x144c3ae85c30eea 0x8a427c84fb0986 0xa342db83d30206 0x40439f8323064e))) (q (q (w 0x1f142e58183035a 0x16f41f185390ba6 0x60e43784f48203 0x40601081010b71) (w 0xf8e17b84f30011 0x111c42384610aed 0x18c431685a11316 0x136a230c3c9086a)) (q (w 0x7942ed808d0636 0x13cc31a84610dce 0x27f41c78975110e 0x118621f845b0e36) (w 0x18fa29cc45b09e5 0x2423085778f26 0x18e422d82190a72 0x1cfe1d3878088c3)))) (q (q (q (w 0x744bb47c1833a 0x84080846103c6 0x19404889fe8f8b 0x5840b18005022e) (w 0x142c23047f7813e 0x8643fb8008908b 0x18243fbc01d08b6 0x116c10c83e3108a)) (q (w 0x8408087c508c2 0xe043e086208f8b 0x1f0610c845b07c6 0x1f143e087f70d5d) (w 0x118422d821907c6 0x20423e0c0210202 0xfbc3ed47c580fa 0x1b7c23f860d035a))) (q (q (w 0x7422d82190012 0x1f04010810108c2 0x183450486b88fb7 0x86400486df08fe) (w 0x27523fbc01d08b6 0x1f6c3fb48118e0a 0x8408084610f82 0x1f043c986b28fb7)) (q (w 0x7422d82190012 0x1f6c010810108c2 0xf3416387f288c3 0x1044209884b078a) (w 0x1b6c2ac85670b22 0xe242acc3ef086a 0x18bc31a825707ce 0xfbc0d683991132))))) (q (q (q (q (w 0x14e4004862d0b42 0x17dc21a845b0432 0x86429c80090aee 0x24f431d43e788b6) (w 0x116c29c800907ce 0x156447543e78432 0xfbc30e86150c2e 0xa8c108819d0e7e)) (q (w 0x741f781ad0b16 0xe041c7843503c6 0x143c7828c8a73 0x15de07682dd0122) (w 0x1f062bb83d51175 0x1f041ff83bd0e7d 0x226429c871a87ff 0x116c10c800907c6))) (q (q (w 0x40423083e7003a 0x1dec48c45398042 0xc5c429873f87aa 0x86400485f507fe) (w 0x14e41c0801d08b6 0xf9c22d821907c6 0x14e6010810108c2 0xffc18b873f10d9)) (q (w 0x116c10c80090c4e 0xf8c29c8381003a 0x11841f3845b0432 0x243c980210202) (w 0xf9c00e845b0432 0x14e6010810108c2 0xffe22d83ff0c45 0xc6c3be89d10bd9)))) (q (q (q (w 0x1a2433183ff0606 0x24f40f186090b5e 0x86400483e31272 0x14e41f3801d08b6) (w 0x40623080210202 0x137c4ab80690451 0x1a610882130da6 0x1c9c01980ff09b1)) (q (w 0x23418f40338612 0xf3431280330bde 0x1a42c48a1b121e 0x16c433281ad0746) (w 0x86400483430d1a 0x78c2e8801d08b6 0x8430586bd0c7a 0xce08082110426))) (q (q (w 0x19da07fc31f0c49 0x2582019c1010066 0x147439586cb09f2 0xc242328299076e) (w 0x16242cb8a1b0892 0x10d40f1801d12ae 0x182c01989b1063f 0xbb434685b10cca)) (q (w 0x7422d82190012 0x1af4010863d0ba2 0xe5c1c140338202 0x24416e43e787de) (w 0x11860d5880687ff 0x1c9c3f180df0445 0x13e40d28461122a 0x741e3891f0d96)))))) (q (q (q (q (q (w 0x24441be40df83c6 0x1ac412482dd0122 0xf0414c830301be 0x165c50d84490612) (w 0x16c433289570b12 0x86400482ed0d1a 0x78c2e8801d08b6 0xcc35e84350c7a)) (q (w 0x37e01081010c16 0x2343e4824b1391 0x174400480df0bde 0x18f400e845b0432) (w 0xce01980210202 0x255c03488b90a41 0x1a342d886650da6 0x8642e880090686))) (q (q (w 0x182c31e801d08b6 0x84410980210202 0x92e2af87b881bf 0x58c16e81170651) (w 0x92c35b89890122 0x19dc18c82ed0d3e 0x77c06785ee822f 0x45c0868957019f)) (q (w 0xd0c34685b10cca 0x8642e880090632 0x19dc305801d08b6 0x84080863d0d62) (w 0x189437485ee821b 0xca08bc1df03c2 0xd9437b410d821a 0xf9c15f82c7083a)))) (q (q (q (w 0x1adc50782570826 0xe8c2d8866508b6 0xca612983fe8497 0x157c2b985970495) (w 0x844149867701be 0x140b080b10d3e 0x4340d682ed0652 0x174400480330632)) (q (w 0x18f400e845b0432 0x2c6080860b0042 0x6b41d1882b11a1 0x43414986770c16) (w 0x404010863d0066 0x1b0c1b740b18162 0xeb41af87b70826 0xe7c22d86b7141e))) (q (q (w 0x157c2a9860b0d62 0x2442bc40df8ae6 0x140b080de821b 0x33c03440df821a) (w 0x6b41cf80df12ae 0xd0c34685b10cca 0x1744004831905da 0x182c00e845b0432)) (q (w 0x40431e86b10162 0x18f2034c0330042 0x1ac40d68021146e 0xc6408b81010c16) (w 0x8642e880090066 0x40431e801d08b6 0xdf2034c0690042 0x1a412486f3026a))))) (q (q (q (q (w 0xbb4058810d000a 0x86400480330632 0x8431e801d08b6 0xcc2019c1010ba2) (w 0x1a601981010042 0x17bc35b83ef0e11 0xca400289fb02c2 0xbb434685b10cca)) (q (w 0x7422d82190012 0x19dc1d180690ba2 0x404010863d0c4a 0x1df44e885ee8163) (w 0x16c433283030636 0x8642e880090d1a 0x1af40f1801d08b6 0x33e01081010c7a))) (q (q (w 0x27ec2f780b1063d 0x1af434685b10cca 0x33c19480050c4a 0x86400482ed0c16) (w 0x8431e801d08b6 0x2c608085d100d2 0x1a405883190e9d 0x7422d82190012)) (q (w 0x4042e880210c7a 0x1d94124864880d3 0xcc09d81010042 0x86080860b00d2) (w 0x2b2019c1e51329 0xbf417040698976 0xc241e789148163 0x1b8403c80cf878e)))) (q (q (q (w 0x241c0d584bd0a96 0xe5407d84d9015a 0xbac4ac4079806a 0x2182086c38101bf) (w 0x108c03c8a47062a 0x1e607d839506be 0xac433e88230d01 0x197c187854e822f)) (q (w 0x45c21a8079046e 0x22442f34079872a 0x242208bc6350c3a 0x147c3d9424b8666) (w 0x23f2149c6370bd2 0x1e408b82930666 0x19b444885e080f3 0x185c338866f0666))) (q (q (w 0x10d408680790c5e 0x18d4368861c80f3 0x1e409d842312fa 0x33c22343158042) (w 0x2b40d584bd0dc2 0x3ec21a89070f9a 0x18bc3688616819f 0x8403c813b062a)) (q (w 0xf2437186fc80f3 0x2b434984c0862b 0x74438686228663 0x821d6c13b0da2) (w 0x24ec3b643e7862a 0xb721ffc3c91182 0x26418d81d112c6 0xffe1ff80208983))))))) (q (q (q (q (q (q (w 0x26400281610bd9 0x4ec0e880998136 0x20cc2c443ff87fe 0xe844fe83c90eda) (w 0xf9c010803507fe 0x1a0c32f43e780f2 0x13042f043ff8cba 0x1782260c2eb062a)) (q (w 0x1304338868303e6 0x18bc010866f02c2 0x1e603c83e70cea 0xf9e30286830c05) (w 0x108c1498a310c05 0x37e1c080df07ce 0x5842fa8a150f85 0x1e406f86090bee))) (q (q (w 0x1b5203cc0790bfa 0x202204cc1e50132 0x143af80970d8e 0x176c4fd831b01bf) (w 0x43404c83e78dce 0x1b5204cc1e503be 0x1a2086c1df02ce 0x9b20b3c4251282)) (q (w 0x872260c3530972 0xe8421a87550436 0xa4c086862f006a 0x840f281170132) (w 0x12cc2fb409980f2 0x1bf203cc0790132 0x10c41c781ad092a 0x8401a899505d6)))) (q (q (q (w 0x1bac50140998ce6 0x2b425f853f0c42 0x26435281090666 0x19cc01080350d36) (w 0x1e431c86070066 0x1bf40f985f08067 0xd40d68a0b09f2 0x8435983a10c7e)) (q (w 0x73a03cc0330cf2 0x1e40ef8099942a 0x18fc175895902c2 0xeb419840798066) (w 0x4241d0803511a6 0x116c20d83330042 0x1e435586790d42 0x1e601986b30c7e))) (q (q (w 0x1832086c1810159 0x1c1a019c03300f2 0xb44111407983be 0x37a08bc0fb0106) (w 0x245206fc1f713f6 0x255c0d585890612 0xca0c0c1e311da 0x20a441a41ab8a16)) (q (w 0xe9c310421b90c2 0xbac01a892b0bd6 0x14cc27c80f2843b 0x2bc3e580f3897e) (w 0xe9c2f580fb0106 0x78c10e81431306 0xd434286610b5a 0x87633982eb0042))))) (q (q (q (q (w 0x1a94149c33304f1 0x6ac339869b043a 0x92a0d5c0330042 0x1e0a10ec1e3003a) (w 0xf241ce8a1b140e 0xb1c481424b83c6 0x167449342c78362 0x153442a8a05058e)) (q (w 0x16242c1870509da 0xf241ce8a1b0afa 0x84c21a81e3003a 0x20c47f42d18422) (w 0x52416880208663 0x9413642d18282 0xcec4938027804e 0x88450283f30816))) (q (q (w 0x1534234846508ce 0x1c1436984ed0a22 0x286c2be85890b06 0x741e4839d058e) (w 0x52a163c43503c6 0x286c1e38309037a 0x13dc36486e1038a 0x78c07d80830446)) (q (w 0xb1a0a5c1410292 0x92c0a4814105a2 0xcc2fe86030042 0x424440424b8356) (w 0x10d442a86810b2a 0x6ac1258606858f 0x42401a8a1e8357 0xb4604b80d88497)))) (q (q (q (w 0x24ac2f883a70c4d 0xbac0108035028a 0xccc12b81668677 0x1aac14986a082cf) (w 0x1acc33c80210676 0x6ac30680330356 0x2bc0a180f28067 0x3ec041892b0f96)) (q (w 0x133c03f856481e7 0x21e441c81439252 0x6ae0f186d309da 0xcee31b89c30bd1) (w 0x130c27c86fd13a5 0xeb61b381ad02da 0x841d680350c2d 0x1bbc1c785f50dde))) (q (q (w 0x13521d6c2eb0862 0x18ec0b686350a4a 0xbac1d180351266 0xeb42fb89fd0c5e) (w 0x26dc40443ad8042 0x1c2c1f3446793f6 0xcc1d681df03ca 0x1df417e884a875b)) (q (w 0x6ac48a85890b2e 0x1c542ef83cd078a 0x1bf443c82a30e26 0x78c00e8435035a) (w 0x14942be42a387de 0x180c48b85451436 0x17f42eb80fb0452 0xa8c2ff859d0bf6)))))) (q (q (q (q (q (w 0x2902151c21303c6 0xf3417e83130106 0x212c50d877d121e 0x1b24370890b10aa) (w 0x13d427b86db0e0a 0x7421a83ef0546 0x1b2439542a383c6 0x1bf44f084f71072)) (q (w 0x198c2d785ed0106 0x78c15186090d12 0x15cc0c982948547 0x18740d681ab0ab2) (w 0x185c30a859f0c32 0x84c00e83ef0bea 0xe642fe43e78422 0xe8c33a4469872e))) (q (q (w 0x188a24ac4690c12 0x8415183a707ce 0xa8e24a82eb0686 0x165c07d86d30445) (w 0x10d42c5881d0bae 0xc7c2f643e783c6 0x182434486630b5e 0x3d42a243e787ce)) (q (w 0x245c11182211436 0x165c2c786d30dc2 0x16742fd85fd0c06 0x10d42c5881d0bfe) (w 0x37c31144b383c6 0xa8c1f3831b0966 0xcc17589330042 0x1bbc30f40df875a)))) (q (q (q (w 0x28942c442a38c6e 0x1a0c3eb86030cde 0xeb641682a303ca 0xd9c1d689d30bb5) (w 0x42401a8166875b 0x18bc2fb86350c76 0xeb405f81f30676 0x227c398890482cf)) (q (w 0x18721d6c4350666 0xa8c1d686350dde 0xeb64c085da8547 0x18d401a893f113d) (w 0xeb40f9862f0bee 0x10d4151833b0212 0x59c1d2838d07d2 0xd4079416784be))) (q (q (w 0xa8e2d586710c0a 0x1f5c301817b0b11 0x2fc1ff82a30d06 0x5ee00e82c703c6) (w 0xedc151c3650705 0x1df414b80b10626 0x157c2c4826b1436 0xe6c12b85170a62)) (q (w 0x1a6435381ab006a 0x78c2d5865f0ce2 0x11214bc01d058e 0x19742d4824b087a) (w 0x78c00e84350cde 0x6ac2cb884a808b 0x86c14986590cea 0xa5c08480450666))))) (q (q (q (q (w 0x740bd82c7086a 0x116c4b2845b13b6 0x78c0a1404584be 0x10d42c586a68287) (w 0xfd449a417b83c6 0x1b2437084650286 0x16a427a84f70e0a 0x874435869d0cba)) (q (w 0xb1c0f1843502f6 0x874301417b803a 0x50c2b1424b8c0a 0x69411185ab0cbe) (w 0x165c36984ed10d6 0xe941c683e908ca 0xb1c022824b02f6 0x10d40b3801d03c6))) (q (q (w 0x37c019802104be 0x13e403c86fc808b 0x6b40f98a0b0be2 0x1b6c2b5829480f3) (w 0x2aa06fc4d50986 0x133c03f85250976 0x64c41c80df1182 0x8444b286b907de)) (q (w 0x199c348845b0426 0xe8c0d680350b66 0x37e1d388428157 0x21bc27a86270442) (w 0xe8c0d6821904ae 0x1e431f80ab124a 0xbac1d180350686 0x116c12f841b0d42)))) (q (q (q (w 0x11401980210cf2 0x14c203cc0450c1a 0x42448a87e51446 0x2ac17380688157) (w 0x208c15e82c507ea 0x1a4412b839b0982 0xd408485b30cce 0xccc22d841b0cf2)) (q (w 0x259435c40698d42 0x116c355825f00d2 0x8402280790066 0x3fa019c0450c1a) (w 0x794022c5ef012a 0x1994067804480d3 0x1a4010868d0b62 0x164a022c021006a))) (q (q (w 0x1ac4022863d0eca 0x182c01986770d7a 0x1b240a140458066 0x78c0a5811680d3) (w 0x25632d85ee80f3 0x28c34f82fb0d06 0x1af402286a90c4a 0x1892022c0330042)) (q (w 0x2ae02280330dde 0x26dc028896d01ad 0x18944fd81f71286 0x19dc01a80f30bde) (w 0x16243be83030146 0x16c434686650356 0x2ac31e81e30042 0x2ae01986bd0c16)))))))) (q (q (q (q (q (q (q (w 0x3ec03e855b0445 0x11431288e302aa 0x19dc01081bf006a 0x1af40df8a3f0066) (w 0x241a022c0450066 0x27ec4db880901e2 0x874354831b0c4a 0x1a7c0f18021006a)) (q (w 0x11431e831f0bde 0x1a342d886650156 0xcc30586bd0cee 0x1164b6824e8067) (w 0x2ae2eb80830875 0x33e05187451351 0x16b4330868501e5 0x176206bc92b028a))) (q (q (w 0xd406b40f38bca 0x3fe513860481af 0x3ce07f80d701e5 0x35e30180d70bcd) (w 0x1b4c276810b1041 0x17ec2eb88f50a8e 0x86c13c86070bfe 0x3cc08480d70666)) (q (w 0x13cc05180cf008a 0x6b447640cf88b6 0x19cc0a280450bc2 0x118c06785fd0c5e) (w 0x216c10882130146 0x1a94041896e819f 0x13e40a284d3097e 0xd4416822909b2)))) (q (q (q (w 0x1b3206bc4ad035a 0x2f2079c47f1062 0x18dc12f845b12ca 0xb3c36640bd81e6) (w 0xcc435340f388fe 0x3fe41686990bd2 0x3fc41d80831199 0x20c4df86fc81ff)) (q (w 0x20b407f85e103c2 0x116c4b2845b13b6 0x28c02280f304be 0xcc0678463017a) (w 0xd450e40458042 0x10ac1c7861708ae 0xbac46281df03f2 0x260c05540bd88fe))) (q (q (w 0x7e4416874501ae 0x18da055c1df03f6 0x35a067c635135e 0x150c05780cf0382) (w 0x1ea427c84fd097e 0x6b4256882d044e 0x42407c40cf806a 0x35e31a86370666)) (q (w 0x51447782250d49 0x6b411387a909f2 0x1fcc3ec40f9806a 0xf0c208823f07e6) (w 0x1c142a5856b129e 0x1f3c26a84d70986 0x1a942d5865f028a 0x3d408281090d32))))) (q (q (q (q (w 0x11641e080d701f2 0x6b401a80cf064e 0x33e256845b09e6 0x181419981090259) (w 0x13cc05580cf0c06 0xbc14140ab88b6 0x42446b88ed0f52 0x27b40d681450666)) (q (w 0x1694339866f0ce2 0x17f4317866b0cb2 0x116c279843f0156 0x1eea055c463017a) (w 0x2ac01040bd8106 0x188a055c0450066 0x13ec289841107de 0xf041d181ad0442))) (q (q (w 0x16402387330c2e 0x11e23f82eb0d9a 0x1660d680350219 0x42441683270eb1) (w 0x246a02cc04700b2 0xe941c680cf8e0a 0x1b1446b867509ea 0x19c41998109035a)) (q (w 0x97c02380590cde 0x11a40c189f4808f 0x175c399860904ae 0x11fc19088c505d6) (w 0x33c29d40598bfa 0x276c47a83a5071a 0xccc2fe825f08b6 0x181408486030c0a)))) (q (q (q (w 0x2ac023860300b2 0x11602280330042 0x11e3dc83ef0aa9 0x6b4023838d0d6d) (w 0x116423583b30782 0xe8412f869f03ea 0xc6435886770c16 0x11e019845b008a)) (q (w 0xdc420a826505c9 0x130c293854b0ad6 0x6b446084d509ae 0x17bc0fd84590782) (w 0x11c31e87651256 0xe8401080350d3e 0xc6435886770c16 0xcc22d80450b4e))) (q (q (w 0x74c26f8900808f 0x1f431e854703ea 0xcc466827911ea 0x424022860b0cee) (w 0x11c35483330042 0xca023c0450d3e 0x18ca02cc0450fea 0xcc02380590632)) (q (w 0x279c3df4047808a 0x86402380590e6e 0xce022845b0066 0x29142ed81f70c21) (w 0x188418a85f4808b 0x7c40ef80210efe 0xeac3a04047948a 0xcc44c804680b3)))))) (q (q (q (q (q (w 0x176c1d38610808f 0x842fb86fd0157 0x18e426285890da6 0x18fc01982f5086a) (w 0x1409a8740819f 0x9241d587c9012e 0xdfc09d816881af 0xfbc1cc84110782)) (q (w 0x13ec28984f90986 0x1de40c4837681f3 0x3e431d40ff8492 0x176c10786fd01fe) (w 0x9240ef80210432 0x35c4fe85f70066 0x77c02380cf0756 0xbd415c40478066))) (q (q (w 0x2342023c033008e 0x1472067c6d30356 0x1bf418484f700d2 0xf3c0c04069921e) (w 0x1a40fb85ea81af 0x162450d83cd0c42 0x142c2d68685019e 0x2082034c1df13e6)) (q (w 0x8a447482130362 0x13b436980fb00f2 0x33e21a84c50b12 0x33c2eb81f70be9) (w 0x17fc2ce85fb0c0e 0x1a601081df00d2 0x6b447685c70be1 0x1a4359860d028a)))) (q (q (q (w 0x35a034c021008e 0x286a067ca1b078e 0xe9c30a40d78e9a 0xe9c2cd40f98bbe) (w 0x1bf407c81ab0b3e 0x1b4c01081df11a2 0x18426380b881f3 0xacc41c84af001e)) (q (w 0x72c0e281b1037a 0x175c07d80830452 0x84c10885f503ee 0x167426684ed0da6) (w 0x1c1442a80f90bf6 0x162400e84350afa 0x8403481df01ae 0x3e01982f5008e))) (q (q (w 0x20742fa80ff0c11 0x215407c800f086a 0x35c2be85890e0a 0x11c00e82f5086a) (w 0x3e01980690756 0x77400281370e81 0xeac3e48097019a 0x290c1bf40618492)) (q (w 0x4ec1f783990a26 0x1bf447686b909f6 0x86410785f101fe 0x9240df81df0042) (w 0x183403081ad0066 0x1a41d58047001e 0x23b4245400f8066 0x115c030c983035a))))) (q (q (q (q (w 0x11fc010804703f2 0x3c23f884f001e 0x10d4262400f8066 0x3c10c8486808f) (w 0x21cc019400f88b6 0x20c3fe400f801e 0xbbc39c40698fae 0x3363a2800e8173)) (q (w 0x18601081f900c1 0x3c03081f90be9 0x113c3ae4061819a 0xbbc03083ab0856) (w 0x82007c00f0066 0x219a007c00f00c6 0x5c3a0406181be 0x9d41388073007e))) (q (q (w 0xeac50880178492 0x3360a281ca807f 0x5e17783ab002d 0x189206bc53105c1) (w 0x33a06fc00f145a 0x843b281ab0b12 0x1ac434685b10cca 0x33e007863d03c6)) (q (w 0x17bc067800f0c15 0x189401982e90cb6 0x33e00786bd01be 0xba43b281170129) (w 0x18f431281e30066 0x3c01086bd01be 0x1e404a40f9819e 0xcc17480cf01f2)))) (q (q (q (w 0x1af406f863d0c4a 0x19942d8868d0d62 0x180203cc00f0042 0x1e412486250ef6) (w 0x286a019c033001e 0x16242cb8353080e 0x87430581ab0a8e 0x16c4332869f0666)) (q (w 0x1aa408484350d1a 0x18f435e80210066 0xada010c0df001e 0xc64019c62511e6) (w 0x122203cc00f0042 0x84007845b0432 0x10d4348400f80f2 0x16a4393407990aa))) (q (q (w 0xb8433e40958cba 0x37e50b8624819f 0x2a204ac67d0129 0x1d8c27b40f981ba) (w 0x11cc455846e81ff 0xef40cf84008217 0x45e106828c821b 0x114c096c3b90519)) (q (w 0x203209ac46d13c6 0x4de209835307d2 0x18a20a5c01d1195 0x1074271415583f2) (w 0x24841b64167888a 0x5ee400837c82d3 0x24d20a4c14912a1 0xa320c0c51d0872))))))) (q (q (q (q (q (q (w 0xb0c4204183864a 0x64e1e489908313 0x31406083110085 0x85c24680e1094e) (w 0x6c40dd81bd0016 0x72c0e280a50352 0x13b425084cd0452 0x2e04181e30da6)) (q (w 0x38406080070085 0x1e0d481b1042e 0x88a021c3d506f1 0x2e07d86d30016) (w 0x1824196825701ad 0x2254399846f0bfa 0x2522060c47905d6 0x11341aa84f7081a))) (q (q (w 0x304302830f0ec6 0x20c00585470b12 0x744f485d701f6 0x28c37786d70bee) (w 0x17fc22d860b0bea 0x180c306859d0bf6 0x35e0f8849e8183 0x88c11480070149)) (q (w 0x12ac3c584cb09f2 0x71414284eb0d96 0x1134184841f0622 0x2c2c484c5121e) (w 0x27a42eb80fb0106 0x35c36b85f70a6a 0x116c05180c10c0e 0x16742fd85ff0bea)))) (q (q (q (w 0x7e409a40078c1a 0x279451084528017 0x182c00381f908e6 0x11e419f40078bea) (w 0x1b6c1c440a588e2 0x3464b680d08183 0x3c31284810c25 0x109429882e281af)) (q (w 0x108427141358666 0x6964d1864a833f 0x220d5c2ef0f2d 0xc9c2ee41b188e6) (w 0xeac3ce41d38106 0x8464fd89b6841f 0x84e0fb87ef1169 0x6d60bc81b5031d))) (q (q (w 0x16ea10dc3eb0545 0x15ac0c4421d93f6 0x754086846c8443 0x8961c086f08447) (w 0x2ca113c0670c25 0x265c41b40b381fa 0x92e00e835f072a 0x192c0d589a30c89)) (q (w 0xd0c24387210ca2 0x94c16e424f8cae 0xf5441f4265812e 0xeac4cf427587ba) (w 0x20fa13cc431074a 0x230c13c428387a6 0x11441ec828284f3 0x9e613c831908fe))))) (q (q (q (q (w 0xe220d7c1af02d9 0xfa4052428387e2 0x128c210802a814b 0x1c64433402b8f06) (w 0xa5603f82ca8527 0x15f214bc0fd0179 0xa8e21a877d1022 0xace00780070d75)) (q (w 0x22035c32700d5 0xae6240847f0eae 0xb4215ec47b08dd 0xb1e00282c5809e) (w 0xb2e08181e10451 0x1942167c1f10c45 0x1cb2168c6bb001e 0xb6c0bd42cf859e))) (q (q (w 0xa06140845082f7 0x1aec2e784b70ce9 0x11ec17982ef0d72 0x1a2433185af0902) (w 0x10e4182844485b7 0xb9e1a1833e85c7 0x63a05ec0350179 0x22d410981730192)) (q (w 0x1a60f3806885d3 0x14146804f0369 0x6d64fd8203064a 0xb3c31d87630ffd) (w 0x18ec0f3830f05f7 0xa3218ac0fd059e 0x1ae415b812907be 0x7c00d85cf062a)))) (q (q (q (w 0x8442f6807d0122 0x7e415c84548037 0x72c5068608803f 0xf24226858909da) (w 0x246167863b06ce 0x244357814f02f5 0xc3c0f3800500fa 0x6c04e801f0d72)) (q (w 0x17b4167863b003a 0x115200dc6b70422 0x2760f780918902 0x25ba00dc01b0c45) (w 0x194415986fd0f12 0x8460d689488253 0x12040d843158566 0xc7e04e86508363))) (q (q (w 0x2162190c1ad0595 0xfe2198c623040a 0x1db4226830b0a0a 0xaa19dc2e3121e) (w 0x18ec30489ef141a 0x117219fc367059e 0x47411680d301d6 0x77c0f385ed0c46)) (q (w 0x3ae240842e81a7 0x18ea1bcc71d0f49 0x1bc2069c2cf01a6 0x57c032437f83d6) (w 0x2d401d809f000a 0x10201ec11d007a 0x9941ba80b5036e 0x1abc08e803d0c46)))))) (q (q (q (q (q (w 0x1db402385ed0782 0x34c3f0857d0fae 0x1c6c0d886bb0d72 0x18ec00e86df125e) (w 0xb7434e8343059e 0xf635b801b05e6 0xeac304817d0d5d 0x2562069c2cf0c76)) (q (w 0x6c435c80d306ce 0x18ec00e83430dbe 0xf4328871b059e 0x6c17982dd047a) (w 0x150c09b417d8d6e 0x8a427d84fd0a26 0x188a09bc2c301e2 0x1040368071031a))) (q (q (w 0x6b40028137016a 0xdcc19480ed06ea 0x19d40be86af0c12 0x1ae4442838f01a6) (w 0x8f436f81b10e36 0x1adc00d82f305ba 0xd0c01e80090ca2 0xf6167863b003a)) (q (w 0x1b635b800f063d 0x231c13b812d08a1 0xb7403686bb08e6 0x283200dc6b70036) (w 0x81c2f682970662 0xd451982cf0c76 0xbbc33a803d0b9e 0x622036c6b70036)))) (q (q (q (w 0x6b435d84fb0a26 0x1b4328800f062a 0x28cc01e85cf0746 0x1adc00d82ef0cea) (w 0x11cc168401b8c12 0x6e35b801b0902 0x20c14788890bd9 0x107c21c81c50a3a)) (q (w 0x1b840a1890f126a 0xc5431184f70d92 0x16bc32888850566 0xf42e786890cc6) (w 0x6c35c82cf0c76 0x8ac40082e880db 0x17b40f6862308ce 0x1aec34e83330166))) (q (q (w 0x18ec35b806d08f6 0x1ae401e85cf059e 0xf2419f40718036 0x2cc03886ae8167) (w 0x22d2038c01b0d72 0x188c23380d38ebe 0x1c40ef81e70bda 0x1ae4167863b00da)) (q (w 0x22bc311406d8036 0x77c44281e70bda 0x6c35c82cf0c76 0x2cc357407180da) (w 0x44422e822e825b 0x1b431181ed08ce 0x20c07e82fa826f 0x1c409b85ed061e))))) (q (q (q (q (w 0x6c35c82cf0c76 0x62209bc03d0b9e 0x1abc00b8675092a 0x1aec27d80b30a26) (w 0x3c1598315035a 0x98403681370ca2 0x173c00d86b900e2 0x4b200dc6b7007a)) (q (w 0xf617784330756 0x1b63118203115d 0x3f43b1853d0f49 0x19d403685ed0106) (w 0x6c18186b7007a 0x19d2036c2cf0c76 0xacc01e81ad06f2 0x42400d83030d6e))) (q (q (w 0x84a01ec06d0ca2 0x17b431182310196 0xf40ef888503ce 0x6c167863b087e) (w 0x13fc4f1883c807b 0x188c35b803d0d72 0xc9c2f6406d83be 0x1944065c1e100e3)) (q (w 0x6c167863b00da 0x6a036c03d0d72 0x4b601e86b9064e 0xf601e89ad0d71) (w 0x4a421782ef0ce9 0x17b4041803d0d6e 0xb3c31d806d025a 0x1b610289c4807b)))) (q (q (q (w 0xb3c31d808300e1 0x161c2a8816680e3 0x194406588848253 0x17b2065c2cf0c76) (w 0x1ae431181e7036a 0x6c06582cf0c76 0xc0c16d83a6825b 0x1abc35b803d0036)) (q (w 0x4b4152828d07aa 0x1ae40f385ed0c46 0x6c06582cf0c76 0x4b424086b6825b) (w 0x32e01e801b0196 0x3f42f681ed0de1 0x1ae43b184bd0152 0xb3c31d86b70902))) (q (q (w 0x32c01e801b0606 0xc0c37f869c8153 0x1a72096c6bb0036 0x6c18186751006) (w 0x266c151825a826f 0x4dc131869d0666 0x150c096810701ee 0x1df42be85870a4e)) (q (w 0x1ae435b847b0d76 0x18ec00e80a900e2 0xf400d8303059e 0x10e428e40718196) (w 0x50c1e683c50892 0x1b2437086b9089a 0xc5435d84f708e6 0x198c2d7800f0566))))))))) (q (q (q (q (q (q (q (q (w 0xc0c167863b0d12 0x1adc065803d0036 0x1b7a01ec0710ca2 0x18ec00e83430362) (w 0xf42e786b7059e 0x4741f0862280e3 0x221435c81e70bda 0x173c167863b00e2)) (q (w 0x1cac49b40a9807a 0xc8427b86c90dc2 0x1252065c3c5079a 0x1ada096c38f0f3a) (w 0x4de01e85cf05e6 0x1bc406581f70bd9 0xdfc32881ad0e92 0xeac33a82c30c46))) (q (q (w 0x1abc09681370862 0x1adc03886b90166 0xf42e780a90c12 0x18ec34486630b5e) (w 0x6e00d8303059e 0x1a9c242847905a1 0x6c35388cf0036 0xf6395851c8037)) (q (w 0x9ba00dc01b0d6d 0x1b2401e40718f8a 0xf6184890f02a2 0x22da054c3c9081d) (w 0x1c8400d40b3810a 0x4de1c083b08197 0x10120b3c38104c1 0xe3400d417d8702)))) (q (q (q (w 0x5961c08164831b 0x6a0d8c3a90035 0xe041d741b5874a 0x7161fd801a836f) (w 0x6a0f6c38b0035 0x58c00d416182c2 0x81e399801a82c7 0x6a109c7790035)) (q (w 0x140400d422b904a 0x986499801a84b7 0x6a14bc7b10035 0xe044f742a38806) (w 0x6761c0819c8567 0x6a167c68f0035 0xe0441d42d19312 0x88e1c0822285b7))) (q (q (w 0x43200dc4990035 0xe041bf410d8702 0x4b61c0812c85d3 0xd3a17dc4290545) (w 0x280218ac33710ae 0x6d41bd431f84a2 0x8bc08a845c8663 0x1d403241158462)) (q (w 0x8bc118819901ce 0x39e45680ac80eb 0x15d219fc0310f8d 0xcf21a7c7a50972) (w 0x7e420c875707ae 0x1aac3d586ad0c3e 0xdd61e9875c86e7 0x3c326806d0c3d))))) (q (q (q (q (w 0xdec19e809c86f7 0x3c2b7800f0c9a 0xdce35486ab06e6 0xcf20fdc1fb0df1) (w 0x7bc20484550776 0x13e40f2822886f7 0x7cc50585e9105a 0x59c00b8671006a)) (q (w 0x18144fb83730732 0x984496864d0146 0xe0643d861e86ff 0xdfc356800f0c9a) (w 0x7cc41680e686ff 0xd41c080e78c9a 0x19c412b89d70c0a 0xe061bf869905de))) (q (q (w 0x6d41c5c6fb0e49 0x187a1bfc37f0702 0x13620a9c1d102a6 0x824326882d13ee) (w 0x77c0a9815d03fa 0x28540e881cf0276 0x54e302803506fe 0x1a9430283a102c2)) (q (w 0x576177867106fe 0x6c4338838f02a5 0x15ea0a9c15d0862 0x54e30f815303e2) (w 0xdac29781470485 0xc442a586e10986 0x1bf438f84f709f2 0x51e0f281ad0792)))) (q (q (q (w 0x6dc2f4882d04c6 0x197c340843103e6 0x18141ca835f06e6 0x1a940a9892d0c9a) (w 0x1d0c30f415d86fe 0x574356800f0c9a 0x90e0f4872c82bb 0x95c4eb803501ce)) (q (w 0x1a640a982ef0ce2 0x73a073c60502ba 0x39c2e588a9011e 0x142bd861e811f) (w 0x722047c8a9011e 0x6c421840e78936 0x57620e838682a7 0x96a1bfc2570d31))) (q (q (w 0xf540c84127824e 0x11ec11a417982f2 0x39e22580e6846b 0x27a201ec6e10079) (w 0xe0630f83a705e6 0xe241c3c2570ce1 0xe3c3528261041e 0x65c38d8699123a)) (q (w 0x3742e5821705e6 0x234411486fd08c2 0xf427b855709ae 0x740f183810bd2) (w 0x1aa4047800f0c6e 0xdcc340865f0b56 0x172a01ec9f70c0a 0x6d409d871b10c6)))))) (q (q (q (q (q (w 0x18141d183c10456 0x744588698811f 0xf043ae8671011e 0x187c1948804811f) (w 0x1641c3438185e6 0x1084273813b0d32 0x15f436d83850712 0x741c083030efa)) (q (w 0x18141cc861f03d6 0x24bc35683ef06e6 0x25121c0c03d0c9a 0xe043528387828a) (w 0x18141b9892f0d5a 0x19c21c0c03d0c9a 0x95612a801706fe 0x1b84291808f088d))) (q (q (w 0x157c2ab855d09be 0xe1c35282550712 0xdcc00e843507de 0x23e1c086050732) (w 0x23c356867f0445 0xf4326861f03d6 0x1dec021408f8d52 0x10c50882a28087)) (q (w 0x23c30f86a9036a 0x514015404388b6 0x10b2015c3c9073e 0x10c35481b50cfe) (w 0xdcc047802b0d4a 0x60a021c03d0c0a 0x79c2f481df0ff2 0x23e30f83730086)))) (q (q (q (w 0x34e00280d30589 0x79c2f489fb011e 0x187c1b9804303be 0x28a2021c03d0c9a) (w 0x10c31b861f03fa 0x1f4a01ec03d0c9a 0x10c31b803d0136 0x7ac08a403d8c3e)) (q (w 0x28e422f80d68087 0x52c2df408f8cae 0x177404180fd0666 0x242df864b011e) (w 0x23e01e8657003a 0x2b204dc1a50c89 0x4d423384a101e2 0x12dc01a864b0606))) (q (q (w 0x168c32382970c8a 0x2b632b803d0c86 0x1534382856b0921 0x2b43b883ef0a92) (w 0xe7c01586131086 0x168c2df83c90bf2 0x194c243801d0012 0x195c0478655086a)) (q (w 0x2b4127864e815b 0x23e01e8653011e 0x2b636087d50055 0x6b447685f31472) (w 0x183c35a8115828a 0x3c35f82ef0f2e 0x2408a85d4826b 0x183c047800f003a))))) (q (q (q (q (w 0x1d9a08ac08f001e 0x60e4f1814b87ae 0x17ca0d2c00f0c1d 0x77c0f087d50e46) (w 0x88e0d6860e83fb 0x1144181824f86f2 0x3c084862907b6 0x93e084824e84ab)) (q (w 0x228a0d2c1a5011d 0x252421e84fb0882 0x69401a81ad09b2 0x1a541618397049e) (w 0x1b0408486690b6a 0x45435a81fd04aa 0x242ea81350cf6 0xf4047800f003a))) (q (q (w 0x45421f8486822b 0x6962b5840e826b 0x1052127c00f0445 0xc0c27d85130fa2) (w 0x261412783790452 0xf416185d50212 0x3c35f86c1072e 0x23c00e8009026a)) (q (w 0xb343ae4135822a 0x5041fe424f86ea 0xdac4bd82c1002a 0x5061c8835f082a) (w 0x17cc04180cd0c1d 0x26140a083c100f6 0x1b242a58513052a 0x16d411484f709f6)))) (q (q (q (w 0x1ad4111843f0212 0xf42ea8487049e 0x2409a867b022a 0x23c00786bf003a) (w 0x7ec106814a80f7 0x1f54066c9850be6 0x45403d81e303c2 0x1ee047800f0d7e)) (q (w 0x7843ea80cd03f9 0x23c00786bf03c6 0x45622f8628819b 0xdda09ac00f0d82) (w 0x5060c682a30772 0x93c0da825304be 0x4d609a808e8297 0x20c30781450f31))) (q (q (w 0x52c00241fb8be6 0x1ad400786bf02c2 0x3c2ea810903f6 0x74004803d026a) (w 0x3c36080cd00f6 0xac35a4009811e 0x52e0da860f026b 0x240a5843f1115)) (q (w 0x3c35f807b019a 0xac41c1407b811e 0x11cc03d408f855a 0x40c323407b8902) (w 0xc0c3a9809d0bc6 0xabc155834b10ba 0x1a34348834300f6 0xab400e80ce819b))))))) (q (q (q (q (q (q (w 0x33429d8527055e 0x33e0748280819b 0x3cc342824b0bfd 0x11fc18c84510782) (w 0xac415680cd007a 0x9b2066c68d0d22 0xaac01a839b0fba 0x191a074c2af055a)) (q (w 0x11e42428695001e 0xd7c46a40f38d1a 0x1a141e4824a8297 0x1a3415882ad0756) (w 0x17fc0fdc68d121a 0x30428641fd819a 0x19ac1cd803504da 0xaac00e85ff03fa))) (q (q (w 0x7f62e282b1055a 0x7f20fdc1fb0199 0x159a0fec68d125e 0xab40d6885f0182) (w 0x7ec335839b0562 0x30600e81fd0c8e 0x74381843f00f1 0x19ac1cd82b1055a)) (q (w 0x30434a80cd03f6 0x11ec32340c18bfe 0x217403c81090d2a 0x149c37a853b0b22) (w 0x2203cc0f3007a 0x25fc3d6842d08fe 0x98401586848013 0x17fc06081e305e6)))) (q (q (q (w 0x7ee0da871a819b 0xac41558435114d 0x24bc34a41fd855e 0x1a141e4839f03fa) (w 0x74066864703f6 0x1b7a066c5ff0182 0x334348879300f6 0x19f43ee8574819b)) (q (w 0x6c433588cf007a 0x171415782ad003a 0x3062ff80c1019a 0x10b20fec2f50079) (w 0x1e417040c18182 0xabc156867d00f3 0x171406080f300f6 0x1a3403dc01d019a))) (q (q (w 0x336241803c8183 0xf2079c4790079 0x49401e420d88fe 0x88e175803c824b) (w 0xf2125c47d0079 0x11d401e4255890a 0xa8e17b803c8503 0xf2166c3190079)) (q (w 0x48c01e42eb85da 0x47e08f803c8247 0xf2176c31b0079 0xc5c01e42f5863a) (w 0xc5e1ab803c85ef 0xf208cc1190079 0x4ac01e41138226 0xf61ad803c8257))))) (q (q (q (q (w 0x4ba18cc3430655 0xd0c243412f8686 0x2621f80088637 0xbea141c3990505) (w 0xf2409442fb88f6 0x1a340d887ac8253 0x1a541778750863b 0x191c346800f0362)) (q (w 0x1c44318431d863a 0x68c119432b8182 0x171401a88930982 0x17fc1c782230dbe) (w 0x804240842f0f5a 0xaac346800f0c8e 0x30431882af055a 0x21fa100c31d0cd6))) (q (q (w 0xb3419385c5069a 0x14c15782ad0f6a 0x9f413d805700aa 0xc0c060863104fe) (w 0xc7433587570bfe 0x7d434682010d2a 0x10ba060c0c10c62 0xe642ff41f58546)) (q (w 0xab417042018182 0x23c2ae8523055e 0x804195868506be 0x23e33e80c1084e) (w 0xab415583c90295 0x30604786910562 0x1a340a5c223085d 0x191c01086948403)))) (q (q (q (w 0x23c346825501e6 0x109c0a940218402 0x15c02a8053012a 0xbbc13f827d04f6) (w 0xe3c06042018d1a 0x80434682ef0862 0x80634682ef02a6 0x21c218ec167002d)) (q (w 0x14c0518201007e 0x9f413d805700aa 0xfe34682ef04fe 0xf2406084171139) (w 0x1c3c342871b071e 0x17143da801b03be 0x1a4415882ab007e 0x1a3403d8631011e))) (q (q (w 0xac415587bc8037 0x19ac20b808f0d22 0x109c04a403f8036 0x9ec02b805500a6) (w 0x10c204ac27f04fa 0x21c404a81b50716 0x15c02a8053007e 0x18c413f827d04f6)) (q (w 0x26201fc68d00f6 0x1a3403d863102c2 0xfe01f81df012a 0xe3c3ef86970a55) (w 0xaac17980930e36 0x1ec31882af055a 0x19ac33e803f0d1a 0x2a2010c0210036)))))) (q (q (q (q (q (w 0x6d428886850ad6 0x17fc01a80e904da 0xac415682ab071e 0xfc346808f0d22) (w 0x171400d866b0cfa 0x1e4216401b8042 0x23c01085c50036 0xab401f867d0d1a)) (q (w 0x12c0dc401b855e 0x860bb81990322 0x12c201fc01b042d 0x6c28e404b8036) (w 0x15600d84ae80a7 0x141202bc01b0509 0x6c24b40798036 0x23e00d848e80f7))) (q (q (w 0x1c9a04ac01b0625 0x6c4d940998036 0x30600d84b68153 0x6ca074c01b1339) (w 0x6c06341918036 0x6ce00d8362818f 0xcea0dcc01b0d9d 0x6c0a342018036)) (q (w 0x6e00d8180828f 0xd420c0c3e90319 0x129401b42178a86 0x9ee2838052806f) (w 0x1ed213ec16300c9 0xbb44b541e983d2 0xbd4146427f8492 0x10b41c78a0a850b)))) (q (q (q (w 0x46409580648557 0x48e09180648233 0x1142095c80f08d9 0x4c0e542ad859a) (w 0x7bc32b4013802a 0x7be0268454802b 0xb1a017c02f035d 0x17ca0d7c2090dda)) (q (w 0x42408185d5048e 0x17cc17681ae8413 0x82403385d501f6 0x1b40f7406781e2) (w 0x114a0d7c657102a 0xc943b341838306 0x27ec0f580d283df 0x34e0f587f903de))) (q (q (w 0x6b447681150be5 0x7841bc4115828a 0xc0c19385f30206 0x6b408a85d50572) (w 0x4560aa8815003a 0x55608a820b0c81 0x82601a8a230ae5 0x137c4b7898d1181)) (q (w 0xda43cf420b8942 0x1054105851704de 0x1ed42ea80350412 0x19c0d682c3073a) (w 0x4540aa86410c52 0x10a40044067902a 0x5560d488de822b 0x183a105c8a511e9))))) (q (q (q (q (w 0x19e36087ab00ce 0x8762db821d136d 0x1ebc3c680731179 0x5e414683dd063e) (w 0x7dc129804f0046 0x91e3bd837c82f3 0x10ba157c2db0be5 0xae615182b181e6)) (q (w 0x72c04186df0b75 0x122c0e5c7ed0c4a 0x77c41b855309da 0xb1e310844f0782) (w 0x16ec14b8a4b0c2d 0x18943f686df0c42 0x122c0e584e9093a 0x17d422781df058e))) (q (q (w 0x11ec04586288397 0x77c3da86e6858f 0xc3c07f832085eb 0x1894007862901e6) (w 0x227c30e40ff83ce 0xa1a189c62907de 0x98431089830792 0x13b438d838f0626)) (q (w 0x1f5c2be85890e0a 0x954314830f086a 0x17d407f861308f6 0x79c03e862505e6) (w 0x2342ec80930c22 0x189c06b898481ff 0x15243c240d78c4a 0xc0c16e823d0fc2)))) (q (q (q (w 0x10d430e833311f2 0xbcc1308621003a 0xf2430b82c30e36 0x98438d86210362) (w 0x1c14189428785e6 0xeac163431388b6 0x1dc4310871b04aa 0x17d414383130a92)) (q (w 0x1842143c255086a 0x3c309828703d2 0xa1e06b80ff0c4a 0x1ed4022c30f0089) (w 0xf2416186110e92 0x6c431086170056 0x21a407982f304c2 0x24bc30982f50bea))) (q (q (w 0x35c21f82870c52 0x1132189c625071e 0x25ec2a68583008a 0x18443da81d10276) (w 0x3fc2fa802b0792 0x24bc30982f501e6 0x35c21f82870c52 0x159a0e8c3130c4a)) (q (w 0x11043b5861d1376 0xc7e3878611003a 0xb0c0aa80c706f1 0x1d241e680570c3a) (w 0x107421c8437063e 0xbd443486150b3e 0x35c189838f087e 0xb0c49786130bea)))))))) (q (q (q (q (q (q (w 0x74431083ab0c2e 0x1894143862901e6 0x8f412b873c80af 0x112418182dd0c3a) (w 0x185c00e80570c36 0x188438783ab0c22 0xbcc1c7831303a2 0x17d443480f301fe)) (q (w 0x18a4497861305ea 0x16ec06b843f050e 0x16ec312871b0c4a 0x15e2dd86250dbe) (w 0x189c30886e70055 0x3fe11182b0818f 0x1894309800f0c52 0x746111862482ab))) (q (q (w 0x554143c255085d 0x27320aac1d10c4a 0x26b402b41d187a6 0x114c0e883e48563) (w 0x3c312862913ca 0x10fc06b82b10c26 0x1f9a0e8c43f0efe 0xd408488690746)) (q (w 0xc9c0e584508627 0x5520e5c5d90e46 0x35c00786290626 0xac430985f5087e) (w 0xc4e0e8861100ae 0x21a44c188ed0395 0x184418986170356 0xac430985f503a2)))) (q (q (q (w 0x15c312843f01ae 0x1894439861681af 0x746104876a8397 0x17d431282ab0ad5) (w 0xe8c0d681888557 0x6b40e580350556 0x15c00786290bea 0xd451e42ab82aa)) (q (w 0xdda158c0570746 0x187412b8313836a 0xb0c3c3826f047a 0xe8c02b803502aa) (w 0xf243108a190c4a 0x189c158876b0782 0xe8c01a815501ae 0x32c312426f80ae))) (q (q (w 0x3c44a682bc8563 0x18a428882350a7e 0x189430e808b11f6 0x55416182ab0c26) (w 0x9bc0d18057006a 0x3a2045c2b104c6 0x4fc4a783c305c6 0x1b242a586e112be)) (q (w 0x284c11ac3c90746 0x167c310898304df 0xd40aa80d70c4e 0x22c02b86110746) (w 0x176443b87b28117 0x15c3d280fd0563 0x184c04581bf02aa 0xc3c15842e38556))))) (q (q (q (q (w 0x35c313815505c6 0x22c1558613037e 0x69c36a82008563 0x18841e4876b081e) (w 0x144428988fb0196 0x14fc2a0861d0dc2 0x185403e82b10a7a 0x55416180d70c4e)) (q (w 0x22c1d18057006a 0x8cc053408b8c4a 0x68c0d3820103be 0x18841e4876b081e) (w 0x144428988fb0196 0x150430e84a10dc2 0xac42a3853d0a7e 0xb0c06b86270c2a))) (q (q (w 0xe8c02b803502aa 0x22c15586130c4a 0x1882045c1cb0bea 0x24340a983ab12f2) (w 0x189406b862705de 0x18941638154814f 0xe8c45f41a78116 0x6d41bb85f5047a)) (q (w 0x14fc1e08511034e 0x64c3d289910c42 0x3f405386170586 0x55402b85d9061e) (w 0x11ec31480d70c4e 0x8aa053c6250116 0x6340b083b902b6 0x6d41308a1105f6)))) (q (q (q (w 0x22c0aa82c702b7 0x17d20d3c1ff0c4a 0x69c0e5c6210056 0x189c05381ff0c22) (w 0xeac0e5420181ae 0x7fc3088201121a 0x189406b8627014e 0x1c7c0f987ea814f)) (q (w 0x35c31383c9018e 0x17d443481550212 0x31e053861300ae 0x1e94226874d0c2d) (w 0x42406b86270c4a 0x13f42a184f70dc2 0x55402b85f50422 0x31c31080a70c26))) (q (q (w 0x50c487801a818f 0xc2c2ec81f30c22 0x1b2437080c7061e 0x184c2fa821109ee) (w 0x15c30a859f014e 0x29e06b862702aa 0x77c045822502b5 0x35c30888670c4a)) (q (w 0x108405940c7814e 0x138c1b8813f07fa 0x257c1cf854b046a 0x58c0d188d88167) (w 0x155c26b8813123a 0x56c36480b282b7 0x110c06386211306 0x17642fa859f0616)))))) (q (q (w 0x11ec314862703ce 0x29c06b861110ce 0x55402b808b0c4a 0xf244dc815a80af) (w 0x2e40d340c7886a 0x17d402b80c70c42 0x79c23d85d90c52 0x35c313861110ce)) (w 0x1cb405386250116 0x2bc0a703be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019703812),(3,140192094945305),(4,139104932921397),(5,140754603188397),(7,1040449),(9,1387146622408237061),(10,1144053406257627200),(11,1121522214787137688),(13,980563363679048020811007410236),(14,974901),(15,9335174018562138513526),(16,4787230556315634463286921876758685),(19,1477237857751474183),(21,563005482785480745),(22,10330505473189352775685),(23,1333122667057979409),(25,16980574428),(27,22972247214594934089785348),(30,8191345279406278180960),(31,4648863258642112184326),(33,140750441783449),(34,851249055560081460),(35,1711437685778587708),(36,62871706564247692854304901),(37,1783450743219552262),(38,1144053409278304382),(41,1783483732595408962),(42,1765436344710070278),(43,172),(44,136904567234724),(45,1139536612960870563),(47,139102986404013),(48,1135025866238566453),(49,1540121),(50,11678236816),(51,77682855977694953697222729),(52,38388006895661207014055961),(53,16980418717),(54,1153060608599924909),(56,812155164660750123127571390472),(58,17181450428),(60,1769972933713297474),(61,1806001730732261442),(67,11806479192864413949977),(71,1751958535203815490),(72,1139547609687924924),(74,32040076413534073833144348),(76,262470491963644309505084358662),(77,7379562390438177153088),(78,139104932823233),(80,1319064),(82,1157565308678160495),(84,11602063203519509276579811752766393448445807558662),(85,118759335821340),(86,76776087569302506673971241),(88,12618104422306761334854),(89,4650124622541059705666896222807593746069397510),(92,16711983305),(94,180757381578499278764184412185),(96,21104029986856292911396497556418797574),(101,140754200338534),(102,141304224292960),(103,140754468774108),(104,8117288054694446530700),(105,1144020419835306110),(111,16644940005),(114,12617785503),(115,2535568626940742411780187117355028),(116,262473817026188621641226010630),(117,139104932790465),(118,15705350341),(121,141304358969440),(124,1261042532360593428),(127,17114800224),(128,136897721016344),(133,140204713123992),(134,16040419431),(137,88521357631584),(138,1157564209167015989),(139,139103925805213),(140,106114550341728),(143,88521223381088),(145,783714856452989024),(146,106113677893728),(147,106113677860966),(148,15790975932580309049380),(149,108208306736957833572311138),(150,136899466174567),(151,7084274890716094791777),(153,139103926198300),(154,76775201828348840701763625),(155,136355079848039),(158,140204713123993),(159,13134568226422339739683),(160,9371990950465372717158),(161,8052879221495280078494403580338182),(163,170158465473180463617653716597793079140377),(164,119989614136321549866778630),(165,17181909088),(166,572025879065829436),(168,1711436583045398557),(169,136903694819430),(172,1540259),(174,13208422764408371732550),(176,1335398),(178,11678269543),(179,1630311),(180,940942028867007175288410570788),(183,210565000388709),(184,1135035763789889564),(188,69218087501874730745626757),(189,125905692557461),(190,139654017171559),(192,127556637286502),(193,9445877019145481330814),(194,1139532214646046784),(195,71636086715060426458071173),(196,111230621285986709457674288),(197,8671001142324062691491),(198,130857454583910),(200,19344621101940865436352518),(201,37782658542149351095115801),(205,131403519107230),(206,1400935),(207,13134568224769716854820),(210,1891572323883745360),(213,140754200338633),(215,76776124719529922546090048),(216,136904835670118),(217,30529029805961730265759748),(218,136904835899494),(219,128108407095399),(220,262470491963644302907209203716),(226,140203773485158),(232,267426484135949259200235044889),(233,76472712416232191306178581),(237,129205234147482),(244,12953493657),(246,16040927334),(247,1144042963044900990),(250,140754199715936),(253,136904566841446),(254,136903761928288),(259,1153058409174204518),(260,1661868397425852441),(261,1265564827913887776),(262,141304224751712),(263,136904567234713),(264,11806353092076122742809),(265,125907571605606),(267,15827743316089871400992),(269,13208400240362920927302),(270,83572883161112),(272,126946656940976888728854576),(273,16711884896),(274,1540199),(275,105565264224320),(277,1121526064956604518),(289,1581237),(290,1459221259950268420),(291,129757741613229),(293,141304358510688),(294,1711436584387715132),(295,139104932896969),(298,141303955857504),(300,38387305919409498479984711),(301,10268835942),(302,179227241136199),(303,1638599),(304,136904567357542),(306,1031445275443699845),(311,170158465473177988039326877305843820331014),(313,9187451440589568508040),(314,1067479018654507072),(315,140754468577477),(316,9335174023512826839104),(317,1463728159052103746),(318,10604380262),(319,1031434826123780192),(320,141304359002208),(321,13208400238161615511593),(322,139103926198368),(323,136903694753888),(324,139104127287360),(325,1135013221654036508),(326,1917132),(329,623988277804180849720545484853),(330,1387141674135920659),(331,140754200109158),(334,128452353245149422426816524),(337,136903761535072),(340,1585320401322614801),(342,140754468831328),(343,9371846795138746294300),(345,15301681255),(346,12101528036447238037572),(347,139104060407981),(348,140204443902048),(350,140204444467393),(354,8117414164280642871429),(357,11806353092075653038109),(358,16980353120),(359,1121524407165583400),(360,1081446),(361,126035128817725671611801620),(365,7379400260851591815196),(367,89070979195029),(371,14966571105),(372,12953428071),(373,14563876960),(374,14832345184),(378,1135001674365542461),(379,14832738400),(381,77682671442750254937022566),(383,128657692524572),(384,15237560095721850101786),(388,1711436583984922653),(393,1121526064956866662),(394,945892580172179116144766713887),(395,141302076940384),(396,1135028615823720545),(397,1157564759123951713),(398,1121522214786760807),(400,11806353092075652980765),(404,1031445275443667077),(408,1121522214451314790),(414,16980459741),(415,99135754568056224639819793),(416,17047478430),(423,29319845655365578500866073),(428,1540228),(430,267426484283635828720778395716),(442,1139547610694852809),(444,29319845655362830996996128),(445,17181941953),(457,7379508347242648707124),(467,14496931997),(481,1603340298196131876),(496,106114483224729),(497,9372067505061565464729),(507,1139531665762648237),(510,22972247214591635689095172),(524,140754468831405),(558,106114751766686),(559,16979959965),(560,11806208974137992650769),(581,16980090908),(584,520012603719168191002908200682606433738758),(585,14647012050793696116740),(592,3547417),(596,810717758425391156),(602,129757741424773),(604,2892105),(607,3449113),(608,257520848090832965900962103304),(612,3416349),(614,3547421),(615,119988322805682997972582406),(616,3481959),(617,1026906480504512540),(620,257511175429753319072771342344),(621,990887036314656916),(623,3547433),(624,1031445275444060308),(625,13134568224772870971428),(626,1121522216062230676),(630,3547445),(633,17047126135),(641,1053963820920447028),(643,3252549),(644,3252551),(648,3449161),(649,3481969),(650,3514697),(652,140754468700353),(653,918839888711082048),(657,3514711),(659,3383639),(660,37783285731457754636795964),(661,35666890770370808653676614),(666,125352715067432),(667,4353823453047620272136),(673,3514721),(677,3416421),(678,3449189),(694,1337628469936914480),(698,12101501001654193168409),(699,8634107671771513987225),(703,4612172460518827106333),(704,11843278113668143284232),(710,1481701871268823048),(831,1157562001888378944),(835,140750440865841),(837,10872889493),(868,3416373),(869,3449141),(873,3547457),(875,1135006066506440744),(876,180877582327878),(877,3383655),(878,2941285),(879,17181909145),(880,3416445),(882,2924865),(894,11806208974137992650777),(896,1351829),(898,3383679),(907,129757741351061),(909,16712007833),(911,37782916774043986845630496),(916,61146678563865986124268795509522808838),(917,983017480915942727563469889542),(919,14966554779),(922,1157524068602740788),(924,136904567357641),(925,1153060608197230765),(928,127558718398628),(931,140204713033921),(932,37782916828102027123327024),(933,19647258416743740181053460),(941,13577375654783514107984),(942,136905037226185),(943,12617900205),(944,11611119760),(948,1860056472072544350),(949,13577290084191100805168),(951,13577290084191100739601),(952,13134644787066249322537),(953,139648513900670),(954,13577299087540454170665),(955,238046415101972),(957,15369347237),(960,1392796),(967,125907840114851),(968,9335174027361385980077),(970,10330505466592283009044),(971,1153058409174204617),(973,84628386370159656615223316),(976,250079907973828805620891025416),(977,22065294469363942759276564),(978,1585320401322975264),(979,2695489),(981,1157562001888608352),(987,1612358492500041798),(1002,9372081002112122069045),(1009,14093884498194169839678),(1012,11806479210458210877469),(1016,7140254967139149950700523096711237),(1020,15772123309),(1021,15772000413),(1024,15906676909),(1025,12987079838376689066057),(1029,881506399244266231986502672420),(1034,1157564209166270528),(1035,10920801280799883427865),(1036,2576128492272046993798200480104454),(1037,32644834412690426231652360),(1038,1720444884832018494),(1039,905319193217540233),(1043,15385071003414905503780),(1047,1067479017849200692),(1049,1950115816477630472),(1055,128656552230976),(1057,1135012669683114037),(1060,7379400247656378327068),(1061,1720444884832018526),(1065,15705145384),(1068,1139536614571606189),(1078,138554170245244),(1081,17181909193),(1082,1711436586065559629),(1083,106115556081692),(1086,2150175607069896720337866078683142),(1089,12148121765),(1091,9187527986383426224180),(1094,140204444549313),(1099,1657381293090267177),(1102,37783433363966486458794044),(1103,14093884496544365551703),(1104,4612235514213554421796),(1106,2892057),(1107,314473646569911892749279019088),(1113,37782990615083270971883568),(1120,10920801290145732263961),(1121,140204713124056),(1124,495453140528324681),(1128,1441187619047702569),(1133,13577299087540454031401),(1136,84628386370166254490329113),(1139,1540300899468714024),(1142,2398315446753187569689),(1146,1585320401457192992),(1147,22065294554938933353119769),(1148,37783433354953239219109968),(1149,12101528030949210136584),(1159,208915598762044),(1161,11611119748),(1164,129757741818020),(1166,1333121018596032553),(1174,140204444418241),(1175,140204444229785),(1176,11806353092076122742801),(1187,16980574445),(1188,11806353092076122800153),(1189,1459221259950268425),(1191,107598382910851808959569961),(1194,881506399096678750456002289700),(1198,32945885226412326380421124),(1199,11363649242107258019859),(1200,11806479192865823432745),(1203,1135012663307706397),(1204,37783433305411991768399901),(1208,1612353545167495269),(1209,572013784303673431),(1219,119307481849884),(1223,1392792),(1224,37782916796566383028838425),(1225,2924887),(1228,14093884498194169970782),(1232,12986944727637813633041),(1233,572013784035156041),(1234,106114684551229),(1235,6641399880319473623092),(1237,16980123800),(1242,1153060608600219836),(1243,10872922261),(1246,125357010624612),(1248,41409694286939317107982384),(1251,99135754595085519187116040),(1253,16644915404),(1255,227056064061510),(1258,14093884496544902397999),(1260,2576128492272046993798200681635846),(1262,99135754568056224639950865),(1263,129757741613093),(1268,11611119768),(1269,13134644787616005259300),(1270,125357748199465),(1276,37782326410679633729421344),(1277,11611168925),(1278,98960409002033),(1282,1603340847951945795),(1288,16712007879),(1292,1481741455231098888),(1301,1139539363417817152),(1302,1482925),(1306,1445711009280294953),(1309,127558718169252),(1310,1661885440325918728),(1315,13208400238713586335751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e2045c2ef02a5 0x50c487801b0616 0x207c0af8004814f 0x4c4ae403b8076) (w 0x255440581bb037a 0x243c02940c78386 0x35e0f383090e56 0x35a059c3c90165)) (q (w 0x33428c40d782a2 0x77c11240cd859a 0x8bc0cc811882a3 0x71423841198462) (w 0x56e04982dc82ab 0x48a0b1c56d102d 0x65c1c241138226 0x8dc13d82448247))) (q (q (w 0x115403681328333 0x69e10280568267 0xfbc31a816f113d 0x11ec12a8641086a) (w 0x18e421780eb0c7e 0x18bc21888870756 0xc3c081871e82df 0xf0420c8056837b)) (q (w 0x9cc04f803a838b 0x1143a4403b8c5e 0x22ca022c1df0792 0xaec01d823d014a) (w 0x27f4112809f008a 0x18fc07985f70732 0x19041af842f08e6 0xee0b7862b001e)))) (q (q (q (w 0x2aa022c3a700ad 0xec2de8109028e 0x17dc1cc862d06be 0x10bc239863f01e6) (w 0x5bc315800f0c82 0xec39c86388077 0xee31781530c5e 0x3c03340a5934e)) (q (w 0x2ae31f84730e6a 0x51e315800f0c81 0x51a0a9c25501e6 0xb420a3c2550572) (w 0x23405a825b0072 0x23e418785db023a 0x10d405286350666 0xf2421f86410636))) (q (q (w 0x10bc05581470586 0x8f44e0416f8076 0xc0c07882dd016a 0x3c6161834b06a6) (w 0x55616e81550a05 0xa405a811b0ec1 0x55411e881b00ae 0x176c04680f1065a)) (q (w 0x1dac2b885430afe 0x11ec31581b713fa 0xf240a382c302de 0x10bc21880ab071e) (w 0x3c631c803b04c6 0x4242fb89fd03a1 0x51e05583c9073a 0x128428880710f29))))) (q (q (q (q (w 0xb0c47a85470a7e 0x13cc0544071806a 0x12a403880f7020e 0xc0c161839d0bee) (w 0x18b42d080a50182 0x51c315847b0c82 0x18e405580f10b7a 0x15a038c1530076)) (q (w 0x1c421740a583d6 0x1b603680568153 0x622055c3df00ad 0xe8408489fd0412) (w 0x110c10840c18bee 0xcbc369856b0e52 0xd3c28b8511066a 0xe8c12b88fb0982))) (q (q (w 0x51e08482c3006a 0x27f431685a10c6a 0x18fc130803b0bee 0x10bc038847301e6) (w 0x28f43ba41538c56 0x51c0aac18d07d2 0x168421484730c7e 0x97c31a89fd0c5a)) (q (w 0x18bc01a83a30446 0x18ac2fb815305de 0xe8c0da8154828f 0x23ec288822082ab) (w 0x51c060863902aa 0x18bc1d180350586 0x88c177863504be 0x18ac2fb89fd02a6)))) (q (q (q (w 0xaf407782e68183 0x51e11180c101df 0x3060a3892d0181 0xf240ef899110ed) (w 0x30449785bc828f 0xa0c4ee805482a7 0x1b7c2de407980f2 0xea0c4c0c102df)) (q (w 0x1e20e5c62f05f2 0x15ac36d85110436 0x277203cc3970ace 0xfac43e89a10972) (w 0xb0c03c8775112e 0xcd42138257072e 0x9840784079865e 0x74606085bd05e6))) (q (q (w 0x9a4417823d048d 0x11342b582f50a22 0x54c31583cd0ed6 0x3cc16184730c7e) (w 0xbcc07881cb0312 0x95c03c80c10b7a 0x16142a0834b0c6a 0x54c315862d0b42)) (q (w 0xe5c0c480f30586 0x3042de85f70396 0x168403c863483d7 0x3cc0a9862b0c5a) (w 0x16f42fb81cb0312 0x1dac1e6852b0182 0x11cc31f81eb0a26 0xe5c0c480f30586)))))) (q (q (q (q (q (w 0x3042de81cb04ae 0x27ec02b4079884e 0x1418785db0397 0x11cc31f83030652) (w 0xbcc078818901e6 0x1e2060c0c10b7a 0x74431a80c113fa 0x18ba03cc1530c56)) (q (w 0x229a01dc03b05de 0xec16183c90302 0x30603c8641086a 0x302078c3b90319) (w 0x1e40a08639073a 0x98403840c18076 0x10a416a80c080e3 0xe4c279825f00e2))) (q (q (w 0x18d4199803b04c6 0x1e4320800f0e6a 0x1d40a3863e8183 0x32c31c80a31356) (w 0xec13183930182 0x1e4320800f0c56 0x1c20a3c16f0183 0x3042de814705e6)) (q (w 0x98c03c86410726 0x9540fa40718076 0xe5c1f788c88183 0x1e432086350076) (w 0x1c411180a88077 0x1c412a803b0196 0x1e4320800f0c56 0x1c618588748077)))) (q (q (q (w 0xd4a03cc03b0c79 0xde2054c33501ba 0x89c2df4147835a 0x51e084814682a7) (w 0x15a0b7ca2d00ad 0xccc4b4414f829e 0x193a0c0c43501fa 0x9a20c4c6b5001e)) (q (w 0xa0a0c6c26d1296 0xe141b2881904b2 0xfbc16182c90582 0xe6436d87690732) (w 0x10540ca840e83a3 0x7ae17786be832b 0x6b41bc875d0b85 0x173408185b90782))) (q (q (w 0xc3c0f2844d0792 0x6b42dc41f38b7e 0x7cc2c486d30452 0x7ce2df810303ca) (w 0x15a0fac1f900ad 0xbf404a41f990b2 0x7fe106842e812b 0x1464106806d0509)) (q (w 0x42c2ea4201841a 0x804085c5bf001e 0x8161eb80568403 0x1742100c2010ba1) (w 0x7b43a3410b8216 0x42e4d5810a8413 0xf4206bc6e101ad 0x15a047c08f0ac2))))) (q (q (q (q (w 0x3f405e417382e6 0x10e0218056817b 0x15a10dc73b00ad 0x7dc02b41f183e2) (w 0x80e101805683ef 0x15a0abc15700ad 0x14402b422187ba 0x63e0c7805680a3)) (q (w 0x15a0bac17500ad 0xf5402b404f809e 0x5de0bb80568467 0x15a0bfc17f00ad) (w 0x1d7c02b42358ec2 0x9663c88056848f 0x15a131c7fb00ad 0xf8402b426d8ff2))) (q (q (w 0x9ee22e805684e7 0x15a142c51b00ad 0x244c02b4187830e 0xac63bd80568557) (w 0x15a15dc78f00ad 0x62c02b40498092 0xaf640080568317 0x15a163c4db00ad)) (q (w 0x117c02b405b80b6 0xade15b805685c7 0x15a173c88300ad 0x15dc02b42f59476) (w 0x76e0ed805685f3 0x15a17ec9e900ad 0x2c02b4117822e 0x17e02f80568017)))) (q (q (q (w 0x15a13ac27500ad 0xba402b42c5858a 0x7e00f805685d3 0x15a0bdc17b00ad) (w 0x5e402b40218042 0x60e0c1805682f3 0x15a184c4b500ad 0x6bc02b431f87ee)) (q (w 0x34e0698056835f 0x1e5202bc13300ad 0x28aa099c7a5114a 0x7c40e74205840a) (w 0x174c0f985b6839f 0xcae239821a83e3 0xcb632284810cf1 0x23820bbc177077d))) (q (q (w 0x20c169432f8942 0xcd60b7803a85a7 0x31a19dc2630519 0x34c32b43438a96) (w 0xd3604b877281a7 0x2ca069c0d30be5 0xba409340b3828a 0x49c139434f84e6)) (q (w 0xd461ce85fc824f 0x32c17d80f10455 0x210c01542fb84c2 0xd0a1a9c5d70be2) (w 0x13dc01a83438d92 0x4240d6821109b2 0x2a1abc145073e 0x2e01d835308e6))))))) (q (q (q (q (q (q (w 0xec0ef832b1085 0x6b447b85e08657 0x17c21adc5d70212 0xd6c0d58473014e) (w 0x84427b86c90dc2 0x42400585eb0656 0x6b401d85df0b36 0x2e2db85dd0bae)) (q (w 0x29e14188330abd 0x9ac14880130489 0x1374364851511f6 0x1fc29b41ab89ae) (w 0x141c0d588c1099e 0x29c08280f50096 0x12e0d6801d006a 0x502053c14f0009))) (q (q (w 0x3ca07aca1105aa 0x177400785f30016 0x5064c38260820b 0xbea082c1050195) (w 0xac40a081051422 0xaba082c1bf036a 0x52a0a0c105063a 0x5060a081ab84aa)) (q (w 0x504077847b0295 0x17cc0df800a8283 0x17cc07f85dd001e 0x5060a085dd001e) (w 0x6fe0a08987085d 0x24c414180a9007d 0x1b4c268853b12c2 0x74298852d0a4e)))) (q (q (q (w 0x2a400e82e48153 0x177442185e71092 0xae416181bf08f6 0x166c22d820f0bc2) (w 0x5042eb8105087e 0x83c16d80c08153 0x17cc0a0800f0bba 0x2282054c1050152)) (q (w 0x2a42f584d302a2 0x9ba082c5f3086a 0x95404585e1006a 0xe7c269859b00ea) (w 0x77c082843f06a6 0x175c05485eb0056 0x10fc1a9834f0b6e 0x4aa03ac0a90bd6))) (q (q (w 0x1dc41af85490db6 0x41623d839f003a 0x41423681ed1119 0x17ac1a9807508f6) (w 0xcd421f85d70152 0x17cc00785dc80eb 0x9840da80f48153 0x120423980a881eb)) (q (w 0x2a054c0750be2 0x1d42f8842d0412 0x5bc05486df0296 0x17740d380568017) (w 0x17c400585f3001e 0x2862005c0a900ea 0xd42ee88fb035a 0x261c2db85e701de))))) (q (q (q (q (w 0x175c00583990586 0x15e03a85f11186 0x230c02b82ef0bc1 0x2a40a580750be2) (w 0x3c4d585dc80af 0x1d42f880570be6 0x3bc15180ea81df 0x15c2f9800f0bba)) (q (w 0xaba03ac0750be2 0x15c03a800b0756 0x179a054c0a9085a 0x1d405485eb12e6) (w 0x17bc00580570be6 0x15e18480048017 0x2a03ac2b102f5 0x1b9419040a9824a))) (q (q (w 0x78403387ab018e 0x10fc2da81af0306 0x5bc3208145073e 0x60c19087aa818f) (w 0x31c36584f9035e 0x1ad421f816f0c82 0x26d402640c78d7e 0x1e9433d40ef88aa)) (q (w 0x40c181804d06ea 0x190419084fd0a86 0x20543d581f902de 0x1afc21f80c701de) (w 0x79c36480d6809b 0x1afc11280f4818f 0x13436081e7026a 0x1902026c16f0c82)))) (q (q (q (w 0x195a06bc16f0056 0xe22077c04d014a 0x19ec0b6841304ce 0xf8c107819704c2) (w 0x1bf406e85d5007e 0x15a423088d10452 0x31c27b855709ae 0x16d40778219035a)) (q (w 0x5bc320801d0cd2 0x1340ef80d70d6a 0x7f421840d78d7e 0x16d406384f70642) (w 0xe3c0b786410cd2 0x35c07783a30cf6 0x93c33d40d78d7e 0x1904041879b01bb))) (q (q (w 0x4c0cc40ef82de 0xb0c3b58269076e 0x1a8c46d8257025a 0x1754130820f0cf6) (w 0x12fc288851301de 0x13dc27c84fb0d92 0x7fc190830d060e 0xd9c0d6816f0c82)) (q (w 0x4e35f804d03be 0x19040098115019d 0x4e18186bf02de 0x1eac190834309ed) (w 0x17541f1842f00ce 0x19e1cf814511da 0x77c2da80130d6a 0x190410c86c1009a)))))) (q (q (q (q (q (w 0x4e35f81ad02de 0x190410c85b500cd 0xde2033c1ad02de 0x83c3d5867b0206) (w 0x1ad400981ad085e 0x1afc02681df00ce 0x7fc09980dc819f 0x33c2ea808301f6)) (q (w 0x4c0b786410d82 0x1340ef80670d6a 0xde433d40678d7e 0x175407d822303d6) (w 0x6b4009806707c6 0x77c35f816f0432 0x35c3608015009a 0x560698013809a))) (q (q (w 0x1041a080730079 0xbb416e801904fe 0xb8c056401985d6 0x190400a8219007b) (w 0x106009800b02de 0x1f52026c2ab0015 0x8640b7864100d6 0x22400c80b480cf)) (q (w 0xc6c04f82ab023e 0x5bc1f1842f0016 0x1ad417186bf0432 0x54009800b0082) (w 0x19ec3ae86be8033 0x7bc17681470466 0x6a020c0670606 0x1b840a1890f049a)))) (q (q (q (w 0x6b44a484f70d92 0xac4010818a8037 0xb7400280ed057a 0xd3435f822304ca) (w 0x1b0400d80410432 0x5bc320806700d6 0x2c0fb85b50cd2 0x6c01e86b48037)) (q (w 0x5bc32082190016 0x4c00a80190baa 0x56176800a8027 0x8a009c0130c1d) (w 0x80c0054019809e 0x86046800a8037 0xf621f834f0635 0x9ca020c27b1349))) (q (q (w 0x1b7a033c00b023a 0x1ae143803d807a 0x57c13a817d02ed 0x3c194800505f2) (w 0x29c48c40738026 0x1cc044c2750612 0x1ce009800f04c2 0x852053c00f0bf1)) (q (w 0x13bc3f189d501c2 0x124c18183390602 0x1f404082dd0366 0x724325823f0482) (w 0x22c210823d0c8a 0x1dc427189eb027e 0x15340538145073e 0x16242c1870509da))))) (q (q (q (q (w 0x193c1e480470afa 0x10fc005884300e6 0x742d18643086a 0x4c00782270c56) (w 0x29c1cf894e80e7 0xf2402385830a9a 0x2b600782270c56 0x5dc11581a102f9)) (q (w 0x3b400282750562 0x8f405681890652 0x23408f829305ba 0x89c315807305da) (w 0x4c007803d00d6 0x54a01ec2f3087e 0x3c051803b03d2 0x1ce14281d480d7))) (q (q (w 0x7e00f81f50309 0xf400e82e90caa 0xcb2046c013001e 0x234179842f0116) (w 0x23601e8013001e 0x3ac00e800f003d 0x49a00fc2f30026 0x195406086a11346)) (q (w 0x4c007803d003e 0x7e009806b011a 0x64201ec02b0bf1 0x342035c1230592) (w 0x574224408d8142 0x8cc18440a18dc2 0x2d61d18644815b 0x1742060c2b10425)))) (q (q (q (w 0x36400540cf824e 0x96012816a81a3 0x85a04ac3470129 0x11343a48587043e) (w 0x35e06384f681a7 0xae400940d98642 0x11b4086898e81bb 0x3ae236801281c3)) (q (w 0x232077c1f70015 0x72c4db8005009e 0x5e2046c1e10016 0x91c03240f582ae) (w 0x234136817081f7 0x2360f181e103be 0x2a082c1df04d9 0x8a086c1e104c6))) (q (q (w 0x21b414f80490542 0x8d416381d50072 0x72c16f8005009e 0x23408680238016) (w 0x45c0f081e303be 0x2c13181e10016 0xa04009403983c2 0x236191831e8093)) (q (w 0x234086c26d0519 0x91c089411583ea 0x7dc0e58005058a 0x23ea089c00b05da) (w 0xd40aa82110f4e 0x19e412f82230586 0x1a840d684e505ba 0x1e8c15e89de822f)))))))) (q (q (q (q (q (q (q (w 0x4760078013000e 0x1eac10382570095 0xe41d1811d0212 0xd9c0078013000e) (w 0x12c05c86788097 0x1a8433385b305ae 0x1c35e811700fa 0x1f601c800f0026)) (q (w 0x28c00b81670181 0x12c35040178d7a 0x88c176800b0106 0xc0c00b8679028e) (w 0x4c003803900fa 0x1af433385b3001e 0x8441618580802f 0x52a025c0350746))) (q (q (w 0x19e4025807d8f56 0xe400b823d0492 0x1af40078013000e 0x1acc1ab807c802f) (w 0xe435e85b3002e 0x5e0078013000e 0x12e00580970555 0x1f64a484f705a6)) (q (w 0x6b401c842f01e6 0x2e60078013000e 0xe405c807d0445 0x3c0098007035a) (w 0x1c06b808680fb 0xbf2043c00f0026 0x16c4043800b0146 0x1f603e80878cca)))) (q (q (q (w 0x6205cc0ff0025 0x72c05780050052 0x4ec16984bf0016 0x8443a584f709f2) (w 0x1c03e8039035a 0x66084800f0026 0x64014c0b9010d 0x20c0894019801e)) (q (w 0xa9c19d40878032 0x2e40c381d48173 0x394097806f00ee 0x864002804f058a) (w 0x2c0fb81cb0146 0x64043807d0106 0x1bc192833a80df 0x6600c80830016))) (q (q (w 0xa600b800f0051 0x72c19d82510009 0x84200cc0170032 0x6400582d309ee) (w 0x1c01c80170052 0x1e08a800f0026 0x4c23986df0216 0x1200bc0070202)) (q (w 0x7c40e5821d01ea 0x5c2e9821903e6 0x3cc0654017800e 0x4c07980e08033) (w 0x5c00c80070202 0x5e00381010026 0x6600b82f30089 0xc02e816503f5))))) (q (q (q (q (w 0x77439784708007 0x96c032819d0342 0x1e02001c003013e 0x4c00180050272) (w 0x6400b80070202 0x5e175815a8007 0xa2a00cc92f003d 0x4f400f4029834e)) (q (w 0x7e15c801e808b 0xaa02ec00703a5 0x3401b406f8072 0xde0a782f4801b) (w 0x74203bc1e50379 0x11ec009407d8846 0x27e2398012810f 0x4a051c4770025))) (q (q (w 0x32400540138496 0x2ee05d800a8173 0x2a060c3250015 0xc9c005405180a2) (w 0x35e08d800a8193 0x2a070c1210015 0x13c0054097812e 0x396088800a809f)) (q (w 0x2a079c10f0015 0x2fc18c400b81aa 0x35615a864a817f 0x1e5a07ac3e901d5) (w 0x1d0438082dd062e 0x3fe1d5824905de 0xbbc07f816704e1 0x25c207fc3ab0492)))) (q (q (q (w 0x3aa080c557003a 0x4041f483ef102a 0x122c14484588203 0x4406141098192) (w 0x6ec0ed83fd016e 0x257c07e81c70266 0xc0c02285bf0106 0x8340468459107e)) (q (w 0x7140fa83c10796 0x1b242a584e306de 0x168c08481010992 0x460a2835f0722) (w 0x205422a820508a5 0x4600885f8811b 0xab2061c81510e5 0x77c24580bd0512))) (q (q (w 0x20543278145011a 0x191402285bf0bf2 0xcbc245408d8186 0xb0c47d85170436) (w 0x9e411180cb0c96 0xd440a862b011a 0x1142df80c30c8a 0x4ca046c16f0bf2)) (q (w 0xc0c064805d01fa 0x16fc0b7862b056e 0x6c432285f9008a 0x11410682ac808b) (w 0x276447a40458512 0xc342a5853f0786 0x1e8409984bd097e 0xe7c04180fd11c2)))))) (q (q (q (q (q (w 0x2202ec035028a 0x260b7862b008a 0x4613c80110c9d 0x5bc31580090446) (w 0x5bc008862a808b 0xbbc04d40118012 0x23400480450022 0x14342ba85f88013)) (q (w 0x88c17985bf139e 0x192c177864504ae 0xbbc05a85f88023 0x94c0ab8330808b) (w 0x440b0408d8022 0x4404680048023 0x168c0a2826e8023 0x4432780450446))) (q (q (w 0x191401a80090caa 0x4617985bf05de 0x44022c16f00f1 0x77c01540118bf2) (w 0x5bc31585f9044a 0x2ba046c0090caa 0x23ea006c1c1001a 0x22416e409b806a)) (q (w 0x234327801100ea 0x1c5a044c23d00eb 0x1c04046864f04ea 0xfa41f780ea815f) (w 0x2432a83cd113a 0x227205ac41f057e 0xf3405a867f07de 0x107c15f80090caa)))) (q (q (q (w 0x160c28880d4816b 0x195420f80b500e2 0x17e41cc80890012 0x23432783ab0c8a) (w 0xb0407f864480e3 0x2d6046864f057e 0xc4416e82530099 0x23432780110606)) (q (w 0x13605780090caa 0x13414e85850899 0x2240048655079a 0x161c226404d816a) (w 0xa6c0048655079a 0x26c32540c3809a 0x17e405a801f0b7e 0x23432780ff0c8a))) (q (q (w 0x191204dc0c30a2a 0x193c09d805901aa 0x10c202cc089011a 0x16400881c300e2) (w 0x160c288858909da 0xa6c0b7862b089a 0x2432a83cd009a 0x2b41ac404d8136)) (q (w 0x1340ef883f00b3 0x136046864f051e 0x20fc07680c105b9 0x234327801100b2) (w 0x5bc315896703be 0x244b3804b0012 0x12025c16f0c56 0x1b640c64059812e))))) (q (q (q (q (w 0x95c29480530a0e 0x83c322864b0586 0x190c2fc8399003e 0x19540b7862b003a) (w 0x134046864f0012 0x6e2038c3b50096 0xa5404a80b1005a 0x31c17081310142)) (q (w 0x149c36d84ed0942 0x143428b850f000a 0x7411e8253138e 0x95c01a8399076a) (w 0x1d412486450c96 0x168c03885bf0bf2 0x18ac00486550c86 0x134046864f02de))) (q (q (w 0x3b4327402d8096 0xaec02b404b811a 0x12c16e883f054a 0x2bc046864f0022) (w 0x12e045802d805a 0x18ac004802b0ca9 0x193c08285f902de 0x15e01682d0809b)) (q (w 0x20fa026c04d04a6 0x136026805704a2 0x15e16e80c100e5 0x18ac008800900c1) (w 0x4402b406182de 0xc4a02bc0ef009a 0x1c632781b501e2 0xd2c0a283c310f9)))) (q (q (q (w 0x150c2fc81950552 0x16142c3854d0a26 0xf241ce844d0b06 0xa3c15283130c9e) (w 0x190c2d180bf0586 0x2432a816f0c56 0x1840258645005a 0x4432582dd0606)) (q (w 0xf43154073809a 0x2432a806102de 0x1cc17b883f00e2 0x97c16e802d00ae) (w 0x46025804d0022 0x1c04198803d0c9d 0xb402680610022 0x2432a816f0c56))) (q (q (w 0xb61dc80ea8023 0x1201ec0110ca5 0x1fc4074404b809e 0x2c0bf81d8809b) (w 0x274004400b8176 0x1b2c2a6880a8013 0x324245805e80af 0xa4027835880bf)) (q (w 0x12e02580d08053 0xa32027c093039d 0xb0c0b1402d805a 0x39413d822e80c3) (w 0x26f40e640718462 0x30402880d080e7 0x1ce173807280a3 0x1d61bd84810d61))))))) (q (q (q (q (q (q (w 0x18e4003801f0b99 0x27c36f408980e6 0x18e400385cd0d62 0x1d4327800f00e6) (w 0x12e077804a80eb 0x12a005c00b04f5 0x2a400d815900b2 0x23604382308097)) (q (w 0x234072819b045d 0x236043801b01d6 0x24e07080e501f5 0x6c04ac0510219) (w 0x6c0ac80590c9e 0x193c00d80930c9e 0x1c600d8070812f 0x173401080ef0129))) (q (q (w 0x1cc31c8097000e 0x1940778246812b 0x25404dc0d701e6 0x18e404b80070b9a) (w 0x224358409580e6 0x29408c40898c9e 0x22604480138026 0x3c32781ab0d61)) (q (w 0x16b406c40898112 0x25404486070c9e 0x1cc31c80750d66 0x21c02140978cc2) (w 0x20c099409d812e 0x19cc04e85cd01fa 0x22418780730c72 0x181c03a86b3012a)))) (q (q (q (w 0x1ac404b808710e6 0x25e00c8096813b 0x25c2e681810d35 0x18e4044809d03ce) (w 0x25403a86b300e6 0x27b41a840738d62 0xe7c039407580e6 0x1be03780788113)) (q (w 0x1c03c409582de 0x27610085d2812f 0x25601e809500e5 0x15c2b580f50821) (w 0x1af402482ad0782 0x6b40a2803901ba 0xb613b802c8073 0xe7c04a803900f1))) (q (q (w 0x5a01cc03d00e6 0x12416682ad005a 0x25401c801f0d7a 0x1bc04b809c802f) (w 0x5c01e807302de 0x1c00f85b8802f 0x5c2fc816f0076 0x4e00980170c16)) (q (w 0x1cc1af82b306d9 0x9b402889ca802f 0x7e01080ef0136 0x8e077826d0045) (w 0x8c0d68a350595 0x1cc009863f0ba6 0x8e04a803d02de 0x9b404d805110a5))))) (q (q (q (q (w 0x8c2dc80ef0042 0x102c4b882ce8043 0xfc07180d30586 0x7403b87e90352) (w 0x1624369857d0db6 0x144c1c7876f0b3a 0x1c6c187844d0b0a 0x183436b85f70a6a)) (q (w 0x182c01080730026 0x5bc011803d0b72 0xf400380448043 0x19da010c1150042) (w 0xbbc0db40238f4a 0x182a016c42d085e 0x28c35e4039810e 0x84038803f810e))) (q (q (w 0x1260338020808b 0x15e01080a306f5 0xd405e86870f41 0x20c01682970cf2) (w 0x18340a2804501fa 0xfc35e80190ba6 0x15c31f80210026 0x10a016c16f00e6)) (q (w 0xd62dc80210072 0x15343b881270041 0xc3c0f3844d0b06 0x1cc01683c90026) (w 0x174201cc0790092 0x1342e1403f811a 0xf0c4f5813f05de 0x2042a6842f0b92)))) (q (q (q (w 0x39c29185430b06 0xc3c0f38129089a 0x21c1cf83c9007e 0x51401c85990ba2) (w 0x840098079003a 0xd601a8073005a 0xe6370854b02d1 0x18a01fc0b903b1)) (q (w 0x10e01a80210036 0x31405b80a503ad 0xf242268589099a 0x20c0f380fd061e) (w 0xb400980730042 0x5bc03c80350086 0x41c2c6833e8027 0x70441340218062))) (q (q (w 0xf24207889d0ad2 0xc60d5860a805b 0xf201ac0510519 0x54025400f801e) (w 0x4c01880a6802b 0x6ac06686bc8063 0x1cc018802b0087 0x90c03c804303ce)) (q (w 0x56009800f002a 0x63a018c06d0519 0x6c005403f807e 0x15340cf81c68017) (w 0x11142c4858309da 0x4c21a80730792 0xbe01780548087 0x1162e980190d79)))))) (q (q (q (q (q (w 0x12607280e104f9 0x6c13680930069 0xfa01ac067043a 0x38413d806502e6) (w 0x63a01fc01b01ca 0x344005805902ea 0x2e00d8029007e 0x4a014c08b00e9)) (q (w 0xec00e801511ce 0x15ca01fc60b02de 0x1360ca804b8eee 0x13404c80210cdd) (w 0xcdc1a2834704ba 0xa404580130666 0x14c284860b002a 0x3e410585fc8043))) (q (q (w 0x275410c821501ee 0x7421a80210fc6 0x5bc03983c90076 0x13c4305808b0026) (w 0x54185830500f6 0xfc4c9836c8043 0x1fc04281490366 0xf240b7803b0042)) (q (w 0x14c305802900e6 0x8600a83050616 0x842ca8523007d 0x12a010c0350b3a) (w 0xd141a3840f005a 0x1cc1e4803b086a 0x4c00a816f0c16 0xfe16185fc805b)))) (q (q (q (w 0xd841f6802d114e 0xd404580290042 0xec00e8013086a 0x182c1e4801502de) (w 0x34023402180e6 0x152c370836d06d6 0xb241a482c30942 0x212c45385970b1e)) (q (w 0xec00e8435005a 0x54185816f0792 0xfbc039839106be 0xd401080130c16) (w 0x64401385a4801b 0xd540ca8415020e 0xa418a803f002a 0x1c1401a82190116))) (q (q (w 0x144c2c185110afa 0x11142c385430b0a 0xf2400a8013086a 0xc54035402180e6) (w 0x20743ad8a470822 0x841af839107de 0x1b6c38285130a86 0x11142be85850b0e)) (q (w 0xec00e83c9001a 0x1cc10c860b02de 0x3600a8013086a 0x15b448e40218112) (w 0x68c024822c804f 0x6c1a28027005b 0x1cc00683c90042 0x1240204027802a))))) (q (q (q (q (w 0x1f8c4ea821501b6 0x86403d84f1004e 0x741858305086a 0x3400a80130056) (w 0x9e039824300f2 0x26642a683450349 0x4c01383ed0786 0x51400e8021002a)) (q (w 0xf24006824300f2 0x94059402780e6 0x165c2c784ed09be 0x90c03c8145004e) (w 0xc2c006803500e6 0xba010c021002a 0x4fc1f98001062a 0x163c2a680250922))) (q (q (w 0x2142c184d70ad2 0x111401c854300fe 0xf241cf81290086 0x90c03c801d028a) (w 0x10d403980350432 0x8400680150026 0x400d82248003 0x3601680608003)) (q (w 0x15342b5807d0eb5 0xbfa00bc0170a92 0xf0400d800b04da 0x19e4006800b8002) (w 0xe7c00a801b0116 0xec01a860d028a 0x1cc00082430d7a 0x340058016801b)))) (q (q (q (w 0xec306839f028a 0x42d986bd0486 0x600a801300e6 0x32410c80090065) (w 0x32404840018002 0xd7432c40098036 0x8e400a80290116 0x2e039823b046e)) (q (w 0xe443db86dd1409 0x2433383c90016 0x1cc00082390cca 0x6009800f0026) (w 0x3c055832304b1 0x79c0c940098026 0x2e000801500e6 0x1204004806d10a5))) (q (q (w 0x16e42fe800b0c1a 0x6412180790116 0x2e009800f0c16 0x2624080090061) (w 0x532006c013001e 0x2c006860d03ce 0x1e400080730c16 0x2e009800f0486)) (q (w 0x69c15b826d0679 0x1af44a38013001e 0x514000801500d2 0x3c12180790016) (w 0x3c06780730026 0x17433c400d8026 0x400a80690b66 0x90c03c800b028a))))))))) (q (q (q (q (w 0x5e0398013001e 0xe429e88030b91 0x170c02283c9061e 0x5140008015002e) (w 0x1cc12180790016 0x34014808b0032 0x340048013001e 0x4a006c013001e)) (q (w 0x514000801500d2 0xba4006400180e6 0x2a006c013001e 0x5bc01d86670002) (w 0x3c33280190b82 0x1994004800d0026 0x6009800f001a 0x924000400986ce))) (q (q (w 0x361be80008017 0x2007c2210001 0x16c00040138466 0x5e1948000802b) (w 0x200cc4e10001 0x53c000401b82f6 0x8601b8000803b 0x2004c009011d)) (q (w 0x37c00040258612 0xa61588000804f 0x194a000c0030001 0xea001c5d1000e) (w 0x1e00880018002 0xa32008c02505a1 0x3e008800f0026 0x3616c80290019)))) (q (q (q (w 0x12008c2e9001d 0x2c4a38025002a 0x4e008803c8017 0x4c000800300f1) (w 0x7c000c16f0022 0x1a2c00e801a8007 0x182c06c80028027 0x19942d8865300f2)) (q (w 0xe000804f0022 0x44000804f000d 0x41788018800f 0x66003860a802b) (w 0xfac14c83070011 0x150c3ba876b0046 0x6b427d84fd0a26 0x19dc1cb80190642))) (q (q (w 0x1e402f800b0206 0xc35e86650ca6 0x13c008800f000e 0x8400240038002) (w 0x1c00a8017026e 0x4007800305d6 0x4c0038027001a 0x2)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h106 h107 h123 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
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
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have good : Claims4 f s2472376 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1539,(R Z2855 u120 120),(R Z3989 u84 84)⟩,⟨Z446,(R u37 Z1882 37),Z3303,Z4118⟩,⟨Z773,(R Z2299 u41 41),Z3620,Z773⟩,⟨Z1107,Z2594,Z3875,Z1107⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1628 u28 28) u64 64),(R u57 Z2927 57),(R Z4011 u22 22)⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u101 Z1936 101),Z3339,(R Z4145 u107 107)⟩,⟨Z798,Z2371,Z3670,Z798⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2663,Z3903,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1728,Z3166,Z4033⟩,⟨Z673,(R u56 Z2025 56),Z3436,Z4167⟩,⟨Z873,(R (R Z2434 u107 107) u109 109),Z3761,Z873⟩,⟨Z1305,Z2753,Z3946,Z1305⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1817 u67 67) u97 97) u107 107),Z3231,Z4091⟩,⟨(R u7 Z719 7),(R (R Z2191 u41 41) u44 44),Z3524,(R u7 Z719 7)⟩,⟨(R u91 (R u83 Z958 83) 91),(R u57 Z2493 57),Z3810,(R u91 (R u83 Z958 83) 91)⟩,⟨Z1512,(R Z2800 u120 120),Z3968,Z1512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1543,(R u56 Z2863 56),(R Z3994 u84 84)⟩,⟨Z477,(R u101 Z1892 101),(R Z3315 u120 120),Z4122⟩,⟨Z777,Z2339,Z3645,Z777⟩,⟨Z1120,(R Z2619 u19 19),Z3879,Z1120⟩⟩,⟨⟨Z141,(R (R Z1632 u28 28) u64 64),Z3095,(R Z4016 u22 22)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1958,Z3375,(R Z4150 u60 60)⟩,⟨Z802,Z2375,Z3718,Z802⟩,⟨(R u56 Z1191 56),Z2681,(R Z3923 u107 107),(R u56 Z1191 56)⟩⟩,⟨⟨Z285,(R u106 Z1752 106),(R (R Z3181 u58 58) u64 64),Z4069⟩,⟨Z680,(R u56 Z2031 56),Z3452,Z680⟩,⟨Z884,Z2450,Z3775,Z884⟩,⟨(R Z1313 u58 58),(R u56 Z2764 56),(R Z3952 u107 107),(R Z1313 u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1839 u44 44),(R Z3235 u64 64),Z4101⟩,⟨(R u71 Z740 71),(R u106 Z2260 106),Z3568,(R u71 Z740 71)⟩,⟨(R (R Z992 u19 19) u28 28),Z2560,Z3827,(R (R Z992 u19 19) u28 28)⟩,⟨(R u93 Z1527 93),Z2806,Z3973,(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1562,(R (R u56 Z2881 56) u64 64),(R Z3999 u22 22)⟩,⟨(R u106 Z481 106),(R u37 Z1906 37),Z3319,Z4128⟩,⟨Z787,Z2349,Z3654,Z787⟩,⟨Z1127,(R u56 Z2648 56),Z3883,Z1127⟩⟩,⟨⟨Z159,(R (R Z1655 u92 92) u95 95),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4023⟩,⟨(R u75 Z576 75),(R u37 (R u7 Z1974 7) 37),Z3385,(R Z4155 u60 60)⟩,⟨Z811,Z2385,Z3724,Z811⟩,⟨(R u56 Z1202 56),(R (R Z2698 u84 84) u120 120),(R Z3933 u60 60),(R u56 Z1202 56)⟩⟩,⟨⟨Z293,(R u106 Z1756 106),(R (R Z3205 u122 122) u125 125),Z4074⟩,⟨Z700,(R Z2061 u120 120),Z3479,Z700⟩,⟨Z899,(R Z2459 u64 64),Z3782,Z899⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2778 u22 22),(R Z3957 u60 60),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z1865,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4107⟩,⟨Z758,(R u106 Z2264 106),Z3610,Z758⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2567 u58 58),Z3831,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩,⟨(R u93 Z1531 93),(R u56 Z2813 56),Z3978,(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1606,(R u57 Z2920 57),(R Z4006 u22 22)⟩,⟨(R u106 Z485 106),(R u37 Z1913 37),Z3328,(R Z4140 u107 107)⟩,⟨Z794,(R u106 Z2367 106),Z3661,Z794⟩,⟨(R u83 (R u71 Z1161 71) 83),(R u56 Z2654 56),Z3895,(R u83 (R u71 Z1161 71) 83)⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1672 1) 37),(R u57 Z3111 57),Z4028⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 (R u71 Z2000 71) 101),Z3395,Z4160⟩,⟨(R u83 (R u65 Z849 65) 83),Z2394,Z3756,(R u83 (R u65 Z849 65) 83)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u101 Z2729 101),(R Z3940 u84 84),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1787,(R (R Z3209 u122 122) u125 125),Z4079⟩,⟨Z704,(R u106 (R u105 Z2148 105) 106),Z3510,Z704⟩,⟨Z910,Z2481,Z3787,Z910⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),Z2796,(R Z3961 u22 22),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩,⟨⟨Z386,Z1870,Z3296,Z4112⟩,⟨Z768,Z2269,Z3616,Z768⟩,⟨(R u93 Z1058 93),(R (R Z2589 u113 113) u122 122),Z3866,(R u93 Z1058 93)⟩,⟨(R u93 Z1535 93),Z2832,(R Z3984 u84 84),(R u93 Z1535 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1540,(R Z2856 u120 120),(R (R Z3991 u84 84) u107 107)⟩,⟨Z452,(R u37 Z1885 37),Z3306,Z4119⟩,⟨Z774,Z2329,Z3632,Z774⟩,⟨Z1108,Z2615,Z3876,Z1108⟩⟩,⟨⟨Z87,(R (R Z1629 u28 28) u64 64),(R u57 Z3010 57),(R Z4012 u22 22)⟩,⟨Z546,(R u101 Z1937 101),Z3341,(R Z4146 u107 107)⟩,⟨Z799,(R u106 Z2372 106),Z3675,Z799⟩,⟨Z1182,(R u56 Z2666 56),Z3909,Z1182⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R Z1734 u42 42),Z3178,Z4065⟩,⟨Z674,(R u56 Z2028 56),Z3437,Z674⟩,⟨Z878,Z2435,Z3762,Z878⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 Z2754 56),Z3948,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z1818,(R Z3232 u64 64),Z4093⟩,⟨(R u7 Z725 7),(R (R (R Z2193 u11 11) u41 41) u44 44),Z3545,(R u7 Z725 7)⟩,⟨(R u91 (R u83 Z961 83) 91),(R u57 Z2497 57),Z3820,(R u91 (R u83 Z961 83) 91)⟩,⟨Z1513,(R Z2801 u120 120),Z3969,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1544,(R u56 Z2869 56),(R (R Z3996 u60 60) u84 84)⟩,⟨Z478,(R u101 Z1896 101),(R Z3316 u120 120),Z4123⟩,⟨Z778,Z2343,Z3651,Z778⟩,⟨Z1124,(R u83 Z2627 83),Z3880,Z1124⟩⟩,⟨⟨Z155,Z1652,(R (R Z3099 u122 122) u123 123),Z4019⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),Z3380,Z4151⟩,⟨Z804,(R Z2379 u109 109),Z3719,Z804⟩,⟨Z1199,Z2687,Z3925,Z1199⟩⟩,⟨⟨Z287,(R u106 Z1753 106),(R Z3183 u58 58),(R Z4071 u107 107)⟩,⟨Z682,Z2033,Z3456,Z682⟩,⟨(R Z887 u22 22),(R (R Z2456 u44 44) u64 64),Z3776,(R Z887 u22 22)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u56 Z2765 56),Z3953,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z360,(R Z1842 u44 44),(R Z3236 u64 64),Z4103⟩,⟨(R u75 (R u71 Z742 71) 75),(R u106 Z2261 106),Z3569,(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z994 u19 19) u28 28),(R Z2562 u58 58),Z3828,(R (R Z994 u19 19) u28 28)⟩,⟨(R u93 Z1528 93),(R u56 Z2807 56),Z3974,(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1563,(R (R u56 Z2884 56) u64 64),(R Z4002 u22 22)⟩,⟨(R u106 Z482 106),(R u37 Z1907 37),Z3321,Z4129⟩,⟨Z788,(R Z2351 u42 42),Z3656,Z788⟩,⟨Z1128,Z2650,Z3884,Z1128⟩⟩,⟨⟨Z160,(R Z1656 u95 95),(R (R Z3103 u92 92) u123 123),Z4024⟩,⟨(R u75 Z579 75),(R u101 (R u71 Z1988 71) 101),Z3386,Z4156⟩,⟨(R Z833 u19 19),Z2388,Z3733,(R Z833 u19 19)⟩,⟨(R Z1203 u22 22),(R (R Z2699 u84 84) u120 120),Z3935,(R Z1203 u22 22)⟩⟩,⟨⟨(R u7 Z306 7),(R u106 Z1758 106),(R (R Z3206 u122 122) u125 125),(R Z4076 u60 60)⟩,⟨Z701,(R u106 (R u105 Z2144 105) 106),Z3488,Z701⟩,⟨Z907,(R (R Z2460 u44 44) u64 64),Z3783,Z907⟩,⟨(R (R Z1339 u89 89) u122 122),Z2784,Z3958,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z1866,Z3291,Z4108⟩,⟨Z761,(R u106 Z2265 106),Z3613,Z761⟩,⟨(R u93 Z1051 93),Z2579,Z3832,(R u93 Z1051 93)⟩,⟨(R u93 Z1532 93),(R u56 Z2815 56),Z3979,(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1608,(R u57 Z2922 57),(R Z4007 u22 22)⟩,⟨(R u106 Z486 106),(R u37 Z1914 37),Z3333,(R Z4141 u107 107)⟩,⟨Z795,(R u106 Z2368 106),Z3663,Z795⟩,⟨(R u71 Z1165 71),Z2657,Z3897,(R u71 Z1165 71)⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1678 1) 37),(R u57 Z3116 57),Z4029⟩,⟨(R u93 Z628 93),Z2011,Z3432,Z4161⟩,⟨Z864,Z2401,Z3758,Z864⟩,⟨(R u57 Z1244 57),(R u101 Z2736 101),(R Z3941 u22 22),(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1788,Z3211,Z4082⟩,⟨Z705,(R u106 (R u105 Z2152 105) 106),Z3512,Z705⟩,⟨(R Z911 u84 84),Z2483,Z3789,(R Z911 u84 84)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2797,Z3962,(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R u37 Z1873 37),Z3297,Z4113⟩,⟨Z770,(R Z2274 u107 107),Z3617,Z770⟩,⟨(R Z1072 u69 69),(R (R Z2591 u113 113) u122 122),Z3868,(R Z1072 u69 69)⟩,⟨(R u93 Z1536 93),Z2843,(R Z3985 u84 84),(R u93 Z1536 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1541,(R Z2857 u120 120),(R Z3992 u84 84)⟩,⟨Z454,(R u37 (R Z1888 u5 5) 37),Z3309,Z4120⟩,⟨Z775,Z2332,Z3633,Z775⟩,⟨Z1109,(R Z2616 u19 19),Z3877,Z1109⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1630 u64 64),(R u57 Z3011 57),(R (R Z4014 u22 22) u60 60)⟩,⟨(R (R Z567 u11 11) u28 28),(R u101 Z1939 101),Z3352,Z4147⟩,⟨Z800,(R u106 Z2373 106),Z3689,Z800⟩,⟨Z1187,Z2675,Z3915,Z1187⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R Z1737 u42 42),(R (R Z3179 u58 58) u64 64),Z4067⟩,⟨Z675,Z2029,Z3439,Z675⟩,⟨Z879,Z2437,Z3763,Z879⟩,⟨(R (R Z1311 u28 28) u58 58),(R u56 Z2755 56),Z3949,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1819,(R Z3233 u64 64),(R Z4097 u60 60)⟩,⟨(R u71 Z733 71),(R (R (R Z2194 u11 11) u41 41) u44 44),Z3564,(R u71 Z733 71)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u57 Z2499 57),Z3823,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨Z1516,(R Z2802 u120 120),Z3970,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1546,(R u56 Z2875 56),(R Z3997 u84 84)⟩,⟨(R u106 Z479 106),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3317,(R Z4126 u60 60)⟩,⟨Z780,Z2344,Z3652,Z780⟩,⟨Z1125,(R (R Z2641 u113 113) u123 123),Z3881,Z1125⟩⟩,⟨⟨Z156,(R (R Z1653 u92 92) u95 95),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4020⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 (R u7 Z1971 7) 37),Z3382,Z4152⟩,⟨Z808,Z2382,Z3721,Z808⟩,⟨(R u56 Z1200 56),(R (R Z2695 u84 84) u120 120),Z3927,(R u56 Z1200 56)⟩⟩,⟨⟨Z288,Z1754,(R (R Z3184 u58 58) u64 64),Z4072⟩,⟨Z684,Z2048,Z3458,Z684⟩,⟨Z895,(R Z2457 u44 44),Z3778,Z895⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u56 Z2767 56),Z3954,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1843 u44 44),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4104⟩,⟨(R u71 Z746 71),(R u106 Z2262 106),Z3570,(R u71 Z746 71)⟩,⟨(R (R Z995 u19 19) u28 28),(R Z2563 u58 58),Z3829,(R (R Z995 u19 19) u28 28)⟩,⟨(R u93 Z1529 93),(R u56 Z2808 56),Z3975,(R u93 Z1529 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1574 u27 27) u29 29),(R (R u56 Z2885 56) u64 64),(R Z4003 u22 22)⟩,⟨Z483,(R u37 Z1908 37),Z3322,Z4130⟩,⟨Z790,(R Z2354 u42 42),Z3658,Z790⟩,⟨(R u7 Z1139 7),Z2651,Z3885,(R u7 Z1139 7)⟩⟩,⟨⟨Z161,(R (R Z1657 u92 92) u95 95),(R u57 Z3106 57),(R Z4026 u107 107)⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1997 71) 101),Z3388,Z4157⟩,⟨(R u83 (R u65 Z840 65) 83),Z2389,Z3739,(R u83 (R u65 Z840 65) 83)⟩,⟨Z1210,Z2700,Z3937,Z1210⟩⟩,⟨⟨(R u7 Z315 7),Z1765,(R (R Z3207 u122 122) u125 125),Z4077⟩,⟨Z702,(R u106 (R u105 Z2145 105) 106),Z3508,Z702⟩,⟨Z908,(R (R Z2461 u44 44) u64 64),Z3784,Z908⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),Z2786,Z3959,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z1868,Z3293,Z4109⟩,⟨Z764,Z2266,Z3614,Z764⟩,⟨(R u93 Z1054 93),Z2583,Z3854,(R u93 Z1054 93)⟩,⟨(R u93 Z1533 93),Z2817,(R (R Z3980 u22 22) u84 84),(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1609,(R u57 Z2923 57),(R (R Z4009 u22 22) u107 107)⟩,⟨(R Z487 u73 73),Z1931,Z3335,(R Z4142 u107 107)⟩,⟨Z796,Z2369,Z3665,Z796⟩,⟨(R u83 (R u71 Z1167 71) 83),(R u56 Z2659 56),(R Z3899 u84 84),(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨Z185,Z1712,(R u57 Z3117 57),(R Z4031 u60 60)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z2022,Z3433,(R Z4165 u60 60)⟩,⟨Z866,Z2418,Z3759,Z866⟩,⟨(R u57 Z1245 57),(R u101 Z2742 101),Z3942,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1791,Z3228,(R Z4087 u107 107)⟩,⟨(R u7 Z713 7),(R (R u106 Z2169 106) u122 122),Z3514,(R u7 Z713 7)⟩,⟨(R Z913 u84 84),Z2487,Z3791,(R Z913 u84 84)⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2798,Z3965,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨Z440,(R u37 Z1879 37),Z3300,(R Z4116 u107 107)⟩,⟨Z771,(R u37 Z2278 37),Z3618,Z771⟩,⟨Z1103,(R (R Z2592 u113 113) u122 122),Z3873,Z1103⟩,⟨Z1537,Z2850,(R Z3987 u84 84),Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1542,(R u56 Z2862 56),(R Z3993 u84 84)⟩,⟨Z457,(R u101 Z1889 101),(R Z3314 u120 120),Z4121⟩,⟨Z776,Z2333,Z3635,Z776⟩,⟨Z1112,(R Z2618 u19 19),Z3878,Z1112⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1631 u28 28) u64 64),(R u57 Z3013 57),(R Z4015 u22 22)⟩,⟨(R (R Z568 u11 11) u44 44),Z1957,Z3372,Z4148⟩,⟨Z801,(R u106 Z2374 106),Z3716,Z801⟩,⟨(R u56 Z1189 56),Z2676,Z3918,(R u56 Z1189 56)⟩⟩,⟨⟨Z284,Z1750,(R (R Z3180 u58 58) u64 64),Z4068⟩,⟨Z678,(R u56 Z2030 56),Z3443,Z678⟩,⟨Z880,Z2439,Z3764,Z880⟩,⟨(R (R Z1312 u28 28) u58 58),Z2758,Z3950,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z334,Z1825,(R Z3234 u64 64),Z4099⟩,⟨(R u75 (R u71 Z736 71) 75),(R (R Z2195 u11 11) u44 44),Z3566,(R u75 (R u71 Z736 71) 75)⟩,⟨(R (R Z991 u19 19) u28 28),Z2541,Z3826,(R (R Z991 u19 19) u28 28)⟩,⟨Z1519,(R Z2805 u120 120),(R Z3972 u107 107),Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1552,(R (R u56 Z2880 56) u64 64),(R Z3998 u84 84)⟩,⟨Z480,Z1905,Z3318,(R Z4127 u60 60)⟩,⟨Z785,Z2345,Z3653,Z785⟩,⟨Z1126,Z2647,Z3882,Z1126⟩⟩,⟨⟨Z158,(R (R Z1654 u92 92) u95 95),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4022⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1973 7) 37),Z3384,Z4153⟩,⟨Z809,Z2383,Z3722,Z809⟩,⟨(R u56 Z1201 56),(R (R Z2696 u84 84) u120 120),Z3929,(R u56 Z1201 56)⟩⟩,⟨⟨Z290,(R u106 Z1755 106),Z3199,Z4073⟩,⟨Z699,Z2052,Z3469,Z699⟩,⟨Z897,(R (R Z2458 u44 44) u64 64),Z3780,Z897⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2770,Z3955,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1844 u44 44),(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z4106 u107 107)⟩,⟨(R u75 (R u71 Z749 71) 75),(R u106 Z2263 106),Z3609,(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z996 u28 28),(R Z2565 u58 58),Z3830,(R Z996 u28 28)⟩,⟨(R u93 Z1530 93),(R u56 Z2811 56),(R Z3977 u60 60),(R u93 Z1530 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1579 u27 27) u29 29),(R u57 Z2919 57),(R Z4005 u22 22)⟩,⟨(R u106 Z484 106),(R u37 Z1911 37),Z3324,Z4131⟩,⟨Z791,(R u106 Z2366 106),Z3660,Z791⟩,⟨(R u7 Z1149 7),(R u56 Z2653 56),Z3886,(R u7 Z1149 7)⟩⟩,⟨⟨Z164,(R u37 (R u1 Z1666 1) 37),(R u57 Z3110 57),Z4027⟩,⟨Z599,(R u101 (R u71 Z1999 71) 101),Z3390,(R Z4159 u60 60)⟩,⟨(R u65 Z843 65),Z2392,Z3746,(R u65 Z843 65)⟩,⟨Z1222,(R u37 Z2703 37),Z3939,Z1222⟩⟩,⟨⟨(R u7 Z316 7),Z1773,(R Z3208 u125 125),Z4078⟩,⟨Z703,(R u106 (R u105 Z2147 105) 106),Z3509,Z703⟩,⟨Z909,Z2475,Z3786,Z909⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2788,(R Z3960 u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z1869,Z3294,(R Z4111 u60 60)⟩,⟨Z765,Z2268,Z3615,Z765⟩,⟨Z1056,(R (R Z2588 u113 113) u122 122),Z3861,Z1056⟩,⟨(R u93 Z1534 93),Z2821,(R Z3981 u84 84),(R u93 Z1534 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1614,(R u57 Z2925 57),(R Z4010 u22 22)⟩,⟨(R u91 (R u75 Z525 75) 91),(R u101 Z1933 101),Z3337,(R (R Z4144 u60 60) u107 107)⟩,⟨Z797,Z2370,Z3666,Z797⟩,⟨(R u71 Z1171 71),(R u56 Z2660 56),(R Z3901 u22 22),(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1724,Z3158,Z4032⟩,⟨Z652,(R u56 Z2023 56),Z3434,(R Z4166 u60 60)⟩,⟨Z868,(R (R Z2430 u107 107) u109 109),Z3760,Z868⟩,⟨Z1288,(R (R Z2748 u113 113) u125 125),Z3945,Z1288⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1813 u67 67) u97 97) u107 107),Z3230,Z4089⟩,⟨(R u7 Z714 7),Z2187,Z3515,(R u7 Z714 7)⟩,⟨(R u91 (R u83 Z954 83) 91),(R u57 Z2490 57),Z3792,(R u91 (R u83 Z954 83) 91)⟩,⟨Z1500,Z2799,Z3966,Z1500⟩⟩,⟨⟨Z443,(R u37 Z1880 37),Z3302,(R Z4117 u107 107)⟩,⟨Z772,(R u37 Z2285 37),Z3619,Z772⟩,⟨Z1105,(R Z2593 u122 122),Z3874,Z1105⟩,⟨Z1538,(R Z2853 u120 120),(R Z3988 u84 84),Z1538⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
