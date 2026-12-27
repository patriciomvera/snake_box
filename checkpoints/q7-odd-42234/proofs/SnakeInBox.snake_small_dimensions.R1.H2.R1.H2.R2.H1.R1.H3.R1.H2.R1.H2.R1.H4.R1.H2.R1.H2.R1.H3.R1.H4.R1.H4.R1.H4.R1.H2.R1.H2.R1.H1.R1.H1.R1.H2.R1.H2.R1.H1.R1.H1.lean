import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 140754468831420) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 102266795671606) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533920) (lf 69825364418591)) (node (node (lf 46731190509587) (lf 3195157) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 125358956118106) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 1892455)) (node (node (lf 50029725442067) (lf 3195245) (lf 50029725442067) (lf 50029725442067)) (lf 3825655861) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 8265006124671490523280) (lf 14228267092) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187741) (lf 119311441748119) (lf 62129856946257))) (node (node (node (lf 92369178460297) (lf 140204310388927) (lf 92369178460297) (lf 92369178460297)) (node (lf 129205167038635) (lf 117660227125306) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 140202699612367)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 139653278580836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035271) (lf 8781695141208057757862)) (node (node (lf 4093911069) (lf 12080021509) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 10773132750418941878276) (lf 16912621692) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 9298023808194401697948) (lf 48934106505241) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 141304224555201) (lf 1679517) (lf 1679517)) (node (lf 12684992683) (lf 128655746220096) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 1153045214564909264)) (node (node (lf 100066162573463) (lf 3309885) (lf 100066162573463) (lf 100066162573463)) (lf 103915996995733) (lf 8560262142083443769480) (lf 1049465172316979368)) (node (node (lf 6375612447) (lf 10200743943) (lf 6375612447) (lf 6375612447)) (lf 4228341803) (lf 8265082710607389065360) (lf 62129856897071)) (node (node (lf 56628003282983) (lf 131951596797976) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705591) (lf 1008925627905638600) (lf 1859795))) (node (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 15034122324) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 6778552356)) (node (node (lf 119307817394327) (lf 3195211) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091735) (lf 5167996997) (lf 1071985919098699946)) (node (node (lf 1318945) (lf 17046683655) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 119311307530437) (lf 132507192058031)) (node (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 120410617757850) (lf 1040475)))) (node (node (node (node (lf 303109) (lf 8523735135) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 117659958689846) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 123710025195735)) (node (node (lf 46732801155093) (lf 3211543) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 138553095848026) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 60480052314150)) (node (node (lf 10404368998033204142098) (lf 3211631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655849) (lf 7449731143) (lf 139104396091627)) (node (node (lf 1859749) (lf 14630920282) (lf 1859749) (lf 1859749)) (lf 139100906021045) (lf 122609976533143) (lf 62129789829168))) (node (node (node (lf 368657) (lf 1153061708850118846) (lf 368657) (lf 368657)) (node (lf 15772115115) (lf 126456320278586) (lf 15772115115) (lf 15772115115)) (lf 4765294659) (lf 8265145767599913156766)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482931) (lf 139653412798566) (lf 1482931) (lf 1482931)) (lf 119311039013061) (lf 132506789404901)) (node (node (lf 6241624093) (lf 13422362629) (lf 6241624093) (lf 6241624093)) (lf 101717107875993) (lf 12396576851988690042896) (lf 9298240007368016167084)) (node (node (lf 12148088997) (lf 98966247473176) (lf 12148088997) (lf 12148088997)) (lf 1564735) (lf 5973385241) (lf 141303419314385))) (node (node (node (lf 385041) (lf 1157564759124213952) (lf 385041) (lf 385041)) (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 125908377215173) (lf 9445746397715736690848)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 12175256455500821782594) (lf 7449976939)) (node (node (lf 6375858207) (lf 12482723847) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 8855446076609772716176) (lf 61030076833871)) (node (node (lf 10847144907794660253702) (lf 100066832859176) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 106115691405495) (lf 1008925627771322520) (lf 17114783975))) (node (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 128108474425541)) (node (node (lf 119307817394325) (lf 3244369) (lf 119307817394325) (lf 119307817394325)) (lf 105015642742935) (lf 6241755205) (lf 62129722712141)) (node (node (lf 123705863954589) (lf 11275477032) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 118761551708356) (lf 131407411994831)) (node (node (lf 252227970163589156) (lf 105565196386356) (lf 252227970163589156) (lf 252227970163589156)) (lf 7084410014100092207262) (lf 51133398294557) (lf 745531)))) (node (node (node (node (lf 319495) (lf 69826371108926) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 126456051843126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691323553) (lf 123710025162959)) (node (node (lf 99516339658901) (lf 3195163) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 15705309290) (lf 132504104607919) (lf 132504104607919)) (lf 396356904081195016) (lf 131407277777095)) (node (node (lf 120409073885339) (lf 3162491) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 14966989007) (lf 130307900350669)) (node (node (lf 1466539) (lf 15302008932) (lf 1466539) (lf 1466539)) (lf 106115557138589) (lf 9076770979996205891734) (lf 62129655382064))) (node (node (node (lf 368669) (lf 141304359002353) (lf 368669) (lf 368669)) (node (lf 3020251173) (lf 139650460008506) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 141302345490649)) (node (node (lf 47832446984211) (lf 3162411) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (lf 119310502109321) (lf 132506789404841)) (node (node (lf 10805813397) (lf 1835013) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 132505178595533) (lf 9298240007367613317292)) (node (node (lf 15369412773) (lf 109961363914776) (lf 15369412773) (lf 15369412773)) (lf 69823350956091) (lf 119311441764505) (lf 9445818464107210014896))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125358554284229) (lf 1876195)) (node (node (lf 3246879176145877778452) (lf 3293509) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 846777897163456660) (lf 129206509478091) (lf 130307900334283)) (node (node (lf 14966595743) (lf 14362001415) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 119861130461395) (lf 110621361578709332567638062)) (node (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 423388948615217178) (lf 16577781943))) (node (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 15034138710) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 130307766132901)) (node (node (lf 119309428072601) (lf 3244381) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651925142) (lf 14027432139) (lf 59930565189677)) (node (node (lf 106113677893785) (lf 12215001142) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 117112082825364) (lf 140203773452495)) (node (node (lf 252227970163572744) (lf 119858847760436) (lf 252227970163572744) (lf 252227970163572744)) (lf 9371810785588483047582) (lf 12839352759550854397980) (lf 8389500989)))) (node (node (node (node (lf 79790579942186610048679940) (lf 141304358887647) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 140202833862815)) (node (node (lf 98966516727957) (lf 3211553) (lf 98966516727957) (lf 98966516727957)) (node (lf 132504104607913) (lf 126459138850916) (lf 132504104607913) (lf 132504104607913)) (lf 119310502125765) (lf 128108608413863)) (node (node (lf 119859250954395) (lf 3342715) (lf 119859250954395) (lf 119859250954395)) (lf 4362543145) (lf 16040714443) (lf 139104396091621)) (node (node (lf 29140078370853) (lf 15704662122) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 48934106603593) (lf 132507192074449))) (node (node (node (lf 1286289) (lf 141304358904001) (lf 1286289) (lf 1286289)) (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 141302345490593)) (node (node (lf 100615985504407) (lf 3178801) (lf 100615985504407) (lf 100615985504407)) (lf 32989107363860) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 864792845495894168) (lf 123709085556937) (lf 62129856929871)) (node (node (lf 125906229502117) (lf 15033630744) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 123709622493385) (lf 9445818463007429755056))) (node (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 1876069)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (lf 34088619008022) (lf 128656686547147) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 51132995510293) (lf 132507192090831)) (node (node (lf 15503581351) (lf 125355600674856) (lf 15503581351) (lf 15503581351)) (lf 140200686117023) (lf 120410684874907) (lf 1024107))) (node (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (lf 126457663258823) (lf 1062977070778040484)) (node (node (lf 7969822186296669536392) (lf 3211615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 15906513101) (lf 68727060930637)) (node (node (lf 7084274890716363292816) (lf 12886089792) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714830349899919622172) (lf 51682952798278) (lf 8855513644349823500462)) (node (node (lf 101716168335497) (lf 128654940913716) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260897) (lf 52232909938767) (lf 141304224653501))))) (node (node (node (node (node (lf 1161964988953313284) (lf 16980476092) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 128105521225897) (lf 105565330604086) (lf 128105521225897) (lf 128105521225897)) (lf 292768064666468384) (lf 12913148743045081579550)) (node (node (lf 46732801122323) (lf 3227925) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 126458467762266) (lf 62126769446953) (lf 62126769446953)) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 6376005711) (lf 110016824881924623630434348)) (node (node (lf 1368229) (lf 14362001425) (lf 1368229) (lf 1368229)) (lf 139101174472891) (lf 135804653084887) (lf 62129856946225))) (node (node (node (lf 109961364504713) (lf 140204310257855) (lf 109961364504713) (lf 109961364504713)) (node (lf 12550791339) (lf 119859250413626) (lf 12550791339) (lf 12550791339)) (lf 9445602264933595480224) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827363070096) (lf 128658296356966) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906183) (lf 9076843046387410583718)) (node (node (lf 6241394717) (lf 12214255621) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 1712209) (lf 139104127590605)) (node (node (lf 10773348923201055662084) (lf 17046683665) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 9298023808194401632412) (lf 5973401625) (lf 132507057856689))) (node (node (node (lf 1679533) (lf 141303419248833) (lf 1679533) (lf 1679533)) (node (lf 15906218155) (lf 131954281152576) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 1013431976446263456)) (node (node (lf 117658348617879) (lf 3162431) (lf 117658348617879) (lf 117658348617879)) (lf 103916265447589) (lf 8560262142083443753096) (lf 1080992019110232232)) (node (node (lf 6375596059) (lf 11274616839) (lf 6375596059) (lf 6375596059)) (lf 4228341787) (lf 8855378520966094717072) (lf 69826572574799)) (node (node (lf 56628540153895) (lf 138548666662936) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 1008925627905638552) (lf 1859763))) (node (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (lf 47834057990211) (lf 59380406452260)) (node (node (lf 119309428007063) (lf 3244363) (lf 119309428007063) (lf 119309428007063)) (lf 135802505339063) (lf 5436448837) (lf 1941613)) (node (node (lf 35736342749209) (lf 10200743953) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 119311307530389) (lf 140203907735759)) (node (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 999919527894007962) (lf 1040443)))) (node (node (node (node (lf 565253) (lf 8523735103) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 119858981978166) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 123710025195727)) (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 139652607492186) (lf 132503030849709) (lf 132503030849709)) (lf 396360752573235268) (lf 6912786470)) (node (node (lf 10404369013426501156891) (lf 3285391) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825655833) (lf 7449862223) (lf 132507057873101)) (node (node (lf 1400999) (lf 1835025) (lf 1400999) (lf 1400999)) (lf 139100906021037) (lf 9076798002144061571270) (lf 508967238280806448))) (node (node (node (lf 630801) (lf 1153061708849987774) (lf 630801) (lf 630801)) (node (lf 1053944579064430763) (lf 128655343566906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 40686628405315) (lf 9371954918371161129118)) (node (node (lf 47832447000599) (lf 3227943) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 131957099724906) (lf 12550856883) (lf 12550856883)) (lf 128107132035269) (lf 128108608659657)) (node (node (lf 10805813403) (lf 14227767301) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 12396716465226540220432) (lf 8855504637150434525356)) (node (node (lf 15369314469) (lf 100065759117336) (lf 15369314469) (lf 15369314469)) (lf 35738356244535) (lf 5973286937) (lf 141303419314353))) (node (node (node (lf 647185) (lf 1157564758318907584) (lf 647185) (lf 647185)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 1153045214162190496)) (node (node (lf 13745439023113) (lf 3178821) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571348) (lf 12175328519692063703115) (lf 495455339819909162)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 14430150867) (lf 61030076833839)) (node (node (lf 11745435815) (lf 102265856147496) (lf 11745435815) (lf 11745435815)) (lf 106115691405487) (lf 1794139) (lf 17114783959))) (node (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 138552693194836) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 130307497681093)) (node (node (lf 101715094446217) (lf 3260753) (lf 101715094446217) (lf 101715094446217)) (lf 135802505322663) (lf 7315497029) (lf 62129722712109)) (node (node (lf 106113677910169) (lf 12080021521) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 972894631594852500) (lf 131407411994799)) (node (node (lf 216195324652584968) (lf 109963242962996) (lf 216195324652584968) (lf 216195324652584968)) (lf 9371810785588751548590) (lf 68725718605901) (lf 13946306041454304903226)))) (node (node (node (node (lf 581639) (lf 141304358953199) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (lf 141300197744817) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 3244315) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 16107962480) (lf 106114751766697) (lf 106114751766697)) (lf 396360752573235208) (lf 131407277777063)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 16040730831) (lf 130307900350637)) (node (node (lf 1859755) (lf 15435874321) (lf 1859755) (lf 1859755)) (lf 139101174472885) (lf 9076798002144061472918) (lf 132507192107241))) (node (node (node (lf 630813) (lf 141304359002337) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 109964048269376) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 123710025179297)) (node (node (lf 47832447049751) (lf 3244331) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 139654083887216) (lf 31339638464533) (lf 31339638464533)) (lf 128106595131529) (lf 128108608430249)) (node (node (lf 12684894365) (lf 15301640197) (lf 12684894365) (lf 12684894365)) (lf 864792845495992488) (lf 123709085573321) (lf 1957999)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 123709622509769) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 125358554316997) (lf 15772475619)) (node (node (lf 3246879172297385738248) (lf 3342661) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1499191) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 1744981) (lf 110621361574202983892762670)) (node (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 122610245066955) (lf 16577650871))) (node (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076626847213796245654) (lf 13758980293) (lf 68727060930661)) (node (node (lf 123705863938201) (lf 12482723857) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 118761551593620) (lf 140203773452463)) (node (node (lf 128104447402149) (lf 15033860148) (lf 128104447402149) (lf 128104447402149)) (lf 9371806279240076607646) (lf 12839492372788973043740) (lf 8389369917)))) (node (node (node (node (lf 79791760533807327459983364) (lf 141304358887615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 122610245099727)) (node (node (lf 116558702772373) (lf 3277089) (lf 116558702772373) (lf 116558702772373)) (node (lf 7084346957107568115856) (lf 128658162139236) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147973) (lf 135805726941383)) (node (node (lf 1286173) (lf 1187845) (lf 1286173) (lf 1286173)) (lf 4362543129) (lf 14966972615) (lf 132507057823949)) (node (node (lf 55528357437477) (lf 16107044881) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 5973401685) (lf 132507192074417))) (node (node (node (lf 1417361) (lf 141304358772929) (lf 1417361) (lf 1417361)) (node (lf 7315234853) (lf 15033958464) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 141302345441489)) (node (node (lf 118208171548823) (lf 3211569) (lf 118208171548823) (lf 118208171548823)) (lf 30789882642452) (lf 7969930299079227113608) (lf 132506789159081)) (node (node (lf 2214846491) (lf 16912449541) (lf 2214846491) (lf 2214846491)) (lf 864792845361676440) (lf 132505178579145) (lf 62129856929839)) (node (node (lf 1026919682631073957) (lf 125354526933016) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956063) (lf 123709622493337) (lf 2023651))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 101715094462613) (lf 3293511) (lf 101715094462613) (lf 101715094462613)) (lf 30790016876566) (lf 128657491869899) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 15704342535) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 50583441154116) (lf 132507192090799)) (node (node (lf 15503646887) (lf 126455112319016) (lf 15503646887) (lf 15503646887)) (lf 105015911309487) (lf 122060489244874) (lf 1024091))) (node (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (lf 126458200129735) (lf 1044961022799544484)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 15906480325) (lf 68727060930605)) (node (node (lf 8264866511433774596240) (lf 13422362641) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714816837451367415836) (lf 51682952798230) (lf 9372026984762365821102)) (node (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 35738356162593) (lf 69825364451415) (lf 17181941996))))) (node (node (node (node (node (lf 73733) (lf 140754468831420) (lf 73733) (lf 73733)) (node (lf 128105521160329) (lf 109963377180726) (lf 128105521160329) (lf 128105521160329)) (lf 292768064398032928) (lf 12913288357382577569822)) (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 91880723694654925561987088) (lf 128657491050586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933703852103) (lf 7382818886)) (node (node (lf 50031738707987) (lf 3342701) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558553) (lf 7449747535) (lf 110016824868412175078228012)) (node (node (lf 1400997) (lf 14362484822) (lf 1400997) (lf 1400997)) (lf 103916399665325) (lf 122610110881943) (lf 62129856716849))) (node (node (node (lf 109962438246537) (lf 140203773386943) (lf 109962438246537) (lf 109962438246537)) (node (lf 15772016811) (lf 15033909306) (lf 15772016811) (lf 15772016811)) (lf 9445602264933327044768) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3309861) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282405043) (lf 131956831289446) (lf 12282405043) (lf 12282405043)) (lf 119310502125705) (lf 9076870068535266164902)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 106115288719529) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 10773348927599370608644) (lf 17046839422) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 9298010295745849426076) (lf 5973385289) (lf 141303419347153))) (node (node (node (lf 112161730035856) (lf 1157564759124345056) (lf 112161730035856) (lf 112161730035856)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 1153045214564909216)) (node (node (lf 117659959279767) (lf 3277119) (lf 117659959279767) (lf 117659959279767)) (lf 103916265447573) (lf 1663051) (lf 1080992018976014504)) (node (node (lf 4228112407) (lf 12080021511) (lf 4228112407) (lf 4228112407)) (lf 279256166205571098) (lf 8855446076609906966672) (lf 69826572574767)) (node (node (lf 56628540203047) (lf 139648178307096) (lf 56628540203047) (lf 56628540203047)) (lf 96114251527134608856825886) (lf 977398781112287384) (lf 1728691))) (node (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (lf 56630151012419) (lf 59380406452260)) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (lf 101717107859607) (lf 6241787981) (lf 62129722712165)) (node (node (lf 35736342732825) (lf 10201735192) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 117112149942421) (lf 140203907735727)) (node (node (lf 22542605918217) (lf 100067638165556) (lf 22542605918217) (lf 22542605918217)) (lf 140200551833775) (lf 51133398294605) (lf 876635)))) (node (node (node (node (lf 73735) (lf 8523604031) (lf 73735) (lf 73735)) (node (lf 8560118005452542083208) (lf 15033876534) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 140202833862875)) (node (node (lf 83417800140907063963435012) (lf 3277079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 15302656100) (lf 106114751783081) (lf 106114751783081)) (lf 3246987285079943315464) (lf 60480052314150)) (node (node (lf 102815008792731) (lf 3342703) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 14027448523) (lf 132507057873069)) (node (node (lf 1466535) (lf 1835153) (lf 1466535) (lf 1466535)) (lf 139100906021021) (lf 8191327264458147414166) (lf 508967238280806448))) (node (node (node (lf 237573) (lf 1153061708313116862) (lf 237573) (lf 237573)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 9371954918370892693662)) (node (node (lf 30238650327059) (lf 3309863) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499315) (lf 138554169589866) (lf 1499315) (lf 1499315)) (lf 114912455598217) (lf 128108608659625)) (node (node (lf 10537361557) (lf 14362001413) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 114912858317001) (lf 9298240007368015970476)) (node (node (lf 12148121765) (lf 102264782405656) (lf 12148121765) (lf 12148121765)) (lf 35738356244527) (lf 123709622509781) (lf 132506789224625))) (node (node (node (lf 385055) (lf 1157563658807279808) (lf 385055) (lf 385055)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 116561924391109) (lf 15504023779)) (node (node (lf 18143619768329) (lf 3195205) (lf 18143619768329) (lf 18143619768329)) (lf 828761849185206420) (lf 12175328519692063694914) (lf 131407546245323)) (node (node (lf 10805829783) (lf 13422362631) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 14698586323) (lf 69826438291535)) (node (node (lf 12282306727) (lf 105564391079976) (lf 12282306727) (lf 12282306727)) (lf 106115691405471) (lf 6376104027) (lf 17114783927))) (node (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 119307280490633) (lf 3342673) (lf 119307280490633) (lf 119307280490633)) (lf 7010591510958326464662) (lf 7315628109) (lf 68726792478821)) (node (node (lf 123705863954585) (lf 12080783412) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 118761551708308) (lf 140203773485263)) (node (node (lf 252224121671548936) (lf 116560312827956) (lf 252224121671548936) (lf 252224121671548936)) (lf 9371810785588751548574) (lf 68725718556749) (lf 2072701)))) (node (node (node (node (lf 1122313) (lf 141304358953183) (lf 1122313) (lf 1122313)) (node (lf 1342104577880981547) (lf 131953610063926) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 141300197744801) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 16913268860) (lf 132503030833321) (lf 132503030833321)) (lf 396360752573218824) (lf 135805324288199)) (node (node (lf 102265185861787) (lf 3195259) (lf 102265185861787) (lf 102265185861787)) (lf 3825639449) (lf 13893198023) (lf 139104127639757)) (node (node (lf 1017911383730471076) (lf 15436226662) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 139101174472877) (lf 9076798001593970114710) (lf 132507192107217))) (node (node (node (lf 630829) (lf 141304359002305) (lf 630829) (lf 630829)) (node (lf 4094042157) (lf 116561118134336) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 141302345490641)) (node (node (lf 84022336846697872777953286) (lf 3309867) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 12684861589) (lf 15435874309) (lf 12684861589) (lf 12684861589)) (lf 864792845495992472) (lf 132505178595529) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 123709622509721) (lf 9445818464107209818288))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 1026937276964864197) (lf 1892579)) (node (node (lf 3246879176145877778440) (lf 3162439) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 34638307581975) (lf 129207314800843) (lf 131407411962059)) (node (node (lf 12819095707) (lf 1835015) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 51133264076869) (lf 132507192090855)) (node (node (lf 127005875314855) (lf 119858042454056) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117047) (lf 122610245066907) (lf 1144050110474928310))) (node (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 7969714099905612644488) (lf 3342685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651826838) (lf 15906480331) (lf 62129722662989)) (node (node (lf 123708011454621) (lf 12483436602) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 1761367) (lf 9372026984762366017742)) (node (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 12839492372788972978204) (lf 68726792364093)))) (node (node (node (node (lf 79791760605864921497911300) (lf 141304358756543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 109963645616186) (lf 12550774955) (lf 12550774955)) (lf 7121298999747529801888) (lf 140202699612375)) (node (node (lf 116560313385109) (lf 3293473) (lf 116560313385109) (lf 116560313385109)) (node (lf 8855234388183685070992) (lf 131956697071716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 110514274869385) (lf 9076870068535266394310)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 16040714439) (lf 132507057823917)) (node (node (lf 55528894308389) (lf 16107315312) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 48934106603545) (lf 132507191877809))) (node (node (node (lf 1679505) (lf 141304224686305) (lf 1679505) (lf 1679505)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 141302345441441)) (node (node (lf 118209782161559) (lf 3326257) (lf 118209782161559) (lf 118209782161559)) (lf 270246767524872212) (lf 8560226109437932765320) (lf 1080992019110461640)) (node (node (lf 2214846487) (lf 17046683653) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 119311307448473) (lf 2023635))) (node (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 117661971955796) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 7248584772)) (node (node (lf 119307280507029) (lf 3342663) (lf 119307280507029) (lf 119307280507029)) (lf 279253966913847318) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 50583441154068) (lf 140203907735783)) (node (node (lf 127005875364007) (lf 128654135607336) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 122060489244826) (lf 1024059))) (node (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 139652339056726) (lf 62126769446959) (lf 62126769446959)) (lf 126458200178887) (lf 1062975421309026468)) (node (node (lf 7969822190145161560200) (lf 3342687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 1062963875027697860) (lf 68726792429645)) (node (node (lf 8265006124671624773776) (lf 13422960712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187765) (lf 48384350666774) (lf 9372026984762097385646)) (node (node (lf 128104447402121) (lf 138550545711156) (lf 128104447402121) (lf 128104447402121)) (lf 35738221944865) (lf 52232909938719) (lf 140754468831420))))) (node (node (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 6789194545579406164104) (lf 116560447045686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292766964886405152) (lf 12913288357382309134366)) (node (node (lf 46731190542357) (lf 3162391) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 131956025983066) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453641) (lf 7382818854)) (node (node (lf 10404224882845128286226) (lf 3162479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543159) (lf 6375989319) (lf 132507057873125)) (node (node (lf 1466533) (lf 14630469649) (lf 1466533) (lf 1466533)) (lf 103916399665309) (lf 122609976631447) (lf 62129789829200))) (node (node (node (lf 237585) (lf 1153061708850118878) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 140202699579551)) (node (node (lf 30238650343447) (lf 3162407) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (lf 128106595147913) (lf 9076870067985174806694)) (node (node (lf 6241361941) (lf 12885426181) (lf 6241361941) (lf 6241361941)) (lf 106115288719513) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 11611218085) (lf 92369177608216) (lf 11611218085) (lf 11611218085)) (lf 9298023808193998979228) (lf 48933972287513) (lf 141303419347121))) (node (node (node (lf 253969) (lf 1157564759124345024) (lf 253969) (lf 253969)) (node (lf 12685025453) (lf 139650862661696) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 1153045214564843680)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 58829979623499) (lf 1925227)) (node (node (lf 6375596055) (lf 12214255623) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 8855446076609906933904) (lf 69826438324327)) (node (node (lf 10846928735012546469894) (lf 98967321215016) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 96114251522628260181950494) (lf 1008925627905540248) (lf 135255098540210))) (node (node (node (lf 401425) (lf 3293449) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 130307766132963)) (node (node (lf 101715631349909) (lf 3211601) (lf 101715631349909) (lf 101715631349909)) (lf 105015642841255) (lf 7315529805) (lf 68727060930667)) (node (node (lf 10625473221738958618640) (lf 11274616849) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 26940786647049) (lf 102266661453876) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833759) (lf 68725718605909) (lf 876603)))) (node (node (node (node (lf 188423) (lf 69826438225983) (lf 188423) (lf 188423)) (node (lf 8560118009301034123400) (lf 125356540198966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744825) (lf 123710025195679)) (node (node (lf 83418980732527781374738436) (lf 3162395) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 15436873830) (lf 132503030849705) (lf 132503030849705)) (lf 360328107062231048) (lf 135805726957799)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 14027448519) (lf 139104127639781)) (node (node (lf 1859751) (lf 15301640209) (lf 1859751) (lf 1859751)) (lf 106115557138605) (lf 9076798002144061571222) (lf 62129789599792))) (node (node (node (lf 368645) (lf 1148553160883421374) (lf 368645) (lf 368645)) (node (lf 3288703019) (lf 138550948364346) (lf 3288703019) (lf 3288703019)) (lf 46734143692867) (lf 9371950412022486253726)) (node (node (lf 47830836371475) (lf 3326247) (lf 47830836371475) (lf 47830836371475)) (node (lf 1532083) (lf 139653681234026) (lf 1532083) (lf 1532083)) (lf 128107668906181) (lf 132506789404873)) (node (node (lf 12684861595) (lf 14630469637) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 123709085573325) (lf 9298226494919463764140)) (node (node (lf 15369347237) (lf 105563317338136) (lf 15369347237) (lf 15369347237)) (lf 35738356244511) (lf 119311441764553) (lf 9445818464107210014928))) (node (node (node (lf 647215) (lf 3162371) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 15034024008) (lf 15906349229) (lf 15906349229)) (lf 125358017413317) (lf 15772459235)) (node (node (lf 18143619751945) (lf 3227973) (lf 18143619751945) (lf 18143619751945)) (lf 846776247694688404) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 12819112095) (lf 14227767303) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 14698602707) (lf 69826438291503)) (node (node (lf 15503532199) (lf 109962437656616) (lf 15503532199) (lf 15503532199)) (lf 140200686117051) (lf 6241869851) (lf 16577781975))) (node (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 130307766132933)) (node (node (lf 119309428007061) (lf 3195229) (lf 119309428007061) (lf 119309428007061)) (lf 9076653869361651925158) (lf 3984911095072614334532) (lf 59930565189709)) (node (node (lf 123708011454623) (lf 12214255633) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 972894631594852500) (lf 140203773485231)) (node (node (lf 252227970163589128) (lf 117659824472116) (lf 252227970163589128) (lf 252227970163589128)) (lf 9371810785588751483038) (lf 68725718556701) (lf 8389501021)))) (node (node (node (node (lf 40134926082057) (lf 141304358953151) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966160048171) (lf 138550679928886) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 141300197728441) (lf 140202833862863)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 17047486590) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614661) (lf 135805324288167)) (node (node (lf 119857371906203) (lf 3219847) (lf 119857371906203) (lf 119857371906203)) (lf 35737953443865) (lf 14966972619) (lf 139104127639725)) (node (node (lf 1351717) (lf 15704342545) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 1777753) (lf 141303419363561))) (node (node (node (lf 9887797121271134814212) (lf 141304358904033) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315267629) (lf 117660629778496) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 123710025113761)) (node (node (lf 84023517438318590189256710) (lf 3326251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 32989107363876) (lf 128107668906121) (lf 132506789388457)) (node (node (lf 846764701413228692) (lf 15704342533) (lf 846764701413228692) (lf 846764701413228692)) (lf 833265998702641304) (lf 132506252353743) (lf 69826572574827)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956087) (lf 119311441666201) (lf 9445818464106941382832))) (node (node (node (lf 1695889) (lf 3227907) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 1925347)) (node (node (lf 3246879176145877762056) (lf 3211591) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34088619008038) (lf 119860593524939) (lf 131407411765419)) (node (node (lf 14966579355) (lf 15301640199) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 51133264076821) (lf 140203907735787)) (node (node (lf 12282355879) (lf 15033761832) (lf 12282355879) (lf 12282355879)) (lf 140200686117039) (lf 122610245001371) (lf 1040509))) (node (node (node (lf 14295127719955) (lf 3211535) (lf 14295127719955) (lf 14295127719955)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117661570236615) (lf 1062977070778040516)) (node (node (lf 7969822190145161576596) (lf 3162463) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653868811560468630) (lf 14027432133) (lf 62129722662957)) (node (node (lf 123708011454617) (lf 12885426193) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 52232641372183) (lf 9372026984762366017710)) (node (node (lf 128104984289447) (lf 126455917625396) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 1826911) (lf 68726725247036)))) (node (node (node (node (lf 110512261243017) (lf 140204310388959) (lf 110512261243017) (lf 110512261243017)) (node (lf 15772000427) (lf 116560715481146) (lf 15772000427) (lf 15772000427)) (lf 9445602264933595545776) (lf 122610245099679)) (node (node (lf 116560313417877) (lf 3178789) (lf 116560313417877) (lf 116560313417877)) (node (lf 8855301943827497320592) (lf 138553766936676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013063) (lf 9076870068535266394278)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 16040845519) (lf 139104396091597)) (node (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 5973401673) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 141304224686273) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 141302345375905)) (node (node (lf 118209782210711) (lf 3277117) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447603) (lf 8560262138234951729288) (lf 1080992019110461608)) (node (node (lf 4228128799) (lf 1187847) (lf 4228128799) (lf 4228128799)) (lf 4228358203) (lf 132506252353737) (lf 62129856897103)) (node (node (lf 30239724216359) (lf 128653061865496) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148511) (lf 123709622395033) (lf 2023603))) (node (node (node (lf 113261375897744) (lf 3350935) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 7248584740)) (node (node (lf 101715631349911) (lf 3162443) (lf 101715631349911) (lf 101715631349911)) (lf 34088551759894) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 16912449543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 48384216432660) (lf 132507192058063)) (node (node (lf 1035927981531660455) (lf 131952670539816) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200551866551) (lf 122060489179290) (lf 1040491))) (node (node (node (lf 29139004465171) (lf 3326223) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 15034171482) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 1695823) (lf 68726792429613)) (node (node (lf 8265006124671624741008) (lf 14227767313) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187757) (lf 423386749323493398) (lf 1974385)) (node (node (lf 128104984289445) (lf 139650057355316) (lf 128104984289445) (lf 128104984289445)) (lf 292768064666533936) (lf 69825364418639) (lf 17181941948))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c54b87d9152a1f9453f898d0992206c5aa85190bbe22de1a487fe89931ccc5888a910fbe2a5c3ec8a950fca29fc4c6898b16a613fc45b87710a321d8c5308a8f0bb6177c54987bd0f821f142a78111105629c441a8a3b0d0a119c590880306a6084c12184c9008a1c8c5464b2196222a443ec8a9506ba0e241a68b2113e52d4e5888a910fbe2a5c3ec8a950fca29fc4c68b5b16b20e340228b5d16a61ef440985db16bf13d43fd4b5d8f8a0d2c2ee4b5396222a443ef8a970fb22a54415883514762d643fc883115262d6c4c6838d008a1ccc3f28a7f16ba17741ad85df0f82084c26284f3030a2d4a5aecb1115221f6454a838913e60c441ae87330fbe2a5c3f28a7f131a0d34089805f0ee62a3c15b819716ba1f045904b5d96222a443f28a7f0f8e2bfe57f865115192d665888a910fca29fc4c68b5706a60d541378b5896b72c4454887d9152a1f9453f898d07162d5c1a9835504322d66089805e96af2c4454887d9152a1f9453f87c510062bd42ee4b5587c60f8402f4b538d9619f43728a8c95ef08741a944c98dca1b2c32e878709be132421e8af696a319443e34b4f8ec620c44134b4d8dca19725a5c0b301622b925a4c6e5168f1cd43c34b45843a0d625a1c197056d2d0615b8b3f832e19f259ec7cb07c6189c4174b3b80f20aea59cc3cd06a92c461148b10966f02ac16c4b3583860b5a599c3550f7e20a2598c6230c42017a596c7c9164b194c3e34b1d81061572581c003033e2c0a588cb11164a1f0458e8b2d152e1f842f08a7e965b2c745888b250f860d641ad87c1131a0f8c1f08b1900be1b745978a950fb629fc31085e2963b2c4459287c306b20d6c4c68b1d152e0f8c1f0805f09a213545964b2596222c9c4c68b25152e2ccc58c86e10db62c445978a950fb629fc26a805f07c22cc2599cb25152e2c441f18b31855e0d6a597c38d15dd2cb653f87db152a0e341c58044964b2c444c687d70fc22a5453f8b25163a2c9e1578358963b1f5c54a838d16392c9636f8aef071a0d643e285e096232634592812f1622044c32b8b2316322a5c3eb8b1d152a2bbc58d4b238db61b8412784f500892c46592812f131a29fc59187db16212c964c68657165a044c08882af06a62c9436d86e115de135454a805f0fae2c9a596c65714fe1f843ed8a97152a0abc1a983a9164a0f7c1e786db141a28ec371870f060e2a34595c2d7163e197a594c27103292c9e1f08a96964b05544c6827500be1db428c8a9716361f5c3f08a9514fe04445774b2394fe1f6c54a87e1152e0d741a58383071228ec4f986570db61ccc3b38a8f16430c4434382b7163f06f40cb8194963b26343eb87e1152a29fc1c584d300892c6e32b86de96331dbc3b6805e962f245c44c4b1590ee2c4e01b8b0f90aa21aa57fc34d025e26340898b0f15fe2a5c3ef87d715222c465778a94961f26345858195161e2a4436d86df0a3209cc02f4b0f837a0d743ec8a9507060e2451d89f306220adc0ce89d7039e2a3c586c7350d0d2c2e1ae898d1316255449886550cae2a3c54887350fb21b9454a838307160e2451d804513e613741888685057219743c38429090201e421685010a5215c44728a6110a2020c584c84f00052bfe089834d025e19643bf898d049e011427a85db0c42017c57f87290ede195c3704aff825e2634127804509ea13ec26e834d15fd2c1e0458b0580062c0e01b884f1603244c4344aff931a04445778a910fbe2a5c371898b12aa24c432e865f15fe06543e0865515ea176c547835d07060e242fb861d0e6a28ec4f98a7106220ae403c857114c22ae42bc8787086e10f404184690a52000c4728913109d2bfe4c6811115de2a443ef8a97022606f457f8af50bb60e2431089f300be06740e589d695ff26340888aef15221f7c54b87bd0baa2bfc1a987f910552bfe1d483df079e0d245068abf05ad2bf6371898d032e0934022872315f7197c5464af595f629843ef8a970222044c371898d15fa017c27f86210bb614542678045055e0874392824d0e420d4c5468a9307520f7c1e78a0d1476262c4aa830705ae0b6432e81bd014210fc21e81950f7619542ca8a8f14e21cd40e280b30f0e01442948af510e92bf63ef8af9152d2bee3ef8a970226263445b805f15f30f841118af295ef14a446f8af592262392579c2af06a52bc65278ae788c21a1245bc54d131a262c27f8af1098a135428b84cf152217743ec87df0fce2a5454b8a2502220114157821d045a0e2c1a987ff10060ea41ef881710621b8c392824d141a1f1c5498a8d15ce1954547873505ae1a14365865d0f0e071410a84e3090222dc294885f11d92bc62a6898d0bc2176c310851f152e1f8c3ef87d7144a2a4454a811115de200c1a686dc95df1c5c38a804495db135431085da95d70a9c1be835495d311cc2c54ae785f20c0416489f295cb0714571c00300a2214c48b887695c321dc0284adf8fd2289256ec1d100be01ac036896515b70ca407d4ad9839e1a8a56bc0bd0b212b560ea86a295a71f1404a8ad183520b32567c0950add2b3604a82cc959706dc33d4ac395862af2564c31114052b0e55f8ac3036e2b1e5018ac586322722561cabf06120c1c0db89cc958329c42cf8a4e957f0be41648abd9576280c18889e495770c0418389e8957329842cd8a70956f04b408a80530089) (q (ReplayFast.packedGroup 6 0x165c2af892b176716ec4984b8196322474050891b0016001c5c0855f125602545ff893d176603e42b98c29004a2b4e569856c985311245c34bb38016001c2af892b16322474191832f1856248c48f893917ee20c449a893b0fb61f743ec892f124a24dc2a682a716592e0658c891d01422ecc496859b0b3e24ac4988929012a2e0449c8c2b01f203dc00f8177185130ae58c891d065a0cbc614c927181e247a5c0c83d106e2e025d9c0a112622f5449787e10fb62ecc49e4c2780120014191832d065e248c493891f03e207b414181c312721aa449a4c258b362ea2611c6b9170d308658c891d065a0cbc493891f181e24e435a8b86983f115c3534c1d837a0b5a60dc00b000a2dba60ccb19123a028448d80950a9603e42b78591093a009260bc00b0012304c60ac6611265304e3268449182306c433d4c0f801200145984c0d812a2f0e2a5856c973b1cf45734b31850607c258cc0a112362c640558923173a0c5418d8921124e2fb449e8b310fc61f5c3f087df124a24ec4978937071204445778802973b2c640558923014200240038b9117fe24f43e6891b12622e745e183e707be0f9449d805f124a20cc30b87e7104e1db449b4bff8012001c5ff4c0b8cc624ca604c87b12162312603c1bd0d1930162918646962f2c5c4774c03975224aa5cec2a505e20bdc19081bd173a247a5d0c54d0f8d2e2632787c6963302844968b8905f20c54185831b1242248c49387d317ce2e8c4928b1917152e2649680a117422e22600c6570f8d2e26004800717121f2c49e8bff970a1f8c3eb87df1266249449d89370e1e0aec5fa89209713002c003855f12562e244984bfd86562f125ccc32b173123de48988f697f712444944bf9854e0df41644bf783862e7243fc8fd10bf014442f887e97ab153c5ea4bb7879210825d0c5a30b2e031c050891b125a16a45d0892b126224f42a58bb70fc61f5c3f087df124a24ec4978937022215b404c8aef17eb0e244014bf387061ffa5f8c71b00892fbe224867697a71c7c5e94bed8f9a0f545d14beb8e7a1a125f4c4610d152f9e1e48bbe97cb075434f4be385560f7c1aa4be18c4a2f7e3b8882697bb11cc34e4bdb84e2017a5ecc4570d092f5e1c98bb097ab18242c74bd38e4201125e8c4450ad1223e489888e979f0a9c1aa4ba18f9616a44958ba112612f360ae83f09123245c4484b3196620f541e4893d17971f8c4924b3192362f3449d87db0fba1f5c4978925127a0aac1ad87cd179620ac17b826b16612f3648d8bc9124a1f8c3f387e9127a24dc49787cd106a20a4415876f16612f261558bc897970aac3e682f1082e0d525e4c38306a92f1e1c987fe978b0a642124bc38fba1f5c49283df12792f061c48354977f0aac1784bbd858e19f25ddc37105792ee63b185370f692c6648d87cb079e0f5c1ec892500be1f743f38625127624dc41a8b19104d2ede3f0892f176b153c30485dc976720cc49d4bb1906a1ffa5d7c72500892eb63e58ba097571d744144ba98016001c2af4ba78a961642575c3cf15d52e9615287c697470a9418f82f09743152c2d686130b1d2e7e5c78920973b002400281ec9737187c2ca4b998532109a5cbc62700bd2e562a685dc9727185402f4b91857624821cac39500892e3e004800705752e36152832105e52e2e3f1893c9713152c2d6858f0c26182449e87e1125d2e1e4998b85801600243304b838c3a165222fc45f0d092e0649e87d7127522ae48788aa96ff20d43fd4b7d88e62d9a5bdc44909852de62af892a96ef11a42bc850b0d092dd622b857896e711cc3514b71801200140f848d9921e23625b7c46109212db641e87fa96d717e4234857896d30c7c5b04b678a9616bc2c84b658eba1eda5b1c83b0b66184c3244b618726109a5adc43d0cc12d6633d867916af13ec2264afd8a3a2bf2590c7730a3a017a588c2290dc12c2e03c8aff832e0b3a57ec27500bd2bd627a8243008913265888a910fca1f6453f8a9516422c2c57a8b1115221f9453f8b0b02221f6454a87df152e2bfc2648b210ffe20d451d8b570f7a1f04401882f07520f7c1a88a0d060e0b5c57e8b55837a0652585cb1115221f6454a87df152e2bfc2648b210ffe20c45498b570fca29fc4c685dd0bbe0d541ac87bd0f8213145aa82130316200c28a86e316152c8657f84c916222a443ef8a970fb22a543f28a7f131a0e341c58045164217742ef87bd099e2d544174b2196222a443ec8a95070628ec5ab8aff09921f7c54b8349105e20b43dd87c910622c825abcaff16222a443f28a7f16ba2d5a57fcb5915fe0d2c5ad4aff96222a443f28a7f16b204443ef8a97131a2cc41f084c90fb22a545ad838b008a2bfc1c188290ff628ec3dd87c90e3e2c865478a930e6a2c8257fcb1115221f6454a8b5b071227cc1ae87e514fe2d642ea87df152e20d4418881514762a4c3e38311056e065c57f4b5b96222a443f28a7f16b217543ec8a9515eb2bd44014b5996222a443ef8a97131a1f9453f8b3107c20abc5a9c22306b52c2e36586a7104b1cd454744c996222a443ef8a970fb22a543f28a7f131a132440c87ff071a0e2c02287fb09ea20943e2834b0bc120965888a910fbe2a5c264881f0fca29fc412898d166209bc1ad85d50f8e1f6454a88190ffe0e341c580450ff61c8c546876516162a4a264cb111522) (ReplayFast.packedGroup 6 0x1c4037806d007a00ec39987470f6a26943978acd12e20c1c180897916c225b2566c2f90f9a20a41ea82e712f20c4418d896d159a2592623c197085a1a244be843d130201bc0358c47040e06f462c4c479332065c216868912fa10f44c084310cb201c4037803d0076316c39987b50e5e311c62ccc590d1531761af8400988f1d1c4d287490e66165c62e8971188e0ea462f833112ca314c16c4c478d061d1c4d287490e6624fc48d8061188e20b43e585f7130a2d2c2bf4c5f80aa014c1d483e918be25b4630c3890ffd317e4b8893f12360184158833505b216c45a5898498bb1f3441483df187d316e3428c5988c2315e4c28c558b5a2632629c93f1236018405180a715c91a26038806f00d61aec3db820b097a1ccc0de84570d1131463998c4f837a1a1a626c31118970d7c15b4c49832e1b8c32f4c478e661cd44148831133931163ef899896cb01c4037883116c9310e3728c149883075417b4c3f8fce25d261ec869006d30ee60a897c98731f7c4d24c378fb2268261ac20f03aa25c2584c851161130c62308578985f306c4b84c2781121572611c7b9133930863ec899898370f542124c1781120ae260ac43d0cb9303e2d9847891bf244c46f43a189e6114a1cfc3a1007e0e7a390c83f0e41302e0ea820e872b0e5c1ca4bff89f213dc33b4bcb83b21a7a5d9c32505dd2e9e39187fa97272d7c26b4b8f8ec21eda569c7fb0e461c945694b8b8c9a19ea390c7fb0e421c7c569c045072e1ffa29ac7630a6a1eda498c3d51055248e198817701f5247e0508b8b124e2b4c48f893106262484184892317da24f417c8be717952e061c982ca96f311c434e4931973e2c6448e8931125a2b4c5bc8c251256028448d80251716249c1968095176603e25bccb19123a2e2c4938931125a0cb46074931926224a45c08b7892632c6448e85b712612e062cb89319716249c5c08b19123a02844988bd502ee24bc322861318692e2e569891f0632001400481ed037a02845c98921174e2e2c49182a505e52e2e58c891d12362b4c5c580250142247c4948b8f125a167c18c8c2512562e4c4908095174e03cc0b08009000a07c414189390016124422b8c1b126a07b40de82d517fe1004353835d0f860b2a5d3cb8115a6247c5c58929171e24b42cf8b931242002418c800503e20a0c49c800b0922115c24a8523183624d413c81ed037a2c6448e8bff0d4a1ed46138c0a971f2e3c5c5892916f32c6448e80a10016001c002849108ae2de42d88ba6971f2b4c5c58929123e0c6458c891d0b2e1694495854b171e2e444904b8b97162484569891f17270c645c74b8b97162e4c4968c0f963224745c28c25126624ac22485bd012a15bc3e28c0d83620b325c9cb8b163224742db8ad3123e0c64050891b172624d423985910b261f0449886110c2a303c02f89390ec207645fbc6af0d3d2e4e569891f014200240028b9312460a945fb82f297172b4c48f83191632247400480050646248c5c5892d184a24ac0f681f103860a0c49a89390d5e305a5ffc75d17fe24f25fbc1bd03d92e2e58c891d0b6e0c8c4918ad3123e0c64050891b172624d423985910b261f046078c2112621a745c5893897272b4c5fb891e97171d843af8b9295a7028460a82f9181a248418889270602248c5f38925184624a4569892d0b3e2e2a60acb9f181b2c6448e832f15a624b4612892b012a002c0048c15180706dc56ec2a905992b4e58c891d15a6165c2d88c0295a72c64050891b12622b4c4908c2f18620c441808927124630342c8858f0a36185456e805e98632b4c5cf4c2f98622b4e611892915a624ac2d28ba895a72b4c58c891d05f20cbc5cf4c238142308c4908c2f186e0c0449182ad17f530de6118b9e986b1f8449e4c3386022e3a618c921185f002400382f90575308e58c891d1846165c2de8c0298171b8c6054c23984624b458c891d065e007c05080f9012a30b6612892a984724c458c891d0142007c19785b701f605b46118c2d098218dc2c94c2d923611bc02f81a91857072c1064c0d8f8a2fee0e682f2971b0ab41794b81970224ac5c68ba897032e0417c8b19123a02846158b19123a2ecc5fd892d171a2e0417c80a1181a24841888301124e248c5f38925185a24a45c5cc1b126a075417a83d5171530b65c08c0d185a2482606c2f915a72c6448e809515a52fee5fd8c0d12412fee0508b19123a16c42a5859108ae2e34005800517f62e04616c30112460c4449382f916322474050801f01f60ab420a82f0981b2c6448e8ba38b6230325c8c0950ad92e365c080a11236165c5c8892b0b361694498892d12522e3448f830906260c644918921124e2e8c1e983d100be3066308846f0b252e365c8892b0b4a24a42cd892d1262165c5c082f916322474050891b003e03ec614863902da05dc2c9892708de0c1c02f892303ae2e325c8c59717020be458c891d01422e44496859f126224a460c801f1857247c18483130632248c4908927054a2e8c04a840d0595306617c8b19123a028407d80f902ee0254493831112412e462cb8b8105f22e4448f8313183224825c8c0a10b2e152c2c8858f0a362e0417c8b19123a246c49886390c2a03dc02f809512420c44180892712462b761e88add05e92e06004800717022e42614c0fb01f204c404f4b819632247400580071702))) (q (q (ReplayFast.packedGroup 6 0x334268ac43d0915344e15587c69a231ccc36d4d0f887a2642686c1a917f1342e32a8c949a130ea42024cd38f9e334a683c19d0575335e418875d19ad3416618897c9a0701c403580571a0311f42604cff81ea259267ec1cf0d3d33ee00b81ec99f30edc16c4cf7802e12425bdc07100d62dea67acb75097533ce2fd857899e316942ad4cef891207c2676c7cb0b1533ae2a5858a99471c3c6514ce98c9a06dc356867a99cf1f2c4134ce5836219f2671c75d0ece2674664ccc913313386356867699bf0b645a582d696c30be46178b6112d921e643c805099bb11842be4cdb8e661d7462b4cd98d5219da5b4c31b06160c544bc897116d225b266bc7c9104d30d618e8c3512d1335641a893099a7152c5744cd18cae2662667c6571841333625d897c999708a41a94cc9807231a2663c2cb059e06dc19c4cc58fb62682661c6f30cb9330611486da997f065c32f4cbd84521b7a65dc7dd12e932e60e182da996f025407e4cb58fae269260dc06f00da20d460d4cb38e6a1a12658c3a905ad32be32b8b10995b0ea43c48733105132ae15487c699530aa45a84ca78666025419c456f885a15ba652c19d0cbd328e3f28998994306743304c9f8cae1b6264ec7e312e9326e3278c99855a1f1a64bc6e30cb9325615787c69927022415d4c9183861a1a647c19d056d323605e832701f5322e2d48c269913194c36c4b6180de01b417c830716c225e2643c0bd01f52da6037806d16d132163eb89a099070a9432687c6990303ec4b24c7f850607ba63ec59d184d31ee02980c298f3166c2bd4c77815615ea63ac07100de1d5c38487b498e70a0c3c44c71887a156a637c60d0c8d31b60c487c698d71ccc3424c698dca197a61cc99900721f644d0865f0dc61b944ce88511871319e15e8c5f86ba200a62bcae7132930d6037806b05f20c2c61a4b8383b61a9a58ac1db0d452c0641887fc90d31f2c5c1485190621fea427c0390cbd1cbe3a386848ddf0c644b4806f00d6075410342bf8e8e1a1a0f2c31f084d01f639986868073266403e89690e5e01f44b48039033a25b40cb899903ca259404a8c6683cb01f44b4819d12da065c4cc8c670b2e0afc03e896903ca0be401c819d12da066c4cc893f1236018403c8b15015602944b8831f12f22c0406b8165131a16e44be8c570006213c4288869006e1bbc21d865c98af10c422c8490960301f44b48b0100712c5617c859701a62c0600b897d0d1316e44c641e580720afc2ba807d12d206744b681970b2e1a244b2831d16020b2416882a500f225c405582db03ca034a56ec0ab18a51a26036806b00a6025416680f3054a031201cc07d12d206744b681971332165c01c89810d12263456e8b15059a10f44be85bf01352b764cc807d12d206744b68689032e00e43ec89a115ba2c0461bc09b059d2c064cc807d12d21cbe0ce896d0fb21cbc4d04add81de1cbc16742bf80fa25a40ce896d1332261415f8c5f0dc61bb44d0872f10050afe4cc8c3718ae00e404d82be900b20f440242bf80fa25a40cb819d130a2b7462b898112da26344cc865900e201bc036805500a616cc4be8c150dc61b944ce883d0c8e31a458087b50b06161430982bf07260e2436083ef06721a4c17b4c69807a00ec16782a50ffe200c19c883f0e55319e34482ce98cb1b8c4014c6383861a2a62fc5b70b6225f460a898098ab01e42af4c5387560b6256ec07d12d231540ce896d032e2604629807915b9316e3778c59887e1972629c597131a16cc4be8c3f887a157a611c03901360b4258ac6890abe01e41664b0180e201bc37186e518451cbe1c48c3e8d130a9c61f407d80fa265434489990cb22c045a6872f13392c06358885b8cba1b944ce468980fa26540cb8597127e246c037806b00c210b432d885b133a1a244b881d50416081c35982f9064a0c84194897d12f225b44b28c15087610c40cf89811602261458a8b65006e21a4428884f000601ec2be84838906034a5b2c165010a034258ac93f123601840528003109e21444348037010a0dbc15c4b018072152c468c0990ae11a26344898c90a7245c4294877962a0142435c30b05b51a262cb865b132a078434486b312fa305421d89810b7616b44b28985061602ac16d80ab127e246c030857d0902120c3c8878701a60354119825b023e072401b8b01114d1a2621681970b2e01c4037806b041608440de868890b701f44ca86b110b51a26344843d12fa16fc2d984bd12ca261422b80ab0af9216e4cc86590e5f30e4038806f007a00ec3ae8b650e5e1eca42ac2390466101a344c98105f216ec2d68965130a02ac16d407d93321a244ce86e50e6a07840cb8597127e246c037806b00c2197434386850f0e1e240de842909c612042808233040e21ac17c896d03420cbc190889f114222944b2897110a2215442d8c53109e218c4688003003a110403e80d290d7078449f891b00de01ac03086870d0a1e1c3c481bd0852138c2408501040e0be443b885510a621ac4668003006e110404088d7857204a42ae487784ae24fc0308877115222ec46b8051038e0a142358c47876a02cc16c468993321a243ef89a5106230da344c9990d121b8c37687fb134130be037806d06220c046178978959b02242af4689832e1964037806b0cba10b4344897d087a260462382f9040e06f434382f91332) (ReplayFast.packedGroup 6 0x392654b8a7f0bf629c2723c21b0db93916288851b0981390e1d5836507fd39063ec8a769c7f12a425787b29c7b025c1c882ca9c77284c3768a0e9c73055c08b4e37863a005c0f84e3582a205ea719c71d008a38c6225867c9c5f09bc13981949c5b07643534e2b9b821b62714c7dd0fb228aa2a3c5110a8d389e28d847c9c4b1f6c711c7d9150938861d883c11405387e70b8e1d955e1bb45504e1b8fbe284a70cc1570229385e32e8aa0987330e44c84e158dda1972701ce0315561bb454e4e1393c62aa46318a189c23195c6554e0f8f2e1e7c36c4e0d8fba1f5c5184e0b82b6030a704c4450975381e15487c703120b22702c2a90595009603580249c071b9c3798a9a9c0315342b68569012e37bc6ffc1150bc137f64db80ab141537ee53885a3137137e60c884d70dc137de3ed8df58fba288a6f9c23f0db537ae36c89130e61356636d8bc9830a19f248ccc3d027a21d248bc44f0ad124561868c8e86070eac18183fe92271b6412186e092230eac1818b34921f066c32f490b8b3230c2480c7d11ab123ee1e48bc89193098c6f5401b80c6006a00cc06300310076031801c8037003400d4019801a006200ec00d003900de46480368007232400148bd919222f2457c8c9115d014647d805091b723ec46d489d91f62272433c8fb10cd21be485886e90bb242c42e485992162162475c90b11d5215e48788569147243c451488b921e222a441c90f1105219648788648fd7245c3f548ef922e2402470c91711dd230e48b88e09143245c4504881922e220243dc91310f522c648988c2914f244c45848879226229a43ec913110d1fae48a87ea90f724443f5487392321faa028c87d00a121be43d8050806f21cc01b486d90da00da42ec86f006d000e42e800290b32164001485790ae000a6c5c73d1b1535562cf8d549697003c5a54ae580222b925b2c30f16c937c639a8ae697571f245d543eb8d560faa6acc2ad1ab137a63e88de89ab71f446ad4d43864e350a5e0c2a71781320e3e88c82985f0be461740b7801e02da143c067050d059e0328166811f001c047428580ce0a120d2c0090349068600481a0834700240d140b5801e02d20e4c0110391071e00881c688d7004c235446d802611b2221c00b0885110600584408a5301a4294401b800a006a00cc005003114ae034852a803b001400e408d800e02326f5c06f1bd536161958d849a8301c46a04c75906231d266ac7cd19a92df63e78b7c8a8f01c42a3454980e215222a0c0710a81151603885448a8701c42a1429d80de0a7214dc06f05350a8603782a0854701bc151417980da05e20bfc06d02fd0606036818082f701b40bd429f80de0a7a0bec06d02f935de0368d769bdf13cc26c4ded8b4631da6f5c23f053d37a61558d5a9bcf010c1d34de5803e03ea6f1c4d50bb5378626a86de9bbf11d43534d759aea191a588c6530ed213545884ddd8e121ff26edc4d50db1376660e869e9baf135432987690db1375600f84c09ba713542904dd19b2229b26e7c5f70c85373600f80fc97bb1f3c5ee4dcb8f9e1f1a665c2af199537263e488289b8f111c33f4dc58e1e200a6e1c15706a93706385870d008936fe110835290eb21d40284dbd8f96184c4154dbb84760ada6dcc26104be0b5a1bbc08506ee0ae26dbcc650f2121c601b88fb10e1345e68b82da98133024028485390a6000a587c2af171122ee1428037161e22ea467c90f119d096612c825705ad36d611383529b6706ac33d4db186ba0d4a6d7c35d1b5b01e415c4dab91ce233648b88cc9b5310b432e4da7870620026d2c6e514cd368e096809e9b43007c0794d9f845235826cec18d03160d4a6cdc6f30cbd366600f84c29b2f1d9c4174d958e6620ba56cc7cf0f822b626c9c4c1097e13dc2294d918fbe299a6c7cd6314d9363629c86429b171cfc3a0805118120f126c4c7bd0b192d0e1ae8b429b0f0abc1aa4d85836e2fe26c1c42d0cc135f639e8d7c9b031f945334d7d8cbe1e2434381971af935fe30e882e9afb09e40de82069af7153c3e34d798fb6297a6bbc14b025605ea6bac1770b8a19026b9ca670fb229aa6b8c7d914cd35be29184ba9adb1e240cb8279040d35ae0e682ee9ad301f44174d67908614fc3db4d65888e19da6b1c7d714d535861ad8353025e2c8a5f8c6e30f211ca637186da8e3b1c745f847278e4e010c3944d5f84520d6a46ac91311a9357639e86869ab707541774d5983b60bda6abc041007e1caa1f6c5db049e04bc5af804487d7193423886a285eb0fb402c83ea85db0bd43df82ec97cb1f445f24d5588c215fa6a9c0ab0afd2c5632a87d11629168605585a10af93546155835306b20f7408b4d4f87ba2bf26a6c5010af1352e20b840d05dd352602080430739351e0ae83ee9a8b0b3416481350135350e1e980b905e1350627c85409a7f0eac16b4d3d835619e269dc76507c220a269cc28f0eca1eda69bc3e7105534d62a785dc9a670f9c313882a9a6313642ef4875922621d2697c13517a534b64178827079e2132483c913120d34ae0cc836d056d223602880b510f6242c4464d298352081a60dc83505f22d8460d89709a4f1b8c692c2830f213336038806b08ae11846664d238ece209a690c2830809334e2d78cd29a3f0c0416c4d1d83221b6a68dc6571931346618382d89a2f02842ca4cd18fbe)) (q (ReplayFast.packedGroup 6 0x20cc415503386da067c15e503186e20ada604cc09078d40be05485fd0af509fe13f819b03d140b605f82f6a05717ec2bd50298fde156a813c831105524c63e68930a04b1d6436c502383aa356c80e8206a043176c28f86d8a03f1db4310882ea03b099c14f501b905e1e5c4154be7864e02f45f35019817a16d45ea501787be20ba80ac1bd05ed404e05e833aa02322a40e3500f84ba095c1ff4ed38c9e3b4a295c5010a5540363798c14a0170e2416750098f961f1a803c5e70ab9401617d8c1ca0070f841a9500186da0adc7ffc23307fd3ff604180769ff70bec6294ff9844e0d6a7fbc8a303453fd613a83f09fe7089c1f0835a988f0bec6234e9186de3a427f8c5ff1fdf11742bc4c5d85f60eac62e4fed86e2305a7f5c6f30fed3fa605382d89fcf10ec272848a9fcb15342b848bf90ba22fa7f1cb4b0af53f8646c846c9fbf1ef44134fdd88d21a127edc6230bb53f661e7838306a53f5e1be83529fab09a414e4fd3862a305a7e8c7430bfe20427e7c59b0ab90486202812107fd3f3641988269f97138c272855a9f933f1c2008123023e15727e3c129024a15727e2c08b0ab93f0e13e8db90f113f063df83cf107618344154fbf90821ffa7dec1d107a20bb27ddcb13028e2b827dcc2270db53ede1db82d69f6b156415d4fb3827e21da7d8c15d02ae0d5a7d7c617169d3eb614181e89f571cf43c4430385060c0a7d4c59d18ed3bbe25f8eef09853e9e58e819f1f4b022c782c43f1e093e8e28b85e09f4305541f44f9f830205e4319814f10553e760a8817c9f371bfc1b987f6978716b45e14f99833e197a7cbc7130e2201127cac4610b413e4e233846915c53e461cc839b00890fe61fc80d09f1f0e2c1c680451f1b13ec3fd4f8b822217827c4c59d15993e1e12183589f0b06744f14f838296190a7c0c1b70cf13dfe141878e9efb1f047ab865c9ef70b647b183b510e93de60a881789eef0f7c1a94adf89922b7a7bac1b70e261c4416482cd026a01127b9c7dd1ee313245124f6f86d60ae27b6c32d17f13dae3e586251ed31dc44174f67907636f27b2c15301813d8e16c825d05b53d8622c857c9ebf01ec15c4f5d8d72007c25f4f5b8ce219cc27e4f598eaa1a7a647c313191d3d5e216856899b3112c66c4f5580d2018c24a897a9ea714f43254297852e1ed2792c6091e493d4641e87fe846308c410b4f4f8112034a7a6c08310ad3d2e29384ee9e931bcc3c84f478de61e1a788c5270f0d155e04185571e213d162cd85789e8709f41ff4f41861e305a79fc24f07393cf624d844e9e7721fc3014f398a2a11da288c6450c9614442a14f37833a31a244ec1a302ce22744524f3591ca14a2799c42d18a93cc6006801112ae06740f64f2f80d2019c3c74f2d80da01c43234baf8e462eba795ce9f033a263a794c43909153c9e03680710c9532360bb85b519193c962a783ec9e47004c007857c9e4318243224f1f8a5200dc4764ea39d460aea78ec43f0dea3a0278dc35d08412f763268bdc9e3305bc2114f1788723c562f2855a9e2716e47784ae98b662ba2394c7290f213b661568ed884b7096c12f81ee9e2302d42bd4ee79dce1b6a787c5691e1b13cc2274f0b8bba3c2676b85709d8b1aac7624f0790ca21b2782c43716093a6e0cb8e9a9e0711642bc4f018fce2aba77fc4491df53bf603c85709df7152c2d785689df31f8c54b4ef78b6215b277ac5bd0ae53bce2a6856c9de3153475c4edd9dba059a724c54b0a9a3922732c35f1cc93bbe28785449ddb0d7415c4eeb8a2a136276fcedf0bb53ba60c286de9dcf061433c4ee58d52193438c86789dc7149c3748786983f06f460f4ee19dae178276fc1570bc13b76437889a9db707743534ed983ae0bba76bc12d01312f763558bdc9dab115c2494ed38e1e19f2768c8610032124a767c0bd12013b362a78e709d971bfc4874ec992da017a763ce6f0d0d3b163268bee9d8702f43e982f09d8317c442e88f29d7f01cc2bd4ebd800e001458c80d29d77134c2a04e738fa639ca75cc4490ad10d9e1b38b049d6f14242bc4eab90ea3aac5704eb58fc627fa73fc7ff0a9a39fc1f64eb393f61cf44fb4eb193f21cdc4fd4eaf810e035a756c43d09213aae61e843310a5230e4618ae09d532a4c39b8a909d4f1f8c55a4ea58c9e19e2751c08316093a8652383ab14313a7e031806703e13a7612d825f03d110ce219855a9ce31f4c7384e9b885a19f274cc73d147d3a5e54e873715353a56520873714853a4e32b821f0db50da61b48e9181160ae2747c01703dd3a360c1867a9d1706f40f44e898c9e1c4c33e4e87802e1252742c64d0d5219e2741c70f18893a060ce86649cff0e5c1ca8b5f1cfb38642f043ed8ffe1fec1f685dc9cf7145c6f74e7986260d9a73bc703006e241256bc7d315ad39d64c9895910ed39ce2a585b11ce302f42c74e6f83822b8a736c35f05712ffe5ff85409cd70a0c1ff4e69817a0bc21b3c36703320ada465c8d51195399e216819717153996141830d07fd398e1e082d89cc3147423b4e5f90b22212082c105160939764c4805e8007110c00188d29cb71f8c3f48a8a9cb31fec3ff8e57872e2bba72ac88b10f1394e21f855a9ca329dc3b38a749c9f393c18c8311138d393e4e6831313d13936726830906262792726c9c70602272248ac35f1229392e3f187e11445) (ReplayFast.packedGroup 6 0x1f0461c50d58dda197a869c6551329434666889a4987315a432b8c38a19f0154029805719e9433602a805300ae179c4c6860d1cb9431632b8cc8a18717dc61850bd80f2035a85cc9850c263cb2681c7330ece1e24373899899ff015402980570c8633d63068c818fb6397261ac55d00f2031407a4b7b8752307248bc371057111662cd857c84f7340c4ca827b0b36167c4c0898d12fa116485c8990911301bc03581d50652083a22cc6ab16f509ee67a897d04f6430c781427ba18a24fc48d845900e6215c8628459218601cc13d4459a186116486280a11a06265448b86ad12d2320461a805500a6015c3ef8999111233fc76482b90fae0d746e289a099ff25c4050893f123633fc4b280a510ad222667a897d1a06265422c89170d5226747f890c5186a25c4444827a99ff01b4035832301f52226050893f00da01ac03080a5015e259443c80fb0e8a0c9c40883b912f109ee86280a11a06265422c89170d5a25a4640893f1236214c444827a990301b40358c8084f733d44be8d03132a116448b86a9133a3fc461a86ad12d2431449f806119fe02a400b88790e8a09ec408825d03dd33fe4b880a100da01ac4b280b501f6051409e83271a4225e261acd03132a116448b86a9133a431467a897d127e018448d80b30162430c7818ff115c60f0e1e187451021245e8628cf512fa264448b80a100da01ac21e855f19fe01e44b680f512ca02ac4b882a50fae1f8c5ad89a112ea065c80544599a06265422c86531889116667a897d1a06265486280a1186a42f44c890c308b2245e48b8980a1970cc407d491780aa014c02b803d0fc239742a6891688b3028449f806d00d6018448d843d0af2156c2af845708b201e40938ebf01ea259405580cb12e212543e884e50d4606f40ea8969209207b285ecc851d06340c4ca90c5014230d402a805300ae19dc33c842d032e43247648cff130242f4633c07918cd33fe036806b0abe01e40448cfea19306c433c4c3580da01ac61a50c7818a03ea352c7bb0d494316861857aa1830c7400b80d2a16f0c4c6834ef18fa21f1a67ad0c30af6340c7788cf5216d320617c831d190133d605089950d6625a4861899100e201b403590c112ca03d4862842d19e9431603c805500a6015c2af8981012a328476450c181422654861807100d602ac4b88b7509761f7c4cc849b218220441d48900a1831f443298733170542de861807100d62dd42604ef19a062654038806b0d56130422b807100da15e42fb8ec78c86263261ac2f901f630d44b24d03927e01c403580611236430c77890c1186225f4681898118f215e422b846708d23334260842d0d721ad42af8969133a3afc39e8811028a3b1a681c6810aea340c35a8449133a33345f54ef1900e15d4038806d00a6015c2cd859f130226344be90b713223bc43178642a187263403685f700e2190a860c991131a42de85b8f26a17f00ec01e8803172a2adc1c48ed6a17b15b402a805300ae153485dc7e11cb942e6403857500ae014c03680710c8618bc2cd85a30b3e26044b2897d0a9a42e45c8896ca173201c02b805300da01c4321862f0a9a01bc0358569085a19840cb819d12d21acc0e7820aa16f321485c897900e201b4035883d0c8626742fb873d17d6204422b8461076e25f485b84c0a173210464250b78d02196449f807100da018441e8643133a1afc2fb873d1aba2fac0f0881120aa11a41dc8051115a071a85ac31f059542ce1c490b1854e0d4a81fc7c9207d42be4068604a15b169463850a5859a0b2409a90a4a1570a9c16490a9870a0e1c02250a78552194416682c90cf219ec09a84fb214b093c02250a390be2432594c6570d9a09345948d60a143194433e509f854e423284ec7ff0ff60e345e9509b95de0e6c3ff50998ae219d416750978a7e16e4320509583a61a7a849c3d91055424641a877307ae20a25beccd316fa056c060508f948a28bc69f8a16a11b0254165508b8a7e210c32550898016002433249058fa2076c34f470186220dc48288b1d0fb20adc8148e9104762c0c2758037120a1c02843c097022d3e8e2a68fa31729421617d82d6a1071f143de908185de0bcc0ac80c2a0ff04d404c507d938e27dc4f289e91222279a83dcb3514e931be4198c6ea0f30a0443b5077885215e2839c93f00c2246c194833112e225e40598fc315c5401e79385bf20e926268038989131a31be038806d18dd401e8039073134141d64b28089185e41ce15c835d0ffd3e9e7d3855ca0e313ec227506f889e15c2836c5bd013141ae27984d6a0d3091c14f506786220ae2832c12f0229418e39986a6a0c304c4211505f86020ada82ec6530fa21a9a82dc6530f921a9a82cc65320af1f3c35350558c020eec408505390661fea828c3710fed2c0e21f8437160536be6d78570a09f2ddc23384cb085541362be85070af5412e054857b02820342582c8411cb1079e32f819b20961e440f380d701a6048c0528b04a097412c09180d101ae02940f388570f1223a481e504b806e21b447688570a520294280857ca093066c5824c17862a305c3f983150112157c21b843f182e0aec7e3819f10ba21b447988570bea02942e78076a08f0c94176504581560342821c63709754106329876b1f7140fe3b38828a07b1414294503b906220a281cc153018540de0a98116a06b)))) (q (q (ReplayFast.packedGroup 6 0x15d431787ff06ba172c4d287fb0dc617dc79384ef130216ec2dc854d12ca25f432f8f5f0b2e3c0c37187ed127e246c01c819f0d8e1c2442b899d11c63fc426682b911e22604030891b00f202142b8886d0be610b47a544ef80e201b432385f71e4e165c2bd87ff06ba1fec3718c150b2e24fc030891b12fa16fc4b280a50112309c2af82bd086e2c0c0ce88530246218c00e80d686cf1ffc85c8c6f00e201b432386130ff61b8c793862b18ea1f241b384ef16c22da4617897112ca25b42dd82a50aa21f1a277c9910bee165c2bc8457109e40fc3b3905b037a076c1d482d712e10d9e63a87fb06ba42e4371807100da191c2fb8f270b2e1c644ce83670b7625945b484ef12f231dc2bd897101420f5448044ef8f9218ac63b8579195a25c422b828312d2131e3568ad486cf1fec38789990e32267463a90b900a6015402b8c6f1cba01c403686470c261b8c2fb8f270b2e260465185bf12fa01b40358c790af23c0c050836705f22d8460d8c2f01e625c44bc896d058e1bba1b3c45d01421f241ae893f00da01ac030805500a6246c02b8cd11d92262403c8083011603cc263907312d20d9c4ba838312f20a0c65644c79f96131c2f2843909dd33463e4835d00de01ac1c98979195a0a0c4b486ad036e0cbc1084cad995a0ffa651c9810f920d742fb85970c5601c403589650b8a41d45b486ab12da0e4c4bc8c7918ee15e44b88457097a1a8c21681d50abe25a40648c7b8506101a63ac7fb00a6015402b8c6f1cba31d4651899098eb265485c807100da191c2fb8f270b2e42ec4ca90b900e201b432385f71e4e165c63a85bf1a0931d64c08659217201c403686470c261fec37185f71e4e165c03589650b8a401c4b6865d0cbe31dc2bc842d032e00e44b8845718ea0a9425e86bf06423512622c6a70d3a07ec362489d80da01c4321803d0b72153485f906e87f701b4038827b0bee190c4208979134a0fec4c085bb172a16b4622870f1b8a259418d8985134a18ac02a805300ae1f8c4ba8349069a030c36d877d120225c42abc3b7166d0fee13d8841134a26746228979134a37141ae83fb12e20c1c1db83ff08020a041418141060e0d7432c805500a6015c3f1897507123b247e982b71d2222721fdc979134a32746e2835d0d8e196403680710bee190c2cb87ed127e018402a805300ae0e2476483111fa625942da85bf130a25f430085ff0aae203c1d483b915c221d4477889707f6101c1418969065237a462b43fb87f6059c3c4803100661c12407c93f00c20ffc2008fc904fa3b722abc5ff0c0224fc030880f0e8a10047e48edc84f721044bc89a500aa014c02b8ec713223f9c1d483b9076e0ec41dd897112ea1f7c4cc870f1b8a0d741c48ec9062231ec6688981018e18ac49f806100aa014c02b87e105720adc72e81970cfa10b413d85970b6a16fc2ad898512fa155c7f88e5484f701c4036827b0c853346038806d00aa014c02b85bb19a131ee02a805300ae25947e989810fc20ae472e80790a9a15b45e1898518f626542cb90bb8b7234127f3c9a51d8e264431587df102226643f187330e1e33044ba427b8c1209ec4c24ec7908225e44ce805500a6015c76385970c623f9c4b88307076e0f0c40887e10e7a1d0c16c8e5d132a028485d8965015626142d985ad0a9e1f3c4be89810b2a10f460a84570f02122a85dc597127e018448d85b50b7e26144be80b301623c0c5714fe7933a3b1c2cb8659108225e449f806105a63f9c4c290bb07720eec86980c70b7e16ec4be89811fe231e421e88790abe222c75f80b4a1a70ea44c290d312fa31ec5ce899498f731ec48050d392ca165c2dc898118f215e405080a512f20ec44ba83bb07720ea449f80611236202c86987d11f262652869c97905560bdc17881bd0d0e26540ea89690676434663990c58712319285dc597133a18ac40887330e7a15e42bd899508ae1f4434e86a7037a07544b486c506320a0c2df840503de03344b24fe79d8e21044bc85b50b6616b44b2897d13020c6c7f38811187230527f3c7d30c5601540298057076225d415587e11af63972763c07100da0154029805719a3190c13d8ccf930a182485d462ba1a618ac3288991199e268466889a51d8e1b8c42890c49d8f19444c890d90c5718ac763898d0c264342763c07100da3b1a7ddc4ed0ab518ae32889910c56260449f8061123626142cd8b7721ba25f45ad8c15087a1184618823b0ab6157c342868b0afa3f9c093825f1f75437602b868108fa19444c8862b007a114c038806b097643143288991199e268486e87fb0dc61c2442750dd907a2632862d0c51339436e11b83fea1b3197c32b80389c0320cc3ff4c398dc61e0c401835d07fd18ae32b862a90b71b8c397ceed10051a2617b81fb05e118ae4cc8689007a194461c844f00e201ac86c89850c56130422b8473132a1cbc659899c8e5f194401e8c39089e1a24038806b098211cc4ca8457199e2684038806f0e5e1a144d2873310621eda315d0d9130a26643e086510d1200f461c844f085a1eec24d858b10b61aec4b48689187210b43288991199e268402980570cba1984371819d0ff6200c428896d107a18ac1c48e00a1b326643448c39085a19444c88ccf134209ec4d2885b192e214242dc65110b62642344c651187200f4344844ea1af1c245b64c398ca2) (q (ReplayFast.packedGroup 6 0x10144ba882e91131f244038039134224fc3028d0311ee20bc1d48b3080c313bc4ca87c900de2b5401c89a105c62d8441b899d00da01ac03890cd0c8616fc4be85e70bda17bc41d8979100e031c31580611236222439988e3105e0ea44c4893f166223dc302857908ae1a745b4885d1136059c201840512eb0d94183897507be25c25b4c3730df630541ff899106321ab44b44b3180722684030891b112e30f40b38373080524fe49f80611236266613e9078931302cc4c48970911313bc4ca87c900de2b5401c89a105c62d8441b899d00da01ac03890cd0c8616fc4be85e70bda17bc41d8979100e031c31580611236167461e886d10ba23dc432889b133215e422b845d166202cc0a2813d12e22da4141896911121ab40ea899119c61a9a5b4c7890fea100a598c7c90072268449f806102ce21d413e8d030f1220bc3fa83a9080526660a385770c0a14942498f7f0031167637d82810f1113be0378ad5007226841718b61106e2674036806b00e2433432185bf12fa179c4038461186215f40a38685127e0184471874111e10b961ef8bbe80d701bc1718b6115aa20ec4bc8837133a00e44d08b31085a13bc035859d132901ae5b4897100d625a444486b30d5a343c4be406b96d225c4036806b0506157403c80f501fa1f6468180a105ca26642be845720b52da62ba806d00d6014c1698c3489df0b8c5b08b31085a01bc56a883b12f220dc4ce80c700722684030891b0c6216fc4be87d9087210f44cc89910aba1f742778975132a1f243b3882f07520f7c4b883071f922da44b4828307fe10141b8837310da2174441889b011a059c0a08ebe96d318ac02a805300ae1ab4674869f200a3b225b0c9850b6a2ada598c55b15ab165c2cd8ab689df0b8c21684ef0b3a2ade038806d130a213e30986428b3b01b4035859b199a15742be8079014203d2277c2e3127e01b403580611236165c2da85bf130a25f4230842f0af215f42ae80a1028e01cc03c80f316ee1a2c7378ae512d20ca44b8406f85c6031c01c89a1127e01b4035806112363c9c85c85970b7e25f4277806f133a1f646788999085a10f421789910aba01e4427899508c230c42be85f70142051c039859d01e625c455b87330d1a070c5728b090a4a3b4255bc2f9133a17dc2ce8971132a18ac49f8061123620b41d48ab70dc600ec66f4ab78cee19f410086c2909f00e44d0805500a6015c3e4876719ea209a037c4ef05c63c9c2df897d0b2e213c03789950d5231c44c8406f85c63c9c2df897d0072268455b806e89df00e44d0807100da4334323406f80de01c43da86e3182a13bc4c84ab785c63c9c2df897d217225b62308c6a909f42e41718f270b7e25f4038806f19b61eda171c84f05c617dc796459d8f9a2ada171c27b134a213c17189650b3a00e44d08c7712e21f344b68ab7905626261ef8cba92db09ec4d28039219e2682478c85f11fa1812471c50b1d6d22760d882ce909f0b8c4b2859d0072268449f806100aa014c02b85f31cba1f5c3ee87d9134a25d44cc860d107625e418d8fed12da0a9c427889d12e202ac63b8f63166e41340a4887f90fe42ba44ec57500a61f3441787330ece265434381bd01860bda427c3a907be2cdc4b846ef802e0c5c59845f380723312171c2e3132217cc4c28039134201c4036805500a6015c3ed87d71cba269430488370c8626742d986f318750b8e4c289650aa600e44d0862b00aa014c02b86ef05c617cc3ed87d71cba26942a787cb107625e46558fed1d91203e01b88fc8ddf261401c89a10c56015402980570fb61f5c3ee8e5d134a25d4304854f16ba40222f9c98500722684038806d00aa014c02b86470c123202277c707184113361b88fd287f725e441d8cb485c7259417c8315063a25b44b481b7184509ee01c8c848077140c2858786807301c40368039107a20cc13d89a50bee190c01d89850b6a16b44b2898107f6264474182e287f700e441e8833134a01b4038827b0bee190c01d89850b6a25942d9897d0b5a26040f382e390060d747e984cc83cf1b8c60a403b80da01c401c8833107a09ec2fb8643134a2674420862b00aa014c01d8057007a17ec72e83fb132233240f389810b762e542dc854d0bb6113c44e85710dc61fe43698ed7156e0aa485987c707e20b8c65f82c883cf00e40368071106620f413d85f70c86165c029805500ae26944ce85ff0c0221044bc81e710060d743f1897507123b2418884ef018e203440744ef8072015c02a8053106626940f388030fc625d41c48ec906ba3f4c4b241e783ce00e40368071106620f413d85f70c862694029805500ae17ec72e83fb13221b8c3fc8c3b0b7e25942a98597127e018448d865f032e13bc61185f30ab9079e01c8833107a09ec4d2805300aa015c2fd8e5d07f62644371865f007221044bc806d00e220cc41e827b0bee190c4ce89a500a6015402b85fb1cba0fec4c886e30ff230ec2df8965063611fc2cb893f00c2246c0cb84ef0abe157421f843703ce25a42ab8971064217ce60b8ec889df01e4044896d06cf0aa416740399e4e1fec1b389a500722da44b285bf0b7625f44c086e3182a3a0c4c8403986ce2694038806d0c8e0154029805709de00e466744ef86ce269474187fa80730d9c3ff89a5007213364b68389193900e64c8807100da191c1b3805700a6) (ReplayFast.packedGroup 6 0x452608b804502aa0e2c57b51478ad215b475c842d088a024c35289f5228e0e2c4018bd315de27ec5a689f8a28f279c70c811907da20cc75a4e5785f20b3472640398072395a852c039214942ae01c90aaa13700e484d509d80724272853c039214d2c1601c8b049f1f00e47c74f9180723e425d7c039175d3e5e01c8f969e4b00e47924f7580723dd21f6c03907d939fe01c8e7e9c6700e47194e59807239626cfc0391b3d38ae01c8e2a8e3b00e438e4d4f8072353a6b0c0391ac1370601c8dc09a5f00e46974bd380722f4a569c03915a50e5601c83948e4300e43904b2180722c8257ac03915e9008601c8020804700e40114afd80722bf2022c03900892c8e01c8b2295df00e45774b2f80722cba8a2c2b70576198409284eb10d9450e0cf865f047a0ada8a0c6af0ebe44fe23886a0a27b2a2489dc7e11569321e1948c86a2731c2436e51378f8a2b4266ec59f19b944d62a582ab0f962eb430985ad017e20bc2c5851d19024464137835b025e045a899c3291cd144c61878f5ea25f20dc6de512d9052341417b512b807206dc7c0867b09f64292894cab3076e290a893c6131b7a339c13a83e91fce053c2c984a10c91449601c86131b7a339c1f18afd0182164a854c03921513816048832d1c09448e440889880bf00e4414882717c205741f2805ea24300e457786daa23f162c2ca85b7018137e601c87d105e61a8c6fc869ea23b06dc166511b8a32153c2ed511987c20d4c137882e9b8705746e151178ada15c42dc844ea22b0edc4085113a2222ad43ed8a8aa2231f5c3f08a88a21f2ac4886c7d71565442e153910984520d62883c7bb10421b62882cb7722070eac880c30719bd43fe01c87570cae38aa87ec03921361fea87dc6510ced43e628a84d6a1ef00e42698045021e17725b9c6b316e543d60d58e2ea1e71dcc41750f182a60452877c7df13fd43b60988178a1d7057486c50e98fc227fa68ac5a51a29439e355869ea1cb04ac32350e382220d62870c2210db5437e237858a9a1f1aec68750dd8616279286cc1550bb9434e3f289f89cbf397c04650cf8fd2279a866c74119c542fe443889e8103020403b50bb8386068285cc37305020ffa029c37500a61fda857cc3d1f8621d2851c1770c9141e63ec89f8a0eb185c839c763104d41be00f84baa0b71f8c4f350498fbe27e21e0c15d0c8d0b7e1e082dea0631f5c4ff5019847e0a6a31bc0390c6e05d46e087b4a013073c106500784960d4a594c03909a604445948044a00b28b45138cff13953fb6513819d13953f9e0ac83e89f7b28b43798a269f2700e44158df9104d3dde53289f7147e13344de4f4b94c2179c53f4f2d8a1a13c42a24f278742176a77ec0bb0b1d3b460e882ee9d8f084c3704eb787ca39ba741c6251ceb1db44134e6f8ede20a272ac2750ef138b623e8d929bf3056457e4d2b832e366a689c01f0421343e00f820e9a0b09cc6404d03817e163a5cbc039172d33fe3798ca48aaf0c142ab42ff85fe2cda3bbc6f11f311a9601c812d00891a8635286a08eeb1dd402e877699eb00248244b0380122c0a671c0131f25336e0088e6e99b31f0c6fc4cd1926a39d2667c30d1a55333638d8cd897c31f2c5f04cc98caa38b2662c657197932ee3b3905a996b1f4c80c4cad864a3ef2651c2ab1eed327628a8478990b19ac8384b7996f2320601c805e97b700e45ed4c75803607c2638c7cd0f8d31be42587fe98af0c7c1ea82ee98770f0416b4c3586e230be17d82b6984f0edc611c1c32109308662f82b698370d7482f4c1790961fea5fbc7cb0a961f1a5dfc3112061005e00b831703e12ece3e682ab07be0bba5b4c2a50fa602f419182f296c3061436d4b3183561b0a56ac095156f0cbc16649a586ba1fda4d0c4491b6526763e487c6932b0edc8424991847208d40f448bf871218aa1bdc8bf06f526365ec84ba931316f42b6498580f20b424c0c095059d21a62a7886892fb07341034979865e16f404a8dcc92eb1d5c41c83cf1051021e043855c92e31d041424969906a0fa24b2d0a30ea524fe372878691130f545d948498f921d745fb462b98ca197a2d0cc650cb9100e24480d684f708e432f4071855601be2a787d30f8d01b637b8c3c80c31cdc639405790921ed202ac7090ff500f645581c8807326340378039134201b40388061130200f44be85b919fd00f601c89a1007a32ea029c123080100f601e827b134a222402984030f92315a029c061130200e44d0805500a6015c2a68c80880718ac64a403d80722684610803d080600e44d08837196913be4838c3c87f71f4c689403d80c22604399803d07f60fd427789a5055e1682444c061130226142d68ab68b4318ac2d087c70f96261201ec057007a153426b8cae8b43100c03089810c5601c403687c7165a1f3440a899512e2190c23085bb0b4225922f9cefd057113be2018039100e211a1fdc40300720fec4d0440380722684038806d0c8e100c3068cb48807014c02a80570be63972171c1450af501be13d89a480c300e44d08061196901ae2f684390ab5018617180c700722684315807100da01bc41b883b133a25e456a8b6100d617bc2f385ed219a190c27789950f92018463c857d209a115c44481490282100c1418969127e1a8c35386ad19c6264249fc1bd03aa25c448dc30705b9100e3e48d030806))) (q (q (ReplayFast.packedGroup 6 0x1f1c2a7925f095e12ac35586b9088e190c0ef8161032a0d1c10e8045026205cc1678d2124c2291450b8aa718462782930ce4f23ba28d451b89af140616a404490449a4327944f489fb138e0c24690525f8ce61944157844d09e613dc2ef852106a211ec92ec6990329494631092510692177c7d183a0a4a318849288bdf0d7e1af492d8621055e3e8c2a6844506a204442ed80450a32069c41382510f7607dc0ca525b885a0e846629259a4a6380c92bc7d90cba2a6a5efc7c917bd4946310881b24a249562ed854d08a6114427b849b0a41494640b83cf109a1884157805b075210b426784d50a1a0e842278fa30a9a16e477983510f8e190c87686a5012a06240b0825104f2493c928925395622ab45a68a9ea4a3380c7be8a3d06221012927c9fb13f22d344fa524d899e492e8aa8846a4930e3402252478c1e053c32152458952490e27b844ca4831f3c2c8523f822204d41ac523d95ca0b5a715c04509a638aa871d0a921c548ee0ac815306b548e613883f0a46f054c0625235954e179c54152339086428a918c59b152e0efe3048a7c877b0ef41df8ae0a45f06dc19582d0a45b0aa415789ff06d628c2915c7c10c9a16442c7851b08f148a630a92278c2232027a9c8431ea5489614683d10849402e153900aa44715347d18def0bc1488690e83010a9a1dfc1ae85f308960e54523884b18ba0ae47fd807901923bcc90fc5bb138948762a687ff0ff61c3c5d7812f026a3e8c2f08def0ae1486e3ac875b190148663da87af04c608fc35b829aa01306a480452178b723ae28ecc64d039e476290ac64d0d5a484e0d58b58a42310b4674520f83660b42906cced0b1e11d405d8c80a417231c1e352098d4e1a8432686c4820b1934356869e8207040c0824e6b863239aa8d2c4732349481e3ee8a00a407189c9015205906245da901c625190148063768ca4a3fb0f9c30c882ea3f702e419d4b97a3f6017e312805f103a20645cb82ad03ba0bdc2c48cc880bf47f402f51ff87ca32028fed1fb0c4a1dcc5cb51fba3f620bc8f08900a3f70f941f391bca3f320ac8fbc3e523eb0f9c64051f38226320281dc7652075437e2d790dea3e3074417651ef8ae203742b451ed8c6215a28f1c32923c547ae359913ea3d3185c7e651e7851a081a89fc771227d479635984731629478e1f380b905d9478605f919ea3bf16a42d289b0a05b0f9c81651dd86e210028edc3db07ba3202263c64d098d476635686a2a3af0f241aa51d5872a20028e9c6e518e547463fd91751ea1473e28f91cd82ba09d46404eaf82ca3aba8e5c42d169947261e983d11901471e32a86a68ec31dac3b48c808ebf1d7c3b08c80a38b228c43651c3817e0f9c48051c1854a0c846ad51bf8dce31ca8dec1db0caa32043b88ddea37704cc0bc51b9854a0c846c451b78dce1e228b9c76522e514ae248852b092946d6107820d048a0a7a8d9c76d105d46c615283211da146be022844b0ad146b602081310a86190a8d5c7d914a933ee18e8cfaa3531f7451051a7848a0a728d2c6b30d41468e2dd856ca3430f94177519f8ee21dcc640519d909a209a8cdc0250b8203e28ccc46f0b2518f601280f901e618f42e050f78c1e43da8cbc75b051e1eca8cac18d030e082a794cfcb1e5139a669d9173105136260ea87d105e5164e6c48592983316fc15287d316d202f47348d4318322f6a8c9c7ab0f3e09428c8c391071e01128c7c0930089462e8c585dca31b15345ca918b8bb604442698044a17f0dc480783ff056e40040f181c9217e068a8c4c7c103161b826dfc38b1b7d461e4198dbca30b0c8415290a4a307460c4d783071355460e18d830b140546064df831b14813de63258f790c8145fe3f387e51445420e0e69082a2fb0904115517b8fa20f9487949a18f8226828bcc1a9059145de3ff87fb22eb1c7c7c84e618d3e398435151738ec632028b8c021097545be1128c80a2db057430b916b87ae32028b4ca7d22cf1f7c53b51658f8a06b41cc82ce9657152c2a68a6f16561fa45105163831608ac02e8e2f22c31a9c34f86ab08ed457e3de915d8ee620a28adc1db039a1b0a718d15b07320e6c718515b9ca245665d788029ca31f1404b82ce9657152c2a68a6f16561f6c53d4b9387020dfc0224b2b9726152c5958a731ca229c28abc7c10cfa112c8aac803213f0e341c580449ca320cc71cc7ff0ff60e345d74b938a9615345c98a6e9c631f040228baf1c612cae2a5854d14de2cac5c9c7e114f92cae2a5915714f645442a5915714f645542a687c50f7a1f0453c8b2b0dc61b9453b86db198a1ccc3b7876d1ca22e4c6408687103606f41a9835b216606541ae815313de065c17b905f14112cae2a591550f8a455c53d854d0f7a2cac1a9835b071a38e4415883314e12cae8aa854b07be28241d487c5213e1f045954b1f963e0b5a8abc54b0a9a1f6c53751558a961534537822922a71f9453b5151906242728a7c2c9194e0b3a8a6c83d2139452e3de87c10ee220bc28d86a69ed31ef430b8f68a13f152c8a58a090602427c4f7514b85f2152c3e287bd229627bc189831113a628dc0e683c905dd452e17c854b0f8a1ef48a582ef21060f2404a8a37226e0c644e9514b85f2060c0e68bf913a60c6451b509f85f20c1c1858a37136a0df484f50db847a436a7ffc2391ffd451e4f985bd228d) (ReplayFast.packedGroup 6 0x210435f81a91a914b067069286a57f210c3da5231a46229b295ec1150bbe32041338275103a1ed43fd9258a577114422686510ce6010427982bf857e31b60ae81550bbd0afe6408bdb022a09b42f087c5032907de15f8c6d03ee12bc02d854d1f4615b495bc12d022907de02d82bf00ba07dc1f982ad18da153495b86510ce64ae495d861b0a2e147c36c8fa32526045401f822aa57715346f1854d00b601741f9865125720ab47d187c7022a1f4c01f822b25254ae61568ef0a56f016c15f8c6d089e010408a8fa2a56706a40ca528994fa2aa45f48a5a83ef31b42a682bf00ba016c3108aed0bb63e8c26785150a32045401f812d025e04ac115880303ee49ae257856c881f197451341f78a9a10b422786510ce615b42cb928925664ad436181f70f7e0634156882707d2104c2078207002a4adc714926aa56f2a9452b8b6f14f107de3e381950f9a205c0fd81f7084e0fa295ac7c90d4e06343e352b38ca21adc35492a90f7e0ab4413883907d14aa63e381950f9a077a944c86917ee16c4690c2ad018131b615f805d00b631b432886731a42133c26a85190a1a145c22684af0d561ae435a92a907de4a8c9448641082a190a958c54f0fa6162a954d2a920a64abe7148a2f0fce2ab2956c9db145228fc73289f6a5571cd48df52a987524aa44018f9116fe0fa4156917d032a06f45498a8f161a29044fc89dd1cca28aa954d19d254f38a4952cab1155a278450b8aa7253b1cd4648528d94d227ec56689c0a33b1f341ea919ca4fb153c6764d21857e31b402d805d1a420fcc1f786730ca249f494e860b0a3e1b64946844725124a8e1ca8802a543464494fc31f05914a36156844d22b64a3294ec05b0bbe0454020812f0256113425784ab0c86200c94dca97252b38343f18a2ea52312bc24d858aa51b0654021822aa4fb016c15f805d1a420fbc63686510d6a1c842268041008604542ef860b0a3e38ac9444e1f94aa30c453b4d21857e016c31082eb022a0104097812b10061134257849b0956190c290876d1c522a52636c2bf00ba016c1d084530082045417583ef0bbe182c28f8c9f2512200c20687fa85d718842ef42bf80ba0abc69082bf1f4615341a88c6d0ca219cc35b86a9032a1f1c17581de9c2b198470a89f9033a2772636c2bf1f460d24401927d0a2e33142168d2118da387a942c7d725094a2e196908ca4fb348415f8fa3069231b42a685db09aa10b44018e1fa536387c55a526395361d1c54c4c6d9f4604442a6805b0c424a5c26785150a1a113c25784b30d7633b4636925f906e1902636c3df008a0f3c0be856d194e431c76b81ad21550afe9458d2118da4a4435a844d09e6331427b80410d521adc3398651055e01741d4926324fa177c92f835106921ccc3cb8195251a077c1e482bf0c8e058494a929ba4724a1294acab5148e27fc72791dc857f06f454b82bf25314a4635a86210ec649f492f4c6d98da4a2e30584c8a4ab4a2c4ff4c6d9a420e8494b842d08a6010402184f708a21abc35d8c6d0f82331493185df24aa0d441a487332522065c94a5291855e4a340ca81bd25221a1c94cc7d7154d4a469488ab4a52f18843b1925498db33142f085db0692186c30586210a3e31b294ad2390cc22a7a945c9e319422a82636c2af00ba200c02b83c925161f54636928ca51748e494540578536015a949c7c7032a0bac3ea529193c62a8470e928f994a27fa946c05d00b60b24167809b1eda0c8c1f8528b953e278465089fc857f0afc3468a5508c229da940caa508c2295a926c1df032948e63eb910d8fb22aba690cd21055e016c88686510ce649347d1854d0892112c1a8834902221f1c0ca80450d2e456c91c825105261b0a926cd21249a145c3058cc524ff49cc944524da21a3484931927f095e126c25586ab250213549269289a5064a1e55a92858fbe2ab2941c7d7152d4a0666287750a4149fe93e86730ca23484157844d24be13cc66285df0eea0d443498194a4fb19cc32882af00ba153c1fd87c70bb617743e784cf06a211340ca86b903bd49363208643082a4932886cd21221a3e8c1a4927f09aa200c216927c93bf277c54e8ca513f549fe8868fa30692200c690842d198a49f692987d71c3d49ee34b8194a21b10b41d08cc5221a182c938527390061fec1c1884aa4e349c4549510d885a34841d0845108a612bc88687c1198a13dc15792630bbe49541a887750d2606540cb92730c82190c20a8846a4f32ac45568c69153d443666285db0bc2182c1a48803221a494a93bc2c9059e49d6197809aa4e749c43308a9ca21b4434938ca8d169a2a42937ca7314f22d3453b5269937e2d344dd4d218c423484931d251099e4552928c5df0692200a5d0c7c90caa2e82690c2af24a219443398d211f461534224844b06a20d24088899d0d86065402281f704a1348692886730ca218841ef82af00ba016c6908bdf24c61ae40ef819506a2177c2ee85191fbd498e3398651079e0f7c15783a9089a1b0c02084f309ee33142ed85df0a9e0d441a480c5032a06f40fd81fd0592027c931864702c24994934926d956249ae53d8a59154e37c4556526995864774933ca37148628cc51f8df1148149964fb89ef13f627e46f889eaa4c7170407c918305ae2832930d07913f9348633986510c420f3c1ef82af00ba0ea440d884d102e)) (q (ReplayFast.packedGroup 6 0x4ee69578d1d0d8a1afc25793b3088a10b42b6938f0d1e1d9c70893b79d4e3be47de8a271fda19929dac6530f9e4d6c30f87610db6062c35353b38ca6375c1d086df1dbe45ba9d8c5df0c86052c08a53af99024eb60e882ef27570bdc19480c2a75320bc73e85daa74f380c21683a10bb618349d2c65d15194e8e0d982c8a73718246755371908e191c0a58178a6ab2b249274e7d8a3237ba707c7e325d134769b88d1d1c1e4e6c9aa86bb008213cc73e9376a74328c45238a19273f0eac1a24e0f8f82153402a83a11c1d4e6e9b89387095e347402a872110061e5c9cd84451de63e4409a8e9307394e7650d83b714014e6e1d08c9e9a3b4dc468e87c10a9a11441d086d90dbe383c3ab875922de4a6c30793789a3b347499553998cae45bc36d533f8cae4cfa9cbc10f272b3a4c022539382a6062c17b53918bb64df42f053879e1a1b043aa8c889a3b4dc43ab81f715da4e1c2558d1d107220b43da862320330a446404d1da70e1aec25584af26e21d5c68e87bb0db21b6c26983a10ada4e3c40a87b504c640629c7c5dd1d261a9268ed3710eae4e3c3e18d1ca71f30049b8538da56e0b3a9c3c1f726e24e1c9bb85f70c1a18749c5cac11ee64e2653d8aa7186229629c3c6af0ca640fc7868e0ea6e34dc496d53858f8a1ef417b82ef27070c8c705538185de075c640537fa4463bcc9bec157256d4da62ed9369074126d64da859f13614dee52c8aa715ce29ea9bcc4af0956190271dca0f1c7619729bbcf0d0bb54dd651783b114894dce0ce89fca6e32144957536f85221ed29b6c62126d7188c6404d77a3224a2c6bb8422a64b28bc4f08a17148a0c241d59324a6d3176c98b805b1bdd4d9e0c98c81031e1d9441487ab04ed4d9641892aea6c70eac51e5361a6c21cf439b8aa2a6c32a943a38aaaa6bf182c290535d969a299a9adc7cf0b154d661558ef0a6af2a845598cc315694d5635b86bb089d4d4e3e78c94a6a30884953530b95821f7c985534f8cae32529a6c61b19014d2e30e927d15fa339a9a4c2af1339374e310876d1ba549f630e927ca6370a9c98d534789aa1df29a2ca7d26871f5c53d53418e6a31ca75ecebd14f94cfe10f86dea67b1f7450f533b87b2320299cc30916694cde50f87e314d94cd619092f2a5430a9495053338b52166c4da5331906a2b4a997c3230591428e41d90a2a65b0c8c979532b9c1a3a9a6f0c21f1902195c6f053298eda3202993c36b06ca27a2992ca17154e2cd44f053238fba289a990c7cd19314c7e5358a7b263b166c2ad43479b8a0e2c1c68347008a13cc36f531ba1520b3a36ec6d90dba1f041a885e0a6332bb464053178a9a176c2ee8f0d256e49aa98ac2f926261f8c15c89e6a6270ae44ff5311944e1f8c550530f944e1f7454f530d955e296c5598aa91be229f267bca5b13c62aa453e8cf713894c2e52a89dd154629dc67b89bea61328c43ee8ab4a21b443455a4415882a1902983c59f0b362922758ceb113fd4c16279844ca6072ab45538b0d15613a9e7538a2ea0f7282483d89d29d7b1f8c5104cf788c233da48ecebd12394c065108ded13594bfe77c8a30a5fb27f497dc35f1fa54be63ef8a40a5ef01741f452f583862fa2979c2a505993fb67f689e6a5e30c0415c52ef94320c044ff52ed893611da975c7dd14594ba65158a27169a28b2973c32f05954b9625584f70a812b2655d8ac8a5c70a945c052e1825e43c296dcf0125971f8c3ef8a2a9e033c0451852c1832e081a8e3c7cf238d4946216925888ab29542d28a6687a712ac27b8454857f126c22841f783ee0f4c96e8c8125b60afc1e992230692200c0fb92dd25950afe0fb83d325ba320413682750a9a494432886730892112c36d8def2446176c15f812f10062f6c640826d0ca206543df82750db64b041338275103a183430e854108ee1ed466492df9c5249b296ec15d02aa2e5296ac2831479380e70192d5153d494692892db8cae4b0a928c05907a615349118115256e0104935844e87a707dc1e992510ca219cc96792d91902044c0ae85df1bde134c114844d0db61aac35a877ca5b30abc13892d784460652967c3e124c70f8c640525187a607dc2168453074211440218cc524a205746408bdb07c24b3c93152d5955a1b94558526382ba32041f0822317b617dc66282af07524b445fa92d5032a065c0dd86bb25a619849318810a5ab1f0440183490bc14b4e5508aaf169a2aca968ccc5254d4b3e11182af0caa1acc0ca81bb259b2fd49535251998a49442ef8113259732041f092a6a57b1f7c54d52bb908e1902953d239250d0f4e1e987c10cd2114c1d08041248f39f42ed43d383ee4aec25584b3095e4af433986ab0d72111c35a92a71bde4b0c640924702ba4b0c64081550bba4b2c1e982f525464a6a1e9c3d310961fec94d52cb8f8a4b0c640814f02b20ea48fb83d903be065410f86d7008a3f7c42688031f220d7409a907d01ea4b2672782b9151e4b240448a07166a2742964c9a7166a26aa963ca1f1fa626b2961c27504da1b6a953c2bf258605748e78c8117b61b6413681950f8a0ab42f0812f10064a9a962c9e313fe0c4c4f18aa9166a2862961c5df021e32045ed826d032a1f142ed52bd83ee4aec255849b085a114c1d08c6d00820afc640811504ea177c36c92bd0bc21ef42a78cc90c5a4b0440187fb107a) (ReplayFast.packedGroup 6 0x103c339866903ee407c9f886d90ba620ba9f8d3e119014fbe2078b6f20a615343e287bd10060d7442893310cd207dc3119163105e365c9f793050dbe177c10980ff27264e7e5128a3b273e28329f7c54f00b215343e2880306ba19cc33481f7085a1ae42238f9127da1b7c0ca85d903be393c97480b902be05849dfc9d7152631ec51d52e995724ba211bc78f046e1e1a974ca6113e62b344dc4b6f881e19cc33481f725d2016431193eb22c6365c5b787bd0f8a153c415882f0e66347441d93bf095e12ac35c84470c860a849f6816102d205340ca804503be0944178835d05f24fbc55889e118f62912999d33314ba168c4d953ef8fba272c5168c7b14354efe9df937aa7db1b5c10f85df2793043c0224d1da6022a525b7c1f725d2188c20793eb22c6365c02c805b0ce619a47ed85dd09e6052c9cb87330dae2dbc3df87cb1026065495481bd0d72150c3238a950fba28745148a2108c21a325b7d2e90c4617740878fdb09e601140fb840f27d6458c9cb873302a6052c6cb805b0cd210b43e3882b1c220ab468e84490d8611e42a1886916de20ec32185bb277e28bc53d8a45142e270c8c18adca77f1f7450e8a2915ce28825b7cac1109a2dbc9df4d1d885a4c1468e809f095e12cc25580f50c8637ec9e493ed13e60dac51253ed8fba4f5a8b1c62300b2016c33986691bde176c3de87c50a9a153c41787790d561a4c22681950086458a9f5c62300b607dc80d87bd1fb617742798def0eae4e5a9f4ca05142a28445098df114114f9e3ab882c96df00549808aa714f62dbc52c40f3866603ca83dca21141228dc1d5907aa79b04ac08a52e983ee4ba43de92af203e4f329f0c7c51c5d4ba69578aed27c24ba440f9398a0c304d483052e995da4ba44099398a7c34abc57693e127c62bb40fb929b105d4f8657681f7253620a2980c7dd14494ba657681f7105a4a6e3b78c80a5234c149ee8c809bff37bc73e86211059347630e87cb0bb64a44982440f9a3a103c6ff854d0ff6200c229845107a60e841ae8041095e12cc980929b25d2212c1c984170836027c07e8ef927af4b1c4f352e9a60201642078dff0f8215341d092e90dbe06140c582130db20f4c229804108a212bc94d84b309ba200c1ae82bf0a9e1f143de8d1d03ee10b431193b716fe177c35f8d4920d203fc9c981e10562081c17c832f157224743998a25068a4ecc9b493b91e5e4f1c9b18a0ea78f198432e86f7238b47140d053b994860eac50a53b3a772281a9b4c55f024e156a974cdff0a9a114c98087c50f7a1f0468e92db00b2010c115805b03ee10b4311882f0ef21a4c0ca819726d24ba296ad2d513b14da633087e715354c066ff854d08a601041d087c126021b649ef86dea60337fc2a683a108a6010408a85df1a3a10b4980860d1c1d4c0668e842d1c1e103c6ff854d0742114c02081150bbe17dc22884b3095e200c3fd82bf0a9e1f143de8d1d03ee10b43108b7f103205f46a48f832602026c1629381218d4c0635f8ab924de15ec05080f50d124c045068c7727c13e0e6648c809bff103c68e8dff00b63b7c6f784d31e1a200c1ca84af09561fec9b4884b0c1e3e0c2ee5369881e37fc76f83a11e1a12bc779807900b637bc269880306ba12cc7c886230bba052c0a98ed7228e03ec17c82b8a62b02c46714dff881e34749b493b327ae37fc40187fb262e0d74318860b1de601e49c8813509a63c340228f910966091c12593c70d7e4e646829315040d4f1e6ff936927664c5c30593c719014f9698087e314fa29b450c8fa913894c069808a00a7674da42078d1d27661af42578dff088a3bcc3fd931725464adc4258fa327c720649cc53b9875628d29daca371bda26ba9d9d3691a3a07dc6eb93b327721b1498b84af09364ed49db862c9bff114c1d080411bfd4d769ae8a62a7c31f9c4df53699a3a10b49b48e0f9c1e4b4a9d8ca0f14262d3450a5369881e4da43108def0bc241944014dd38ee63322207cd1d03ee10b49578dd30f821534229845107a60e8402084af09661b6436f93dd27be103c94dc60f2761103e02d81850a9e15343e287bd15724a6c35f877d0c4620ac2ef884d0296054c207809f01360cac07d440f81ea103c19582cca5371d9c94d53df822a45bc28f85dea7bb1b6413786dea78f1dac9cc4dd39a3a374c9eb93c6a7b70c0418a89aaa7b31f8c51353d78c1a4ddc2ed85dd095e12ac1d0864302964c5a9ead3d10e7a4f4e3f18a2ca7a31f8c5144dd39a3a374c9e35395834e081a793c21b279d374e68e92af272a4ee435e849b0956374c793862327994f3e0e58194a5e3285497889faa79b32049e5c76f2731103e20793c994d627f456689c29e4f347479393c7885a103c75353c5834e06529e1c0590ef94eee9dd87f6a7831dbc10d86daa77f0a4c0c881a7031a094420b8206a77b06540de938f8d0e2a9c34390cb8fba28a2793d2af0bba176c9ca93b91a3a1af42578f27088a12cc0fb842d0ada4c5c9c786a50e661b5c36a81a721961efc0ca81bd081e1a1c553440f881e4eee3ee8fbc881f1f7420750cb82a6052c708882b1dae432c42653b98d663c3422793770bc2010470c53b7a776365e3e48d96a72b4abc68e86c50d7e12bc24d93b3088a07dc21693b927764edc2b68e11012e1a3c9ca53bb8ca6375c81f8623103232ec36d826b1901))))) (q (q (q (ReplayFast.packedGroup 6 0x182ca1dc2a70352320411181cb051e0d4c1628206a6a315342b69439012e0a9c255844524be42a4022935106a550e69668097054e4f7e35e93a7888a3722966c0971ed30a9c2258dc9a15230de57b804481e307dc20793df054e2fd46e484af248a114422686690ce601040218c370b064b3435486ad0b821714151942d1ed2211c15380f12872191a078c0e901e230327b4cf6913394b3620782a703ee4f7c6e484af08a219a42c192cd0b81160e2a785830bb54b360fb840f27be372425784510ce610b49d38cc5285e4b32a19c2cf01de0b22a17c60d20364fee3de85daa74f504c2e28bf50b2e0a9c3618ab700f233149d353f59902072c96b53a7a7f61f642af8a6aa6cf044c31193f49b93103c0fb93df17ea37249684e858fae2a7a6e4ce8508a24d9c357840f17ea50bc2298041057e07dc9ef82a7085a4edc70193a70f822a346e48c37032e1992a17ce8508a24d9c3578453008601042078bf503ee4f7ca16942f286650ec153837d06a6061461b543b8d661abc151884726f250e63059437854e195464081d9044609dc1ad868f0baa1f1aa19cf69274d50be20781f727be33129b3c40f17ea07dc9ef8cc526ce4a9aa15cc8125ae38bc13287b4a85332040eb92d6a6cf3a140fb840f27be10b4a15942f07a60a9c94b93eb2852176ca1a819728661eec9b354358cc22a32a19cc810eca0a9c96b82650f6a50c640a87c6a85f50ac74284530082103c5fa81f727be1afc66292a703520a9c9d387bd186e49dc426936b105617541ad542b9d0a103c5fa83d303ee4f7ca15925f25a150ae20781f727be3a14229804117ea0f4c21686bf28564b42a16c1130c1e177aa15d41317ea0a9c30685df0c861904089883b02f233140d48e03156e01e432e8a6314e64fc62cd855ea6d70d3411193f505d64daa90cc7d915453a16339840f03ee4f7c5fa92191d0a331415393df0cd21aac2268673008230dc6e492a6a743153c339866925da457a96bd2d71901457e3de93f11f0537263e4899d1ed221346e4882b22be1dc49b54f698f9218347b485df21e647ca90cc673081e07dc9ef8bf5054e4e8435a844d008230dc90c92d0986f0a9c1be8f6d186d48669f586b5089a13dc3398669081e07dca1487c70bb6207c31088150f6a48646408265032950a63de901b0c42509e2ea8b531901497e306925e9c571d5c71553a1881e2fd40fb93df27424b42a05c6d927ba1df29d0c40f03ee4f7c5fa93a1089a010427b940b284b3314a11ca9128431f6454a540b83ee4f7c3618673054e49dc6c28bf50cd210b430685df0c86044c1a681790dbe2adc03c93fb0fb229ac52c85a50abd4fee53384550abd4e8633982a7088e42a49d053df854e13cc1d090a90ce64e861a98bcf263608743524ca1944e32844e552c783ba0bba956c54d2722488c6f7929180b64ada910ca311552278c52389111431401680289e6a3372a644ed8a3f122a27da8b1c0b919013be610f82509b9f1f744e58a29192228024d5c54f1441160e2c187c6881f26ac96d92ad1bae103c35686a91356458c3fd88031b9e0d7433481f72442212c9518393072e105c279844b0db21b7c9488ef903221a3ca0289e7013e35ec8cd92c6a443200c1ae87fb10824e842a6844b1f22488495c92c8a44315345188ab313fe488495c8a18a743375c98293fb25221b7c30782130bbe03fc9d092c98fc6272c5168a1b14020edc73552ad881e26ac8b187fb1006373c334842d255a1adc9ef844b0a9a1fec40183951096408423c92c91f220d74a0587e3143a28a45168b9d1441502e5598aa914b629f44ff93f9148e167c23082b900f23bcc248848b0b76271406784070f0a1a12956c7fb1006373c361883d1df228926e7c35d0fda10b42e584af093612ac22486ab0d72111c35a8f91072a212c97093371b9e4f4c58b873d28164ab258bd3d31c9e1f8c4e58a2113ce286c2cd931d159a4da414190551efe101c7e58167162e17d26e7ce4f266e268c49e8a3115662aa44f18a7d13fe291c732859b0abe0a0c1d783ad0106101c67181611b9e15e2a0fc7e3144950763058640a8370bbc06d82f6936b26d42d585a3149550662dd8b90a82f048c2035415822a177aa09c54f0c12176aa08cab3155e2aa44f1929d1431503e15682f69d433a845184b9b8a9e2e6aa06c7bd1dbd502e51483b1147d43c68788a2aa80b056ca025409876e286aa03c1530b2950160a985dea8071f8c50f54018fc61f5c51753ff812615b2810c4d520410a261448250a7fb45bc0ca53fb8fa2375c98292910dbe0ab4480939302b6177a9fcc9ff0622291a74cce9914854fce152832105910e9612383a4a7df287c3ee8a6aa59318242d692c8a7bf4c1422686d90dbe4f7402093df00b61df2970c6092593153c2ee92e10b25458e4d5932a96df135430585da9357103c0fb8b6f100621449f789ab22c6419457850f1943a28a45108df114592bc62ee85e10c4237ba4d5d3ef16de1fec57689ab0c464f8a4d5d3ef15da103c5b7880306ba1fec8298851266219a40fb85dd1b2e176c09784f321e201147c88241022a44840a5873310261f1c15689ab08f221a45388af1151d26ae25784b308921ae46d1907d01ea4b1c96493b327723f4c4d589a7060626ba9f7cb6f20a64fbc9f993f7944a1f9c54853f5905e39f42ef53f38f7a) (q (ReplayFast.packedGroup 6 0x4c149f48abd24ca0b6c82f82b9001e0b5c0d18079028a227c2b685971eaa21d41d982610d0e28fa0ffc40f03ee07fc6eb90410bab0abc11484519902044c1ad41ff81e2103c02b85d503fe1abc3588451089e488c02181bb055e19547b488030f8e0d3493d4f6981e217540ff86af26ee3da4953525b8cc219743769128a2bf2a6c4fc89dd1426067482f4f698d5e3c343e492970eba18749768cc926d907fe2ea80f1081e07dc7b492230226496c94586b326ee07fc93f468f8a36147c35341ff839e1954157860b1902457c11181ff04ee1a3c3e3528b855e488c08886c5088a011410e835307164a9a92dc7c92752187431092ed19021dcc7c14f698baa03c4207805708a611441d082bf00861acc76f85db03763da492d925d855e457a92dc60b24fd492e7e989bea2bf195496b81d919013da63e486211ed21f0c9a44f698caa4b5c3498f828bab03c420786690baa488c2258111008a4d249538e158716200a34bc21d03291756355840f01e219a433993050bc24d2415787c70d2e4a9c401834d0329113650a8f37139103c6207844d01e207f68a684c881e3103c2a680f1074233140fe80f10d7e103c226854d057e0e841e981f70baa49cc3ba942d26be2114640818503fe07cc13b45d5885a015c3de87c501e2153c0fe840f089a1afc401838306ba15342298041013e114425783a10f8207dc829936b26ce2ae40be835b0baa20bc3998e15032a065c1008bb3249e198482f8a0e9c2b1afc0de81fb1b9a4a343438a99169a2a8a226c54d01e20e842078cc503ee103c078844d0a9a114c021805708a21aec0dd84af00820afc1d083d3085a3854a168f689c2b2a34a1a8e1522534dcc4f04f698f8a1f047b483a710865074a15444d81e211342074c7b83fe09da226c54d24b507f62a680f108a6010c15f83a107a6114420780570d5e1acc0dd844d100607f4939942d0f82457c3058c7a889b03c42a683a1081e11349684f9d953e27846bbcca513f9113607881fd80ae1534229804308a21acc0dd82bf0742103c0fb93b703f903c622680f0986f44a450a40f1881e19cc07884af0a9a4914982854f0b8230dca1681f7198a3e746bb514b908635d27cec54f0a9a1704a1792a69c8328fc1db8a109aef1534982840f198a35da61bc54f08f630da078c0f1089b11342a686ab260a19cc20781f7198a07f49534dc99c8229ea63dcc7b0f8a1f042ef8521069a497263dc7c50f821a4c28f8195069a177a0fec7c50f7a1f049b381fd1b3a452c96b444d881e200c2a686ab089a13dc98286a90ce61f143e081f7198a07f4939942d2742182c2ef834d032a1a64349935e83fb1f143de87c126d60d6c0ca85d50d2620ba078c67301e207f463d840f0a9a4c14a16844d09ee010c020854f08f61f143e0805703ee37247b483a7108635d4305942a9ed350b43e287c106aa36742ea92d70c821e5c9af4dc98a9a4c142078cc5285a113427b8d778a9e11ec361884526be1ccc93687d919ef29545518ae714ed31ee2a681fd01e24c14a12840e83fb1534078844d09ee153c23d93050ce6103c0fe8c37a29a414ca1686c3198a1dd49af88458f8a1f049fa41fd8a9e153455c840f10060e0c3fd805701e21134020809f09ee4c14339842d198a07f442886b70f2e00944228f9d186e03d405085f70af645a261bcab9261633da422c0250a9e153404f847b0f8a1f042ef8521022650a40be80c501ea153c2a692e883fb1534982840f198a153c401838306ba015c2268041013e1f143de87c103ee1b0c939936726d605f41ad81950baa06f40fd81fd105e03f439992650d0e29947e989bc81e3103c22391550cd2103c0fb84470d6a211461b92d10f8a03c46cf92a6986f1f143de8c370ba61754662835526d60d6a61bc7c50f7a20ac696884d01e2177c0888af7808a2ade1bf8af6908b1ad422386b909561f14339866900ae103c0fb8845156e182c3079426956f12ac3e2840f03ee190c320924b083605d461b48458f8a1ef43068643105620bc0b0883b01e233142ef8111008a08741a9819506ba06f49818e4f0fb2160e5558a4118f62772078c7c51cfa17646af4057881e2fd4078854d108a12bc2b38d771e1a113c9bb804309ee37247b4854d1dbe2fd415386550b061f1c4ce85c70d1e18b402e928b00ae06a455b405780ae1b12945c2a706fa4a2a7b4c2a70d8233140d486c1156e171c30e92a69b9303c42a68845095e103c2b38d7726ee3c3476f8bf50c1637247b486b1270e18349534f69a87a1b126e4c1f701e2103c42284af0ace35dc7868bf50d7a50bc9684d778ce6112c98d484581e215342b68097259a07dc2078bf51b9221149d38f0d054e1954662899d254d211604b82a70cd219cc22586a90d5a320c4ce90ab21520114653884506a62f3c11f8d769b93103c078854d03ee2fd45c8856d012e4d446e484f3088a008c3608edf1ed250ec6629297254d37261538dc8a6a33da415386690ce6112c71990a915ed3da61538f6927bd4b36078854d0ada025c5c8840f17ea07dc966935128721abc786844f26ee3b7c27b860b286e32043d582911ef150e60fb840f01e22fd49a8854d0ada4b34a1c8f0d0d8a4ddc76f860b287b0a9c32a81a9039e4b5aa1cc54d0ada025c9d3c2a7274d4d462a6856d259a2e44a1c93511e1a1b0401193771dbe) (ReplayFast.packedGroup 6 0x2acc3fb8d25050639ac2728789080e333c130873f1f653eae3eb8aa713c229145588b5585063eaa038c07102224b145548a5b14fa167c8618b54a5db2e4c67d52c58fae2a9c558873d25d9442608882a721520efe1ac86d3221106660fe92a71f2e1c4c3888f770ce219bc33383bf0d72044408d86e326e24dbc9b989a3127a258455a89e3148e4b144ff8a1915660a0c1b88c2f1a4a0ed41d98789033214142728876a6e70444423937b0bee4a24099934926d54dbe9b787d7142e308c1db8a44877f04441df9371972644243698b26a21317843e29108a513462c2ef87c50da60d621dfc111157a4dc45548ab514b6291c4ff837116aa17dc94485f3246230c41df84c8a51317dc2a6854f246207fa5aad18b0bbe1f142a786d316aa4a229b8c84702224dc436984d50a864dec2fb9372a6f7443c3eb8aa7142e291439e9114a6e704448c587c506b204cc323936aa6e317842a7910f0fae2a9c52c8b9d14f54dbe55a8a4720a227fa9b5c7d71529475e8eb85dea6cf090c1a951d7908e19042df93709eef07f438392a699f70aac8eb4b6182220e9a31ec1f71eee4d9c3ec936a8a63015c33e81b100ae19f40cb86b50d6e07f40c281af055e14c45b08839259a044491f835b0752205c40e83df07c6308c3e38b950666153c062863d0fb233ea5b0c18516c20f841e78349259e0a6c17587630a1a1ed25b0c183055e0d6c0888113259a4dbc640862116c14dbe3b2829104ed14c615780570a620d4c1ac87a9102e04443e380450bb213f2839c62120e54dae52c846114f533ee67d8aa2a6cf1f6455389e118c6285a968c7630f692d863b1882c8a630abc1ac835302220f841e792cf008a0a6c3b185310f6907f602b92d103fa193c33e8b611b8a0e340228c2189a633125b0c24b1b891dd6327879716c107f6328877503fa4b4402b867d032e2fd44ff8c210d724c34038880318362862610c77525a2015c33e89e317ea27fc189819718411dd632880570cfa06ac96880570cfa07f43ba86c3030a06bc0c187fb24e6200c420835d071a0a8c022853909fa133c9af83a90fbe4be45558e6b13b907f60fe92d0a6c71f7c548535f855e0d6c13b91f2a6a31f7c55152d1a5a24d44953535da1520d529a8c64f055e3314114935109a6135436d81af008a1df408892c302f94d466628229032a135436d82730ef941b62a6857120da15a26cec37f1b39106e320841b0c854d2632384b50c893dde7bb8aa6a5a3015c35b92a725a2193c672864f204a3ee4640811302fa0ea41ee92c4a5a34a9c327805719ca4a9c35a805725a2193c33e818526171b6c39992eca6071f141ad52ed8fae4dea7dcc75b1f7136d69618db4a5a34a6435b80570c9e4094968867d1c9a065c0c287d70db627844fe8a170eb6070c82f8c8105ae0d7408983a906ad4ba664e8594a04b135481252e58ad215c404a85c6a5a31944038440f881e298267dc9dd1426070c67d4c23954e27845228a17184627f2966c24b074d4a5e532931d14e94a2e2108247084938867108ea0a4d328ac3ef8a3081e7009407952599f2250ca928d25114ed36766ce8696a4a34c7453351938f9a20aa8aec1cb27893f6615387c69ed30d4c131841e84332e4c10c80449db741949c64cfb94aa277467d89be8f5b09448c987ad0c8d387e3e4915c9abf4d8c5134c7b8fa23b6a579ca1918ee2712563c7df05134454520421984320a22207c5a5149d07de52a8aa314ee115461840f1958e0c1c18489cc80af015c20781f701e22bcc6624c298eae188c9cc4af38bae05f61578d5e81e3015c20780f1231608842ee81130bb613540fb8af316ba092c32b8d9f1c5e320202bc057081e07f40be42039c3e2a8a0ffcc3114f905f60be92a680af05f4953880303ee103c0ff8f6902fa03c492c8e7b1dbe178495387750d7e0abc1a680570f7649cc305860919021f540e58c7b2851015e20780f103ee015c0ff8f6902fa496473d85e102221af476f92a7071601142228383069a0d7425984af0eea1afc157842d040649ca578c1cd05de08040ca4203813e182c3048c81275e072c91b8277040630a4999817924d105f67b480f1081e07dc578811302fa3f6435d8f0d252e32043b2822303960a3c13b4fd982fa103c0788f6903fe015c0fb86c109563f644288af102220abc9b6876504460d4c80383a7051609dc3da818f2861401e3b2883926dd3f6620782af01e207dc9d4927f0f760874803928a82fb103c0788af10222044c1578f6903fe015c0fb842d0d7e1af425784b3093649f492c86210c1a3204111835306ba49441c58fd9008a05f4222809f157249a4946c7cd275d49a691b924f01ea4a349ae8fd324d14966157842d24fe08741a9838b24b13da62078f6903fa4b32925c9f92496299a966c1ff0cd219cc7b486b7254e4a2e20780f1055e1f1c9f5928b0c42183440a92e528554a2e15785db24fe37bc10e805d25513da620780f10cd20abc3e3867303fe3da4953927310060e2c93f860b0c12183ca1487d4a4ff176c2ee84f30222011293dca13076e29027b4c40f01e219a415787c70ce607fc02b81f715e21f340898f690bb61884306881525ae32043fd81cb254a1f645484f6995e2044433482af0f8e1f2c3e686730cb210b42798def008a017427f822d043a1a5c9548353037a078435c835d06fe))) (q (q (ReplayFast.packedGroup 6 0x3c34a204637a6d64ea498580710c6e1aec2a68f8b28821f5ca1f9388a88315344d9543f8a9a165c2b4543d80d2018c4c1846109253e2e02b8f0d1f163702a1dcb93254150e62a68568a86f4f7c14c832b1086464420f53df8a7a4f7a9d4c6c700e218dc35d877f0fae24ec4cf8a9f14b229ac9d485a5087a2d6c11d90ad26d213b473b530ba6164a9a3fac4f50bb51bf601f82a7070a06cc93b46ed82923cea295c6ed0dfa1fd44cb893714aa299c22a843d0bde3f4c589886311ce00642954d358c82191c0b9812b1a6a1712a1ac657204a50d24c2c197130950d6640875b27312e664218b98a6174c2c94a4ef9834e3be2a19c019092950c61988177084d50be421816f173150b63ee8a1ca61717dc03886370d764c2c371870d231a1f5ca14ca9f2753296460a8a6aa6eb044494493718266191a871c2a721c60112985d2990bee18dc35d937123161f042a7822926154dc61108657034e0abc7498c5103293ee632b8fb919013f767c887fe9b3f195c1578d9e8e071d347ee463780e21b04381863726e21e7c3d08dc126ea3dc29d3c9e7194a272a935c54d1f66025c93553758b72192c0988ef2a6e318dc7b8805700e24e8436052498e16134c29d844509f948ce03280670809323e5ca89db9fca4e5c95b46378e0601c431b89db15324a645478709107a369c40089f706ba323a31bc70327ea18da8a2c5010d093b2e9508dbf24911e6e7c888028c6f01c474293a70c6e3dc23acc4d30a7613f231bc0710e061b0429f93df0f360c6418987590c1e182c31b47598fae14fc9ef8a450eb227f23cdc70300e21b0429f93df0f36183c3058f4d1d9618de94a87d7148a32044218b930eb60a441e5863708453d363eb899e9d97358c1fa93b7170a4a543eb9145190227f411390a9054e4dd41a98b3507b6285a3cdc0710e061b043cd92331d96358c9db8b850a7e4f7c3eb8a450eb23d344fe52a186aa0d4c088941ca46714fc9ef92a127513b2e6b183f5276e2e1429f93df24663b2ca169370a4671f8c1fa9429276e2e1429f93df0fae45144fe937510222cd43a68a17246629eca138c790b363f241bd8b13080204f4570542da6ea45144fe479b8e064fd43cd542b89c619729fad0d71ee31f8c7b8479b8f364a629efc70b00ae4fd23cdc79b274f1f5c4f052338a7e16cc3e98bd5017e486c919879f0c811e6e3cd936aa66f47249c05233a56211bc9cc479b80e21b0429f93a70bee1c0c9c693df27ea48cc3eb94290eb229149ba8319266d1d664219191052e1ccc3cd87590eb632446408a1702de0792a14c1c10e9e1a1a9bac3a926ea42a46655337a76e2e142fb9371285216cca159337142d50a653d85ff285150ae2fb85b32562115c4048684a85329ac53d94270c02166c7e48876a84f29ac21f931f27d713b432e52338a7e4a8418c831d12ee48cc4b152a180ce018c74f81ef032e070c4b793eb254225da9f5c06700ca4fac20242978a7e210ca12870d052d50960228175269150761108044a7eb1c2c8bb53eb80ce01941d483b1080e25cc1ae8ccaa7bf4edc5c293a90fae27f47a68a6aa76f004c008868aa75325ac1898f2aa74f01c43818e8521ae2a32919c5bf246545de26984fc8217223c584810b1ff91c0e38187df254e45dc3cf87e317ea28aa9d0c54d0b7215a29c6c42d192e015a9b8d0db121d4cde0e1868b05ba115c97cc0a10b254b2621f86fd0cb947462d480d09b4f20f48e84c6789f6015a381c0710efe4a9c3f687df132e256c49b8a9b13f22774652819d06261b8c02b866118ce13ac5339145148220fc3818e791b4e28aa381c3130e06240c438808b05753d360ce83130cc210dc65291431e99477e1b78400a28b06741898661086e32946678f4da28a3d3415d4c6798ce3f9258bc14b025605e2569cfe50b7a3b5a4d9c5ad0ad123ee8ef89b30b5629223baca1d0b4a287a0fec3190636269a038c8fb00e207f45698841152d07f647d80710332291c3ba864f0e1e07f433e8a31032e06c462689fe8eeb23ec58b86b90eea4c3496d854f11f601c40fe8baf022217743048a96962f23ec52387751566278c1418aa9155e1cd43c486e326e123ee0cc807125f21c3c327867d0356066403892f90e1e193c33e877511f61b0c58b81850dbe134c9514b17832e1c3c32787ed0b96200c1ae87fb10963c4c0d88e4f030a4f4c99b92c90db61b7c156873309aa01bc3be8b1704a6002c79787e31452279c50d8a21057a41549c3c08326e7338c34252f991f64b6a934c7e324d12ed602d860f1a6123ee03881fd175e04443ba870f11f61ae49a893610fbe29542648ae7176a29da47dc07103fa2ebc08887750e1e1b8c9b0937311f61f7c97c8aab18e627729b9d3610fbe27745098c9115454dc60fe92da8eeb01c438c81fd03324b6c38c864f0cfa1dd43fd458d8a9e18242d9858ca6df06ac33e4acf8b7a2b3a7bac1b70c9e3dd433e53098b2e2ae45678dfaa58b19c438890a4959f153456751098b2a128c2c74fab8dc62cfa038c0711f564c227d9c54d012e15c27d5c07125293dde0a3814101a9336e0a48cda974b1534a0c46678a9e1f4c3288ba4877f272c1848a00833319bc02b407183fa1b8c33386711eee4a9c3888f970e26046c088910903320aac97680710d720efc1ae8e4f1f56268c49e896115522ad44f18a4713fe) (ReplayFast.packedGroup 6 0x182415485dd2826186c47c891300de3d942c687df08ae2fac551406f80de0c840c48d449227153c30482a90bba504c2698f910f361c5c35281a9059d23e638084d31f221e6c37187170cbe1a9457f461b8a9e182415485dd28260cbc30d92db07122fd408882c909ea06cc02247018fbe2aaa30dc32f0a9e182415485dd2826134c7c887010d4a4b9a250cae505b5042e489918c813f042c54b81ff02162acc0388aa1156a1bcc554893d13461afc0f086bd0b964d5c6cd938d094229f430d89ff0fba067c5188d6307ea027c4e283150b460ddc4b88b7711f229b42a685b90ad601e476b82b920960d743028cfb1bda286204fca7d156a0cc40bb85bf003e03f404f93a114d9027e03c89ff0aa63f3c6d1809f0fe6010415c92ed25dd186e0858ab500e22a840ff8ab31b36065c35f8d0d0216128453e8ab500e22a8455481ff1566366c0cb938d0de6258449e89a30d7a11fc35f81e1148e211c3ee8cf9146229b42cd92c916ee186c4e2831b010e3a142bd8579015202947b490cd0b393da661e8b1310ea239c3a085290f0d3a1623f85cb0bee3a1442a81612691021e2f780869d0b30f458988f710c6181400e8f768c370cbc2df801f0c3617dc2bd85790142115c82180fa8c3716fc197863321551286038810b15424e3455a81ff1566366c9ab86f30d7a1afc2e5854f0c1216cc30d89ff0fba067c5188d63254e3a144e2897114da12845ca49719fa61fcc64548f991f223f458988bd09c61e1c4b887909d0b27fc2d9833102ee007c65a80fd01f62864977807901420b6415c922d04520ea46d84d6393fe24f44d18a4727f20dc482882b909d2049c2ac8ec08c3701c40ff810b156a2a845598d9b032e1afc30d8d0d86562fe4706461b80e207fc35e860902162ad435f88470fba186c518410ba6d601c40858e8489433b5c2b5410ba53212840ff80710d7a1afc3eb810b15621cf45f58d5d1022115c0de9285252a34349a18d6318f234bc5354d63875206f405082d5208e285a686c54f0c1216cc2c587bb0f7e08a49e2918a821707fc03886bd1a5e042a376c1cb23cd042e0ff8d630fae2ac439e899f12be24ec25080710d7a11fc35f81e10b964e345f58d5d08ae141c68689fd0dda4d0ca13859b0c0215dc2338f691386022418a8c7d01a2034c091801d0fc6042c4304f69866205dc2df801f01fa12ec03c809f0a463f3c08d82371d4700dc723c8f50be91bb62fb899f12be172c2ba85b30b1a4ac40508a171a3e07143764d0d86561f8c6868a2e9c3b08a40ca44a189424daa709c657032912860ff80710d7a12847428d2fa71a4e8267cc5b90a9a2e947798569012e12ac7bc4637849636d2250c1ff00e21afc25085f70c12182c30792990c6e3a146b19343170a4edc381910f0fae1cf47978a45284e27f464090550622094c8a18e9110ed18de6b1934326f631e419080a1221e4a546ae8c81037a0f6c17644a1a53201c474292950c6e07fc6b184a126862e149db910f250a1f5c39e8f2f17d63574522942713fa119c0de8311055e195c114819522863a440cb8ea2894301c40ff86bd108e16cc32084a12562163455e80a10fae291467c8a168f570c444d446378c6e4a523cbc7e313591c060d982a9214a195c99f8e931e4e4d1a31bc07103fe1afc35e863721520e1c29c91d709a64a9a31bd2a7054e06a41149277247e0b3a30dc61b254d18ce29c86408c37153c9a485dd23162dbc0a583850366320432b92d9199507fe31987210c6e18cc0ff854d289a0d74a24879f00ae186c4ff93f90be5186e31981ff289a51243cf80571fca20f43d5854d0e021aec3cb82c725ca0254162861b0c3e008c10381cb190107fe31b87010d76296c3cb8aa9152e48c42fb860903fd1c0631b80710c662a5c4f18aa10e021c84523475b9a5e1fea380cda713fe20f448a909d146118ce31b8a970c6618dc3cb86bb14b62aa43048a7d0b3e430a319c637156a383431b8a970e0218dc03886c1156a1e5c305860f108614fc64082910eb6278c5508633251d1d6e14886e31c3a1d6c95f46338c16183c64083cb15420a9c1be8f690c660c7c22b8e128e0301c436086370f2e2a849c68a97148e2ad49d0860b0c1e32043bf8a6d246248e49ef87012152391a380caa113c60c644b0893d134627fc92a910d0e01391e15393df044e0d6487185d70222391aa29c83f1002109c0b88bd2a8a30e0c96d544f8b7a2e423cbc6370f2e513c96d90d7152d513e3cb8637229a2a5aa26c7ff0f3e200a886c19d1f692d765fa879f21391e5e31b8ab5221a1e5c7064697855e1a5a3cbcab50fb22abc3cb879f0f42093c6e09375152d1e5e55a87d9155e08a432b8b5d286a1b6c08987970f320d6c0a78647152d443631b8ab51c1a513431b910ca89b08a41578ccb06b2055408894439b8250d29b8c7a126e22f4aa1bc26d06a9439687285dca85f0a649ef9437173250bc5ed817528860112a25c7ff289301543fd8bd31a5e04bc9118fe48c67108c319817700424e3425d54478a7e4d24320814b0b7e05e215ec1970579511602281111a6a34c428685de9c8f37043ad8e46a8870cac0d98206a7530c442f94637a7524b6c31b93a9229a4d8aa20c43d1ea950fe4319432a7eb134c65753a9a7ea18da985c35f06220ffa31bc637254d35ae1568d6a8c6f18dc94a4f8ba826)) (q (ReplayFast.packedGroup 6 0x4e3432e93a114da01bc21f8083006e0ae41af88728313027c03881ff0d7a00b430d8aef0dc62a8435f818918ce49ac32f81971226358a30dca4700ae4e8430d8a6d0f3627fc9fc88f5138a305c0448f6994620d7c98948f59566291c02b861b0f3627fc9fc93a114da2a844b0893d13461fb42e580c7182e28c41af8c4d06d2450c989808300de2c0c37a8b13006e226447a85f5263a29f465a8a1918ba3fec78fc13d02cd391e5f98e7e9adb15343ff87fb07123e4427d84f5170b4e447f24633865606a4319402d805a01c40ff86bf0d7a027c5468b852579318629c84ba970b2e144fa8c611ada28f44208dad131a4f626d6c84100ae186c8ea4d6d93760c5454c8a9d0e7a1f8c5138c170dc62bbc38b8b2f131a1e2408892890bee18e4408813707ee36b2630ca9d15321cf400f85bf1c8228f43f18a27182e1c545778717165e04440b992890bee1824305860f222a3da41948a0e982f015c30d9154970b318463393d8931b2cbc3ff406f8cbe2c0c32e402d805a4d44037802d131a07fc03886bd013e305c5478aef023627dc4de893512b2264c37187ed0b962484532854d0b723bcc9d08f7d1dae10b45ca85e127a2199430486d3032e05f41579292924316a4259c65f0cba067c490402d80e207fc35f86bd08fe01bc60b86e309664124380936103c200b2019ced70ad900b65c28031004e00b4019865d0f121e1c9db8beb1aba095c280852908522394476888711aa21d445e81c708d60a1466fc307076a337a259c07103fe1af423f809f00de305c3718aef023612cc5c28d6d03fe01c435e809f00de263460b86e315de046c259938d0cba391c2a68fe51df63b5c09a8b951f46178431686d31f624f4a723c6e31382197c0cf831512ba24e44cd8aef02361fb453493d3087e2c0c19e8b2f10e23d7c3ff88c110960fd41bc4d6d83fe01c435e809f00de263460b86e315de046c259847f1c8e2e1639e8b850cbe1974797878717d6067c2718d6c9c8f1fb42e5899b127225744e0938d0cbe19749d0819f14d216a4490c43f160600dc7238b1c896727ec75989f3124225ac23f8f1f13da16e49d084b31eed3c7e32f865d0f121e1c5f5843f046635b62808f1e982f2634037809f00e207fc35e8057182e35b493992da9adb4e84824880306ba35b47e98d90a08f16a45304d6d8fbe26fa60bc057013e01c40ff86bd182e0104269861b22ee14b4a0587c124e6491a60bc07103fe1af404f806f131a015c9518d6d0c36305a6b6cc172742200c1ae909f1ad93c864208f249afb279c18a89ac9adb1f8c9eb498d80e207fc35f86bd013e26346b68e41151d35b603881ff0d7e263419886bd003e3c846b686e31af935b604f898d1ada51444014d6d9e4201c40ff86bf0d7a027c4c68331003e411c25a84af1aba06f46b686e3100645dc1ca4d6d8e7a35b432f504780e207fc35e809f131a411c1c18395072e00e4269805709fa14b4a0587c1248d411e790807103fe1afc35e801f208e1b8c7bb4f2180e207fc35f86bd013e26345498e418662007c42081770b7e4d24790860b0c1e431c9128c80931b26347209362a1871534821c5bd0ad12636720935100e207fc35e85bf21861afc7208701003e027c82186e5131a1f8c29c909f1455430e0ff809f18de390482393510dc607fc72090430e01411e401809e9c83027c720904721862cbca0f49898a9a2622861c1ff208e212c3fd809ea13b092c1238206a08f4274720809f21861b8c5979046a18701c40ff86bd0b7e427472086bf003e01bc04f80570c36427c9e890c3073a05cc09a80fd01ea0ca40508e858fc6286c4f38e851401430e39e824704962e147978d5d17d606f422b820725c20ca43f18a1b13ce2884500870308ce0edc5a58d1ea13b390404f807103fe1af49c6909d1096430c3fd509da13a430e59793d2a13b186c84f93d29c83027c0ff8e4118dd3a161db8d1e9c8301bc04f807103fe1af435f8e851b46200c3718e41208f4f44821c07103fe1af42df86bf003e3dde39e87870a462632720c6e302e600fc08d80410b7e007c0889289026e17dc304860b0c1e01e404987ff0c6a3da417c8329131a284451f89f714ca390453a83c30576067c7e88fcf188e19742748cd0931b1cf49c6898c9ed3431c64082ab07b64a82742c7ed13f6368c40186e30cbe19740cf93d302e600fc08d89391336172c0889289026e182403c809314f229a42cd843f1d4615726d1caef100534be51f831113ed062687e884b15fe3182037c09f00e207fc35f806f07260cac4018c49031118ce1c9818985520b22037c09f03fe062403881ff0d7a34bc04f807103fe1afc037863307124b6a319c8030dc6355c32f819724d20a9c93b406f80e201bc0ff86bf0d7a027c3198c6100821e6c3718c67197e358e1cd93f327ca17dc1548d0d80821e6c1cd82c9059e07ec09685df0cae33e6369819498cf010401f822921c518ce1978aff18c233e47c88c671f2214e400f85bf097633ec27e87f91c4e18ca67dc4cf08f933e640186e3197e0b24153926898c32bbc02b88f991f2200a57fc5bf065e02440b98dcc91f343f47c887f90c3714e48bb458d90064b9c0488aee80df027c03881ff0d7a1afc037809f03fe062642590fd18c24b6a037c54f0c12177403785b30c122e949d0849b0b1a4ac47b2406f8a9e) (ReplayFast.packedGroup 6 0x265c49b8a6708aa295453b8b5b087a11840cf925126d23054794852b1d4525d601681f722a245d2101c02d12ea183401689750c46188410186bb1fe6512c0fb8071190243943e68d3a92eb080c35d802d1fe6512c0fb807121fe1d8c967901b0f9a4332101c02d1fe625d4a25854d03ee01c4101860d0bb63c347fd8aad13f229048c5c3712751080e0168ff312ea512c0388ac1231617dc101518b805a3fcca25897503ee01c45488ffb8fb22a9c54f8a5914f62b9c39990171ff545d60389422a1cb4394548420384061f649c4516b8e92457e5a5868aa21b48cc4bb510788de447a87fd017219b4334872c7a90fb22a9c4fe8a1713c232443648ca4a19b2ab44fc90c794820dc48af4ff3805a01c47f950178f9a405a803c7d914d6296421e931e9ff71f6449d899f154e296450b8a7b086311843458ae70e921b2466e865d08622d2a7f9c8371062508a3d4c7d9153d07de01687a91e4a07dc3068ff283ef00b4792807103ee1aec8668a250fce27e452089dd122a2a6a720cb4f0f9a3fea0fbc02d0f523c94a258e4100e223d480385f7218e07da866c85122ea5132863c7e7209328a45108c31143940963b28c80a00f00b43d48ff31e493fee02d805d0ec60fa44164ff39fe61ef41f64ff3904e1e4c42848f58a9e23d2792c071255d3aee29f860d2692497c2df8ebb0f7a177409594469d7741cc7cf8041025634c275bc3e5105139062cb8ab924fa153c30e87cb1f26163a4bac54d11eb18743e58f7720e6406c3b28c81040b18740ac8155040a178a3d4c07126ca00b23d1c32f05a108163e5910925d101c60168757040a01c43cf87a30f421c246e0870b0f5238ac47a83cf12ea2e4c3df92a09c571834614c1750c8d23d6016891302363ddc37188f50bee188464083d71052305c3e68ab913164c044af8a9f14d627f453d8a170af602c40374c178a9a00b47bb90611fca15b425785c70d8205c45dcc331084923d64898fdf105a0f5c98c47a9805a01c43cf87a91b8204445dc87570e1a4db447a4bb99fe61efc69d48f59fbe462a46ac3e11b3d1ea6038879f005a1d5c47a87a90c1a3f7c46a47a991ea01c401687570f3e3ddc38486e3040a2ee483988270bee188c9c586bb13b61f743d4932497731f3451287dd264a1aeca1448f580e2370401687570f3e3ddc38486e3040a153457688f50bee188c306938b0d76276c3ee932519022e163e68eb693b74e9c51348f58a9a177408787b5a62e1b723d4ceb7190101c601687571e4a01c23acd007096a15a236ec54d052f177495b857080e300b45c2802d00e200b45c286dd0f520a5c2a68057005a1d5c2ee917713b51b7614b854d005a305c8c58aed18510a5e01687570eb21aec36e883905321ed414b88f5177218842a0429780820a5a5dcc757104e20b43dd9107204a3aea47ac7571072244c3068bb922d620b236ec02d10a200b43ab8e2b1eee1b743ac86bb1c82103c6d688f500e217dc7fd40718eae209c41687bb220e1b6c96184d300e1390601687571c561b743068fdf104e20b43dd87cd220e4b0c1f48e9321ed38ae36e87590d7600b44188837081e23d47158e410bee18746d68ffba60230c45534e418eae406c3dd87bd0db2134c2ee9397286938ae10287590d7600b441b86dd10620e7c3d480570eae45dca1a86571d264e5c0a783e71c5604dc55e80791c8229ac4f68a1f264e0ae26b1d207142d1d6601687590eae3c923acc02d10a21d625c2c62328691d6601682050d821b7460b80570eb201145c294350c46406c1f393250fba3fb44f38bbf14352e163de8b850c1a20dc29f90e4970b1f346b146dd982e00b436e8111286a24861f1817c840b08144908dc10e163ecc935844e9243081402b8fb300ae153401689210086134c36e8b84924324840224fb18f7e0b2a7d1d16f0dc13df67ef8aec9eef18746734f25907250d4489c3d90c4620b2102c205005a244c6334e41881e157c527843d151936b68d48a7a9ac74c049924c679ee62a52038c7bd10461f3403846dd80ae1d5c71580450f76134c8bb86dd0f5220a260bc02d12431d5c7494913906243f247ad42d14b121ce0d482d0852f134c87f4205805a1d5c306883727be3f7c41387bb0f7e235481286db10e6464414b81850d820b24102942e91ab1e846e08d35269204ac2ee4873906e1d5c30688270f9a1eec7ef882d25861b6c038c5dd272e0d441f4402d805a01c454b461b8126262212bc7410d0e095c3c441ff8576062632d855e813f020c581407180e200b45508aa903fe2acc4b0893d1346027c3f686bd0d7e172c0c48e4110822f1c4e28f2513fe29f418a85a3271a4e84536808918fa412c30d8aaf0dca1cd46598b0d12421e2409482571ebe338a30dc7ed0b9636b43718aef023624820c4c071005a2a8455481ff156625844d1809f0d7a11fc35f81e1148e062455786e50e6a186c46a89ff169a1a1c3c384e30f1232cc13e842910e523565578ab3154223548e593a091ab4b6c6ab8aa115662abc3728389054e197c0cb92768c372abc39a86e5148e25844d1847f00ae4e84536861b13fe2d343438787087e10dc3c48cb304fa21ce280852911ca221c46a8875038e311c235461b97ea4b6a0c4c02d148e01c455081ff12c224f44d1809f0fda1af42e586c70c361b8c577811b031227fc9fc865f033e)))) (q (q (ReplayFast.packedGroup 6 0x209c37e8a7b07521f3450b8b77255e1f9ca138aed160e2914183910305ae0b6421b904f038a02cc4614c17805a01c435e84171a3a305c6ac8bd90eb211fc7928e35255e1dbc640816f269138d671a90ca8eb32e549bc934902961d625ecc7cb17b220aa792c7cd105609d48fa4c1780e200b420b8c170f7a4abc3df87bb0d7e20b457685dd0bb605542698c8125861cc41268f269bd713546f54c17805a105c415882717b209d439983a91ab232041ec83e7182e247c86586870fba1a144b98a21140211a478cc467169535663b692ae97b309d42a782050d6b446c640441797b22a9c54f802d1a3a20ec522841714d628bc4cf895f127601c455886b50d7e078435e85cb1ab229ec37e942716ee3c943e68a17060e0eac78c91029e4b2a9c41d8a45145e267c4af893b156207842e58f250e66206c342868708ce06f48818a17255e1dbc64091e3055a270c177832125f93c964cf895f127620bc1d48d77142e0c1c8808f199f9210dc98e93c722863a8a6accaa70a9e1f2c2d9927d0b1e115c05086850e6620bc1d4820519020f9468c8a1697b3432c957802d1a3a20ec20b86b500e21af435f8d591036204c5ec4ebb990202e4152868897b31ccc23f8bd91c6a1dbc3998687037a320415682ef0d12080432b81950dae50125ecc5b317b249f26acc02d1a3a20ec20b80710d7a11fc6ac87cd0f9638d21d1cb2304820e8a71ac7dd276e289c4928a2d12e6287c50d8fbd1442280412b92c90cba166c5bb8307086e44041da885f11da14a43c8828107ee42bc2f793ba9ab300b468e883b082e1ad4038882f1ab220bc1d487dd276e289c4928973143e286c7de8a210cba166c5bb8437220228046bbd1fd23fd35661d480710d7a00b42a782052212028464083e5182f1f7450d8d1914012d762a785dd02a64422439c32b10e512ae15492b2882f4abc03886bd082e16e45ca87b50296190c25593a0882f105c54a4b33855a0bba20bc02d00e21afc35e86b5109a2ccc20b90ca896f0a4c20e44178a9a2d74399876f19022e547ed810f09a61b3436b804500ae069c1498251082e313c84e84b70ad12d7641787bb0f7e1ed45ca940d0296043c2698045272e087c9e28293049e07ec20e4b33909a2c1e1eb933a8d6b1ad495748518a66016c29082eb282a128c09586428f53165c83793328f271f2c86f47598a9a2e542dc92b70ad51ad601684d50eda01c402d85c10cae37aa31ed0cb154d170602094148a631d941eb882c80e301c435b86b5004a00b43d48851182e17dc31086230c3a18343ac85c11ab22d7432885310e361c743c98111160e32041f08b3321522e4c09981350c7a0ccc07e4d598e0e3ee23acc02d0c1a187442886b5033215343ac86510a621c742b48fe50126171a5aec02d10a22d7260bc0710f5200b460b8d5916ba19442988793259e20b26acc02d00e21ea460b876316ba41cc7ef87bb0a621c7408885dc96bb1e7c5ae4c178c9e1d5c3838cc096bb194429847a980e200b43d488518e3221424bac24b1e3123d62ee86470f5b052c9e647a980e206640168759255d1e860a388f08f33133c02247598eae1c1c20f452b972a3f940aa92b6883f193c6ac410b89aa042a101c70910a107de3e58d7e80e3080c01681f7107223d403887590c1a1c8479283cf083e1e6435d852a883f20e44168733154629dc20f8ae713ba1aec52a47998c1a20e48a587990a7a14dc7ef84d90bb51d660fb872122e914ae41c87d9154e25d44f0441f926220b43d68a12840700b40fb8839289614ac3d4852b005a07dc41c854d040618345ca90970bb63c3420f86f1879e044c360d1731059107e0168839289623d43ec8aa714b229ec3788ae6840707dc0168203079e1e84360852b1072512c2a6938d0fb22a9c4f089750c42188c6408759083e1b8c1be8d7692eb24c44168a170f5b1ccc648441f805a20e43b283d70522305c20f84231c6a039c7f247a18a5600b40fb8839289623d435d8ac10dfe080c1e787d912762a9c52c8a7b15ce118439987490d1620a441687cd0bee285c6aa8f0316951dde52c8be914f5080e038802d040607da378c73312261b72295c02d03ee20e42a688f500e22a8c53b852b0c1a425c2ed8a551e1a2b9c3998913105a0f3c36e44ef8bae13f2101c83928964aba0fbc1f704062d7427787a9005a25d47f980710de23aec36046fd94d6166c53d46f189de00b44ba860d03ee3fcc1018b5d0eee23d403885cb0d761bc42cb925f0a7a1bf4a2246f1a00e1bfc3ec893b14d62964a1494270de11bfe4c9943d12f513be01681f712ea3fcc1018b5d0eee23d4038877f100e2a6c5518997126e299c53b8aad0b364b245bb84ef1d762952277c59b08c22b9c21e8c150d16097c3a893690dfe13ba3bbc2031fe607dc016854d0eee18345ca90972832176c08981110d8205e432387a10f3213c441690a9008a0d440d987ac960f0f7c3e68e688eef14ac7f9944b284114ae0388a90840700b47f980710a563aec0fb8ff30a561aec5838203005a23d40388a910fb21ddc54f4b07a2a200b23bbce4f0fb2496c49d895f133e29ac4fe89e1284e10dc3bb8d0701062c1a295c203005a3fcc47a81f700e21dfc2e586c103c214ac8a887a91ff61f6452c4ffba00e1f6449d899f14d650a4a1385a50de310f437893691d4514ae54d8aa313f2) (q (ReplayFast.packedGroup 6 0x1dbc255854d0a9e2ae43e287bd0f8201c40f08a2514122af4640811d10061e8c577411d82721ccc36385cb06ba28ec12a8343050e04742004a098eda282457786cd0bbe043c09793af10361ffa504c76f0eda1fec401881b1a9232049f68af0895700b4102873300e21af40f0809d07da17742ed881301fe1b5426986cd0f8e015c401879b06ba419409c8b5d055a22e45128ab9157a1b1c51d8255973e09544fb896b13ca27bc343868507560b6423384aa84ab2e7c15c825527664ee41d583ad01063cbc5089373141122e6569943889572ddc5a54205813a00b4102833f906a3962102c02d013a376c03886bd040a1f043de87c51fbe20bc19f834115de06a468643418f36134c36c433f8a9e2ae40f084ab157a0ea42a787c1144a0cfc57787f906810cfe2e58a250752200c36d833f06ba3524109824102720d14022811b14760a1e5cf8d7f13e63ffc91982b900ea04244498895114621740d186d1050e2564532809f252d1b4627493ea89570ea43e083e7067e1b8c57787170ff240742a78a2506820be4841801f09560c4451d44ab93ea197c0e692c0868328ec4f987c106be100415c816100f204dc07f85d91d8e0d1219fc6db03f645ba102c02d013a078471a82050bba2bb42ed84d30f362bbc36886d3021e32040e584aa842f1f2c7084205805a02746ed80710d7a289455e82051572176c26a84d30bba085c0878dce842f03fc363833f13d23b244f282530756085a19fc0ff0d8e22e419f8341273d22e651d825586be4c2c10b825506890a1e9db8a610866216210bcb9f1afe27cc7ff923326160d7c20082b9068a047c10b88b51166229c43888a31172068c14386f50cba10fc21a8a65129e29748828a069aff48cc62689f513ee25144f689ef13ca19845bb8437220108163e591091afe08140508fe70752017416c8a0f140e251c4b789e514063a441af82b901064e64371806e9c6b00b43e6882f07ce0f9498c4ddb8a9a17743da85db021e134c6e7caef272d35de55589dd1efe2902690c323018533e63288c98813b02749574c638a321de260bc05b00b21de24bac83b126111ee2da80c0882f22640b341b59076424a04ec02d1a3a105c3278071036a1b0c23d8199182e1dbc6318c81118619f48d3809d0f7a1f344098821200e25d4992409d882e347460b802d0c9e01c40da86c308f61dbc6318c811186066433e87331d1202747f94c63805a305c39981b51b9e00b460b876f0e66347420b864f00e206d4361847b1d1206646408c63118619f404ec1b10e66193c33e8197030a06bc36f84d30bb201140b493491076206c727839f02be04dc03c809d01ba190c29182bb13f6271c7bf89e898c7193c7ed4c17805a347420b8071036a1b0c23d819918c6305c67c87cd083e4c9438887131076509267cc827105e35dc41d932498c7193c0cc8059083e19c47cb8713021e401c2ef87bd0f8a1b4c8fe924c982f00b468e841700e206d4361847b0332305c3de87bf0f9a1f2c20f86711f2e1c4c2ed85dd0da64adc095812f1cae4d24167883b102e0a8c64091a904a609dc3ee8b9f037a28a44b989cb13ce286c50082db188e02c46718c62982f00b468e84170c9e01c40da86c308f60664413882f10760ea420f8bdb0ce2305c70887c51db633e42ef4c178fba28b44e589e7143621461b88e6a88f71db426a885083f71db46ed41b5882e1ae40388d1d1d12193c0cc802d0b9606d423d84791a4207ec5588aa714b229ac37e8a7b08c211649c481471c6a305c399876f0d1a32040de90070f8a06ac0ca86cf0cf9401e87b85da9c6b1ef42ed90f7200d305e4cf895f100e305c4178d77148a0ea420f8a170dc60c1c16b81c5007623c20fdc02d1a3a105c32781990d7201c4744847b03f61dbc64081ab0cfa230e7cb87a38d9a043c2ef41fb8f461f143de802d1a3a105c3278199036a1ae40388e8908f611e46908c17105e0ea420f88c30ce21c442a1901b1c6a47f463686d3032a06f40fd92c50fba2af416b8a009c6b230c08d841f0e22193c5ed8e35230a0fa41368194a037165c47d8d3582e6190a3d1c02d1a3a105c3278199036a1ae40388e8908f611e469085db0bba134c87b92b70a86011408d8d35025604bc41d86430b2e1714803929b0d7220bc20f8e350ce21e8a803c64f0f7e32040d5916f279d38d637f83a9083e1b8c3ee8925129228a45168a1d143e2884640904913ce286c0358cdd04a6051c01d8311217221da690c54f0f96504c2ca927d21ee1f1c2da8d2088f7193c0cc805b09fe1db45b784d51c6a107c3e2854f1fbe1b842ef9415105e1b8c338847b1076084c07f811b07523b6c2908523200e28bc4fe8a4506be0d12803c7dd124a25245148a2d12e61dd450e8a1f144241244f38a1b0f2233740358147062242e413e88769d1306647898e890d853fee2e191709fe7278455387c7055a324450b4dcf8f9a373a7edc7c7055a373a744c54d036a2e547f285db09a61a920dac1b51d113ee6671868a9c6b1ef45764d5988de49f260bcb07105d2f66295882c91873e5c20f47598f9a4674417441780e200b440385cb0d7a105c68e8759182e24ec4af899f154e29ac461873317b21bf453d8b770d0e1a146ac84671e4a285c0e28b4b255e31e43b78c81027223c2461ca9f14d628bc4cf895f1276172c7bb8fdf105a) (ReplayFast.packedGroup 6 0x310c52d542194e6283c17f89baa83f29f44ff8a1905fe27128a1d14314f14f869f08a68a82b088438686da9d2f3a5c5504de78082379aa06c5190a2a2e0aa05d3df17b62bf434f540984ea1dea9f6c26f0ef54fae351869d04e61dea9f2ca6914da4f8639b8a669d533aa454b44518d3e07640c58450a7bf1a8c682869ca7ab146428a869ca7a31a7c28e86a2a79b111c84f51bf8bbe34c427991be96c30abc9af835306b6091c5b05367854e42a49b3872ca78f0abc9bc53c380b201740d58844882314dc30587b70822191a9dcca7314a22a6450792f513b14ece3df87bb275f089c6b0530384464c0c2ee53ad8f7a17729d3c2a726f14e7e9cd867709ea01129cdc67b049a19da951d2a314314c7e701931f15394e4e1e7882aa71b452c1674877926e256c4cb8876a71724cc4ab898f10ed4dfe14781d1041d4dee5128a3b141a24444eb5379a86e0d629bac65119294dce05f8c80a6e3153c2c5858f193a4cfa2a2c4c1097e13dc2a24e6385b2398ca04536f944a298451d89b925f627ca9b5d3d50fc64e7440853658cbe1984371842d22094d5e5468a93149e310c5484ed185560f6c768444d93ca11345095109a21227ea9a4c2fb05b14d1e1f88352a6334c649a1c7df24f54cfe7b285e2a677092c0dd533784d2083a993c24f074d2fee05e8bfa931b26343fd531f953228f44ec934115354c669b088108f732354962453b8a761ee298bc041007e1cb2871c64f054e06c470e472597ea2ebc39187250222438c5e0822307e2057402d8d30a62719f402b8678a5fb235497bd01f0ba94bce14189e2a5db0ecc13e8404a5d3119c34252e38c464b861f1882aa5af0edc17d923ca58f09f43c452c599024b061f192b5822605f2959c4d50eda32ba958c09f056d4a8e3eb8a16a5431c3c0d890c92533066433e52978dca4d028f8c32923e110ae217842a9a831edc6a087b09cdf0f5c73752958c9e1c1c961529389f21512947c5bf02da19123c6c50b0a061e326eac5bf0a7e375220fc707106e1d5c3d786d9083e14fc9824f998dee3e627d3c59b1f4d449e3e59126972f1f3c5cb52898dca018275dd1b11d750d1e3878346a50b1e7c9b8526b855a49aa860c5ab218138161c88e0493431ae44d050938efe424a5c1c7d117053a0e3e58e829eef1d9c7bb8653207e2f843e588270c4e320413686e1258613d45ed90f90d4d2e9e4208fbf174e0e5291ec2d9016602c491e50afa11242ba7d3c00b1f4d449e2d99126810f16a40434f29807e4dd22ccc5991e5145268a48118a28f513c8a3512d8f9a44b280dc31f203536761578d9c95e30ab4578528380b24eb293ed37f287149ae0aa9392a41b195495a4b298f9e4832369c6d3165144963e591249187183c4614e4190623902934c2af25ad46f63e691bc98330c8c60c513587be44d2715c83b1c55496e2a5944e91ab1dbc46a41b58c3206d2849c681212549563e892c6a4a316b49cd51fd8f9a47f2574c7cf15d148ae3dd922a970719545c150df8a96437a873c64d21cd40b63e5902ca44b0c9491248898f9a222287ac65121e944ce3e99132a1e71f248794b738f9e2dca710c33d1c4114c641c853084ab183412a4ac985622b22926c7c127c1491e18f92e2898f1f442634c0d85523032848c7c9212133363268ccc9c17161c7054d138662344a91fc06500ce101a752c70f1d4948b63e68d6b039a0f948da51ff8e82403c34351e78e7e2b82872c7cd21c91d3e1dc874f10211d2e3a591e3838a1a1a8bac64f0e1e19dc8ba8678a3af0d7c61750c98c9e1c3c8644dc78ff2371c7c851d5a396200c097839ca39713d439551bf89ea19da8d3c1b727e5429e0d890a6a33b13a475151778e661e3a5acc1b116b145d69828ee8a2e328244174add860a2b728a8d2831529452e096809aa28729cc4f789d31e6e29da884c9f50dca27e24e3c9c718e627a2882d1770f3543fe51b91bf14ed4396413876d1e4943369e98ab2a1972ac439e8ab4a13b016c9e15093a6c21cd45575083887a296a837c0410086134c8039414a09f065c824c07925e5406e15293369ff7153c2c58c9d0bb53fce02d8041099e50527edc54d07d93b1e3e58ce71d8e20aa764cc1712253b1e88d8e54813f022c04f4e898fce2902686c51909b12ef67f28fb3175e2ef4401411d975e200c33e824b07390276016809d00e204746ed8d0c9cb3284c72bca77166e26fa71ac1b72669376e4198255182e38d43de87ff105641946ed8e549c6b20cc1f64ddb8a32177a6e7ce55105535fe5218c691479343608e93f696bb29041838a1295a71f9c5124a119aae200a504c05b25ed1e8e3e683e5105d047604e8071005a047435f870f20a60274038811d0d7e1c3c327802d033219f40d881850dbe134c36d876f2662393c0cb81fb0d863cb43d1854d0a9e176423e8dc50ff63fec1ae824b10360114640813302be02e415b907c8f470274038811d0d7e1c3c32781990cfa061436f84d3095737142ee824b025e011208ec09d023a0664387864f26dd047604e8071005a1af408e8833269209543d685df06871b348294255906608167ef83ec823b0274016833f005a08143b7876d013a12ac3e087c50a9a047487e881b04aa06a46868aef24ee1e6c1ae84d30bbe1b7c07f828784264e7a12ac54f0f7a0c8475d9082823b00b404e82050eda))) (q (q (ReplayFast.packedGroup 6 0x8663e68cf881d303a4a258219255d15062a68fe50ad24e442e3809305cb19449cf421981d20b9c038860d0c4618841728815103e35042a090190431150640f88150f7603a430686210a9a2ffc3d7871b1b3a1c7210cc0e90c421834173807105ca205440f8d410f9a512c30e8ac10c4617dc10c842d1aaa0a3c640421985ca1f3407482e700e2512c30e860d1582188c31085f70a9a4b947f285690b8e03bc8f7809301da150410c42e581d2188c31082e5107234ec64042e58a9a0b949ba842d01d20b9c038944b0c3a183456086230c4217dc2a68ca9054e1f1c9b6844f190a063c3b283e109ee1ecc1478d5527024e0c17b4d558dfe35543ec8a111c7532a6074944b0c461884654844e85cb15349ba82e49b3b188408884d90bc13556553893b14f629645568a1708c235545738f0322d50b96306861d0a9a4b9407482e700e2512c56086230c4217dc7f285690b8e47bc04980ef01da08641728541995201146548541204a41e46bdc295042209343d94ca99bce1d22508caa314ee295497a89dc8e930abc6408223259e0d4a10ccaa71276267c53d8a59155a32042308d5507c21a143458749037a3c0c1768b4b142d03a60748219255d2216197912a874b10841d284248433086490e88150a9a32a430e821901d24cc490e881510322074311862105ce15346408b5119f206340c8926704ee09e487893e907564c2c93240e98432188c310888501d2066422592230222011415781af1902088c96786511b3a19e41a99367264d03a644282e70c3a18342a692e514221f3441188150f7e1eec7f285690b8e03bc07486210c463254210842506ba32049f4854d25ca098c1328195032e417c9324c95957a49b4932926706e217ca508d4630431221610c854d243a20549ba42198432188c30e82e7110a10b49118a11192930ce6ab8f3e942341945088e18910b0864173861d25be0864306861d05ce15344428b7fa5ca43c4932854724cd221641a8e7e8a8f0d7c9d4421985ce35ec30e860d043220543e68547085a475464a45478a9a4b947f2856900f2171c07480ef0a8e4fa493692650602245c2f98f1b24cd151e5f987ff06ba114655e82b924c908663068219085a11447019257152913be3ec8a9a88a30b9c6bd84510f864db410c822306a60d740c7844f09ba010c642842d0c3a183456086230c4217dc2a6855321663e3c5bf881926be09e4151928d26aa493c9f4926f0dfe499c619905f080e0ae403c8ebf023e15b42e380c7011e221442e819f15190866173845126da1f0c6bd860d0a8e187431186210a9a4b947f2856900f2171c8f780ef012603b4178945b0e4e4fa4936926506020aec48b85f3032e499c1ae821909de0d52a2dc5690b8e47bc3e182f125ca1af4a2d882917e61fec39993370dc6271aa2dc83525ca1f0c55e926505720d740c98352a3ab3e3c3ff4dd38fb249b26bdc621259d3256701926f0cba2a6454e8a511be22a6a3dac1bd0cba2a6454e8b0d153511462a68c9485cf0b9c22887b50c3a35ec6cb86530f92153457685dd0a5605540cc940a9af71144173861d0f6a1534a2d47b58ece194c30e942f02162cf4640445185ce11443da87c90c3a19342a687c70bb639f4a3d4d0b8f92518a3dac45105ce342c0fb854d0c3a176c2ee94770a560554640819928c1114622892af0f920b9c30e84510caa35ec15491d488a30b9c3da861d0a9a374c3b88450a8cb285ca03c7d9142511463e484509ba71874a17854d167a519464047b585ce18743e4854d0bb617747868d0b1ba61a44a0387b49ba71874a3842e7a8d60b9c6858dd31b2e1d9c32987c90a9a2bb4295847703321a72a35c2e71a1615346e9945ba6ee14ac6cb42e79a161f242a68dd328da51cc32687c705ce51e4a37947e85cf1f243ae8827105e516c34f883905ce51aaa3cd4790f9251cc2a6946d1ba651fe2ed864d27aa37bc33b9317273d51e6a39864d28da374c68587c90a9a4cc42ed947927aa37baa39cdd31a1651cca3f546b8f9220bc1f4917104e251aaa2dc7c928b551fe6858dd30a9a176c78692e5255e47562a685db1e1a177466b8fdb106a475436e49c7938e277aa36d46d03321f242a6864d0f8e374c68585db0a5651ec417547d956227846398a44a8f7061c68684f50cf951e62a685dd25ca1b74087811ca8ef15342ed805d00b237bc36e546d9a1651b4a2592aea8eb209c1eb884ca8db374c685946d28e751bc95754718f9214ac417546f90663f6aa36cd0b255e15346e985db1e1a4b942ee8d0b1fb620d43da91d5a3aa016c02184d893b71f744ed544b9062512aa35c4770d4151a65068d3f1475431e54a9079a18e41e2a33c2af0caa26726e9c7c90c42188c6e94d0b8f92342aa32d4610bb5342e2a68d0aa18f1f6486354618f925182a31c54d26e9518632a93d488a317740898450a8bf15043d9545d83a60412a2dd0d9105d45c63b89170938f2a443c489c725aa3cdc4eb545988fa1512226c44d141d00ce2a6803317294cde6408d05266d515e3ee8a1aa8ab26ec5078a2715ba29ca8cdd19b145151463108bdea8930f5c70f5447a0c2026284ac76b212951163b48deaa87b1dac370543785ae28526e9cc8108ee374a228c655055e3204967877308a150be1f090f2a85b29141db8a16a84f146c28f869ca84b29b45598aaf1542) (ReplayFast.packedGroup 6 0x3b4173854d021602743d690070e260b923d6c0e90a9a2bb494d80ed0a9a09a42ed810b172a4adc77985bb0eee2f0c173946f01d22bb426985430f5a18f43ee8a1d144226b410c8f9514011eb65178a7b13864e647cb8e2b148a2b7410c8a168eef153407480ed15da09a42ed84d30a8651bc5ca82e71f161eb402c81392582401c0a588f5045a190c41d821f0cae165c2dd86ff0f660ac470882a9035a1f344098195255218f48c186db037a078437187772646197c343868b276e0684284889f10ea1d0413094368f6709a4076854d01d22bb42ed84d30a862e543d6814b0c8616ec9bb85408f5b09a42a6810b0f651b064ed8f9c81db03a4076875705ce01c43d682690a9a1b04508c5db0bba134c0878dc1272d1b0607686c104d2277e2a687b3a6ee1b723d6c64f0f3b1c1c77346c181d209a43ab918d256650543dd92cf105d042e36080e881db03a42a680ed042e042a378c1f719ce0f64426410b82164c0437847598f9a346a378c0e904d203b408582e7013a1bc454a471b885a4b92378c54d21924ddc97246c1a5661ee22a0c54d1e1512863ee900481db042c0768d1c86ff1a2c5a58cdc81db0b9c134809d01d215347ed85dd089a176c25084d3021e0114577865710064e5c172835d048e092c4098f0d0f8e346c7f28569031a2af404c80ed0be6082c83e410b84d203a48c6810b079e0dfc665410b81d209a48c6856b0a822134074810b0eda4b12085c0e904d246342b58d2d105a1eec1f1810b190115ae38b8e148a830b9c13480e911aa027402c8d1d0943153436e9377089612ac75244318dc6197498743a58c4618841c7c8d519010d4619182f084d30b9c2fb861d0c1a09a214ac70f273109a65608a4f151e30c453840f3902a15349a740e981d20b9c2a680f30bb6327413487cb24a109a607982951076153407485db172a0b9c134807106a210c473e87ad11ea1b7429e879d021e0f640228423071e0e92218c83b0a9a176c5ec882d082237ba1a8c83b0de109a607980e9052a51bc17392df107615342ed83cf1f8220b46ff85190ef215a42b8822304d216ec1a9837d288d0d3e54c8a5115ce29ca14ac0e901e651bc95780e901e651bc173834f24da46ac17380e901e60d3c14a8ba5054e15342ed8351154629dc4df84a1070a3e5421893e889430b9c55180f3174a26fc53b80e9172a0444089854d0bb649fc0228fe5099e4b3c6408749058a3e549f487cd1db110c63e690172232318a1a8c2e701d203cca378dd3069f15342ed834f0a7a14dc26c434f906e2e5492f86470b762c5a14ac54d01d203cc5ca85db02260d3c55e829505ce4fa41a88aa3126e265c53b8a55155627e4520859f06e20ae403c8c471de616ec4df8ae7015644c439f8f6109410d463ec8294869f1f34155901707be146473e8d0505de4a3417b833b01b616ec2b5429581d203cca378b95022215342ed82e7154e296453d926d106e01c41a78ae70e66405c413835105290e9e2a685db0bba0444228901707be42cc73e8ed71fc90a56553893b133e29ec52c8aad142e10c454f40f381d20b9c2a685db0bba3274079944b052a1f2c7fd85950b62054c7b29173202e4aba1d2c839289615342ee87ad0dba3f942b4810f1dae03bc1d2429581e6512c95782e701e601c42a680e90bba176c0888113069e0a5441c83cf0d810d463dd939e869f1534786927f0e3a0b9632881af0cf10a562a680e90bb6177408882e701e601c417280f32896153497280e90bb60e9c2ee811302220b9c0389173202e0d441a78c81099e143402290c7052a069c3db88170a9a3f942b487c71dae063c076820a86a3153407485db0bba044c08882e700e220bc3dd87bf1fca15a476b80ef01da3204267850d008a08746bd835326764aa2079c3a705ce153407485db193a177407987cb1ff616542d8815319023d9428c82ad202e2d4478686dc81e703a42a685db0bba0e9c079844d255e0f3c0888113055e32042678af681e70b9c1a880f325bd0d4617380f3109a0e9c2a680e90bb617740888113055e320428c84cf1a5a1d6441680450f760ea41a483510a823c340d78ac3032a06f416b93e88a834b9464a40f3874e153407485dd0bb60b9c38d809d0f6615049568e7d1bde3bcc02d80f3105e33e41f440f38b8e13cc3dd87bf0f9a48dc412803f025608ac93380f303624962079cabd01e606ac0ca81bd27d234fc8784825975e0114401824b0cf11ece7868b7e8e3703a47ed83a70a9a17742ed82e70222044c15784510e36205c1a483df0f8e200c64286e3175e4b947f294390d7a3b5c9f4818f01de03b48da89c713be2094508471b86a6427c2678c8088a30d3457a8802874f03a41d39423089b20d47ed43a785ce153407485db193a17742268765074e1f2c7fd85950b6207dc1f28f64874f113417380712896153407485db00ba37bc2ee92e5255e1d9402e83e10222088c41787bf06a64c9c1d38de70516517a226c05d01d20b9c226884d08a21f2c6e78ce688a311342a680e90bb601746f782e725ca499c936918b24c9113602e854d01d2176c6f780590bba0b9c7f294390dba01e409683e1044642cc04c85b101de03b42268baf0ca219f45988676889b0f8402c805d0d7a2a3c22887331a0a4cdc3428bb3089a271c8a193b914221b949404451905e405c3df8db108a1)) (q (ReplayFast.packedGroup 6 0x7d40bd82250066111408583a509421ccc07992c1066e195c154821f035a4ef2079c1f5006605ec226810b01e63202250c1f5006605ec226810b01d211141d280f3044a153464092c1066e1bc404e8657055200fc10f81ad16460b2416781952552159c0fc9458889b042c0748445074a03cc224854d00b223543b7939905521cc41268edb0bb90e96074854d089a1e6c7c8944f15de025c154875904370b3c0d3c2cb031b06a419c417b8c461884640810b01d207d42228033031a188c31084490a9a1dbc9cc8e1105521d643988249049e09343da881510464294a27821b059e05ec2118ca6831b153487e8057902a3842019c10b00ae00cc079c54d1bc500ce07481f500ae0894222810b0a9a00cc07992c10eb20cdc01f818d0132069a0c6c54d021603a40fa80f300664b0402b82250b7a277c0c641a7888a0cdc04e8449085a153431e81150e661a1c0de8a950942069c258856c834f069c105820d05260cd219bd3c91729063604e8449085a16f4a2c801f261e19847f687dd225104562188e9281e7015c074810b0a9a03cc08a87cb0b5e163c3ac80c0822b03cc01980e903ea112402b8445085a042c2a687b90cae32043ac916f0ede14ac3da86db16461efc022817b0dc609241268195074a3c9c5ed8337083903ce07481f5088a186c0228449006610b408587b901e500ce07481f50892015c1128445085a042c2a68fdb0bba11340198113021e02740228aef0cae1d64401939706ba091c12588130f8e063408a8ed7066a15b410485af1c9e41f465082b7054241ec0ce89c9134e2b744e641158a9a17744c4914700f22b2415c40338a9a015c22685dd03ea03a42228449085a042c08a81110c3604bc01988030dc616bc3ac83a58cba0a863ce89f4822b01142b58114844b03a42228449021615343e48d970ca61d9c57692dd28163cf47c14057821607d421680e90892015c1d286230c424db43b78431273103ce32b8c8108624f0202bc61d01d2042c0fa849b0c4618842a6833f01e61ecc02b8759253615342168449054215b41128aef27310a8683f85a105410896224842d0ace12c419a8c81157a05fc112865727321b8437185d7026e0d742578197185641f432e879c895f199415b89f480af18740fa87b3021603cc19f80e9089210b42a68057095e1b8c779907f0ffe205468d865d05411ece074810b0c46188430d8aef27c61fea24dc6230c421f243b38f8326da126c3d949df8f963bf2295d475105d0e3e19a820883eb0e3c08580e90a9a2bb42ed85dd09a63cb40fa8fb31df6011447a91f30a56365c32b82a9035a087c04e847d2552065425e81bd03f242943cd8c8f0e664e3a47ac05911aa04520fac38f03ea03a2433c7332779086e10d8657055245723dac041007e1cc49cc43a78d7236ca1c7c38f074e34722a3d3db21ba26a22a0cabd13e628947b78a94871f188c310838f02150e9e30e810b01d21534a1c8fe50b7a03cc9c884d3074e3ecc577879a874f0cfc2fb83858eb228944f98547276a280a079c0f31319042e074854d021618342dc8b951e2651bc2ed8727070a37bc02b805b0a6614543208643098220ec095817901ca3bca1c2c0e92742042e08593f68543515451e4269982e05544174251866237920fac54d20861502085c10b03ea09a407484491a1615342ed85dd1fca094402189df09b1094635284f5042b06c485041f584d2042c10a83850e4e03a422290a9054e15342ed927f0e92136428c821d035a34b41a9825121561eec1e781f505410e161348215085a2fd437193a4842b0854393810b04d21ed40748acf054e15342ed8f2d074e010c1c28d0d09b208740d68d2d0a2a42ac12887bb0eee07d60fa93c48e93088c80143a78a9a177408985db1e5a3f940748efb159e0a9c35284cf19f61ddc9678c810e92072c0d4822306fa065442687bb1055085608582690f6a03a4567854d054e0ac419e847f089a0e245fa8efb1fca0e9c2ed91830dc6472c126930900f21314116914f03c22a3c5468a910cbe068444f88a5114e219c00e8a0d042a29e447a89c0842b1cd412b82150d951ed61538ba084d3042c13480e908921ed24efc05d01d211242a68651273606bc10e82af0d724aa23dac54d0bba044483642698a9a042c2ee81110bb603a4836842d24fe37bc73e821d055e017428a920d04d234b470187bb13be1ed49e249df9c060abc95481972676198c1a983cf263d09a62a685db01d21774088906d1cfa37bc28a920d055e405c3c984ff24fe08742168269089a427c1a9880307521b8c32e926f15362a74499898f12ae283c54c8a3d22021cd4974410b8216277c561942295ef19344ce4ac381d211243288bbc86d72ac44fd836b1459277e085854d01d211247f28eb90b7a3b5c2f0862101d209a426c48f58156034a45cc685154d1ece3e486551795074e3e481d28217042c9fb41d38d66074c32a869e8f5b1f9c517479d941e357ca1047778d7e008425e410b8c461884640810b28450b9e5588aa716922a7a134c04104d1042e08580e917ea200c84f838d04d31114836410b87c21c9c08582232165042e311862101d2042c84f87488217153422284f511721782076c3d70ede20b2074c26901d20b9c2a680ed02161d5c41b80711422209c3dd87770f3a277a3bbd4152319042e3bb80e904d2) (ReplayFast.packedGroup 6 0xd52508c1c505ad280e088879893bf1ef44edc5190bb5262663c80a1281d23d68fb882e91b710a42af48a5865e0b22411c1c507660b5a3f5c8db11491ed614086eb0f111ece4cc83fe8f4f3cbc5d487890f0e3f2c4cc47a18ef2320408983e3275a20ba1a8c2a506a11e7e0ea810486a302e41a8479d8026003c2be89508f1b21d458480b120991d26009800f08b22542295c9eb249e10f44fa44a59ffe197a207cc6915210cd621e8b5b0abe065c03c900a852b19540e793d083a71dc4640417f866a103c3b781d309920a546d681f7252a06342648295066a103c0e98dad144a1f743b781f719ce05fc04e826704e20ea43e5854f0a621e8c02e8a17153e2914992830705b20284434858f08f2129424f820b1892465a0bfc65302fe1e7c961440f831a0cd43b782950992074c29587cb1b590cd626492af052b063402e84c903960cfc3b787a30f1a0a543ce81f7075209c41338335031a1dbc0fb826d04ce1f2c2a7809d052a1e8c19f87ed00b2017401985cb0cae4e6489086e302361f1c7088abd173e2a3c9bd936f0e92465400f840e8e93262c3a443358f96153c019809d14ca28d45038a63060e4ce44e882d9014221a42c784790b6e127c252820f04160cd40cb93648f3b074c538478d831a072c3b787a3067e1fb40e980330b961f248798653075209c413686a722421b6c08d86e30e1e29c42a784731c222af45cf840f14c228ec919874992aa2a3425989f28de3289450683ab14751b0622c868305b5074e0e98c6684f7017498185db022237bc9cf423d97523f1c61e823d04f5198e3ec8aaa8c7b0c1c56246219d12286a0e9c62103a64fdc19f8a3a8c4306340e98a3b07c220d41c1882b0f7e1d2230ec8a103410a5602c805d0ede0a520e9c36b03a615d401984c91572094c0c688070b96072c3b787a309433c8c5d48a8f13162894250857908b22ddc3d0461b854a0bbc69082f6840b1d9441882048baf4ba4881456ba7f620ba2a0c46708d23f8a0e9d09103a628ea117c36107fe08bc1a244b1a4662664589836107fd12b637b865e89530d8458941d38aea063487983e504e20ea466b942f00662ae45068a93060e0b6405984a908ae15e40c6942f21e609c4254898b12aa09b43b9868104a60174403865508ee2b4c0e98a9113ae1b6c14186e30f1a25943c444a999764fda1cfc64d22c10a861418c74831b188c3108c810396063419f8c66831b18741cf81cb11aa36b401985f70c3a072c46a8ab9031a0e7c15084a90066072c46a93ee85434fbc6d684af144a18f4150801308d2119c5d4898b095912be50d87dd148912b688187dd142d0e7e1b5861d0066063455c839f0bee187453884a998f202840fa449b8e1e4a64752439f8bee18744c58253073e126c51b8927140628fc1458c7889370e7c30e8a710b96201c2fb861d04a6072c36388d50fda262c24d8ba90943004c5478a0d08d2119c881439f8bee18741cf449b929228a45108a010af215ec23480b30fd62b821cfc57914e10636019861d157229c40e587c90ede0632147caa7051e285a1c2c83517e50dae0198a60831b17dc0c643378f9a3ada150c5791b590a5e14189e0851f2ddc78c8b0c851702cc98a4265a8d228920e5c4c927ed06362bc84571991042e52b8c15153903a63ff8c330ff5015e9ab8a60806703a401980570c1a20dc84b40578a9a0cdc576810b00ae00cc3ab8a111901042e02b8033066e1d5c3d1853111aa016407492490a9a177495b810b289e1b742b681cb025e38441548fb1031a0b3a085c33711aa01642a680570bba4adc074810b0b5e15b2085c0e9021600cc02b83370eae1e8c29888d5089210b402c839f0542325ca1a417f80b201743e48d970ca6502a085c33711aa01642a6829700af03a4019836b066e18843118057190200cc41c80e924921d5c2a6829107ae05fc3db90611fca12a42b640578c461884640833711aa042c074803306d649243ab944b0a9a513c02b8b8502fe025c7d9856d085a112425484990f5e1edc69c86e304ca099c19c8cbb10524c943df90a5032e1f743318a2680af15340858057066d072e6e08045051638fa085d36d006603a41b5833724921d5c085817f0c3600cc19b80e906d6042c5c2944b09420e142248623066a50d437186c11a720a3c0e584ad041d05fe6e0804505161ec2085c62301d200cc19b8385073e05fca2584a1095e2074224836b0eae1534258849b0cae1d6408544b180660cdc3119442873f186ca21410b866a0e7c2a08079026e175c37093dd04d61b8c08589db26490e1619b84b1094218742fb854d070912c686180e8895f1e9ca1a44a18c421ee419b444d81aa258a218c1d5227d0e9600f820a86d71abc03843378066512ca11422587ca075c13b41f58f9a0f940eb940e82f70ca400f937e822b0ccc07b410b8412061413b40f392d63cac4b3403382161534019860d0bb6134c0748f1328de2e5457685b9022a4e8421680f32582052c7088645102610c49cb40f381e6320208ac10b006618345ca80e91e2651bc2a68aed01e616e40bd842d1902052c32184ad00661834a37854d02164b0407485b9172a052c322883b073e190c2918f1302a6401c2ed84d3222e1d6403c8ed701f60ccc08a87330d9a3be413c878f06d64bc20bdc033274203a2079c0590ede1ed447a403381d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c41b8833006609ac277860d07ca43cc3d1873304de328c1ae87cb0b8232d441d87d914ce29044df897113f246c433389dd1c0631ca2e0c0e3196a1f2c2a7860d006629ac5568ab113862a9c34284570b1616cc52c8c43153e199c7e989fc89df038c41984ef255d14ae3268caa89df09ac07180590c1a0f84a1781f70e660a3c22b84ef0d0a2a8a277c0e3106e1834a17805904d60f84147845703ee1ccc2778685154913be02c826b051e115c65980e3106e20cc306942f00b209ac1478457243211ee5568aa719662ac2147c7cb0a9e038c306886908f6162a135c0e310664abc071860d04d61e8c139826f0e660f943e6852b106620ec41b80590556328c5d982f706b6186c1ae82f9014203fc9418033051e13bc53c90ff13a513be01984ef04a6166c2be8c2524c248642bd8ffd0fb2265c2c1814119c513be5338a65146a29a495589d0851f29ac4cf8a7b12762a9c5228ab10dfa27f44f086851ffa11a423386870af6336c735426b81c620cc95780e310663724071883328ca00cc0718837107620cc2958d7304d6204c3068733051e19442e08abd184a094c27792190fb2265c52089f9188e4e1c48b45c19fb206c492644ef81c620cc30685cb106e20ec019852b04d61ccc4098d73051e19442cd8253100e267c49d895f154e29149528685278611a47ec89fd0d0e311c4788540851f1d24a32859b184a380c13d828f22320d743fb87d90bde17b44cb8aab153629045ae8aa30b3a4ba45bb8cdf215d0a3e1538abd0fb2265c54d8a4113f2197c32e83710517027c15c427b8b3630944cf8aad154e29145588a9f05ce22e46218b77060e316c14785c084d7038c4198dc904d609ec145940684d70f84071860d105e1efc3de8833106e13bc13583530306172412787f50e5917263dd931289df0f840718833107601742e4822303622d82145c27b0066038c41b883b106614ac6b98e03184a13bc129865f032e17240de87d9132e2d74551868b05160b6a2e4c3e101c6183441787bb00b20174934427b8066038c41b883b106614ac6b9859b07c2183441787bd0f76267c49d8aad142e2a9c5228ab1254a49b46f887350d0a11a414785c90d7209ea2e4caad060e257c4cf8a9f05ce316c2e0c5291ef62392295c0e310661834a1792ae85d305ac5dc42198f9a188c69b418d8eca0cda0bfc6531b2e12841f384d50b825112087d0bf2109038e0c685d5021e153c6f18b4b255e043c071817f0a9e08620bfc0e326621754087818d02fe446c50481f682ff038c08787cb0a9e4dd2071c5d5021e153c57693f7031a038c2ea810f0a9e276c80b40e385d2175408787cb031a2d3c02d817f01c6446c763896903ed038e17485d500b6043c3e5854f031a038c88387cb006617249b840e38baa043c07185b71ab1038e0c685d5021e1f2c5a780330a9e28345308b5107522e84434858b0142038c06e8d1f0a560e2415382ca974306342a78b9b8a2a176a5a8c5d5021e06342a789db03ed0ba62ea810f1ed611d43b8886916a20ba48e34b51821e06343e585d528a220d48b8854f28cd2b3e82389b895734bac55845d582fe043c2a78c8121d60634087854f0f9605fc64085d51736054c2ee45d58baa043c0fb873308ae1a1454745d5831a05fc08785d50a9e32048758d969423153c86c45d58baa4fda4ded2b10ab523d6019933c8de31ef46f145c381423372087c10f18cd15ae3a091e2839720e49f3410f8396043c2b5864f0e1e07ea2b5c1cb1696043c0198ab914c229c43a4833f144a28ec5d4818d0ad60cfc10187ed0b96262c5498a8d159e27cc0cf831106d212cc37a865b1d464c722b5c76d067e13542b58a09055a170c3e08aec8baf061416745c389aa1db402d86e1030a0dae76d82ea84cb065c8eb410f94e2072c0c68b4b02fe09942eb836b0e1e1fec40d803319aa128432792a1013a3a9438791750cee111c0c187cd1b8a20942558c81021e04cc3e2815f05de06ac8fd436b84ca47dc0e5818d02fe0994250836b1696175c04e86f108fa2d44156873319aa1f34101803315ce1a1c0de82f70172195c2e18a25280a3cb426986d70d9a0e840ca84b9032e28cc626879b13d51bc60c6817f0942320432b87cd19aa1bc426986cd0f3628a451f919b13ee35ac97d832913791bc62ef810f24d62bbc36f45d7831a1f3447a44a1a3ea365a132c1cb067e072c132876700662ae45a585d7100e172c2508a0c8baf00cc3b38733125625fc4a78a1f140e299434284690bae0cfc51a426586d6099450680331572072c5a5833f100e172c250c4a1151d129e0e181ee84cb072c1b586f1067e05fc5a583e9029e3f9c1d480331572283419f8a3b0ca61f241838dd9060e48cc7e486530f920cfc10187ed0b960992251cc1d197509961838ba9144a2a4c1328add037a26e435384770946129c35980f513ae01e41818fcf0abe0d848ce46f1941a172c0198ab91696072c0c6833f1b2e29845478807094328ec37884a1060e284242cc2d9016221643c68895021208ba5bfc7cd07be4bda5a5c1cb256617562ea83e316a117560e58b4b0f7a2bb42ea81ca96a305fc6404b4ba5fa072a2eac17f0ba92d2650a830113f51e364368c3d10ae1e340588f6295a717748df85df1a621f140cc84f517920d6a567ca25147631344f94ac587ce0d42561c11307c6) (q (ReplayFast.packedGroup 6 0x39944fe420580e2038c41d883300661ee43068d9707520814903803301c601c441d8833106e1ee43068d970752081410c945684d31ab47c0421991ea46a418380e30c1a365c1d486530ece1f242cd82dd05ae2cdc05981bd0fba3c8c9198cbb073e3ef4029869f08ae11dc2bc86b3007617244e542058ca61d9c3e48a1714f61bf45228a6b133e257c517830715ba423c6298fc9037a02cc65d869f08ae11dc2bc86b313c2172447185031efd037e2918d2480e3037c3f68071255d04ae10c8c8080e309a410280e30c1a11ec14780710a9e36f46738c8115fa4d2c28c88690b6a4cfa038c26908f60814071860d0baa32040388a41079e3f0441587bd156e04aa038c5d504d2081423d8c8128a22a8c53b80e30c1a0a3c50980df060e01c455584ef0df609ea277caa3155600cc5338a770b360c1c1fa84ff09de1ad437c87ef0fe218142ae91ff076a160c43b46059f920b5c0e2860489df2a8c55583070fda380c13d412b81c61834365407181c61834038853720e61d8c3d787b70f7a092432385db0bba04ac3cc428f8f9a0f7c415426981be1fb41028269255e038c27781131902199c14785152825199e071860d0ccd09a606f87ed04d24aba3d0c9cd063a26ba262c05b01c618343e484c522e1106e64089e7135a2b1450042eb807635343c3426981c620ec06f860d04d20bac2ea8aa308360be45ae872d9766314480b441b8066299c53b859b01c620dc555883b1482265c49b84ff0fda183440385cb0d6a380c37986fb0df21fbc81487f10aba47fc2c1860510da30f450988cf11ee405c20d873325d2110a2c1c0791482021c748811f137e27e42c1832f054e447235aca7700b6038c306827b14261f341ef901705561ccc3438c73037a27749d58bb284f700cc533859b132e256c49b84ff1f861ad42f785ed0fe6181413d90b90d820ed405882d51f711ad67e18997126e1fdc1ba83730c0a3f2c219879107ee48f2302c99712b624dc61e887701663dea20dc90b19ba051c30242eb81be00cc17582690ee2038c3069017107620dc01980df0baa299c49b895b132e2aac5098a7714822d743b880e30c1a1f2441783a91f9213fc32a82dd015602c420d86f90bda10cc2ae90511cbd106e85c8b131132106a2eac7d901bd106e91982dd016602ac4cc816708090b762be8c1f05b909a60718837040a18343d0803301be09a4175c7d914ce166c53b42698066037c071820519020f8c0898d710c1a19543e4882f0e661f642ea80e31076290441b8aab132e24dc3f68e03153631cc2ce87871f96044c071883b0fda18345da85dd0f8a2b0c1ae8de70fee197c15885ef2389037e10280e30c1a09a406f8dbd19ce284435a40df84d20bac957820504d20bac20d80e30c1a037c038847b190214dc83987630f6e1ebc3de82490d97176c50185dc88f7038c3068113275a4b8a06fc41b01c6183406f83cf1d9220ac41689df1901106e071860d0f9251444158c8107c64aba175c47b0b820814071860d08360bac6ed8faf19010bae23d82051902038c30685c11056095428c88b705d5106e23d80e30c1a514420d87ff20ca177c5af8d3088f7038c30685c1105605546368b5f1769106e071860d28a21704967882a84d30814071860d106e20ec419841b01be1f2c277826919024abc071860d0f9609a423d8667a02e1464a09447b88f6115c14740df955a1eb45588aad154e1cd40198687037a291453d86fd0d0a49b44af893b133e038c30685cb0cc6285c3e683df202e0aac5d98779182e0bdc28980c30b7e037c32146638d0e119c234874b0a8244041da887e8837038c419841b255d188e3e480e30c1a20bc1d491fd145e1e7c4f08e6513fa1316152940d03620daa20dc205098a106c2778113190211d414744c581c620cc55688370c1a0f7c80b82ab0e661dc464081130caa0d6c1098ad30bbe380c262441b8066038c4198a6b0dfa20dc5588aad12be24ec4cf883b148a08142e58a17060e106c399881b0ee2320432a81130baa380c3938a9f24a61e1c21685230c3627f41538bcf06b642a410984fd098b1314365461b9d2212ca2eac0e30c1a2b4a20dc03301c620cc5358a7b1076291450b83070dfa1f2441b8ab1155a257c4cf82050c1a20bc1d483e31f92320427f82d905ae2cdc05981bd0b9227848f581050835172614181bf1dba101220dca5918862a7a173c0e30c1a09542e08275105509ae6de827519cd08161028e2904d6038c30683e1105a09bc41587bf06a60d743de8dbd040a00cc1738b9306fa176c278841b1aea16fc3ec924a85cf09ac071860d07c220b43b282050cc6038c30683e1105a09bc41587bf06b60d4c097835d0eca1ccc3e68dbd0fda0a1401992190fb2299c49b895b132e284c5208a7716ba09ec3718e030b9206c4966427ba5d216742cd87870fee3f2c2f78b7722020ed43c6420584f6081495742858f921dcc413420581c6183412a82050ee6376a13dc26b01c618341f0942f105620b46de87bf0f9a1d942e092a503c22ab4071860d285e2a9c50b8a7b0eca2ac44af803314d61ccc1298df10d0a11a487a8e0304f62a7c93c82e70f120fd462d82330a520a1445e88ec8b831ef4071860d07d913be2a780e30c1a1772135c0e310664abc27783e504d6038c30687a304de1ccc8798833106e328c1ae85c10cc6) (ReplayFast.packedGroup 6 0x182434085f7006607dc533895b132e2abc5098a4116ba49ec1448a770e861d142cd8b371f9215ec05982d710f2172401e41f798d2065c92e40e381c6072e01992da81c700cc42585f70ff61b8c3ff838910961ffc1ae80e30396299c4ad899714262d7454d89f90516417a0e5c1cb0fbe2a820e5cabd0cbe1f7c4c58a6d12c20a2c4ff417f94da420c550409d80664b6c019809d02571c04559409d813a00cc943854d025635b48ea87ff28723f9484f85bb16be3b82095c54d0bee00cc8f6842d01c74b4c9d88ac725a64ec474b8e950e6e0edc5ae8c390cb902762a68033109602745588a43142a0c1c6b691d50ffe36bc4fd409d80664a1c019884b0a9a35b493987ff0dc60d7484f8b5f0bc20d2c1a68655013a065c0ca81cf1d52271a04ec40f141e417c4fa40718c9e3e02019c07101c618340bf80330eda3df2019c07102fe0864071860d006603b404e87571226320204ec0e30c1a07dc04e80ed19024b04975409d95622c1c0e5403380e205fc10c812b04aa038c30682050f72027401992eb0eae209c7ef882d0f761efc20f827b200e2f6c1f4826d25861b8c0ca81970cbe4c8a13dc70d1be61ec212ac0e30c1a01c40bf8205006607dc3dc809d0432095440385cb1562267c4af90e5154e28bc53d86fd148a285c992830708fa2b74629908f138602cc0e28b771baa23c49c4421980e205fc13d87dd01c618342e580330efe08143dc809d03ee095409582dd01da0d0c3de87bb04f6287c492894912e628845148a01190204e41ec816f1226401c399822d25d20dac10c82f9077e0a4c21242198b3608643c6436b8b3617bc7e39369277610b446186768687172c01980e30c1a08143dc81f704aa04ac16e8e6f05cf06d4640412b970a04aa13dc0e30c1a081412a827b0f7207dc0198a6b21ca2a9c5178a7b0dfa291450b8b07105620b43de87330ede41bc640813902de401c17382f925150b9e11692e912be24ec4cf82190f1a0da44fe919108460a4c64889e084ab038c306854f0f9636f41358c8102b2055412a427b83ee1ee413d83f501c6183410280330b960b743ee841a84f70fd4071860d040a00cc40385cb21ca285c13d84ef0a9e1f2c6de826b01423e8412acbd510d2178c2d98c9c840b1f2469141f781c618342e082e7105632040718255068631b20bfc07101c620dc41981f725662ae403881f72566038c41d820528ae01c40fb82050fba05fa0fdc5331b3105fe03881f72566038c3068837107620cc102817f013a07ec4f3831106d507ee95980e31076017402d860d0eda1bc480f83e91fe61354419883703f50dae038803301c607dc102883b00ba4acc02d860d0eda1bc480f83e9075213544f38371056e39ac1ff93d7032e272c13c8329041246242ed417f80ba4acc02d80e30c1a1db4378901f07d20ea40bf879f098a1f744e5885113cd081607184d528264acc071860d106e20cc41d805d00b61bc480f83e9148a081404e836b01c620cc41d8a4500ba4acc02d860d0eda1bc480f83e91fe6135441b831113fa07ee0fd84ae86d700cc0718833106e20ec02e92b300b61834378901f07d229141028aa714f602745178a6b075211ec4fe852b03f74acc15684d500b6193c0fd8c110cea0daa295c0e3106618349598ff309aa1db441b84af9bd61f042ed447b86be3d0415b8e652616270c0cb89e104f20ca41088209003e06f45f48a58840b4acc3b6805d01c61834311817e83ef038c419883700e207dc1028ab900e207dc23d80e31066081441d852b095d11ee071860d0b0612849b9847a8a57038c306807103ee20cc102803308361f7401980e30c1a20cc102841b0b0612845538a7b0dfa320407191fd0e660f9c019883314d6257c4cf87cd0d0e14ac1d6827d03824c2c4f089fd064235aa295c0e323fa1ccc1f381390f9a201c2e58b770d0e23c40de898884333f2c10c87868837160c25087cd05a6287c5178a211452320429591fd0e661754188831b083517562cd8c81027225cc4a489251f922ddc3d386f90fe21eca2c1c76f0f4514ae2cd89731292201c1d4882f0e661dbc640813916ee1a1c12e8c088943365c1f284a0840b23545bf41f781c620cc41b80710f72081455c80e310661ee46b180e3107620cc3dc84af0b9600cc071883b10661ee416e847b01420c1c629803301c620ec41987b90b960b7423d80a109de4cf451483070a9e038c30685db01420b6416d83a9037a070c0fb89cb0ede1b5436b8c8121ee02ec4d684cd278a0aa44f344ef860e314c517447b8f96038c5ea8c0f10d10b76403827b240e515c3ee933d060e201c492894912e62884514859b16ee0b7416b82d9247a0714059846711e215e216eca29267a28842cd8973124a25245bb8807076a0ecc4788c79262a15e213dca17154e29ec37e8a4514d6267c49d895f145e0eac1838fc9211e0b640e280b30162338c2bc88f111c600ec9748859043313ac276931c840b01c4071883710661ee455c80710f72081410c920701c620ec3dc821928ae08643ee803301c618342a78ae904324cf41838d970752194c3e4883b143a0b640508bd50b6a26b42ee84cd1f42279c961852b0dc63054513421981c618342a78ae91b2e0ea432987670f9220cc41d8033142e29145358a2f14b20c1c84781bd0bba3e8496186e3182a2a7c082852b13c2))) (q (q (ReplayFast.packedGroup 6 0x13021bfcb6b08c20dfa43fc2990d76359a439c3a9210921a6049817301e9219e700824f20a5216629c8e0887a3165c2cf83d090a300fc1109120902720fc6ee47f58f761c4c87047f1876e0b6440880a10bee1a1422b85928f8716cc23985928f73061446482068f672f4c04b8bc28f5b0a9489547998042130a392c1d50d5a1f3c32693d10f3e0ab448090f526e51c363df87bd012e4262378c7bf26b91bb6595856c8dd7261c01989a289530d8c25446cba282320235aca3b141a26e456e8a248ccf0d641a981551fe9198e7508e21273918b66fe8a6e8c53282c1db8a388c4f29142f38a348c47184c320460d83a22222302c9fd00f229141888e6d145d178e84f8d868b8328b45f58a288b4f1f7c3f08a848a6b0abc5a244b7a7460112036c6f500d9103604485a70abd06e60dc804487e7060c73043d3885211aa1e8cb2b0ad1078e32f87890466078c8e242bf9e962a52115c611233105c6827855e81c3157c53640c582d6031407085bd0b8103160628331012205c46d0416b81c216fc63340e181c2031400f892318cd0386062801f066203e404a83d10b81037631480330c59031606e80c524b60f442e0816b0456031405d80e10a6a00b406e83d1022e02f4198801f057e0f4c14682711a510f4e1f9837d22150afe1eb8c811d060aa42069178845705ac06e83d10a6a038406286b924b602ec01686bb0662007c154822b035210b41e986ed1902444c1e78625214649dc1ae82be87a30cc404881711b9905ae06280bb01ba0cc400f816b04550afe302925284570aa40d486ed190211bc25d852d23220b220b5c33102d603641548ad082d7031492d85350d720e8415f83d301c202f405d802d01ba0cc400f8dcd012212dc02182a903521bb464091130f96189488f91b30a423db43e0822b10cd031629a80dd0662031405c816b0c1a01e404880d90b82319c1e885e3085a188c6c793f126890f46299853919020f4425b45e3803e037429a80c502d6183404885c118ce028425d84570bc6188e85187cd07aa185c75d460d818a03741988dcd248e05dc63345c99af229aa0b5c331012a44dca2740c58b9225e40b580c48b931724062402d806600b22e4c0dd066205ac6e680910b91178e6c78459268917260ac84b702b617046c68c668b8306a4154839324ed14d607080dd0662007c29a805b017605ac85389791c5914d606e8331003e14d42e485e3190211bc2e045e3851a06a4689453581ba0cc400f80950352429c6158c810b8211bc6c940e18662007c07044b7a32212dc02240e18d66402206ec0dd10e6178c01983310baa03842de85bf06ba0e4c1be86230c1a0a6441c85351a1e2ff41ec8bda8c4700cc35d860d952a18167a593ba8bc70cc406e85bf03520b441c991508bab1ae485345c98662007c6e684c1097e05c427b9191241e01122e0c0c50b0706a40e6820c8a571934355867689df1fec27c864a898b268475c44b3854e0b2c8558097049a0112257cb030abd11ee0c887c319b21b6c27a86e088a3206440d815e883f33b4312862719021dbc66c441b8eda1d9c23c440f9c02414c09a8bae877f159c0968ed715de441216ec83d212d08663268dca83ef07dc01992a683ef00f47ed8b950a9a176c10c828b15221f7c01e8fdb172a15342ed8219051607da10cc0331096103c0958033077e3c34a1c85970b76460c2d6803304322abc93d82dc881f00cc2dc93a11de637bc27992ad025a016c02e909f055e11449a342dd9e1a50e42dd8e56843308643ef80330b9624f44b089a3148e2a8496983070dca10b401d93a128723f9452d85bb0b5a01e421d89c514fa41140b1816511e2266439d878884331f7c0198a4725a60c1c21693a128723f9452d85bb0b5a01e44e28a7d0156120c6a9403d85ba00f40198219174e4a1a1dfce1b14310dae09f813d05b10b760199287043200cc095803d051621045e382dd068721045f992ca85bb00cc2e5893d12c2268c5578aa114da48c497789ff25a61b9463484b3013e235a145c8411c8d095665289dc84334d8c0fb403d807a17dc019821926322aca10cc219006600f494382550bee4c6430480330b962aa449e8961134628645578a4714fa4c3484986851e2648c433142558066212c71c92da843300f4019812b250e17dc10c860904aa4c642fb8033155224f44d18a19246229f484986850a821a1a12ac033043217dc12a842d05134c6496942558a9a50e47f291ed0b7635b483f87fe843317dc98c81f780662a5a01ec033025600cc953803d0395038e51b859b146900f601e864d01c600cc71c884b0c7218c4304860b0c1e1c9401e85f700662af40fb8a6712b6265c5578a13148249ec1448a7713f22cdc7e890850e66166c62381bd0af23f2422b85c90d421ab44ee41f7957a19642fb80330b961f7c536893d12c2268c50c8a47246229f464089ff0af22bcc1298c471d2207dc37486eb006e3a8c58988d3263a2b8483b845d088507de019896103ee0bac3d341f78bee15e422b857b014200cc64082531346258449e85cb0e66238c57088e103ee296c35581d90d4107de0fb931d0abe17d403c8fcb01ea005424a41f7890210e44cc879081c700cc2a6921d109618c48f6927d0896488c0cc8111104900f6019812b00664a1c0e58033007a027695e8aa0807b0274071860f0c16) (ReplayFast.packedGroup 6 0xd745bf8d630e1e1c1c3eb8ab113fa285c5228ac924d206ac14b8d22896b05f48e78cae893f00cc38791511f2e04440be8b270bbe13548ed86cd0bba1ef4019870f0e0e2e543888b93108e04cc1ae83a91ac6193c79486450a86127c92284b5074e1a7433d8e4f1846065c3eb82b713fd358e7cb81110e2242a459342bd86ba0af25bccc810ed22de2115c5b30455357e04892469ab3191432586170a85355655887db221e00cc5434d53812a4cb2624cc49032935361e784209a8327a41db89fe9a6f04d412582c7073934ce52087df148d347687789f8955b389468e8aac8ef30aac1ef828f1052147c60b877904de328c1ad838d022d34c62d38aaf0fca2a2a696c27103bd19c611487c50f8206543388bb89a53184c6734d23876e0ffa690c79713891896312876319cd34763f28a889a2745bc5d04d0d8eda4a6a685d1f708ea2e0a683ca910dca2a4a64ec9fb193a27d267dc651242533e60868dc306aa05642c94b73839e2dca63dc65308ee31ea206c43d0819337e5738a8299b7056c734475b8ffe1d6c2b64cd99f5e32a40c691f499af28e41d88a22995340ec60e9026994f20a40ae882688470f642114a2ba2fe28ac3f48a84994325cc4a48050993b27ac62189ec992b05dc4218426991f076c5b44c75831a316a148c29107ae109206ec8350f9a33546a180dd105108fe155841d18ea08fc1a94c7585560a74131835298b71f3449881b518b5318e5e98c6298db05dc2df864a98cf194c7784c63872621044004c5b8c2e3202628ce83170a34cc6404b598ca22d62619ce0107362ebc8294c2b81220c8c1654497892e490a60ec617183930a62a8937481bb147c06e41b983720b2260fc421084e099c14e4c1d8c323202608c15b1901303e7368a3098130c848e08bff8caa37e25fec6551cc119b6336857097d341ac28c86da97b308a43278677177241ac6624bcf83061a4c33c4905a1ee3b7a186c30d1a0d1dee58a89050a3a1dea5e5c14f029a0bda5e3c73f228a1e1a467c05b119d2f16429843516252ef6153835897731f045dac6db0a321b7a5d4c7691bbd2e863e0854f09eb1b6c37084f509ad2e3676b835496ff0f6c7fc4b6180b601741f7401785063494371801683c73e6437b81e296a30d641a9815507e12d3e6598a84964f08a45934acf908630a2439c8370f7a41d22c8c19506a606f4439441588920e9a13bc9c10b4629e20eccc8103b245bc3b58276863f030418f86ab136a152c20a431f8182165c18f8eb9082a26d220cc0970ad910561548218863f152c60989b48183165c99984190f9e23ec2c887c101821aac0d891d917ba19e401087330dc6130429187950f0e2ea2060c5972666106447d8acf0b22153c3e78b4f0182164c115861519022d447c140c18b2e4ccc20c88fb159e16443e787c116fe1abc5d48b4f0d6600842a78e0b063e076c0c581830d260304319805b029a0ce46c68b5d08a6135c25d86e10a46380c3c384150b524f9220ac9c50e6e26fa18fc5911c16165c999841911f62b3c3e787c116fe1abc5d48b4f0d6600842a787c520ae2e340608b6120360c7c29982ef0976114c20a8d8c96c31d84399802116c2148c5d04ba9938216a45344b6189762d8495d4ba19aee1e1c3c786e525a92e363998021159e23ec999859700b6016405f814d02b2054c3bd8d8d02fa114c26b84bb0a462e345ae9311219a1e1c37989c30b5229aa5c6c3391a8a3ba4371878721992d3e47d859708324ccc3e785910f822dfc35980210d5e2b3c3e286130f862e3465d90570e66467c8f081b5029a056419c8d8d230e35142298e03030a12ec91d8523169e1e1c4e04b8d83b61a4c0608159105d2dfe6c986a3039e00825b0c45309f63634401814d23752d764208bc68b232b3c99987cf0832165c2c8935b02b618243088613190219540608c7b16a31dac5a885a91ba12d464e287e1136d2d3e2d493ee965b19343558ac7a84e4f7a319c7c51a891066999847311f50e46563837d083218cc1c88f970dc62d145964b4ba11224ca5a2c0331d4e00cc7064b2d86fa03146fb942896070f341a94aed8ed63202572c3cd19010e46020803f07220244917873095a706a49f9441986560aa420c839322f10f06420816f07821082568ca81150a31a4543441985522b1427d8ce909ea0cac563837d039e06a432a82cd15aa065456987270d9e2b443de854d0d3e1acc01182070832102481f911295a71ac414c820895a32cb49c89112958f0aa41959178958b0cac71e9191096d2b0e2b985710a96171a55cc3a91b3d2ade56e8a3084a305dc2df8250954b29b42f38a8a94c313946924a3b8ca63d6250ac83b28910e3e1d2838e942308fc14e43bd86463b0a12cc7870f12149412c83bd1fd22b82504cd49089d22262df801f1111280e3f187e9148e00cc51c49df91b6214a218c3e507ce10c4640479f865e1752263c7cf0f3e1c940ea84c715fa05645c649db806609b496186e10e2243e24e6c99f13862b9405383b505b1271e007801105b6251a4c4c331178925e664086171ce925a63c1840692272e1474191f5230d23d650488290a3e20aa46ac4fb0ad1233e02e83f0918720443f0873d150d22f62b4856d09f61a922a2ce450a89005e00b8e9b1d0d09ae309826a9173369453148b78d5a1934351429f84920a7a444c53f0d76)) (q (ReplayFast.packedGroup 6 0x127c3898f970e221c3c38386e315622a9c08381f5148a0644535825903f616a42d28a951386296412889e128fa0a0c69290cb0a4617441d48e6b0b22106c611425182e6291457f801f13fa321c50b82512226343430987cb105e0ea49a480a10456344c2c7425182e6007c57f80bb01ea04d43528b270c0907ee3878f9703ea291426f8aa7020e064412c849f151229ac38385751562267c4af86e30806179421982511e2e156c2ae8d250f221e1c52c842d13c209f439990cb0e7e1cf435c85d1083e339c42681fb0972138409c885f11fa181a270c64f1902344c4ed8cec897314cc23784b883f717942ad841f075210b478b8a59127613843f48075145e2cf480b83e1142e320416b81fb1399174686587cb0e661b02201c70f0e0e2ac4553819103ea041c12c849f0dc6444c3e584030f121ccc2e883a90d833654414861310991746387870715622a9c37181f50f22148c3c4873f0e823e5c52284df020e064412c899f12be24ec08d840507fe164450b841b13fa0db448c934888371ccc38781f5093e2a243608d9f08362e522c8c7070e1e3e5c52284df080a05843e58c51109e213226fc31906360c1c18889e11386285c4fe80911c69100e383870f1f2e046c24f8a451562444c4cf895f12760a04436886508061cfc4cc870f0e0e2ac43c28a4505061f2c24f8a89152a184c6ca83a90c2604e439987e9145e405c1f08a1719020c1c16c82d70142029c341822b0032124c52c44038e1e29143838ab10506278424f91130f962a2432787e90d0a1a1c5178457037a2a54309858b0f8a06ac70e42598e1e127c889870f04b216cc54a42598e1e1c1c5588a6b0b2e291424f8a89133e257c49d8f9702361b8c52c8f170806096420fc6131529100e399876f0eda1e1c3c48c810a4a04e44cc42598e1e127c54487071562165c52c8f170f9629144cf895f12763e5c08d87110dc6339c417884d075216d44e1831b083e51f43c387890a4a0a044cc8163080209644fe808908062b3212cc93b133e2c4c4af86e3056206dc8c2837b04b2285a20fc70f148a270c18d870707522ac426f8163080a1004141841e89bf1c3c3838ab10e7e1d044e183a9148a267c4af893b1f2e046c570899916260ffc7ff86ef083f278420dc35d0e1e291424f8a890e261c4432786c107be285c15781ab164e08a43528591059e27f20c8c70f020e06442d68a948323041c2a5849f0e221c3c32785690892444c5fb841f0836127c388864f21f2064437041f58e1e2a543878107093e07d441d911284a31794271855a83eb444c7b38e83160d041e37e870f14f609444e185a3093e2a243838ab1154e3e5c37187e1156a2dac0838a17061637b40558cdd0bee17f42be8a5903ea291441d84df0e6620b41d48b3689bf05d437182d5980a1e1a0fac457138602ac4af811b03ea0b6c53586830f4d041e387870715622a9c24f8a8914f63e5c12887e1156a1f3437e89c30b46257c08d86e316d6041c2bd8cdd0afa17dc2fe8a5908ae25d452281f51ada29aa0fad217089226842dc89e1004235bc69241078e1e127c544810705aa44f2083c70f14f609444e180a5015202842d1849f15122a9c5b586fd0e0e2ac44cf895f1f2e046c37187e1156a07d43c3878909be2b9c3428577020d137e129827d183a25d4522410795c2217c44888ed020d07d66ca81f51839041e29484df09ca17443f481068dfb1c3c54a45c3812614462de888084a31c3c1288a9485ab0f7c36042518e1e29ec24f8a89154e1c1c7cb87110dc60b5437e85c304a216ec2df8511142e1f8455a85cd9076316a288ca6b14f62a9c52c899f12760dfc9c4842f0b9a156a128c0a107ea05cc558899f12be144412889e115b603dc17c8327142e02cc0e18c9105ae1fa46c54adb95621f8455a883b18da148c2998791160e09e483045118a2220ec89d46fd94f6165c37e859f111a29622e1c70f14f62b6c2df85c298b72e1462d4adb9f2e05cc3878a7b093e2a243f0857b156a17dc41d8644911b024c440c4490ae5170e66e8a5885ab05cc53d8aa702361b8c16a80930b7615cc2248a590b3e11842e180930b7615cc2168869002a124216aca45018e29ec5588aa7133e257c49d865914d61bf45b587e1156a0b5450b8d7118f2242c9c48579014216fc23388cd13c251f469287411f9614a444688e7028a04f40578880919b007c56d44e18bca156c27085d0910323344408b1308860a042af840506220232446cc7915c222344668ebf0abe15742f284429ae3285c5b5895f0bee17f46b6c7a70e66405c360c7e9145d0b5653d86fd154e2dac53580c7133e257c49d83071ace1e9c3a0887910ea219444b81671ada1b045b580b10aee1a2c16a85cd0802101411a8eaa9adb0c1c55386fd14d6031c53d899f127631e448593890af2028400d85bf08ae150463f89e1003e3d7479980f49acf17f40598c789ac71f5c545451182ea14426a0d42d1569348e6a089e492f305cc6ac43e7970a0f9c4bc4b958c9e06c48718d9f25b2077a5bcd23514c92d1684a8b7895931f4c6b544c983564f3a24fc70f168a0a5e24f8d631f2e0444019864f0992183c3058c81044e12d436682af278e35845bf835d17b60a5c4ff8a1924d2065c82f4297893e1324307860b1f2e044464084b5055e089c32786cd1ac22f6c38893c71726) (ReplayFast.packedGroup 6 0x14dc302474d906e34ec36ecc1d104d108e3e784228c77051c48f880f0c05187e28d8b9a8c3704f420046078d620754350460590724b422f2c61f2699170619485c08b9f1f3c56c92410b1602ec32a8ac68b8302f42aac2ad1b1112be25792a689cb307441644af80662ab2211c5ad08ea162a0b7c16f0845126e61e806d033e1992229cdf905dd109601a84ed09ca1644740943e87db1d3422f43c382ee210c4c4438f9f9e156c58e8fa4868311cc2a7860926b508f6949865117dd07fe0bb83270849028e35d8d388077028c01d81cb839628aa051ca2f0c0e4caa01dc0a3146200ec82940a3960a00ec3f68e4b047a0efc40181ff13ce028c513864f2541028e725803b0fda2c1411e83bf100607fc4f3879b09a6504c5108a1f01464c74216843d09fa14e450e41ff943e286c3f08e4b05620c446a483c3135607fa11ec7fb00772c1450d803b025228c4725870f144e1c5457786e3077e287c051823d13ce3e44152841f135a16a432f8b0b0ab908f6188823d1916288465a89ac82531f341f3403b94362bbc08d870f144e1c243718a010f2600ec419845307520d0450f812907da2884410849a868328043c9870f144e1c243718aef023600ec419845307520b5c0de8717203a197c87e8fed13ce19740cb89731292028c60a8fa7143a2884893838e807728b450d865d0cbe28044b989491462198c1df83411cc63ffc50f8147007610fc85744538dc61c3c5138a010f261c245168a1b0cba197c577811b0fda25cc4a490fd13ce067c2298a31207e36f45148a21178e311c85784e30f0e1ccc1f64453924a25cc4a487e1077e0d0450f85f708a6186a1f6c0331bee28bc3ff835d21fa286c3fd86e30e1e2bbc08d813507da209c41486130752288424dc0331bee28bc1f38a01144e1ffc1ae90fd13ce0bec49289731292197c0cf8c47166e347c20080b102ce164444c43ed944e279c4b989490f7a1f3455e865f05721974216809f0ae2287a094cbc30ffe1fec09a8aee81471fb449289731292154c36885c109362884216843d0aaa156450e85e513ce0fb44d693d71afa324c0948239095e3a8c3f085cf146201dc4198913014628021f6c5b307da392c51888330c2609ac741928f19010fb64f380330c123c847668a31157a0fb224dc7ed124a25cc24d85a516b64da4302449b8b8228842a986590936279c87e88331462392ca0983a10bc9126e31d88411066286c518831109360fb231dcc970ff517063f6892512e6166c2e093690cc2181632e86e304763a8c3f0905314611706216843d0ab217944f385c106221de22f2ca1d0fda24944b990fd1b4e2c144198a2d143628c472587e10bca046c57788f88bcb3a8c2fa86f7050223cc3c8878911d640f22e0c7ed07860ae43f0835d1c0228c21e1ca2f0b3610344928973144600cc96d83c3144e12fc11e8ea3033e3ed4330423d8b3600cc96d83c3144e12fc492897312923f3c58e855b137a10dc584823c897f1b44729440d8116235a1f6c80725b6392c3f194010786289c1f685b30b6a287420689ac87db201c96d8e4b0a9e1f8c1f680a11cc6195c50087d319310fb6725854f28021f8c2c98bd508ae1f3c2e0883d07d9114e1fa8e4b100e4b6ca0087e3143e165c2d487750b3626b4510854f15d232d48378a29005a280433183c32672114c4e5801f098612fc29f85e483ff1f8c72594010f36279c50f880725b6210441e8a1b145a0c441e18a27093607fc2cb85a90eea166c4d68a2115d232d45148a0109571cf43f841ffa802392c3f1879b13ce201c96d884114360c441e18a27107a28b47488f99124a25cc4a487e10fae186c37a81ff1d46317c4de449b8fc650044208a1b062220f45168e911f3224944b989490fc2392c3eb85f70c7218243188341144228042cd8c790c36028437a81ff1d463afc04490ad135a181450e88cd13950f0e327849b168637121dfc7e3100e4b6c72594010a9a289458283c310061fec1df863b0c9e126c22584ab1a6e18c42b6463b90060d743fd8b051436153442793910dba134c188863a909f153488b856d0c6241ba36ec07927220ae4269863b8f36279a1dfc54d1fca50e48f685bb0c760efc2ee43c38a9a1b8c24f871715de289c482865d085a3f94a1c86dd026a18c43ff4341944a500440392db21ae0edc40883f50682279c51294011c96201c96d879305a628b49b583c30ca623f45138e851f321d0c1db892512e6252442788a9115a328461c80ad027a477c2c848fd893637140cb8c1a909f1cf41db8fb7187232940e44341944a5004725880725b61e4c169892512e625246d38b05145a286c331936b222a194c399874306821b8c24f8aef144e046c32f865d1cc63ffc2168fb3143e3c1421f80ad215d1e4e1838779960a286a175c8e305d51c4e0ea87d1281d1bf60d88e308d83185405d87c28c4f1f3466c4607806637da302c19d194a198437b8f048bcb115c2e043e790660f9c5c285d1983a20aa2c8cbc50cb9150e41d8c6c85cb15b40498baf05ca46ba287c5430a1e184467544e18b6a39c2242c481090a156a0f1c03503c50dfe2cf837e89bf00cc3bc44b98b4a3c5a219c2ad17f5107e1528c2a8837152c3c94403806644d21dec2ab16fd0c5e15283bc84b31d9c6444251862e3eb20fdc627147107d61ef8033145506462d48acc820f)))) (q (q (ReplayFast.packedGroup 6 0x1a43998755164b1e3c4cd4ac78a963842409c06700d23d223d8c0ab01a91a6603380691d3e065c5f886788d231f244d144f180ce018c18981ee868f1f24319427b863e09ec4c786530e1e19dc7528ac7030a172c36f86eb09e61f8c4b982af068e3b2a13dc4f112ee09ec18e83090626258c4b7896b1abe0e4c6d1427b84f6266c32c81e100ce01a43c88f2f01e61b8c34c44f184f6266c033806906320a6e91f835d1b6d09ee18f81e104f620c441f89a312ee0c6418f806700c601940f78405037a0edc51d87d112dd09ee32987550e121b6c36c87b10f5e09ec13184f105360e54409447b861225ba18fcb25063e0be423d865306320c74184831312ee258c4b7896b0726381415282c91a8606140ed86950d224482592c98b133e0c7c18c8977180a18ce3eb89a2863f11ec014802b008e01240258027063e4e2c0f0806700c603cc0f78e9f0c6606f40cb896f054a2c944cd86c516ce325c1678c8719120b225b3cb671306168c585932d12c52d9e3298b6908e603043538b67017e1d82592c6af193225ec2cf85ab13062da44b14633805200ac02380490096009c18f938b08f60784033806301e607bc74f81bd032e18cc5928c9913360aa41678c9786ba325a64cc65300c601a43aa86af0d4e3b544bd4c9780ce01a491f897707262df67a4899e964b0aa416782cd06ba2c9491f8977065a258c06085a3165518ce18f81e101e60aa403c8e9f032e019c03181ef037a0c7c0f080f305a600a401580470092012c013938b08f601945be82c50c66035c4b1809512fe06240338069182a25ec3578791133518ce3298b0b13062ea45928b7f1656325c3194b7d9d3e065c033806303de06f418f81e101e611ec014802b008e012402580272716194c1648c8719122c2c4c18ba9193202544b185ab16fa25ea64ccb0b1306194c4bf80c10b4a325e4bd898b0d824ff2644c07900c6019403480d712c60254196897f12ee30544bd86af1a4a266a643c6e30cb6321c7aa86af13361bcc401899e990f194c58589831752321c4bf80c10b4a25ec4c584730d822bb43534c879616194c59587c69617168c2cd896888f700a401580470092012c013831f2716078403380690f7a1f443e7896f13060c2423d897b0d5e266c797879101e61b8c379899f0d331a64401496992fe02544b1469980ca0d741c9896912ed11ee18480290056011c024804b004e4e2c0f0806300d2167c0798495085a10f44bf857100ca01e404a904512c50c7e35486ab12f60c7c3e887cf12de260c184859f16150c7e23d86a91336194c0338063063e25ac18981ef037a418c797431f8d5625ec354869916160c7c2d28b7f12fe50644c54c5b92e62f163ee899e8d330c7434c89629617266c329806700c601a474f8495032e10b45f8867c8d3311ec18c830912ee25bc1528d4303b61a5632987610d4d11ee355897b0d2a1a4434c84570ca62f142cf8b7f13061f1c5d4847b030e2c2a5e2c06300d2124a5bfc5a50b3e2cac4bf4b6f8fc2254a562c2a52169127e1548ac487030cb464a407d8fda383491c9113070201f41578b7e80fb1fb47069239152e0e048898bc50dc6127c55082af0cae08a45b7865f032e06540de807d16461ccc682876918571a1c554407d837a332c5938bdb0bb22c44657807d15512dbe24f8aa11856332c1e58b6f190130ae11486570dc62c8c5b78d05197e49a25bfccc509a6195c5c9804516fe2ce46f04381a2260e040888b2698470cac5fc4b438c9e127c5a18bee983716e43de8bd098172f440224ab18b660d02173c83b1cde2ac2076c613107603b41734c0590761f243b38826956320ec41381b526510b9e41d87cb1d060b9a3f8c6130f9616b43f84827905245b4413421384262ac25fdc9a30e7a1e3a0ffc31306020c544b3896f12c60a641ea81fe97d30ca481c4b3982262ce25e2c3cd25692e6e3e2889c972b396c5184b85854a4a7a38dc71b0cb92dfe1e593dd09a650ea5a1c6ab00592c2e24f93129197025c5d748c188da232c22044ada1fa072a1bcc54d1a610a860ce8313095a21c443688c110ca0a841bc4af78fa249548b182f095c71f8c511424b849604d40224adb950a179c5334acd8a72111c2614ac78c9e3a9438781850cee2ac65f486de952b02a43334a6b95ce2aa252cc6db0dbe146426b4a2d9c5e1df2514c18b0d4528961a9866716a209c434f40a9a3b60d4a052c0a9014a2b8a4edca870e6e2a120b8c1710cc127368498aa89357024c2b949a98fc22aca193c6b318150a7605e86151ce632b4913424787aa0c9c0bb81ff0842091c14e8fd5066d26262fc85fd10f124ee3598be4923f05f46cf8b1102262bb248cc46114651c361578af68cdb0a9c37e8bf5175e1c8c04b870d263619b43e349058fb627c4019903091fb23f448287db13f9241647e89a913d2279448289ef15ba279c87487c913e620cc46687710ee6244e60e92e11901241647e890513e620cc7bb90d2920b43a447ec9f111fa27944d4803313fe155c4f448fd93e227bc0198d1d0a9e00cc4ff865326a6416a47cc2af022e0d6a475c6130c89235e3a091e6919b20a441383e1183922a68f48ca7066e3202427c9b70112297a3f8c7f11759160e00f85829043184486f46158fa61854681480f8d16097c34247f19f26162a3c9c32321191de63e984328c0b) (q (ReplayFast.packedGroup 6 0x1ccc079896700c601a439b873d132e264c0ea87d10ca61a9c5f284570d66124c4bd41ff85f203f414e896b062225dc079896710860f0c0ff83c905fb07ac4d1429d81e6259c3bc82a500ce012c02480470056009c034802905fa1f043de827b053a0c7c9c585830d761acc4cd802d10261e444c3899f0dca1f841a0c99707ce268a18fc6b90f590a760798967053a263c18f87ac85fb03cc4b3877928320bf414e898f16b20c7e07989670d5a1bfa17ec0f312ce506417e807912fe019c0258049008e00ac0138069005216fc00f855f085a0c7c9c583410d761acc4cd8cd10f22204c797873d0dca267c4d18129132d0d06079858312cd0c7e35c8acd036e461433f42fd81e6259c0d4932c853b25fca20897a81fb0be4079896701fa25dc18d83070622258c4b7896b054a1de4149c9830b3625fc13dc1a915a903f62cb80f312ce03f44c1827b12f62dfc2d585a512c625fc14e896f06022e444b5427b81e6259c13d896f06020c2c4b580c512c509ee07e898301e6259c13d8963003e323213dc0fd0b2e03cc4b383150b5225ac4bf849f16562f4207ec59705f203cc4b385750b46166c2cf896312fe25ec062801f02ee25ac07e8301012625bc123c247039a09ec0228d8d0a72216426186b31c4d09ee1499394848f11140228293039a4e520d2c3951726316a079c98b01e60c644bb831d12c605dc184896f062625ac17c82471336210c0d2837d176d06960f581a4848f069402380490052012c013802b04f607bc66840f3834a091c0798f4c848f069402380490052012c013802b04f633444cd81ef8e7a3cba079c0f312d6369c4c540f383c20ac4079871903de20fc4bb8c5f247d07be0d287e31c7225ca0f5c7e312e5069612381ef12ee0c644d181a5133607ac4cf81e101e61c645c08b00848f268c0d2899b03d648144cf41ef83d6267c0d28721133505362d585a30b5225ec4c1897f0a7e2eb4309841b16c614c40a68c8083d706944cd89a300ce018c123896b03de0c2418c831d12de25dc4b18bed10720bf405e8931014206f44c185f703d631e40cb8d5312fd07be123896b034a266c4d18047009200a40258027005609ec668806700c601940f781bd038625bc15287cd05fa25dc91f840506ba0d941d4897305de0bdc5f18323207244bc4c542fd8f9a0a9462b4247834a266c4d1806700c60c4c3ee82fd03de25cc4b781bd07be0aac3e682f7183225dc41c8cdb272506964d18047009200a40258027005609ec668806700d20d044cf81a512d633fc27887dd068e263c0de81c312e6265c327896f07be0aac3e6878f0f220bdc39986e30db61b6480b82270a2e30420d2c341133e268c15881a512ee262c3bf81e110760c7c184831d12de091c4b1431f808e0124014804b004e00ac13d8cd100ce018c1a389970b9a0c7a0d2c341133e011c02480290096009c015827b19a2019c031806500d20c6474f8d2503de48fc20286f303860d940d283c71162227a1a0c9a300d2262c419834112ee0c6491f835d1a4e1ff21a0c0290056011c024804b004e262c3758b050fca21da18fc1ef038625ba17ec047009200a40258027005609ec668806700c60bf4253427b96ce25dc585896b0d220c7c3e28029009600ac0248027008e09ec43b806700d20d044cd8f2b0f1e48fc39b835f13461c344b94341961625ac5b389770d221a643548bf10682267c60cc371247d2fc60c3831e8d332c2c4b5831f0052012c0158049004e011c13d869910ed2d9e585896b063e00a4025802b0092009c023827b10ee2d9c4cd8bf10d334e2c900899f030e1a625f8cb6713360c7c3548187161625ac18f8341133e1f74157897296cf2c2c4b586910052012c0158049004e011c13d88771e560d1c4cf8ba713152c2e18f827b054e072a348c31f06260c244b582a512dd0c7e014804b00560124013804704f621dc18f81970d224e2c5858c6913352c2e585899f063e065c74f83190e4225da585c0290056011c024804b004e1a449c5831f032e09ec86a88768d230c7c0cb8e9f06261a424b4c7df13451e2e3f089868d2306c44b5431f8052012c0158049004e011c13d8877063e25a21a3c06700d20d1a18fc31f12d60c4c014804b00560124013804704f621dc0f0806700c601a41a0869913363cac32686ab12f607bc0de8b0b09263d5422b842d0cfa1b8c3c587330e6e1a449044b0b863e25ac18983411e561aac4bd859f16fe08644c143418682266c34cc3130052012c0158049004e011c772938b033a3a7a1a0c3131e56193434c431f805200ac02380490096009c13d8341063e267a1a3c6e70f210d06585834700f20d04014804b00560124013804704f621dc031806501ae258c5b382c9065a0c8c4bb896f24660edc3f286ea96170be418c82c9072625da1a3cb0b12c60c741a34b0b961625dc18c82cf17030d7491f4b0b8052012c0158049004e011c13d8877065a2e044b4c7d9133d0d061a082f906120c6418e896f12ee258c166898b161625a44c18c1912f50d06014804b00560124013804704f621dc1a3896912f62c2c4c1859713160d043f2898692d316942d58968868f09ec1a3899f059e2d9e1ae839308f748fc4bb43478052012c0158049004e011c18fc7d910ed09ee13d899f068e0c7c329806700c62d9c34f81bd03b611ec0f74b6780ce) (ReplayFast.packedGroup 6 0xa4c2ca4071931605344cd80710e663cba038c0f312ce01c44c986b302d6019c0258049008e00ac01380690052439c34f938b0ca621dc3728790829b00a4025802b0092009c02380f312ce01c44c986b302d628ec43b89690a7e1acc41b875d1a721b72038c14d02d601c44c541eb83ca25bc07e81ea80e325dc0f2896f01fa01c44d181eb876e48ca038c97700e207ac4cf80fd05fa32a2123c8370e9a34ec3b1891283d707944b780fd00ce01942028e4307520edc4b989a3106e34ec2e8407192ee03f4079896700ce01a44cd81eb048e267c3c7879118321cd437186f300e225aa123c1e512de019c034853107560edc4b989a310661e3c39988cc83d707ac4cf899b12ee03f40338069053507ae4cd897703ca25bc03380690fda213429883a9076e268c8bb8828829b05ac033806903d625cc0a6899b0f1e1ccc39e89a3079e20a441d898a829b0f340798967048e258c0f5897301fa018c0328395014203540a6898a872b03cc4b3824702d6262c3f6896310860e540a6c14d0c650e564b181e50866260c2d98bd5224a444a123c299048d07ae0f58bc480e3265c4c786b900e107ae24a81eb072a0e5c2084495907e20d44cd81ef1345104607989670822266c35d829917a614ea208cf2f0e7a1fa437541eb8fc62ec44d1416b82d607ac1a0c6eb0fd225ca0f5c1eb02d70d040b543cd8e42267a1a0c3a90a6225dc1e789a307960f3464081e501e6259c1a087d50fc2261c24a899b0822262a24ac06700d21e443ef86e31bae265a208c6b10ebe210c20843418a6225dc079896700960124023802b004e00a43e78cd103de266c14c87df132e486c4c586110a6e4afc5678dc0853b14c44bb42478662343a0b5c0fd00ce012c0248047005601940138029053a0d04668816b093e07bc4cd840512ee1c847a6416b81fa05ac4c187cb134644343eb84f082d7091c0f2896f01fa03cc4b3806700ca10144bb898b03fe10cc4b1801f02d616fc491896b0142347a1a0c29d0f7e1eec07e806700ca1f244d184050fc21f7c4bb8987132e50ec269834127ba375c6408b390fae0e0c4cf4247931625ec3dd81e512de03f4079896700ce018c0258049008e00ac01380690052091c298897703fe267c29e89630786266c40987911e5e263c24a84930dc610b433b82d70d5a1a0c668453d8866260c3e586328a6303f4919424781fa127c123910c89e3267c0ff898a893f268c37587cb1306166c2cf898b12fe25ec60d849f094f427c700429d853a11ee4d186eb08f6262c829849f8fb6267a23dc6e300ce01a43c887e513361f6c4cb8709133d10ce0f2896f01fa018c03287b0868301040258049008e00ac01380291f2e1c54385938b133e204c4cd429d931607944b783b712ee091e7a681ff90822fca0f2c0fd01e6259c033806503ca25ac1238977131610cc91f840518320d741af83a9133e25cc155835503fe0d044d1914d05390d063e6918708f507fe219849f13360d040ff87cd1345127e123897703ca25ac07e923f06be25cc60c899f229a262a1a0c047009200a40258027005603cc4b381d519a206f4123897703ca25ac07e84331832267c4c581ff161a0d0223dc2ef17d20bda219c24712ee03f407989670866260c2d18963065211ec3de82fd1ad511ee21989830b3625fc2cb824712ee07944b580fd00ce019491f840518320d741af83a9133e25cc40182ab06a60d54226c243117910ce2cb898b048e25dc0f280fd0fa610cc4b185a90b5625fc4bd854b10421854640844d12e60aac1ed923f06ba2e342b6444d848e25dc0f2896b01fa0d7c91f44338fa603cc4b3841b865210ca17ec3a924650a4e050844c848f0ab40798967064a262c149859705fa106c4c185a30b36167c4b1897f12f605dc00f8dcd0126091a20dc0f31592259a17ec3c907aa0bf2149c29313463d34390829d83fe266a149c98b01e6259c41d87cd0c1a30749c98cd518b50796079896706420a4c0f2829d131507960f2898a870306a46a2436580c601a421e849483cb258c14980f312ce03f4031806503ca263c85e8e3483cb258c14982a501e6259c19080fd00c6019406b8079059603f41ae8c971336079423d434786421752149c0f312ce03f42cb829312c616a42d585a3131625fc4bd8983165618543e98821190246c41d491c922190a4e15280f312ce0a4c079896706421de207ec0fd13150a46373887683ff0d1c79740fd85f203cc4b380fd03fe25bc180830b060e25ac4b1897702ee0d9414c838123220e4c4cf86330a7a210c1488391983a191a1b2c0f312ce03144cd83651346019c0348391131e2e9c4cf87910dce265c60280ed0dfd0e46033806910261e444cf86e5160a265a1b2c0f312ce266c0258049008e00ac01380291e5e1cdc39e899713262c141c88653133e09a4409938a83ff03f417c806700d207fc4b18315063625ac4bb8365164a079642180f312ce31d44d181e51e990d9607989670836266c399887f12f60a941b289a300c6012c02480470056009c03480291eaa124c21684570c0e334437f874708c2265c7ba938b087a25fc59589b283cb210c14c839303ca05d4631441b81e6259c152873306ca0d1c4d1436590760f5430684e483ff03f417c80f312ce0a744b5831112ee05dc0ff899b1e5e1ccc1a389a310760f5491284e4868f))) (q (q (ReplayFast.packedGroup 6 0x25041948bff15ed0a164a880c1001a003c009831b0b4625542dc8cf301a6254c03c8ef284eb4edc4ac86b303aa1f44351865304e906969db91e512b103069db8959001a003c4a781a50182250c19589410b520b7c4a5831b12aa1d2406982850f9e01e44a28291128e075471a91b92382255c05f82fd129a11cc1a091a50d2a18443af9408852306944b082df12960044007829085bf0c9416f8956864b253c19589410182250c9db89590022003c3a482fd129a4794435894685bf03044a1894f276e256416f8749064a131a195c0c1128606944b0894f276e2564008800f0e920cac2e0894b0522251a195c94f276e256406089430e920cac4a682fd12ae0cc426382de85fb169400680131d590b7e4a389c70182250c0d289610022003c16f8301129236144a242758fbe256a060c94f0e924edc4ac80c106120c7418989471282323c4a240c1834a25844a793b712b2004400681ed032e0bf44a380c1128a3cc4142894106ca252c63f895d1dca09d21b2d3b712b21f3c5f38949034a1f8c4b04285801a003c2d48f4e818306944b080c1039f1f8c4a440c185fa251c006801103da065c0d28961276e256400781cf062e03044a080d300f2402c13a41cfa76e2564008800d07920f6c1ee894b190231fc23a895d0ebe2e0a0d2c365128606944a3830905f906960d28951276e25640e7894d072e25520e7c1a512a20d944a18395128a073c1428954839f073c18c83d512950e5e30987c322f602fc8de4285872a2514152894f034a2544142836512864edc4ac8011001a16940f681970ab61574216843d00f2255c326867d18660b3c37189a512bd0e561b28943034a25449db895906262e5c4e3436592aa253c9db8959034a25443098341129a16940068013242a3ab44ab434188e61acc56c8ae886571acc23985b70b9d0a160198953276e25642f3895512be184c41991870ff60a145f08fdd190213e40a78646834b06944a7418d831a480a17ec011001e0b6a14ec61109c1073e18e8309039d07be0f787d712c10a461db891a83df00cc0f742758fae257a0f7c7db12a507ae3e9841a83cb2c8c11483a2839f250418b8946834b15d42cd879c82d7168c791414d855209ea086c6ab0c9a1f3c23986a303062e2a07ec7bd0b72306c2b6864b008a024c87640f38d5e2e3c1338baa81db2d841f7827518f5035651787db144501c601d80699bee1fa45444063a60e292c2d28a5c80971f6c3428a82809304346d1404780b2016c0548b508057480c59440298bda394a002c027000a3c1c00e4027805200ac02380490096009c03188770fbe11ea031c0fd00c606f40f2896f00d225cc61d834080d303f403181bd03ca25bc65880290056011c024804b004e018c0de806919a21a1c3998d9e80d3018c07981cf12cd019e04b931a80cb1f040c1867880c703cc4b3806700960124023802b004e01a4014898b05fa260c07681a500ca258c2da817700c61ac4356899b06564e2c79789a30e6e265c5828b7c80c703b417e8983131601944b185b501e6259c2e7845701aa2cac038897b00c601a47ab848e81ab03b4038897b02d603cc4b3806300d207ba032c0ed00e225ec0b580fd01e6259c031806500d216ac148807112f616ac17e8983131605ac07e806300ca2cac2d680d5014205320d2c2fd1306262c038897b12ee06944b185ab053a03f4031806501aa07ac0508bad13450a76038897b12ee06944b185ab01da05ac07e80f312ce018c0328069052325fc1b2898f116e035c22b8089091a48444b541a581da0bf44c5807112f605ac079896700c601a40d281ef92fe16941b2898f1daa22da0d2c9830b6a07944b78b2b0a620edc1d589a312e6184ca178b28829b2eb42c78395134503b60a6829d00e225ec07685ab12c6165c02380490052012c013802b19a20bf44c1898b02ee0cac0798967066205dc4d181ef13360a6464a8f5303490536038897b01da16ac4b185a512fe165c02380490052012c013802b19a20bf44c1898b02d607944b7806700d205344cd829112ee05dc5fd832b907623aa148c1e512de05344cd83a900960124023802b004e01a401483b71346184c5d69187105e02ec4cf87331a1a0a443c3414d875203cc4b383c312ee0edc1d589a3048e25ca076c047009200a40258027005633444c5816b03ca25bc076899b029a0e5c4d1824712e60f341d483ab065625da1e6c1e512de05ac4c580ed13360e5c4d182fd1306184c038897b00d2018c07e849308ae48cc16c897701420cac2ca8873160d0e5e076899b13161f5c3f1803b229a267a1cac6090f150cae03880fd1eaa10b403182fd1306262c079896700ca0f0c14c89630046035c1078079065625ac044897f0b5a15ca0a6c047009200a4025802700563344076899b05fa260c4c580f312ce00b44c386b72716053430987e1134503b607e82fd1306262c0b5806700ca3cbc0f787330e6a268c4cb861301da20bc684897686cf1f0473042fd80e225ec2cf857502d603cc4b3806700c6012c02480470056009c034802905fa4e2c37f849308ae2ff4358899b1e5e1e4439986e50d4e194c4cb42fd80e225ec2cf816b00c601a424980f312ce115c23088b713250a6e2dd82e4852715c42258f9106cd05364c1807112f605ac07e806300ca01a41b2849312fe115c6758b2b0b62) (ReplayFast.packedGroup 6 0x1a45568a89079e0f8c1f083df1902143440e806ba22601a45568a8914721dfc640850d109a282c1839113155a1db427f86c7151201a44ea82d905ae42e405081bd020a2a0c0d18bad0456172452685a500d610ac22b85950ce233ea215ca8321720b64497804b00a60c9417e85b711be02b4265842b0785014e02987830241068e505830705ae071416c8a8922222754497865914de18b427080b308ce0e8c29d8f45114217240d1870b186a27c2286c76d119a3dca23dc7ed22262ab46fb83e307c232043b684ff0fb60f7c50583cf14720ea449787d922221eec3e487cb102e2a0c5378307267227543a88a810a1a355441c85c905b20b5c23d80b3038a119c29d8f448a1b1c1c35b86d90a1a1eba41cc7db0fda44443ec892f0752444c6fb83cf14720f7c50583e307c2320427f87c915061f2c537875115024ce44ea830705b20b5c85c862d0166071438583a313e222841b881a3056d1d4618382d905ae11ec05880b3038a4ba41d18393121a1d4437990b900a61642409c2a71fad20162a88e108ffb0e5c45581c687e719341f986788f671ecc40247d5855a42023d8c32d12061c123d3c6e514791e8e60e882e87ab152c77b40dd8f8a20d41ea893101ba382c480479d8dc62c6c701478d83524cd23c5c2a50f251d7e329875e8ec70254606475f8ed21b823aed3ff15dd1d365398a3713a64a2453b4749944a08a4121872a8e8f1c3495c47378f8a09ea386c7d10a96076c1b3470b812a0cbc60146ff8b5a188a375c3951e691b7669b867c8d6b02bc1e146b1888a3bea354c7c506360c644dd827b13b107e64dd85a314e503de4fc8301142503d607b80f503f20cca34cc54d0c1616ec2ed850d0c851a463a092c68cff3f348c3876f0eda498a31dc2291c2518ce20d86848c5f1ef45c8460d950630c452646078d6a29c22eac3c305f917461ca82fc8b9f42ec33042a18f7a23540224027804e0a82006c00d004e2622212c00d004e1092052c00d004e029224dc02709351706013863a871f009c006838e8b6f003401388d68b23009c006859083c7009c0f145b1801a277a254c027095101b6013806c86ff009c1bf45ab804e00344b2458f804e457a2c1c00d004e3c122b7c0272389150601385408a7b0034013878c89630034258453b801a009c4784531804e00344de44f1801a1e9a270c0272479000e0068002898f009c45d449f804e39da24ac02725ad124e00680271331027e013800d013d123e0138ea280df009c006806e891b009c006910288f7003401391008867009c0068f3a8207003401381028863009c00690ae86f7009c1bd4427801a009c67a4423804e00347d3441d804e00347bd441b804e338a208c0271d810fbe0068852879b003442b43c3801a2c221d1c00d004e2b821cbc00d004e21e21cac027001a21d21c9c00d004e217a1b2c00d004e21ba028c00d004e0142198c02710b90cb60138870806f009c01b432b804e21b2192c02716250bf60138c3c85bf147c31742918cbe4ee2145c6b30ca62d12142c7cf17522bb20f7c655195500460088bd7002207bc131c03315be29fa06ac263142101a603480d483df00cc1968177107601c41be8d4c802300440f6cf71152d073e87e85a6834b1f7c542416b9c962e5201ec7e91461004601e8841002100f68898177007a16fc0b58d8d23223efc0d28c810a66190a0d2d19126560a9c59c416b8b7e05dc01e8d8d23223efc19681770b7e36348c881cf265500f6305860f190206940b5803d160a2ad43f18a2f06fa0f2c11390b0839f0f2c8588263083906962df8177211500461c980c5065a05dc008416b8fae01f2060c7db141600cc3eb8a188023369c3fe84270492307a007c1b10591003600681ef12bd0036006894b12aa03041458953160a1f944ad400d801a251c18389c6801b030400787c5001a0c64188831b1286251413d8940801b4edc4ac80c1001e076c59587c1034a25841fa8011001a05ac2cf85a3129a2504424895d039e31fc4a141cf8d66007c194922c82d703040078f231655003e060816b1282003c18c831112862514009c1a91aa5003e0b58941039e25440d2896112aa4edc4ac87d10182003c00985bb0afa167c4a68eb903da250c0ea83290d6610c459942758b7620cc4338e01283215a49ff8f8f073905ae0e7816b12a1073e4aa81a512c24edc4ac80c10c262eb421191e1017e1e8c64041a5818200340078013034a250c13a8951165625542d681cf12820a144a690c10b5601e42b78490850b4edc4ac8ab116dd073e06085ad0c2a4edc4ac87d1053a02f40ed8c81055a0bdc1ed81ce84eb255479181a512860c649db89590fa203042cf85a3129a250413a873303da193435584491d1a439a0f6c0c10022003479881ed128a065c6a942758b46250418c80c104ea3cc45b78ba5128909d62d189410b3e25342cb80c1276e2564762888d0dc61c74639895c834b4edc4ac8275237225140d289410652362415581ce834b06944a683110182003400780130b56255424880d3085a01e4142895119e63f944a942859786030213ac1a5129a0304006800f04ea250418d85ab12aa034c03c8bc3129a25042d5879c84eb0304006800f002602f44a8859f0922124c2bf842d0a4625542fb85bb0c8603642b941a5a76e25640ea86b3055a069413a8471050a)) (q (ReplayFast.packedGroup 6 0x37453689c5011216a450c8547127a1a0423f8a8b049629f40558af3205e3d8c826857d001a0e8c46c846d000216c2125c6ab0c9a1f3c5ee84730d4606f413982db01422a5c91487c2847b0f141b288c4830f0abc70e40dd882a1aac32680dd1d7216f490b844917162fbc11e8ccd0e0e06c40c28183030e212422985711dae092c1ac423d8d56193406e84491716061c4ce86ab0c9a037475c8bef047a2ebc22485710e1e1c8c2de92171716025c0c3818504963b5c1ac8453a5964bfa11ec6ab08922e2c0d886ab0c9a037475c85bd004211245c58bef030606140c3823d262e234211ec6ab0c9a037490b844917de2d0c11e86a108e213d211ec7690f8e4a4c34d84bc81bb112411e85730b721aac326844917161ef40c186a301ba16f42cb8457141a0fae595857d015626e206ec7bd08921aac5c5818321ce15343268bef01ba1c643aa8aac81bb1f14229823d0f7a1aac32689a108922e2c609818307d606142a5854d17de144444085b90676472417b80c324760164034870f01ba1dea288c511047b1ef44d084490d562e2c0c190e707d61f143268bef0ac61c742b2823d0126506c7cb91f7281108f63e286ab0c9a2fbc4d087bd08922e2c609818321ce158c38e856508a61a8c22b83eb030a152c01080991dae130c09a8359047a1e547df833a8f2b4c5c3b3833b23923af417b80a10afa168c690471d88921c743ca80930f3115962b189a108921aac5c58c13032e19345f785650f2e1c8c0108eef1c9a2e9c59d88fc8acb1ef42a691130d56159455648579f2e2ab2229c6ab0c9a1f440ed8452901f1b7c36d909d0a32341220ac6510829159e37e82930ace42823d1c05124151e8670f8c1c8d231a4450980330fca282a348c69114191bee419909a8d2300cc50580c1142e20cc4c687e914011a2e345880f0ff918961528c668c3f1f2c3128d3b1902480c97041fd83fa1e822f5c9d50066278a2f3c61f0bd6179c49583248c3f24bc52f85ed064914263f787dd14461a4452f85ef0bda24bc3f68e252226210c11982bf064a2ae485c42bf8d0216dc1d187870a02012a119c3b506d610020fdc7ed14be17b42f787ef1c4a444c3ee8a23057e1be46aa8509109e1bec41d81fb108615647e989d50cba2a041198b790f92517408287a28467297c2f785ed125e1a4442e873f10ae08cc42a813f0c3d215e4978a5f0bda17bc42b413f87fe04fc203485d8b3a215e7fb832a908724bc39987670ede1db45bc8c810d0a04e43c387890a02124a37dc7ed057e1be46aa91131c4a1fbc0f287330ede1db460e8c8102da0b5237cc7ed2226389441b875703c9142e4b88a5e8a131fcc15c43c786320a0c4218319050610841e387ef18e510861ba9416878f0c64210828316e20f1c09f87f3080d108637c8a60878f09841d4831905061f6c284805106ca0e4c1ca88c7113623b43ee82fd0df60dcc69287d90fae101c29485ab078e059c0e184208a13297c3f682bf0a161cfc3a185090e722de45528f4515b6365c3098a6e90a70c6414188438fe60ffa20bc325082d20fe0b3840688430c74747423f82ee0c8c1be83c90842210c11f4839a1ae1ebe8a681ca8f2f26ac5d74781a13e3712252d0db09491d4603982d881f705b405c80fa8e1732744fc41df83be34b41398d9e8d3f27743718c728d3b1d9c6858d968d3310fc78a463b839a18ea30fc61f02cd19c61c988ec8c3f0d9444d4121824200de294803711d9175664287c68b9305745ed45c1919e13d22b2c0330ca61d9c34f869d08e2062c27a454387be367a207c2a911390f46097903685d31a1c2ce90ba8537020c04585d484ef0f6417441f99a2a1e0460a41f78f8a1f0457384610e661a2c36d81bd1891066609e857a82a31fe409a824f008a13bc27c864102a20a840cc91bb17ae02620ccc64102a204d40228543012a03941ce8859119a2c84713412d833216547008803025a26d40498da317a607dc21683d114aa1f7c52d41f7a4de167c52a8a51169a295a096c5951c02165c0fb93a10ad22cac69885a30b2a38045778093025a2714593879683ef1b8c0cc842d03ee2bbc049865d03f107de27d8565085a16543ff883d0332165c6ab82770e56090c14d81cb0fda14d4157914903ee02a4305861f0d32176c072940d005a130214dc42d107a380429986351bde176c7078535055e452213bc1f904ee2d3453b85a3137d06662ca80790b2e17041ae8135081e485c2b491af136a0e641c5829b033217242cf8a4d0fd228722e4c2b913dd103e5d7840f0b2e153437e8565057a43a44f845c18b2e17042e48b2b1006168c5d78093136a13144d345c98b2a165c33845c18b2a165c2e085c90ce3485c2b489b5053619bc40145c98b2a371420787c11656159433e8ba71ea2168c3718baf012626bc4e289bf00c209da2e0c595081e17043e28b2b1006168c0c28baf012604b44e283590f2d17062cb92170ad226d4339829a857b15cc03c87c10cfa0af4401459584c607b2296c7c10ad9054e0a5815301f5143600f83290a1a01140e68245841a0914107450d888a14b426144cb86523732215ca6f15160edc18c9113107a2a1c141840502822cd454187cf08561d143a1843288570c6414183b7024231cc7bf82d921b6139c28185c083cb444c55688cd08f64ecc27241a38cae0792082c3a92226) (ReplayFast.packedGroup 6 0x3560da8a8a80ff01fc54382d1059901fe16687ed22261dfc166807f01aa2a020dac7c9107628540da81d3104d03566fb80d51c4901fe16683f50fb22a146028a8305ce366c3df81971bee0df45758f6d00fe4e32166cb5d151108fe198889a818b0be41a28a7f018a297c0098a39047e275418e8309136e282c0bb80950b7618bc6a982a5196e2b140c180252322352c29c8c6c847f08fc5438345018a297c0098353147108fe1a28a7f018a297c0098a39047e358a009c319060e0c6c4ea8a0b002626da11fc83718ea282c1858309047326dc0a689d4818b1fb4034855314fe0d1417c82a7047e031454081b71b0a0b3451c8079060e0c6c50589b70ef20d1c3288a6f00c629343d686b70d5a157c5438a83085a37c47ba8a84818b29fc06289b706360c2c11c8a38818b0d1453f823f077a282c18380c5075628e21dec34514fe08fc2888d62875705dc1be8a4d173210f46618a86847f275418e8319061226dc51c823f14150316183830b147203144db43539bee0d1417c8d8517f234ac540434585f21fb44f8831106260c0451c89d5141637dc88983c90f9a35aa11cc23914150ba6058841a824f0dd41fb832509c61e42008c6f304f6197c5e38257060e0b4c49782e91a4a1e4414081270da23fac82883f713e2068400882d9113e26dc0538394824f1bcc32f8257060e0d143f98233057e049c30e43458de63fac82883750add0ba6379827b0cbe2f1c32e8257060e24bc27182e91fd63e6c82883750ade0c9459a832d876a0e8a174c6f304f61974271865f04ae0c1c3f98233057e2284470812705d214243c28553084217c2093c6f3178e0c1c7cc8917024e10c213dc92f060e1bcc13d859d1e8e197c32e832d09c627c448b9051013e049c208432d8efe1bcc3ee8a23150609ec3c4827d0b3a0cb418383f50fda197c71291130ece0d1213dc6f304f614143c88281125e1f743a18a8b0e722a140278733065a2a0c511830707ea1fb43bf865f0cba0d144f8891720a2027c09386d108210d163e4865305620a9c0d0889f110e072416b83a9105e358481f8227183a2132196c6f318e63494282827b8fb21f5c18386f31f861d4c2d5890d06d60ed4457840505ae0a0c0e44011832e1f7451182a707ea0d740088a5f04f6453a008c69b0021081e3e5846c80ff26dc51c8b8514160c2c1538c2315d60b3c4ea908719221ccc65c8b3d0c5901ee141827d032e24bc139807300fe01ec66e89b7149a0a0c4ea801f04f224bc3438685037a11a41d282070d720ca45408a0b04661074249806d28561e1a139d2e90d0e1a1420d83ef188e4042118c2ab05a627544278329226637a45378a830e7a1a1c38187fc84270d4c1ad838d206d04ee155826f04e60ef41a983d105ed042641987cd0252233426f882b0ee6307203ac33d07ea01d466b8a8b0756282c3e687dd1512072c1f38a7e80eb31340cb87dd15120c441af82b90b620cf4800840107fe39944ea827d0fce072c1188a810c9e3a943878ed30d5a1ae45418a4d00ea084c1a24075823e04ec03a8109112a22441b285b708bd08c60b0811f06be24bc1968231068a04ec03a81091126225444783cd066201b421a865c865b01e4188892f116a22cc453832d00da197421f84350876297c1e68a4d00e601ec62989b7141616f426545b1950e0cf42d846a18fba2a222e6c78f0f1208ec27383248b63288c3ee8a8914fe20f402a81ca884f1f348138e4123ed0b4637c8df684731fb471285cd222500a62f6802913e24144275855a80531f7451187ed222617b42ae80790f96201c26e90a9054e00a420a8b9b1712389200dc5ed263a13ac8284011818e0ac411c892f0de64034526802905a2282c008842714720dd417e8325120e218c00d85b118e6349463f87d90fae141412d81c30ea516c601482390add0b461ae819706460b4403c85b08d370d740cb85a9136e1a6c50582a5265d1a6e2d489b70b4a29341698011147224bc3ee8a23054e0dd411c86f325920c94473869b18e640f4692469b86ba065c45289d48b631fcc2ae442785a60c04185830713e226dc51c8011182a29320cdca6f0b3600a43798553125e109c1e385ef1472197c18482d30b3624bc0cd819d13e2305432e8a4d086e1564008853d209626da213c3090b3600a4379855b0aba197c3fb8437024a066c1e2853c83f71bcc53787dd1446166c2d880290fda154c0fd83c718e615742ad865f0e66444c21b8427202e17dc75f41fb8de629bc2cd89d503f60d741b889f106421fcc2ae89850cbd07ee4ea87dd1446154c3fb87d70cbe29fc552851113e20c440fd45658b3616c437980290aa60c1c17585e50fae3e6c1b98a8b0aca142422945e5860e0f1421845b18bde3f1c7f545658f921bcc01987d9182a2a14526828b07c618646cb4563860e154c0db82cd059201e41ae855d0abe14242168ce91505144615388070f9a0f7c1908ed105de356c60e81bd1ad2114a0b7c2d30d02077c87140d5879e20ec6c2837d1026089c06a84e502de4ca2236c03305ce3892229caa900662a0a20aca8100662a821e2c0b305b2092e0a48c788003037423f8a6d0a8e00041258a190d5619343e78bdd08e6153c35181bd04e6179468b424b9432271453e80ab13fe02242d485470d02507c7b18af3209a15f40a4839711b2236c236400193fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1244ea813101e62a22098c5b901460b7454380df15161f2481a40df80fe28e41418a0b060e028c3148e6b080a0d740b088030c861b8c06f404980fe28e4505830701ba2a040518cd30d0204c429f8539150e09ec544813b151618a402480a1246e314c9a48a23178227c209dce0110ce414c2538d971f22355c1ce404980fe28e406e8a81141604c429f8a870d0209ec54487df150a01244c68276809301fc51c81310a7e2a1c31480dd1502282c18387df150a1a0413d8a890a7214cc29180a319a616e431f813b07fe09e40ec815f0fc6288c84f80488277194c03f8a3906ba200c37187910f0e0ff4399813b0f7a33f209dc07f14720c1c537856d0eba01e40969045136d04c603f8a3914160c1c2dc80a3022a2a24321864102c220cc54586290fbe1004542835d1b4605a4098828b0f7a15b208ac07f147203745408a0b01e7004406ac2d1150d028e08a82d11512028c54581750229028e0ae8a6f014629342cf8115106e04ec2fb8bab0c19028e0cd8a0b00fe28e41838115106e307406a853f014603cc4ea8a83038634fc511914d03ca2a220cdc115106e066a113c7d91511045608a82271516307406a833710662a243ee8a230a862ab219bc3371515066e60e80d5066d04561138a8b125e17dc0ae8a6f150e282c08a8a4d0b3e088c54187c90335088e78184610d0a15fc39f858e833717dc0ae8227151604545268a6f0b3e15e460e815d14de035422b846119922a0a08ac07f1472282c1138a8b0c323074543815d14de04ec06a85f7068a2a243ee8a2300222a0408a87c10f7a1f146f688cd136e18d4318819b14be3d1422b8377165a2754541929d275e2a120cdc88d044623e208ac07f14722a1c5058345151200445409217044e282c1a28a89150e01fc51c8a8b01aa1f74511815d14de17dc52f859b1f523d1463c89b708ae02842df8353119a18d431c837713aa0f1c0cd87d90aba2a0454280790c9e3f6408a43778b7e01fc51c8565003e2a0435c84c086a72a241138a8b01aa1f74511881503c90d1603f8a39044e2a2c60e8a8702ba29bc09d80d50bee24bc4198e1f10522a0c3de8345068e297c7a28b7708ce15042468b0d1446263454243479c02414c2dc81510ad90d1603f859b0b46297c13a89b68027004c4f842df86462f048a5900a844f1f7c1138a84847b194c9ac42278fc6288c06a813b1b3d05763098a8b02ba44420eec2ab01520f441ad41cf9b4e27c20aec15d00fe28e40e789f100ea453451141cf82ba20f430981cf151505763098a8b15c62a1c3098a8b245204ec0ae8a0b0fa60aac0ee82f70426089c0d241dd837a07746ae8a8282bb184c545807f14720edc308922901aa17dc88a831d044e276a09dc0d50bee01fc51c83a902760174136823d05be2a2c0ae8a0b063b445446189db1506194c27a42df847a2a1c09d881d07ca0f845058a2305be09dc54042df83fe1a8213bc07f1472288c03a89f1002212b4544425386ba380211ec13b075208f440e83e51416094c526853f014603cc4ea93391505094e09d823d0c2629bc1f08a2307ca282c03f8a39060e094c2fb892f0b3e314c05980b11e060f347f78396847b04ec03f8a8b02ba0bd48a6911082bb0f6c571413b82ba0ea403f8c1d1cba351c1f885170a3604ec543914d222504ee155807f14720cf406a85f70efe04ec103c07f14720be4062831906220c6c54489d513e226dc1c482c9032e06dc2c68ad082771dfc545892f0fbe230c54291130fae2a0c82e8653037a075436c89d50dc62bbc3878d251cd6046c54089910cba3294271837a81ab147c8e687330bee035409d8a8b0c26307440f87650ee61dbc5418a85155a2a1c03f8a3914de24bc0ff8a810dca37c46398a4d13aa081c511810914162d3449f86870d0a10b429184570a821ea42cb8e0120a605442b942078dca31cc4ea892f00ea27c48d88a0b0d0a24fc2808467091907fe03f8a39186638e40dac9f100ea288a0bad14d1c9504ee725911101aa26342d340d59032444c41e8a8b0b4e05ac28f87330bee01fc51c91151416035409d8c8102ae05f206ac7d30fa2427416f407f80fe2a2c06a88412221035603f816b17e6444a03fc07f036a20ec60e876f150a03543ff8aac81ab1f64544838322fd01fe03f89f102ea2a2c06a834506022a2466a8a0a81ab05d454581b5040e2a0403f89f103fe2a1c06a8a8310761ccc4ba8a0b0ad6324411e8a8904ee3434173c385039509de5828c16847b27547cc873307ea24bc3798f471c4a1e2432e84e30eda1dbc13c84c7190209dc1bb89b6840f03545418175151620ec0da873307ea24bc5d38a890fba288c103828f14de282c97482e70eda1dbc640813900961a1c23481c5047a1382173cba71559035606a817582ea444216ad41d14b105d642087fb0fae2a2416a817515de169a16ac6e30fae2a2442081ff150e06d439982d483ff1c840e941b5836a2a240ff81cb036a2c1454441b58fda444c71281b51076139417393b31be90c2e3e688a8836b06d48898841036a1ffc1c1816a86130f2c57241b5861220ec1e783d907ae30745118c810d422c1469481b5150a29bc541830b150e1cd418e853315ce293218ec3d7183a20ec323840b0ffd0c2e41d85370c0a1edc942944c8613102420987ff151207946fa42cd8fda444a0e9c2d11511) (q (ReplayFast.packedGroup 6 0x29342cf807f147201c44f8814b15120dc452f801302ba282c119891720be014c4978223104614ec292873f00f61e3a0aec14b151201fc51c807113e2297c009803f149a1f6454280751446014c54580a30806405c53787330ece337a0a5c07113e2297c00980531516028c03f8a3920a63804419835d00ea288c8ea84a7071a13e432086470be616ec3de8f9e81bb115c5a7407194be004c0298a8b01ba2a040988a8900e20352098d0531c021bec079c389039501c601f8a4d14be004c0298a8b014601fc51c8a8900e200445058403202e03cc537873319bd037652f801300a62a2c6198071155a0a9c06e8f97070e025c44e40dd8c9e0a9c52f80dd036219f4167844b012e0b5206ed0a908963392009c07f14720c44009405394be014c540880702d6444c2d3864f0e1e37145fa835d213e03744f840b38c9a4d64356870c80cf0c8c3b140538fae1f8c511803f0cb2014c505880714be2a248a680b3213e019c5418d31022b1f4415587150ca6319c3868cc504521b14a0691db15e1019e54487e3144602cc1c6803f149a019c52f914d150e014c50580a30e7a2b9c5378e7301322f0a059c07f14721f8c5118a8900ce27c43158197007e29348a68a870622200c37180b313aa014c50582ab0c76169a059c2831d0206746778d2480cf1f8c5118a5f15124534543805314160aac01f8a4d0cb201fc51c838917ea1e4c37189b7016627541418c731c6e276c0cb8da30e2a019a059c38906424fcc25981970e2a2b42029c07f147201240598a8100222a243ef8a85022a27c40988aef00a504c603f8a390166297c08a89f1012e2f0c537803f01fa155c4db411580fe28e41db8049060e02cc54087df150a297c0088a890efe0b4c01f80a3125e01d47cc9349144602840648da301fa18b42d684ab1786164c5418475235903f602085bb0126113c2b940c9a6920d7484f8401057208cc26e80c9023e105a059c07f14720c1c52f80b313e201d451187d70fbe2a24542864f0e1e37141ae909f01bb0adc2258b3e81671f5c54487df150a1c3c029cbf51c95012603f8a39150e0354544914d144601d40e7403f94be028c0248a83007e014c06e8a8680a701fc51c8a0b0b72036454581150e6604c45378053144601d456e8911047227c2029c07f14720c1c3998735150a04c453787410e7e16e40518d9f07520f8c1f0814b190202cc0558533072a225c07e8fcd151200440298a8102ce13140b791dd13e103f66cf83e300fe28e43de8817068e03f454487f500222a020a5c07f1a3228e2098c07f14720c1c05187cb175a208441780a102b2314c64083e11445045654585b901461a14648868708ae27540e2811525d211a4497807f14720c1c05185b9151604542468a2309c20ed429d8ded136e007c42c84a7151200442628a80822b29bc5958cec81b328e450583070c521cf488a868505b212ac2bb8a6e807f01245418a5f022a04c406c803f155a414c698403f95022a0c543807f14720b4c051803f15121bcc3eb825715162f1c3ee8a23202e1ccc6868c730d0e04e43fe403f8b722a0c06c803f055a414c54588030cae1f8c5118bf5213e0e341148cc5088a2c8c40785190ae606548ed877d013206ec0ee91f0807f01fc51c8043007e052c5448da30f360e2c0da414b81461f5c54587cd0fba288c155901707be0884399876d03ba04ee80a868681b303640a58717049e090c54487d70275052e06c8a810b72028c156815d15121cc43eb8d8d15161f74511901707be3434367814b06b50576371807f147216e438a8aef02ba36a42b9415d8d4a04d404b8b27036903663718a870b72028c03f8a39150a1c9c6ab8735055a057439582a11b1a11142b98c7313aa07345e5817906520364179415d90ce34c209dca8b0fba328c511413194be012408a8a8702621b8c2248a8300fe28e42dc84c5242e15cc4ea813b13e21bf404b8856827701d4511934118e62a14399873d0a862a2a098c4490b7201fc51c84c5242e15cc4ea87c100f20c6433e8197036227c415e8bbb1511045605180dd14bd012652f80a30092037616e81d28093012452f80dd00fe28e454380f3222204544ea828303b604c45718655150e1f445fa86e30f121ccc4ed8d9f0d4e11c48ed413193aa2a1c54089f115c63cdc5428653030e08a499d81bb007e354208ac2ad00fe28e435981d5022a288c03a8c0913e104560ea86b30b720ab43e880a300fe045484f8d8d088a14e45e58d99237504560988115100504c635987d1052904560ea86b30b720ab43e880dd014601fc05488c9048606141d281151b1a08a4395411597962c5c9bc8e5c81e7028c54580df15121f7451190170ece2ab206fc7d110662f7c8fc404994be037454086810b7201fc51c8a0b00921abc3598a8713aa09ec54481310752037a024ca5f009203cc54381150275037e06f8e6b04a62a2a09dc07f147203745408a0b0d0209ec54485b90146414c54582f50fbe2a144019041213e0fc40a78d8c822b01fc51c80dd1502282c543868104f62a241d480a319a629bc2dc8115100e1f7c17a8a850ca62cbc38a8aef027610643ae89f105fe26da09dc7bd0f8a1d2208ac68101ba2a0403f8a3904f62a240518cd30b722a2c700883302a209dc8ea857281e7297c05182dd022a2a22024c07f1472282c52f80dd1502) (ReplayFast.packedGroup 6 0x288c3c48733155a04146cf403f82c6029c068401b8006004c2a980a30682293400d8a89007e2a043268ce916ae09a201fc049201a004a00dc00301460d04526801b1502004c0248c43150a43f441980f903ce004a00dc1b70d5a30cc7528d30800700fc4f8801b1512049c5408c331516000c26e8f9101a9049e001801300921bd462c40038026006c544803f13e201fc51c816f00060c644ea831b136e0c1c50581750dc62a04051865f182a065c52693f3230a16fc3fc84f90c81000e0ba86e3002629bc2cd807f147201240b78a81003600fc4f88003125e3f24175819b13aa049c32f81971ffe123c2f28fcf2092282a0cdc01314de166c03f8a39009205bc0ba86e305d6000c7e48a81125e34940ccc65f182a3ffc01b412794de000c01f89f106420cbc0938a0a82eb006c544803f13e2414c07c416f807e27c400d8a89029730cc54587df150a1c3c07c414586ba371207ccbf502d500fe00d8a890006004c537859b00fe28e4024892f062201d45118fc9029600fc54081451c721c8c419880315160d747e8840107fe124c3008198807f052c01f8a0b00fe28e4188801300060124537859b1f9201d400d8553125e3e6417e848f263a3f3c63e8423087a01e442782b718d22934013887b0b7e27547e883290996007c07c81610142101463c86010925052e0098a6f0b3613740a284bf1501051603f8a3900ea288c00d8a89213e1ffc4198a8b01ab1f7c6e28a84807f01fc51c83110026000c0248a6f0b363f2400d8a8900ea288c9a482ff0162400401f84dd213e035478f8899028a1ffc4198a8b0fbe1e0454240d580fe28e402480751446006c544803f09ba427c0098a6f0622000c80093490162311c2cd8fc925da03545458fd10fbe0e8c5428dc5028b24bc54086f50b210356009807f1472012453783110b3600fc001934901623f2400d8a89106607fc54086f500dd00fe009807f147201245378311000640049a480b105fe311c2cd8fc900362a243bf80a3125e0c9424788991f9e059c202840125da124c15a8fd111c62a2c41981ff15a218cc1028a828037000c0098a6f0b3601fc51c80490aa624bc0628fc9217200fc50580d513e24d2400d850b23ba08fc78f40d580260124062807f147229bc2cd803f14161f7451182cd100e03545408003054e05144ea828310a639ac3ec8fcf06ba2a1403c82cf032e07a40de81c3037e2a0c3e48cbb0ece115c1cf857d1e8a13fc0a3853a828b004c02480c500fe28e4537859b007e282c3ee8a23054e035454080030ac60cbc093cb37136d00fe1668e230092000c062807f1472004c537859b21723f242a980a3125e1f7451190171a1a04e401f89f10036142c20b91dc807f388c3e680130aa62012001c049002601fc51c8003151200fc54080d583f60044505403f8cb2004c537807f1472012406a810f0efe000c4238a890b36028c3ee803f1446013c1d9827d04c20974505878f236e1e2480b8fcb150a1fbc3b3931d15064ba43468485088636ac294410f828a092a01fc03f00062a2402480d50efe01fc42387dd100e004c51c8a6f021e166c2a9892f0fde17b417583a3072a14ec3d188971bda17bc24985e706e620fa01fc0d500921dfc03f8003108e2a240098a3914de0ea4051892f263a1f645428d97150600fc37187f7057e0dcc093403f80062a2403f8a39002629bc98e842d0fb22a14327803f19ca27c201fd0511f562efa001c14b13e201fc06a88331516335c31487ed00260124537810f0b3624bc0ba835d0ff2427c26e8003150200fc7cc815f091e05ba001c01314de154c00187d11851000e32c84dd13e201fc51c804901462a0c39e92e903360a0c7bf84070a4605843218ae7002601fc51c892f149a16fc4db8f892262000a0cdc04913aa2e7452684470d7243ea0bac0d51066200c371803f1b8a34c201fc14b13e201fc06a88331516335c51c83bb077218a408783a9007e2a020aecfcb0f21052e03f80d510662a2c66b8a3907760ee4314804907521dfc1c488030dc6052c54191c113aa31cc3998d9f13b5052e3718013009229bc2cd873d05d61e1c1ca8fcb11ca2b9c294410f80fe28e4024877f018a0c1c1888a89141627c441982a51516081c66b40d5875201fc51c80490efe028c06a83070622282c4f882a5040e335c8c98a8a81ab043c544801300fe28e40248a6f0752166c051892f02962a2c416905310561ccc37187c90f9a1e241758a83141609f43438685076a03520a5c14b02ba043c544801300fe28e453783a90b3624bc31483b90776335c71c8389213e2a044f884dd007e057c029807102df14c47e7415fa6d2022c32d82ba807f004c03f8a39009229bc2cd8553125e0bac32f8395033a08c401f415d86ba052e08787ff1511043e3f6801300fe28e4537859b014624bc3ec8a851bee444c3eb81e5051e08143998d0d14162a0c342813907661a1c5bb80d58a76150203dce910b3612fc02980711f9e108c298865f06da127a038c5592066123a029c55b0cc2067c247403f8b363f3c819855f09d23a4417e401382962a2406a807113e201fc51c814b151201d451187d9150a057450580111502004c3e287bf161d004e0a58a8900fe28e403889f114be004c3ec8a8502ba282c0088a810c9e014c54580a317ee29bc01f8a831b2e0ea4087403f807e))) (q (q (ReplayFast.packedGroup 6 0x476a0dcc35d00664cac1578d41018300cc9958657045203020dac03326560abc0da84d309aa1b5436b86cd06b60d6496183a906120d748548c8107ba030655e8033018227f40dc8a1681832af43eb80c113fe06e658f82b6836b177c01984b5265506965888d5d154d067e29f85bf183a19020cdc6e3148e2aa455a89e3155e2f4c9a08ab2830f476c17b4175871219b20b7c033000505ae2288d0c8297075c91441278d9e199a092c51f0a26190a082cd0d1fe903d632b818681bf124c17d840725da0db42e840d19b6a1b7c36d8b510a3202a205dc73b258d028e0ce8ca5216e0adc092806c80ff197c42a858280eb15c4149844b0cea1e6a035c5af0dd90196371804b8cae3302024c2a51f22107c25b402b86460a947c8841f037100a604a92e6803708a45dc401381422402008caef0ff23942001ca7f000600a40088b9700fe28e400d89f100ea288c01480a30022000c0098a891066461c5ef92ce8027000c0088013136e00a403f8a39003627c403a8a23014650bc2da802b0f82282c18887d9186a2a140cb8d9716f6061a008c07f1472012400d89f100ea288c01480030f960c443bf80a3150601945058013136e16d40688a8900221f6448b8c3515022a1403c8197009601ac4178d0d017605b407a818680d7006c4f88065141601fc51c804901461dfc0018075144600a400989b70b6a0344544801115020dc43e583a907c20f8c735806a81a31f2c33f91871f9a305c1d48afd25f24d22009c01b13e201fc51c802900263f4c26680de80cb00a403f8a390092006c4f8807514461dfc15583df02120344544402980fe28e40248013003627c418880751446000c2a980a3151600a45058065020a2a0c39e816b0296049c0b089b7109e02848e84105820a019454587d70052282c03f8a390026006c4f883110006028c49787c308e602f44db8c8b03222c5427480710d562a020b5c105000601942d98a8b0fae00a4505807f14720124009801b13e201d451180a3125e1cf40a589b7191606442748643091e148c11b41278b660aac3e98126829716cc15587d3017a049e115859323b6115c60382f6820b01fc51c801b13e20364009406595161f5c00d89f1002601fc51c806501b30c4474840659512004c52685a500fe28e4024801b13e201d4511802914160aac00187d3125e03545408065024e0bdc08280d8824f0ea406c40d59f320352082c07f1472004c00d89f10622000c2a980a1017a26dc42783f91fa5019603f8a390092006c4f88075144600a450582ab1516000c3bf81bd00ca276c34381db150501963e9870f1712456c03240d99512293403f8a390092006c4f88075144600a450582ab00061f4c545801306221dfc49787df20022a1406a8a810e1e2e241148bd91772456c8ed821305ed00a6545807f14720124009801b13e20c4400185750efe0b4c3eb83b720023a4416c802913aa041454180d91046230c2d98147149a0fb421941058026006c4f880030aa6028c4978341149a035490a8a8081ab169421e81910abe33c40418425091d00a6001807f1472006c4f88a8b076e01246138a83034a194c3e78995037a2ea403a8a230fae2a242ba877f131a10ac88a873304520c7200dc07f1472006c4ea83190052282c08280d51506049c54586291669049e08280d5003600a403f8a3913aa01245058a83253a2a140ef80dd151200448718a80820b00a4505807f1472006c4ea8049144605ac3ee830301bf094c54440d581aa2a140d28a8b044e03761c48e0081ab000c3e780291416006c4ea8575014601fc51c865301aa2a241c4867f131a2a2c21591150452332c39985c081ab0a9c00180291416006c4ea80490026154c051807f14720f1c0088a8121c608a406a87c317ba48ec3b040d580fe28e400d89d50632012400981bd18fe194c1418553149a2d64678869309121ca2014c00301460a940148a890fb22a14068869d222503463ec8a850fba288c00180a315061f5c54590170e663434627902c805301fc51c801b13aa01240148a8b02d60344541873d21a10346014800302d60e2454581a5018b1f4c152865303b608a45d480a8805301fc51c801b13aa012405181291866037c5428a81252e2a0a00dc02902962a0400d8a2300521f8c545883321fa28aa00dc01b150600a40f082b100fe28e402480130aa60a9c1c4808720164fcc164807914162afc197856b136e452c2d4803f17820ea425290c50cbe2f1c30e83a2810f065c45f402980362a0c03f8a390092028c5448029150200443ee87d71416288c54583210e5900a60098a8900362a0c00181b7005229342d986b905521f74511804b159622142168447136e4c6c2d48c548097000c02480a30f761f0432780dd0b1500a60db804900262a242d280290dc61b9c542864f0cfa10b48144029802616940248a8900362a0c3ee80d500521cd4542864f01a2021a014c07f1472004c0248a8900362a0c00185a500521e1c025807f1472004c0248a89018a03e43ee8a230aa6028c8898aad0fe6210c80b85091415012e242804a81f317bc1ba87f681a3288c02487330e6a2a143888cc0810f01fc51c804900262a2406287dd1446000c01481b703c2154c497931b215601e4190832f141626dc8a58087007e124c068847b0de10356292873f0f0d03460248a890fba) (ReplayFast.packedGroup 6 0x41e083805080bf07740fa805e831b20cc0c6405f81f20a9402f805103ba1b8c3e6865503b607bc177938521e6200c5fa82c3040f45f40ca420394ee1b9453941e7917229a202fc05f1ed643cc8e18c8083bb03e4371819f8ca61d9c36d87cd054a1f1c0f3819f23ee12840c59384833f503412c418d8f921e84415400d913e228c1ca800d0af641dc35a40f981f227ca019c7670f9220cc8f48033207d03e60b790cf00a220cc4c680f8820f20c40c6810681f327e4060c7e502dd02e63c484e70f1d01f65b48271062d00b64f48abd1c9e0c544d7819f0b2a2af472780b9147e27a418a89af005a03041898abb0aea01f451986bb003e22242df853f1a02389c07c8a4703ba080c69a8206840715d4071857883bb13fc30089af01821a2a03ec595157a2aec4f48313062a02e451f802d1c9e26bc060807c81f716ec0f1820280fb01f4523859f186233747f881470d1501f63e6807d048e1882060c45703d6222448c8a36805b27a42ca8abd1c9e0c5405c8a3f005a28cc52189af03d628dc57387330e7a291c0ad8050805b2af405c8595018200b407d419f83d628da07dc19f01f6291a0cfca3f183a31ac07d8a47202e05ea07dca3f17d6290a060cabd0b2a27a418a89af0b7e0be4727801f01f6115c0cf81dd0386030425d8533190207443dc85690ae61f049e2918e818307742248a3d085a27a418a89af1c9e007c2ca84570386290c32e86e30de603045018803213e286a0eecabd0b2a27a418a89af05f2393c05c8a3f08ae07ac0718a3500a2280c50d8109148e34cc74c8687037a00c4216855f0566198451e81ab03b900c62df801f097614e429987b9213e02a2017c031005d05460a8905280eb1bf403a410987be042213bc7cb18a104662e58118822f172c08b42698b961542133c5cb09ad094e2e584da80071784001424f8bba000a088c1110005044e08980028497174c00142458c1e000a11fc60b000508e63048002846313540014227899e000a111c4d3000508862a7800283c71534001402f805e078a109c5310571083e00485cc82a3054470042078b7a1432102c50f0a91080e41e875a83ff47dc89641fb8b72302a01fc305007d079e02f869c800f001c14d41e588522302023cb03008d029658c80a483bf19545e7400b8016160a024c32300910776157863a8213453408441d986420c7a0eac6530509074e3de836681530aac05441cf8ca213220e2c5b91b19070e2dc8858837f16ec43441bb8ca20e9a0dcc6532879041e66a810682b720cc185413b8caa2dca076c8310c4d017e3e4805e805b2af40cf8abd1c9e27a418a89af0b2a07ac51b81d10b7e007c05c82f901da4fe401682ed05de02843dd87bd08b228d43dc856d01264f14605402d84ce083c016813a81db1f348d040b993d20c544d785951c9e2af417c80ed017228ca076c01f0b7e03ec0ad40b985f22af472789e9062a26bc07680b90aa903b617c8abd1c9e27a40dc8d3305f20c544d781eb08fe06e40ea87d101da286c6f486951a9e3ce465740ed867a03b41568d5a837307540dc415b83aa007c0ad41b9976605ea080c01f0d660402040d1330b9202020dac7ed00a106962ed80028347177c001419f855605ee5018a1a82b71acc080937f0d9504ee3f08002820f20c41478426820307541568327048a40746ad40f98d7605ec41b819e818327f41888a4481031f4c05e832905e501f61018050806700cc3298205183a09b427a4051895e195c0284069838a041c174846908ce0e4c1ca88d311da227c2948787046e01b42e7810101021102028c07d222601a40608d0d07c6332c09d807d00d20abc00187db222603043b38aa71a1a0f8c02880f9142e0c1c1808a4506fa27f2028c35d00fa01a4157805102b60d3403e91130182000c3ed8767154e1ccc648868713c206f40ca819703520adc4fe415b80fa01a488980c11242343209dc07d00d20abc88980c11a1a08a491d41078ad618ca028c07d00061f6c88980c10ece2a9c0348d0d07c6285c07c807d2226000c3ed8a170f9a0d740608767154e1d5c6aa8d0d02721db439987e92222056c05c80bf1e4a270c53d85a30d0e06f46a58b77148a47fc02887a3115a39ac0e340f98e661f3409d40c180fa000c3ed80692226150c50b8d9f079e29141838caf0452195c27a85150752012c06084a3020d030603e911300d20f3c00187db148a0c1c1d486e3153e197c16b8197037a03d203ec0332656030408982af0452195c03e86e11ac2012c36984d50612476c1f8407d818200cc99582af0226044403e8297198a176407c407d818200cc99581132436195c15781110b96068c03e80f90dc61b342ed91cf0a3e247c65f8a2c81f3195c6109021008a320431b8e2e80fb00cc99580c10226486c11485d90f3a172c0d1803326560304089921b1aaa195c157807d0fae197c0cb80f51c5e06f40d28c8080fb172c0d1803326560304089921b1aaa153c2a68733055e2ad403e8a6d14fa291c2cd8c731b3617ac0cb88450c7612fc07c859d09fe179495141a3953e1f5c20a40c180664cac59381b500664cac0dc87d7037e068c019932b036a06e43eb81bf06ba0abc0be81bb075203020dfc03300f906e601981bf036a4cac0dc81a3870e068a0dfc1b500664cac9fa8b92837306d4019932b037206ee657817d09aa)) (q (ReplayFast.packedGroup 6 0x1b1419087d4831f0a946388c8525c9008e01181ca80b308149384023807e05d49028803054e01645d1854b17ee1f2c01186550d7a2be418181a9053e063c10542059522293c5498a8f196612045a34059854e00fc40186e3240a05d47008067040a00a402c830b032e0a42102cac10dc60c7403c8a8d0e362cac5278a0d137249c41f580ab0905074627b8204807f00fc15287ff10060a343e9854b0baa0742146c80306ae1ffc01f878b051a0c74184884a851b00fc40183570dc60a946d3828d15424c3432f87d1032e4fcc36286550e1a1f1a146c03f0fc20a320f7c7d103dd0a360f1880306ae369c3ff8ad30d8a41c48f681a51e722c54069d3610fbe33da01fc337068234cc03388031b4e1b8c1ab835b136a0a3450c8aa1138a24f452d8ab325a62abc53e80ab087631a462981971462402c03c904501a600fc0b284890f0e1e4439c849286b702542dd90710ae50a369a1828c86af232c03a43399432271455b8a7c866f08443ff88030dc60ce4550865d0cbe10b40cb83368673084440187ff10962f4c37183391ca2065c1a2c65f25790ce61a0821110061ffc4258bd325ca3c3419c434186820d142a585ad06a715a41a8d07110050d165e1809722b10d0610887ff1006212c0e8871f089d0ce60e587e1052d08463ff821110950cde0e8884b25ca39445e941d18a9615c42b480970b5a07420a6c09502990cb63e98ac6864f200c6d19071012e2b0a18fcf9107121bf4391844b0ca21b742b8431da0e22b0a18ac2a91b46025c10d431384460462092c54b0b5a15a478686571c221b643e78a2d213a05e4092430f8c623c340d2430b8f922e8c90282a700b200a40c186c517f90b0e16187fe86070ce470342c78e6e50620bac0750ca205d404b8baf0f36200c22586dc84231c643cd80750ca2200c0208043058e38ca106d21b227107465e9884a80cf019c2ca41b3948e0c644f1414d888a3bd2033c14d0366354c04a80670b7650640cb8573085a19843548a3c83670c2c1c4814d05f207f418181b3032e34dc0db830f0ae20c6c2168661147906ce0d9804100860be40a681fd060607ec011830b1b4e0a9481181d10e46159c8d741d180461af4108820d03a241a2187c2f9029a07f4181830b0712065c69b81b70ae2360c4dd430b9b4e06cc020814d054a0be43c582c91b46065c8c081fd036e35fc18d89c118d226ea0d9c14d054a0be47c8878b05960b2404b8045036607f2184c09717a5084601186bd04210c0e3de8302860b0a943e68c710607152c39b8301839a1f520a6d183029a03c217fc7e503c50bee2dc80f51542168417ac1e306ba0ae403c8573088a427c01e40f585622abc58293f90e1e03d452d85b908920af207acaaf1b8a0d7438782b1160a4fe45238b2b03c61f143de859f01ea122c24885790afa148c2fb80a105ea100420383a90506278c0d5826f0d12455c33142f582c2033490f864281eb0ac49fc8a47155e115c230845d155247644f182831cd604fc17a848718fe07c40de819701ea00f217ac78f04c21f942d540cf80f2033c8d189c485e7278c0c28d111efd0ba63bf86c70e724c3449f87871efe2a84371827913c50b8e3f28aae85bb052417140b38fa202cc19d81db0fa90b5e0b2849285ab078c1688ed70006093c27991ec85a3078c2b685710c6213cc0d2408f8ea2023a166c3b306590afe39582be858720cc2ca42bf808a15b409a88028567000c57a8356854719549ac429b866223ca14cc23103490a363ef8e5884f3193467041b98ca61da414d40c18db2088c022403981820c040dc89fd157a030418080f913fe1f8c4f383830072200a0dcc0c10602241207bcc8122de06e201cc05101ee03041808abd15de00e413c828d036a279a146c0f91d6909e607c90e8836b044459340f781820c0407c90ef01ed05de8d78093178503062a38abd141a05dc14c8b49036a4bbc0608e4d05f20144420943104f20a3440086e30f22148c1e0864719021f8411f41b581822af40da8bb1142d0a662a382f901822af4726829928a60142060c0c125de2af43f187d714020e0c50b42a18442069214dc2310db103060288abd067e030407b42978222000a14ac9cd15650a4e8aa83be851f19343e8847727d60ab433981db17064fb40ca42698fa219340ed868f055a50349ac82690346200c1a6909f032a14bc7ad42858fa64954142414b8fa60bdc0a58592850b4dcc178427b8f8a1ef45e582f70c8602fc2b085c484ef0d543e2824e84e308fc321426f8ca234f212cd157048f060c0d5833b0fa9089632883fa83eb06145de41dd830a011a0c9c38921662f048a585d6831302241878189192504660d2937d0005041e73d8def2522093a03ec5bd17a1017e32a935280b30e24153898080af017c08386e301f204641f281dd00b2015c13790b30395015e37181dd00b2414c03e87cd07ca46c401086bf054a20bc414883503ae0bdc2c28e0b0b1215143e380570ad2113c02181930546089202cc05900ba4f2a0eec05900ba1b8c9e58e028233041c07c80510dc605bc08c90531a0e1f9454d418194861e9c52041198f9a04640b5c54b1a3504660948277240633543e682a502de07743b68d0d103640b41a880bf05e2060c16f865703161b7c1338041030204640b541dda4061f3441791f70eb21f0436c84d10f35) (ReplayFast.packedGroup 6 0xe44da891d0022025c3f089ff148e2a844e28ab3143229f4035941f1f3240bc09280ab0766427c1ca8b6509ba0bf204bc00d00ea1b1c0088da31006046c37187e1007226d44ff8a471542271452d8ab3143229f4a0f8f991f2a40bc09283b3086216ac788409593fe303c5234075807e00460068059002201d404a8dc480eb003402c8075012b016c03340758022003402c87ff1b460174033c3bf00d501760f1829702223c348f6824e80230034008805b03950046008800d00b21ffc4018baf00460444965806a8047078c127812d23d9004600680590022008c02dc1e3213e0b545af8f8f1e12000a008c00d00b21ffc40180110047198c03587df004629da02cc1e3178608e476b824e802334cc8b48011140a26c42ab8a5a8023015c16a872b045a355c37181e30072004401183a91a460acc76b85f3061e15b2011c02300af27e44df8a13155e02ac93d8d1e80232d2c00880238fbe507a008cd23186e0fdc1b787890f22202c39c852714320c94166400d801a3e4418f8023029a0044131835b20a500460068f9100220e2402d90fd109605d438a81e30446069400181572436327a008c00d1f22008c5d1814d012a0c7c1c485bb28320b1c008835b0ae614b43de8b6d085a3c3402b8d531dd2041a02bc6c5020e2c6c0c58bfd077e4882011c00d1f220c7c15880750046481402e80670d62015c04b805880cf00341c4817b001a01d4011805d1bf61f34902816f1f220c7c26e835d00ce03cc48e805b0e2a38440cf87c11656030c16e8a8d151e2dac4dc8a9313ae4efc0b291ff072a0bf4036890e81e700341ae8023240a01d402e8a930f9a0e2473581cb1c221f044eb80c386420c1202ec7cd054a3e441cd883320a613e437f8f791f3e191c30b8619018607fa011c05d004603ca02ec00d1f220174222838903c615c408c82230395025e3e9816a80bb00341c48075054a01740e587d30a96300202ec023001a3e441c485c701e6078c01483130ad9008e03a800d1f220e6c1cc805d0d6211142dc81fb1836008c2b987c11b4e1c5416287d503b6062c407405d9b4e01d4006838902d2025c0ba800d0712078c02e81ef24ce4c341d890f082d3003403a8389065a072a04bc00d1f2213741ae8067136a247404b89a902aa0494098c1310fc2291a098c3ff026210020aac7e1138904c60b182d6824b1f8452d8a7d08ba17e42bc4097871201740e54075801a0e2403a809700b6181c2a58216812f04c403ac075012e03ce3f08a96812f01d402d90fd109600347c8838906ba078c11181a50006055c07f8287041901d602d800d07123e4402e80970d6201d204bc00d00b6017486b8f910e2a0c7c1cd838900ea2f0c69b82c1024901d63f0806b8672291a02ecf910712078c11181190021016e079800c8053078c02e856c80473e441cd8399088a16e40fd853903c63de43fc84fd04a6145c02d8179038900460f1857105a23e32006c011012a01d401182a9001a380416781970b7a200c2b986e3085a1994546400d804600441548095059e065c014800d00ea16f43c590fd1746513c4018da30ae614b43de86e30e1210b40c1884b0cca05cc51e8aa1153a276409b8b5518e648dc54c8733037e12743534011801a200c6d18dc50dc6025c0088e0100d60a94167819715f501ae18a800c802300346d1809710061c2438a86e31b8a43f4011884b0b722f0c2b6857303c600440d3842d0f1a06140cb806b0cca28f45508a9d13b22d5454c406b8086099c07b8169026e40e40aa8900808750343af400d8586003401182a91302065c04a8043042216f4a27857303c610b43f081ac801b0034011818f0aea01aa0d6c6611541063e011800d008637ec0c781ad04221ffc401944d0dc61e940e182a505960c840e981e5885a1f8470b41d3804215c425e8b2b1c922dd20e1c2a90435069e3e281a71ca106b60218c6e831f008c00680430422078c40185710dc610b415482cf032e0d1470b412d800639ec12740438b7204b42b6857322ca11146d3872b100500360068097031d003604b8023001a1ecc0968efb085a4b4c15487e10085011e10e8535008e045a021cefb0d6201142d7854b047201740218535034a3d941158dee801b025c006818f98de2f4c401412d8dfa485a006c00d0395041e3f092d280bb078c08c81070ad1003601185b90552025c0338bf5229a0d5c096800d15a60084021872b03f613ec27c81c31656130c22b86bf0afa11c405091db1201010e10e8535008e02a458b81170a6609c2006c06717ea0d5c09686e3229a008c2dc809708fe0ac4021872b03f613740f18b2b00ba1a045b587e1123a291c5578aa125a62acc50c8295192202ec32f87b5001a068202ec5530fc24b4c4e28ab3143204b405582eb03ca15f2021c2a9008606b410e8535008e2d4408b805d03c6136492e8569034a10b42fb828882eb1f8401e403f8fc20b8a011c0231b8a00fc7008327007e38040118dc510061c2487e8ba302ea4b9459580110e6e06140c186c503a6293c54681f7151d05d60118dc506a100fe0118dc510061c243718da3012e010487e884b007e0a941678197222e078c32f87e1154100fe0118dc5100643f4384884b06b60c52011c03f240a05d470088030dc6008c3c5818f00b32e5c02c418fa40a05d43e686e3031e01643e0874703b6)))) (q (q (ReplayFast.packedGroup 6 0x2f0c3e985ad0c2a008c14e80bd19020ab40eb941b04da011c90b8177245606bc0ca40478022000c3e980230b5a152c56b82ad0c2a0a746408bc303ae506c1ed8e710102011c03a81ca808f11e436286552815008e0018bc30b5a152c2b480110c2a1f4c0068ed721da008c90b844b03a20ab43218b892452072c1ed85e28047003400880031786008c02c8079001a1f840634041805a0c6c3d54023978616b42a585690046113c02080988007000c0ab80468007011c00185b9001a016c07989ff27f22acc07482ff01e90176194810080b7011c0f187bd0022000c2dc800d00b61f844ff8ab301d20bfc04b80aa80b70be41808e4e808f00340088003004616e42b6807901f5008e2dc8569088a15b490b82ad213e200c011807d01260a8c03582bf00ba011c12682490a6608fc0d286431dd6039c07284c112fa1afa011c569088a025c76b806a8007000c1df8003004600f40f1400380b616ec0118003002200340428e4f01e627fc04a870d261a1c3c6e28cc5057a13cc84f4095812a455c33982bc812b19bc3cb40858f8a1ef43e08329039a06ac17791570d2e40743cb866f0411016e01181e3000600440aa81e30f7a003405982590e1e0252011c0030022008c2dd91a305ca15a415680930cde19cc334915b235e065412088028047008c0aa80a90022000c02d864f257237141ae89b5001a27fc49e8a4727f22acc53e8a5b138a114c2f98461057210b404284910916033c06585250a4e1004203857f0292124a054c023077d016e0e580238006008c2dd80c280470044001805b001a008c04a870f1b8a427c22581510ae1016e3269358804738e402d8dc51006008c014c111175d000e00880290006078c0ba8b2b03c61f041bc8229008603f4096909f1646296c08a873314d5000e01485bb001a468c2b48093085a3c340018119020e28246d14003805216ec2b48f0d0022000c15180950eba331204ac7e12619000e01485bb0ad247540088f0d234601e4006814d000608fc02e835d213e1fe404a8d3320ce347202ec803089a02a2014c05d0052055e0f18155877e00f2014c00d00ba00a46a48154805300a46d1804102ab055403c911682ab017400680fb877e031e4ff8a4727f23da202ec029001a0044169833d00ba03ec595804306ba427c26e8115018d010e11480a900861f8452d8aa103ee2aa207dc00d0052017419e801105a608f407d880306ba427c26e80c78fc22e1c4da8a4727f22acc53e89c51552049481791ff0f46031a0a8c803071a026207dc029001a01743718b2f164e3b5c0f2857080bb263402d805d1b4500a60e5800d06f200a4401805b020e10b407d857082630c4401640fb90060e34006809881d30bfc55740299aae004400680290ff2475446840c7935204c40aa4029805213ec46840298556011412183591dae445a008c0111066023c41c8028811f152c3f84029802220cc82988671c0205bc01485b9068e05442b9852d0f7a11242228f8f11ea011439582670266191430c8d0d1f4500a600890531c0205bc0148b2f00cf1fa401d4029802220cc82980290b76019c5d7872312f1019e13a87c50b7620cc829886702de003439580e91aae13e4277864102da185c60e8117259e2d4a014c011106600a471c81ca80530044700835d1066003407c905310ce00e439580e91aae13ec27c8f790d22417c2f981970f821ef43e288cd1f3e38bc1c84011802216ec0148067107a14fc325817317a61fea03ac3d501261ac4022854b0b7601f45778657043e1b7c36d8bb504ce08e4669824f213a4ada033c029002216ec006803900ce27fc55980c700ea1b1c04780f585ea0bec6d1842d1355031e2dd92170892170c5d782bc811f468c03c80931dda368a03ec07d0eba4552033c0110052023c03387e103c6468c03e809315de0a4a047c0f3242d00a6014914d0022435c78087e101f500a600885bb001a00e401486c7011e37141ae80c713fe2acc15c80790ada15cc21680f4818f00442dd8029011e0efc3878dc5001a00e4061909f03c62cac225804b0e660af44ff89e913ca17ec88a408f80520044063800d0072154c0ab89ff148e28640b2866314624d241af8c5d0572047c78f9123011d05962dd80fd1b462bbc1ae82b900f215cc2968f0d1979055e0148011025a0efa0a6c1e31e1e0692096c0fd1b462bbc84f87e1012b088c6624029802216ec04a802903962abc17f80c2805303cc06187e1005103ce3f081e2818715a4172844b0cde455204ac0110b76019c03acaaf25a60bfc7ab4067801a00442dd80390fc2078c8d1856900f210b492787df1536216c32e4011802216e4033883d0a7e3de432581331ea1019e008800d0072019c5e1805900f201d404b87e1012901d677f8efb085a041a035d09f055e0afc7c3880280cf01d436380110b72003401c806713fe2acc03580970ada02ae2b9842d05f5019e3f08066812f3b5c83f8b2680cf01d400885b9001a078c2b68ed70006093c11882451902019c02d93c680eb00442dc800d007e078c2b4856d1dae04b2008c839002201d404b854b178616b42b480ab1b8a193c387844b026a011412086df176a099a055c00d20fe152c1a9409780ea00440068039136a247404b8dc506ba1f844ff8a47138a296c50c8a7d283e3d7c05581251ec20fbc1664097801a) (q (ReplayFast.packedGroup 6 0x10c4ff93f91f323e2409283310926226c5ad8167056a101a069c3b3024a034a072c00302fe2a8452d80f501c903ee5508ab314b616945548e170d0a1bdc37a8b5b08b6065c61f8079000e402c4ff40f5800629b42d286530f9e03a434c80f5015627fc0c889c516b607ac7c240f5800629b42d29369187e15d4523893d14320c1c3a880ed13fe4d2424d819110fa02dc5ad82b5046503b61c482a717ea049c06140e984720302072c065067a000c0bf8aa114da296c2d28a47127a1fb453e80e126d22b9c55480810d32039450c804313fe4fe47cc8f890662226c5ad82b5080201f40b340e58b4a1a6418381251ace124c27883ff0dee0dec15a8b5a8103027404040df832227fa06ac5a526d103161308a6d127a29f49b4810f072a01b432e406580061ccc0bf80651c2d02ae1c480c480870e240218624812f359c6dc85aa8103194c428893d0fda030406a80b3048a08fc4ff838d02224e9c640403b804600ec5198081000628d452187ed147a1694072403b8076029204ac2a5064206dc6a240638fa6088464d403b8046024c01d83b1012e008c00187ed012a018c50f8a27143a1dd4072406380c60edc1dc83bb0752000c05580df11f616945288a050fa60aac0f580bd062e273c72782f713d60a0c0ce8e8a81bf0ea41dd83b9076e018c05580df055636fc3f082390442016c12782230222011206fc3b70fda283c0728a048157000c50382ab01da27b409880df017e02aa06fca63149224ac53283ed0d0e028e1ca80a30ff902fe3e9876b0ed20a146408ecf067602fc62040ab940e0aac6df80aa812b202c01d4063876e0ee41d883bb0752000c031880b012a03a45138a21124a037c50e40e98006018c6cf80e9125229445258a050fc202745298b7701da27ac0988e9101e712fc06740ed85560e240c9841f1b4503a66cf806301d21f8404e834e81d31fb4072c7e10011037e21e8ff126d2034e1ca806d09e102560018a4914ba500c57387e1012a299404ec0c10ed61da41228c80812b297450f8a0714ca1f441558653013a33cc815845701423114178403b804600ec040c093014900ee011809500761f8c4088a270fc217dc06080df069d00ee0118097012a020400180d30fc620443f0803b0bee037e110805b049e0a6411182290222427c1578aef152a012a069c7ed00c61f8c3f084bf007600244948a4b1fa24154067811b1f922bbc1888bf513d5033e27884930dee031e01b878e801312fc21e90ad182a2d6c9b485f50dee002414d4081818e000ca0188110fc217dc04040c78006292452e8ae7280620443f08a650bee0306329809d0ed61da464081130346088c3669154812b008c060809481873f646cf88cf04522e82060c08f014902ee03680a98a52124c3c840958046025c39e8733012a2a6432987e1013a4f6204ac023012e000c054873d0e660254052c7e3007502563f08063012a02743298a52812b1f843f6843d014a30b42ad84bf16b6025460a40a5814a29d2059caef018102ae3f0809881531cf453287330fc2500c052c653013b214404cccaf0446427c0da8044812f4f4c00180230126295c53485a512721fb454e843d0fc242b425f8b5b021602569b4823b091d024e3f080918e1e200c6628223213d023e3f0808584720206110805b049e088c088909f1b45008e01181ca80fb17f403ac13d18f1004e3e881db17060e7c22b8b6100261162023c7d30e4a076c023890080b708e415040238046000c03a8aaf00fa2a6c3f0805a80fb000c03a8a67025629545208aaf126e1fb403e89f901b21f8406a407d800601d45338a5508aa0cd203ac023000601d43f2805b8472088402d824f069204448ac405b9c72088402d8803034a093c84f838d06960d349828113044e08646408651039e1b0c9cf407580061f7ca12406b862e064a023d01305dd008e0238023000601ac4ff8a4727f22abc3f28063155e2acc52d8075261a193453e8a6d127a1fb403e8a190fa2016440183f304d20d741478b4080fb03641e2807d1dc61ed406f8325091e2264645816680fb1cec3648365072e14ec44d886518ee059c06f84391f963494a19407594fa296c22e8525091610b4174406b8fc2034c011864d0006018c02387ed1a3a1f7c6998131126e29545558a6714ee0364035880306ba427c15b84dd032e19f433c842d0d5a4c744ee8ccf091d01ae0018a6701b23fc40988e390dc62ebc3fc8059022249ec509805720020f147e1817310ee04dc21c8c5480b72ebc3fc811104ed01661558e39175e1fe4088835523b608fca0681a2808f008c001806300b22abc559930d14fa1f940018a5b14da2abc523838917ea1b8c5d780bb242a103c2f5807901220bac2af80471389016602c80d2805300a45fa40598006018c1c4802317ea1b8c5d787df1a6629545558a6714ee3fc490a840f13ba01e40488c730abe26fc3a28047885e0294860402380061fb4011870b026250943f087df1a662e7c54d8a551556299c74880d48047000c04e838910061b8c32e817f0fbe295460a8a6680231f249678771119900361d68f42800716540068011000603b4700810910ce414c0ad88330252023c6a480450e5604d40998023008e16e444040478f8a1f046a487cd1ab216ec2b082470cf638bc8ad8206804715c43359320800720e400880030a96) (ReplayFast.packedGroup 6 0x1f840094061802a1b1c00187ed127229a454e8a7900be27ec09887e100f5017e00a87e100470e245fa80231b461b3c0888bbc80472fd438b8098802b072c004847f0006008c2ba8015155e29b45598aa10dca017c4ff8ca525a6278c21f813b139a2aa43c38685178e018202fc015148e008c2ba800908fe000c158805f15522acc4e68aaf15421b9432f92d3185600bc8e98685178e06843f583d2802b002401185b30006019400a806b0302079c88481310e021f7c54d8aa317d612ac22b8a13055601c44df80bd0456476c0a540718b520622035c0030012008c03280150b6611fc380806b03c24d842ba8d910fbe290454d8aa313f204c434382570cba2fac5e384ab086e11ac0e388af11b900562d98473027601ac0c091091c9e1c043ef8a9b13ba0a0c0ce8fad03e206f400a91c70e663dfc2918d83097501ae3ef8a9b04aa27e2032d0c500060024011805f26c21c042ba847f00061f7c5338a9b154619743c38beb178e10fc030c3d30a522364474405f87120a9c5fa8d5700be402c164809b01b61b04115925c80bf2fd46ab8389054e07d412681dd2396045c02d403b854e01aa011c00900061fb4011803b00c2017c5578ab30dca2a82030c20314f1017e01187ed0006002401d91090262079c38092bd184a166c37187ed0dee1bd40af87e1091e317c109403b807624f45238aaf14da2a8453e89ff27f24b4c32f843f013e3f3c3f28e9100e1011e0878fc88077459c699870108fe4af401d8d910b361e243c3905504fa3f2c023403b985a4f84758859b02623e643f084bf081a197c32e848f0845008e5fa802307120a9c00187ed1aae00ec5578ab31542066c6348197201649d4164403b804600240018d3308fe1c048b393611aae1b8c01d83a907760ee48598243008a13746c8859b0f0e011e17586ea80774d846e8859b0f0e1e2482a8fd11f9609f4375402397ea000c6ab86e307120a9c0048023148e2abc5368ab3154229f42cd8c69032e402c164865d0136039c07780eb085a0cbc4f18d250a46190c25d85f716e9008e69980030dc60e241538009004600ec1d483b72166061416482df186e49ec03089c880771b8c00480030e02008c3a68c2d0076166c3ef8fd11536277418c8d251f923f2c0cc403ba7c231cc4e8402591ca02ea011cd570006008c04d81a92015008e359832f003e402200cc7cf0ca60a9c1c480ab018608a43334017800e123c2ae40138ca6030404e8245047e21440598c81071a04449e340098046000c01d8a4714da2acc004801300ca00646e28017004a45d433186c303d6271404a80de804b0d74327870f14da0e244ff8191138a00947698677032e1b0c61781eb143100969828cc4802f000c5368a5b0b4a37141ae83a90c9e291c01291750cc61ab40d989e30506101c0b08017055a011a00bc3171906271400b89010a46161c2c08642804b000c5368dc50e1e41041c489ff032227142da805f0f8a006c023921502fa3204199802502a501960098023001200ec5598a5b003237140328a310fd2193c38780030442016c11c8081049e4c14097811c80cb291c0018a6d1b8a0d7473589e3127a024406a8389097227fc9fc819107fe10044e2828103d60cc450c889b1e3e4d2200cc0230012193c387803b1566296c2168ed30cee020c59840138012000c01d8a6d1566296c2d28a47127a008c53e80131552242c66e8461028e166403280b701c24da4245849100e6032c2928dc509260d7405f8861112e00640b38319080d02fe43e8395076602d205bc0650752000c01d8a6d14fa296c55980230012004c5548cdd0142193c387893d085a10bc76986770d8608040f982ed0cc628641bf809080cb00ec53e80031566296c011800900262aa4327870f00ca4c144b686d880cb00ec53e800314da2acc52d80230012004c55484610b32337448581470c9e1c3c2d28a47127a3b4c33b81970d8606dc4ff93f901b231346e28a3106ba024403283fe802729f40018a6d14b6169452386c70d0202dc1d4810f01a645d451886630d5a0eb40d989e3050602fc0708cf126d201e46e2835d080e03940098125072a0e8c2d58897041e1bbc0b34013800645d435689e3146229f4536893d0fda004c2478e7913fd039629384ed0f21004e38781b90f36320c11180130362077c10a80f7265a4e1427b827a817f034c51880b70c9e1c3c523842d017e3b4c0cb8ee9189a088c3cd89fe81a729f40018a6d14b602dc087870f0b4a291c49e8091097202fc9b48dc517ea0d744ff93f91f120494249840702ce225c44c839504c2083c15b40bf94fa000c5368a5b021e1a0438785a5148e1b1c2168ed304f2065c0d989e3024a0a0c0f481f104ba12242d5878e816f000c52391750d5a278c0a28e6a8107193c3878a47085a3b4c13c81970366278c14181f109120bca040c05b04461e6a021cae708c207e2004c03b008628c40018aa114da2acc52d87ed00110196092849280131fa42d280088087000c01d817f154229b45598a5b0b4a008c03280fb0d02194c07283a900861f3c074869901020aac05580bf1b3d02060018a6d0b4a4da461f8575148e24f450c80ed060e0ecc1da89ff09360644041887d110e02dc5ad82db033a0722021c0e500ca000c0bf8aa114da296c2d28a47127a29f40709369021e020434c80d31432))) (q (q (ReplayFast.packedGroup 6 0x9400289e305060c3478e813f0112009a002c1e103d627142d481630112035c34c8004803b01c464585e900dd002e01d801d07b648a2003c013154200645548015001a000c536893d0012005c2d9847f143215ac0058c2b0d0a3244017845713c6007c4ff8e91000e00941da82d9019202b4632806e800f1a145e384650dc61bd4003872e803f000c1538389010e402c164832f22962f049bc83f119f2368a005c0131542002400a8003002e00645548a190ad629b449e847f0e661cfc00f8025076a0dac11982d9080a08d405687830016197200fc11b15de012a00cc0131542000c5368009002a003400b84730ca6006409d89ff13c606747d681bd20ae1ccc0ea8c730d8201c44e2401d855600ec1ee83db190208ac299846f017a0b84290838107421dda00bcab3014a004e006808f0029003600a8009000600c45238a6d154229f42cd800d05f24fe40d9831b060e271450c85bf00ba007c02485390e2a05c42168046801b004c018800315422acc53e8a6d0b36291c00a80090fda003400b82eb209a1bdc37a80a1003a01347bf89e300462ddc554404d8a02140c7a24023948e01748dc89c500e227fa00eca310b36291c49e866314323f2456e80b1064a0cac44c88830fd23c7c2478c5d011a3f3a00bc01500622a84009800d1462000c5598a7d14da166c523893d001211fc3f68023003a04e402683af1f92014c4f1805f155230ac97484a500d227fc3f484bf002d01a6169832102e210fc041405f8fa20a2a029cc730506014a00ec59b127a11fc079836926d23f2403289ff085a0ea41d68283072e278c43291c1003a2aa47578685138a115c2df8049003e3182011c59b148e24f43318a191f920f14079400d9462000c5598a7d14da166c523893d001211fc4718023001a2aa43a0805f13c60a0c0328025075e10140a0807480cb0d8c203811f02463f3a012c395008a00d4012405f946229f4536859b127a1fb402f83af1f92129403289ff06be1fa425f848f042501962cd87ed064205c421f87e9091e30e47e7865f00f2065c99a405f83c20034554874114fa29b42cd88e3127a11fc2db8397072a219402f801d018a10b421f802502360da47578aef13fe27142df8049003e14e4023c4fd0976134423e400d94fa29b42cd88e30e6624f436387ed0d02194c49d89e3050600342d58753075e04fc48489071f9212a4036815c801b29f4536859b122a27fc1528283127a0eb412f825b001a3a747e4840504fe0d740cb82c9059e0c8c03c89c501c23f3c0668437087e002c247810300ed008e2cd8a47127a198c50c8fc9078a36e42528044802700c4523801500264fe40d9831b054e0e242c689c480270cf4018800315422acc53e8a6d0b36291c49e8015001211fc01180691432004c5548c2b16ee00bc03d89e305060704027804700c901ee53e8a6d0b3600bc5bb8a19127a11fc0f0807d13fe01ec25f840d01070c94808407b84fa403c1b7804e80cb1e8c7e480448027000c5598a6d0b36291c49e800908fe004c3e880650d3201ec06784ff0bf20bac8268f450dc6028428090411efe32044f183dd0e2501ee09c806b05164bca034c003001200540188a4715662a840118a7d14da166c49e847f00f62aa4615868525d215ac5bb8541005e12fc1e2853d0a761034034407b80062acc536859b148e24f4004847f0026359c34c8065019e17e4175904d1e8a01b4058846307850196009800314da046c2f48aef1f9e2fd404589fe80470cf453e8a6d0b3624f4363847f0fda238c0328a1900f62aa43a0808313fe008c03e869913c60a0c03583950f463f2401240838e8229f4536859b11c624f47cc840d097e011417e887b0bfa01ac63c8783015e01ba03ec389010e4fca03dc733067a166c49e86c70fda1a04329801312761a644f1828300d616ac130825f1d3a3f24735827f033a0dea035c10f00fa1012032c59b127a01945548741097e0f141ca8025023610345778bf513fd01963638681012e004a030d18315fe18f202fcfc900da3164258403180620292029c6f7009f02e4063404587460e54192806d18b100c600a80030fda00c44938a35148628f451b80e30fc2008c01689e91f32103425f848f071d00c600a86c70fda0184029806500be00c44998a7313ea166c09887e120aa004c54c840d0e0613c402087b106da36ea020c4eb1f7500c602f806500a6018400a8031125a27bc09887e11d22004c53a86850d0e01040278bc70a0e140403691151efe0112020c687008201341dd88110286051c0a08d1f1ffa1014037828300da011644381c680831a1c020874f04ae180c47b806c8083028c21991148063002423f80030b3630b43f09055002612fc02282f9008234bc01c8e4f0d0a1c0c6ae8457019e06f49b4842d006101160098003185a166c004847f0fda01ac4fb8703019e046c7e4936915de0ea4691842d055636fc022853900e7088c27e406b8b363e64748832b019e123c44585ff209a322c58e9115016901960298061002a002423f80031256298c52e805f13da04c47cc87e120aa004c53286870e064ba424a80a3077209f43c780b90241014e030801500121cf402f806b00a6019454c40538e861cf423f87ed0fc22024405801314ea24d47598d2f0b363f247cc8f45097e014c19584371fc101ae0018a6500cb) (ReplayFast.packedGroup 6 0x3e2cb8001106605bc001800b230e34a496785130c45002e6c0859b22a50016000816f000a001e0338833131900160e58001001e461c1d488331a52184c006800701f204c40b7800300164b3c27f851d170e360400287e51556284c54d8aa31f320b642b580450142029c2c985b5137d003e0068007000203e40b780030f5e2e1c6c080050fca2aac5098a9b14ee2a8c0218d670ad62dac0128a40801b000401981cb106600440c6400b9062187a003c0070013098c0004007800220cc87e800101ba072a000c00103d900162f48fc48003000441e805503964534000c001000a002c003800d00c6029401e40078016000400280090cc60034003800f014a2864554933913c5003e0048005001a1c3c35c826e800f193c38785b317ba1aac23987cf021a1da47528007088e099c774400d8396002e000800500120034387864f0016005484e800f020a4b0c1fd801b0ef9003e0488ccb071a045c0be400d800a0004006803f04420892006c009000216cc002800d0072003c078400d801a005c0099410802f0034000800500121ae40098aaf15520a5434284570fca16cc110823900b6001c12787bb02224e7c2238824802734cc380800d001200042d993510956386a006c009000200140868447055e427c006400f854e0e2400186b90f3e06dc663914b17822ef49bc88cf179a23240c58c81041605642c9849d0375003635584730c9a1f3c5148a24800300240028001001e00340e580170e1e004c0fe802b088e085200bd3f90262416a009c6b91c6a06dc8d381351b8e2ebc3fd400f801a0014004800f0e1e00845fa8e4e801f00340008005001e04c468e400f85560be41c4800e801b0004002800908fe000c00b893d148e29b45598a7d0b3600345188019003a2aa40098b6b0046278c141801f00ca01ac6398f7f0172013c86d8529075a19c2011c64f0d72076475289ff032e312a00fc7410b362dac141806500d60e5444b88e5003e00d41b080a9080e08ec0b381f104a203343418458803f0bf401380411a49004e3878a310b3624f43f6880300260d747c889ff1d220adc0cb8ea51da61ae421689e30ab639e424780411f96349200ec01f003900660e5800d8006005c5368a7d0b362acc5238001000a1964004847f0fda003400c86c70e1e002c5fa8aa9002a27fc5b587330042278c1418c731efe02e429488e711de333c38240218c9e1c3c35c8d650f0100665368a7d05c600362cd8ab3127a11fc048800d155e0a545548cb3161a2ddc3da802104fa0a0c4f1801913fe10340138b470dc61ba4401849306ba043c011861b18f1009e7e58036804724f42bb853b02863ff413940218b3602e43c7804f0a523f24472810f04ba0e5200bc0170149007e327870f0d561f442958ea5088e3ba49ea8266803b1c3c00988030c9e1aac2958ea5104a3ba409982ad18ce092c58a8499092e190a00bc0050126029469987e1002d00661c491a6802f00240028001002e1c0432c87ed001a4d843ef893714ee2a8c2cd90550e06006468e8e9109e21b8c02088030f620d746dd401987122fd48d3869e802f000c6c8400d80b20032000c0050012000401c91830f3e03c2009c539088e01ca000c005001200040098017148e286400c86ab0d72488200cca3121923a9413289fe802f0294009c00500021c3c3638659001211fc00187ed01222fd400580131552291c5368ab314fa28644ff859b1d220f144118b6b072a239447f80150e6613c402087050a5208da00ac64f0e1e1b6c5e493cd1b89004e00080930009002e002864f0e1e0024355852b1d4a111c84f82af030a0342000cd33039600140018013127a2abc5368ab314fa28642cd8001139a2aa4659868716ee1d2c2a087e51432002c29d8c4713fd0006001801314da29f42cd8aaf0fca001400486ab000629b471c800d00162ebc3fc89ff000204440b9813700f20aec733855e8027000c009936126a2459c98c8c2d25d217fc3ef880d09c2284a009c7e1000a002471c80030fda002c0068baf0ff2046c08887df1a3a24dc5338a7724f6166c800805702e604dc03c8fcf0abe13a4247400d90064f34295400b854e0e240148bf517824de43918bcd119e13640d14005801200540068005002e291c00587e10025002e016918301e22bfc0054017800a003400a83190636005c00c81b303d6271200cc08f0fc6272c0f589ac802f00141838015001a002450c803900c2002e57787e1010100160028a47002a00343f1808f1435001e11082390b1500160038015001a002c0028a310fd2004e3e982211a35002e00280071462002400a800d0b6628646298d3f014206f4009800b15521a1422b85930fd208e2005c7c300161dac9144013801200540068003000a001c5188a191a7e06f46298663154229b449e801708fe1ccc6dc800b15521cfc3f482210472093c07f8c39045e197432f801306d608cc056836300fd004e1d1802511420da485d400b88e64162003c0a5000b002400a800d0006005c0428013127a29b455080191552001c0028c2b0d0a06f422b800b13fe007c4e285a900e2322c00e8699178e1e1c3c485e922620fdc0cc401f85561f4c05e822b030d002e2d9803b00fa002c5b483db0d7e00843be8533098100165548aa114da24f4042833d08fe1fb4399873f0e82002c4ff8f991d22)) (q (ReplayFast.packedGroup 2 0xc54b40059ee2000e0008b05000221040018aaf00021f9c5f98a3080070d0c000c00104c6000441980031c72019c0b740038012000400181290212072a001c00102de001c0028597001a0004419800f00061f2c30991871a5209ac47a8e5507d23f9c0a785930c9214fc23c4003800a00040b780030015) (ReplayFast.packedGroup 0 0x28800300020cfc1734003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h52 h58 h59 h60 h61 h64 h81 h110 h122 h125 h188
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3208 u110 110) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,Z4063,Z992,Z992⟩,(R (R Z1610 u64 64) u160 160),Z2401⟩,⟨⟨Z428,Z3413,Z428,Z428⟩,⟨Z1178,Z4133,Z1178,Z1178⟩,Z1800,Z2594⟩,⟨⟨Z587,Z3811,Z587,Z587⟩,(R u60 Z1379 60),(R u7 Z1965 7),Z2776⟩,⟨⟨Z791,Z3994,Z791,Z791⟩,Z1510,Z2200,Z2862⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3255,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1039,Z4080,Z1039,Z1039⟩,Z1636,Z2422⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨Z1214,Z4152,Z1214,Z1214⟩,Z1831,Z2643⟩,⟨⟨(R u6 Z647 6),Z3907,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,Z2005,Z2794⟩,⟨⟨(R Z866 u17 17),Z4012,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1530,Z2232,Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3306,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1091 70),Z4097,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,(R Z2482 u110 110)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3603,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1301,Z1850,(R Z2697 u124 124)⟩,⟨⟨(R u7 Z695 7),Z3943,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u61 Z1443 61),Z2059,Z2813⟩,⟨⟨Z905,Z4028,Z905,Z905⟩,Z1547,(R Z2270 u124 124),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u7 Z1130 7),(R Z4115 u48 48),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z560,Z3663,Z560,Z560⟩,Z1354,(R u6 Z1912 6),(R Z2752 u125 125)⟩,⟨⟨Z739,Z3977,Z739,Z739⟩,Z1483,Z2145,Z2839⟩,⟨⟨Z951,Z4046,Z951,Z951⟩,Z1575,(R (R Z2327 u110 110) u125 125),(R u61 (R u57 Z3117 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 Z3225 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z999,Z4067,Z999,Z999⟩,Z1615,Z2409⟩,⟨⟨Z437,Z3424,Z437,Z437⟩,⟨Z1191,Z4138,Z1191,Z1191⟩,Z1812,(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3820,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1384 60),(R u7 Z1977 7),Z2781⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3998,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1514,Z2214,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3259 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u81 Z1048 81),Z4084,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R u1 Z1644 1),Z2430⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,⟨(R u121 (R u81 Z1251 81) 121),Z4157,(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,Z1836,Z2674⟩,⟨⟨(R u6 Z653 6),Z3915,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1409,(R Z2033 u48 48),Z2801⟩,⟨⟨(R u81 Z873 81),Z4016,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1534,(R u60 Z2239 60),Z2902⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3313 u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1733,Z2486⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,(R Z1317 u122 122),(R Z1874 u5 5),(R u61 Z2702 61)⟩,⟨⟨(R u7 Z706 7),Z3951,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2063,Z2818⟩,⟨⟨(R Z921 u17 17),Z4033,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1561,(R Z2275 u124 124),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,Z2570⟩,⟨⟨Z566,Z3691,Z566,Z566⟩,Z1365,(R u6 Z1923 6),Z2756⟩,⟨⟨Z769,Z3982,Z769,Z769⟩,Z1487,(R (R Z2164 u110 110) u122 122),Z2844⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4050,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1581,Z2336,(R u61 (R u57 Z3124 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z4071,Z1003,Z1003⟩,Z1621,Z2413⟩,⟨⟨Z459,Z3443,Z459,Z459⟩,⟨Z1198,(R Z4142 u48 48),Z1198,Z1198⟩,(R (R Z1823 u52 52) u164 164),Z2626⟩,⟨⟨Z616,Z3865,Z616,Z616⟩,(R u60 Z1388 60),(R u71 Z1993 71),Z2785⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4002,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1519,Z2220,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3292,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1063 6),Z4089,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2467⟩,⟨⟨Z490,Z3517,Z490,Z490⟩,⟨Z1269,Z4163,Z1269,Z1269⟩,Z1840,Z2680⟩,⟨⟨(R u70 Z670 70),(R Z3923 u48 48),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,Z2040,Z2805⟩,⟨⟨(R u81 Z880 81),Z4020,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1538,Z2253,Z2907⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,(R (R Z1743 u66 66) u97 97),(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨(R Z550 u140 140),Z3639,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1321 u122 122),Z1881,Z2732⟩,⟨⟨(R u71 Z721 71),Z3959,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R (R Z2112 u73 73) u97 97),Z2830⟩,⟨⟨Z929,Z4037,Z929,Z929⟩,Z1565,(R (R Z2298 u41 41) u173 173),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4124 u48 48),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,Z2580⟩,⟨⟨Z572,Z3745,Z572,Z572⟩,Z1371,(R u70 Z1935 70),Z2760⟩,⟨⟨Z777,Z3986,Z777,Z777⟩,Z1494,(R (R Z2168 u110 110) u122 122),Z2849⟩,⟨⟨(R (R Z977 u52 52) u148 148),Z4054,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1585,(R Z2351 u48 48),(R u61 Z3167 61)⟩⟩⟩,⟨⟨⟨⟨Z162,Z3245,Z162,Z162⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,Z1628,Z2418⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3470,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1207,Z4147,Z1207,Z1207⟩,Z1827,Z2630⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3872,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u60 Z1393 60),(R u71 Z2000 71),Z2790⟩,⟨⟨Z856,Z4006,Z856,Z856⟩,Z1525,Z2225,Z2891⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3299,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2471⟩,⟨⟨Z506,Z3545,Z506,Z506⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z1846,Z2689⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,(R Z1426 u124 124),Z2048,Z2809⟩,⟨⟨Z889,(R Z4024 u48 48),Z889,Z889⟩,Z1543,Z2260,Z2911⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4111,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,Z2541⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R Z1901 u69 69) u97 97),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3967,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),Z2135,Z2835⟩,⟨⟨(R u81 Z937 81),Z4041,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1570,Z2320,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨Z421,Z3385,Z421,Z421⟩,⟨Z1163,Z4128,Z1163,Z1163⟩,(R (R Z1795 u67 67) u97 97),(R Z2589 u122 122)⟩,⟨⟨Z577,Z3752,Z577,Z577⟩,Z1375,(R u70 Z1947 70),Z2767⟩,⟨⟨Z786,Z3990,Z786,Z786⟩,Z1505,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2855⟩,⟨⟨Z985,Z4058,Z985,Z985⟩,Z1590,Z2393,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z995,Z4064,Z995,Z995⟩,(R (R Z1611 u64 64) u160 160),(R Z2404 u48 48)⟩,⟨⟨Z431,Z3415,Z431,Z431⟩,⟨Z1181,Z4134,Z1181,Z1181⟩,Z1803,Z2613⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,Z1380,(R u7 Z1967 7),Z2777⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3995,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1511,Z2202,Z2863⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3256,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u81 Z1041 81),Z4081,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1637,Z2424⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,⟨Z1215,Z4153,Z1215,Z1215⟩,Z1833,Z2644⟩,⟨⟨(R u6 Z648 6),Z3909,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2011,Z2796⟩,⟨⟨(R Z868 u17 17),Z4013,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1531,(R u60 Z2233 60),Z2898⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3310,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1093 70),Z4098,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,(R Z2483 u110 110)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3606,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1306,Z1851,(R Z2698 u124 124)⟩,⟨⟨(R u7 Z701 7),Z3945,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u61 Z1444 61),Z2060,Z2814⟩,⟨⟨Z907,Z4030,Z907,Z907⟩,Z1552,(R Z2272 u124 124),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4116,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1757,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z563,Z3665,Z563,Z563⟩,Z1355,(R u6 Z1918 6),Z2753⟩,⟨⟨Z745,Z3979,Z745,Z745⟩,Z1484,Z2147,Z2840⟩,⟨⟨Z952,Z4047,Z952,Z952⟩,Z1576,(R Z2328 u125 125),(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 Z3226 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1000,Z4068,Z1000,Z1000⟩,Z1616,Z2410⟩,⟨⟨Z440,Z3425,Z440,Z440⟩,⟨Z1193,Z4139,Z1193,Z1193⟩,(R (R Z1820 u52 52) u164 164),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z604 u5 5),Z3823,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u60 Z1385 60),(R u7 Z1978 7),Z2782⟩,⟨⟨(R u81 (R u65 Z830 65) 81),(R Z3999 u48 48),(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1516,Z2217,(R (R Z2882 u52 52) u184 184)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3260 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1054 u69 69),Z4085,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2432⟩,⟨⟨Z484,Z3501,Z484,Z484⟩,⟨(R u121 Z1255 121),Z4158,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1837,Z2676⟩,⟨⟨(R u70 Z661 70),Z3917,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R Z2035 u48 48),Z2802⟩,⟨⟨(R u81 Z875 81),Z4017,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1535,(R u60 Z2243 60),Z2903⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3315 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,(R Z2487 u110 110)⟩,⟨⟨Z529,Z3632,Z529,Z529⟩,(R Z1318 u122 122),(R Z1876 u5 5),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,(R u121 Z2093 121),Z2819⟩,⟨⟨(R u81 Z925 81),Z4034,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1562,Z2276,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z4121,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,Z2573⟩,⟨⟨Z567,Z3692,Z567,Z567⟩,Z1366,(R u6 Z1924 6),Z2757⟩,⟨⟨Z771,Z3983,Z771,Z771⟩,Z1488,(R Z2165 u110 110),Z2845⟩,⟨⟨(R (R Z974 u52 52) u148 148),Z4051,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1582,Z2337,(R u61 Z3129 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3242,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z4072,Z1004,Z1004⟩,Z1622,Z2414⟩,⟨⟨Z460,Z3445,Z460,Z460⟩,⟨Z1200,(R Z4143 u48 48),Z1200,Z1200⟩,(R (R Z1824 u52 52) u164 164),Z2627⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,(R u60 Z1390 60),(R u71 Z1994 71),Z2786⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4003,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1520,Z2221,Z2886⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3293,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z4090,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,Z2468⟩,⟨⟨Z493,Z3521,Z493,Z493⟩,⟨Z1283,Z4164,Z1283,Z1283⟩,Z1841,Z2683⟩,⟨⟨(R u70 Z673 70),Z3925,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1423 u124 124),Z2042,Z2806⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,Z1539,Z2254,Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z4107,Z1110,Z1110⟩,(R (R Z1744 u66 66) u97 97),(R u121 Z2525 121)⟩,⟨⟨(R Z551 u140 140),Z3641,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1322,Z1886,Z2736⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),Z2117,Z2832⟩,⟨⟨Z931,Z4038,Z931,Z931⟩,Z1566,Z2313,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,Z2583⟩,⟨⟨Z574,Z3746,Z574,Z574⟩,Z1372,(R u70 Z1938 70),Z2764⟩,⟨⟨Z778,Z3987,Z778,Z778⟩,Z1496,(R (R Z2169 u110 110) u122 122),Z2850⟩,⟨⟨Z981,(R Z4055 u48 48),Z981,Z981⟩,Z1586,(R Z2352 u48 48),(R u61 Z3168 61)⟩⟩⟩,⟨⟨⟨⟨Z163,Z3246,Z163,Z163⟩,⟨Z1034,Z4077,Z1034,Z1034⟩,Z1629,Z2419⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3472,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1210,Z4148,Z1210,Z1210⟩,Z1828,Z2637⟩,⟨⟨Z633,Z3900,Z633,Z633⟩,(R u60 Z1394 60),(R u71 Z2002 71),Z2791⟩,⟨⟨Z858,Z4007,Z858,Z858⟩,Z1526,(R u60 Z2226 60),Z2892⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3300,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1076 6),(R Z4094 u48 48),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2478⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z1847,Z2692⟩,⟨⟨(R u7 Z688 7),Z3935,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1427 u124 124),Z2049,Z2810⟩,⟨⟨(R Z897 u66 66),Z4025,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1544,Z2262,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3326,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,Z2560⟩,⟨⟨Z556,Z3649,Z556,Z556⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R Z1904 u69 69) u97 97),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3969,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2836⟩,⟨⟨(R u81 Z939 81),Z4042,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1571,(R (R Z2323 u110 110) u125 125),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨Z424,Z3386,Z424,Z424⟩,⟨Z1170,Z4130,Z1170,Z1170⟩,(R (R Z1796 u67 67) u97 97),(R Z2591 u122 122)⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,Z1376,(R u70 Z1950 70),Z2768⟩,⟨⟨Z787,Z3991,Z787,Z787⟩,Z1506,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2856⟩,⟨⟨Z986,Z4059,Z986,Z986⟩,Z1595,Z2394,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3210 u110 110) u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z997,Z4065,Z997,Z997⟩,(R (R Z1612 u64 64) u160 160),(R Z2406 u48 48)⟩,⟨⟨Z433,Z3417,Z433,Z433⟩,⟨Z1184,Z4135,Z1184,Z1184⟩,Z1804,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z599,Z3817,Z599,Z599⟩,Z1381,(R u7 Z1968 7),Z2778⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3996,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1512,Z2203,Z2869⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3257,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u81 Z1043 81),(R Z4082 u48 48),(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1638,Z2425⟩,⟨⟨Z478,Z3495,Z478,Z478⟩,⟨(R u121 Z1246 121),Z4154,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1834,Z2645⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1406,Z2017,Z2797⟩,⟨⟨(R Z870 u17 17),Z4014,(R Z870 u17 17),(R Z870 u17 17)⟩,Z1532,(R u60 Z2237 60),Z2899⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R Z3311 u124 124),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,(R Z2484 u110 110)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3610,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1307,Z1852,(R Z2699 u124 124)⟩,⟨⟨(R u7 Z703 7),Z3947,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1449 u25 25) u157 157),Z2061,Z2815⟩,⟨⟨Z916,Z4031,Z916,Z916⟩,Z1558,(R Z2273 u124 124),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4117,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1758,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,Z1356,(R u6 Z1920 6),Z2754⟩,⟨⟨Z751,Z3980,Z751,Z751⟩,Z1485,Z2152,Z2841⟩,⟨⟨Z954,Z4048,Z954,Z954⟩,Z1578,Z2334,(R u61 (R u57 Z3122 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 Z3227 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1001,(R Z4069 u48 48),Z1001,Z1001⟩,Z1617,Z2411⟩,⟨⟨Z442,Z3427,Z442,Z442⟩,⟨Z1194,(R Z4140 u48 48),Z1194,Z1194⟩,(R Z1821 u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z609,Z3825,Z609,Z609⟩,Z1386,(R u71 Z1988 71),Z2783⟩,⟨⟨(R u81 (R u65 Z832 65) 81),(R Z4000 u48 48),(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1517,Z2218,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3261 u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,Z1693,Z2433⟩,⟨⟨Z486,Z3505,Z486,Z486⟩,⟨(R u121 (R u81 Z1257 81) 121),Z4160,(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,Z1838,Z2677⟩,⟨⟨(R u70 Z664 70),Z3919,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,Z2038,Z2803⟩,⟨⟨(R u81 Z876 81),Z4018,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1536,Z2250,Z2904⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3316 u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1741 u66 66) u97 97),(R u121 Z2516 121)⟩,⟨⟨Z532,Z3633,Z532,Z532⟩,(R Z1319 u122 122),(R Z1878 u5 5),Z2729⟩,⟨⟨(R u71 Z717 71),Z3955,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R u121 Z2096 121),Z2823⟩,⟨⟨(R u81 Z926 81),Z4035,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1563,(R u61 Z2279 61),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4122,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2577⟩,⟨⟨Z568,Z3696,Z568,Z568⟩,Z1369,(R u6 Z1925 6),Z2758⟩,⟨⟨Z772,Z3984,Z772,Z772⟩,Z1492,(R (R Z2166 u110 110) u122 122),Z2846⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4052,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1583,Z2346,Z3158⟩⟩⟩,⟨⟨⟨⟨Z141,Z3243,Z141,Z141⟩,⟨(R (R Z1025 u5 5) u17 17),Z4073,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1623,Z2415⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,⟨Z1202,(R Z4145 u48 48),Z1202,Z1202⟩,(R (R Z1825 u52 52) u164 164),Z2628⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3867,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u60 Z1391 60),(R u71 Z1997 71),Z2787⟩,⟨⟨(R u81 Z840 81),Z4004,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1522,Z2222,Z2888⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3294,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1071 6),Z4091,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,Z2469⟩,⟨⟨Z495,Z3524,Z495,Z495⟩,⟨Z1286,Z4167,Z1286,Z1286⟩,Z1842,Z2685⟩,⟨⟨(R u70 Z676 70),Z3927,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1424 u124 124),Z2043,Z2807⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,Z1540,Z2256,Z2909⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3320,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1745 u66 66),(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨(R Z552 u140 140),Z3642,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1339,Z1892,Z2738⟩,⟨⟨(R u71 Z726 71),(R Z3963 u48 48),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),Z2128,Z2833⟩,⟨⟨Z933,Z4039,Z933,Z933⟩,Z1567,Z2315,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2586⟩,⟨⟨Z575,Z3749,Z575,Z575⟩,Z1373,(R u70 Z1941 70),Z2765⟩,⟨⟨Z781,Z3988,Z781,Z781⟩,Z1497,Z2170,Z2853⟩,⟨⟨Z982,Z4056,Z982,Z982⟩,Z1587,(R Z2353 u48 48),Z3178⟩⟩⟩,⟨⟨⟨⟨Z164,Z3247,Z164,Z164⟩,⟨(R u81 Z1035 81),Z4078,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1634,Z2420⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3473,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨Z1212,Z4149,Z1212,Z1212⟩,Z1829,Z2641⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u60 Z1395 60),(R u71 Z2003 71),Z2792⟩,⟨⟨Z860,Z4008,Z860,Z860⟩,Z1528,Z2227,Z2895⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3304,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2480⟩,⟨⟨Z510,Z3551,Z510,Z510⟩,(R (R Z1295 u58 58) u154 154),Z1848,(R Z2694 u124 124)⟩,⟨⟨(R u7 Z691 7),Z3937,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2051,Z2811⟩,⟨⟨Z898,Z4026,Z898,Z898⟩,Z1545,Z2264,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4113,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z557,Z3651,Z557,Z557⟩,(R (R Z1347 u59 59) u155 155),Z1905,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2837⟩,⟨⟨Z942,Z4043,Z942,Z942⟩,Z1572,(R (R Z2325 u110 110) u125 125),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨Z425,Z3388,Z425,Z425⟩,⟨Z1172,Z4131,Z1172,Z1172⟩,(R (R Z1798 u67 67) u97 97),(R Z2592 u122 122)⟩,⟨⟨Z579,Z3757,Z579,Z579⟩,Z1377,(R Z1952 u110 110),Z2770⟩,⟨⟨Z789,Z3992,Z789,Z789⟩,Z1508,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2857⟩,⟨⟨Z987,Z4061,Z987,Z987⟩,Z1601,Z2395,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z998,Z4066,Z998,Z998⟩,(R (R Z1613 u64 64) u160 160),(R Z2407 u48 48)⟩,⟨⟨Z434,Z3422,Z434,Z434⟩,⟨Z1186,Z4136,Z1186,Z1186⟩,Z1806,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3818,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1382 60),(R u7 Z1976 7),Z2780⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3997,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1513,Z2209,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3258 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,Z1639,Z2427⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,⟨(R u121 Z1249 121),Z4156,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1835,Z2646⟩,⟨⟨(R u6 Z651 6),Z3913,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1407,Z2023,Z2800⟩,⟨⟨(R u81 Z872 81),Z4015,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1533,Z2238,Z2900⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3312 u124 124),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1097 70),Z4101,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,(R Z2485 u110 110)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,Z1312,Z1860,Z2700⟩,⟨⟨(R u7 Z704 7),Z3949,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,Z2062,Z2817⟩,⟨⟨(R Z919 u17 17),Z4032,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1560,(R Z2274 u124 124),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3357,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z4118,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2568⟩,⟨⟨Z565,Z3690,Z565,Z565⟩,Z1359,(R u6 Z1921 6),Z2755⟩,⟨⟨(R Z761 u48 48),Z3981,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1486,Z2158,Z2843⟩,⟨⟨Z963,Z4049,Z963,Z963⟩,Z1579,Z2335,(R u61 (R u57 Z3123 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,Z4070,Z1002,Z1002⟩,Z1620,Z2412⟩,⟨⟨Z443,Z3441,Z443,Z443⟩,⟨Z1196,(R Z4141 u48 48),Z1196,Z1196⟩,(R (R Z1822 u52 52) u164 164),Z2625⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,Z1387,(R u71 Z1991 71),Z2784⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4001,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1518,Z2219,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3263 u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1060 6),Z4088,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1695,Z2434⟩,⟨⟨Z487,Z3506,Z487,Z487⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4161,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,Z1839,Z2679⟩,⟨⟨(R u70 Z667 70),Z3921,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2039,Z2804⟩,⟨⟨(R u81 Z878 81),Z4019,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1537,Z2251,Z2906⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3317,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),(R Z4105 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1742 u66 66) u97 97),(R u121 Z2519 121)⟩,⟨⟨Z538,Z3635,Z538,Z538⟩,(R Z1320 u122 122),Z1880,Z2730⟩,⟨⟨(R u71 Z720 71),Z3957,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,(R u121 Z2102 121),Z2824⟩,⟨⟨(R u81 Z928 81),Z4036,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1564,(R u61 Z2286 61),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2579⟩,⟨⟨Z569,Z3743,Z569,Z569⟩,Z1370,(R Z1926 u166 166),Z2759⟩,⟨⟨Z775,Z3985,Z775,Z775⟩,Z1493,(R Z2167 u122 122),Z2847⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z4053,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1584,Z2348,(R u61 Z3166 61)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3244,Z161,Z161⟩,⟨(R (R Z1027 u5 5) u17 17),Z4075,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1626,Z2416⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,⟨Z1204,(R Z4146 u48 48),Z1204,Z1204⟩,Z1826,Z2629⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3868,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1392,(R u71 Z1999 71),Z2788⟩,⟨⟨Z845,Z4005,Z845,Z845⟩,Z1523,Z2223,Z2890⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3298,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1073 6),Z4092,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2470⟩,⟨⟨Z496,Z3525,Z496,Z496⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z1845,Z2686⟩,⟨⟨(R Z682 u110 110),Z3929,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1425 u124 124),Z2045,Z2808⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,Z1541,Z2258,Z2910⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3321,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨(R Z553 u140 140),Z3644,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R Z1900 u69 69) u97 97),Z2742⟩,⟨⟨(R u71 Z727 71),Z3965,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2130,Z2834⟩,⟨⟨(R u81 Z935 81),(R Z4040 u48 48),(R u81 Z935 81),(R u81 Z935 81)⟩,Z1569,Z2317,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3384,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,(R (R Z1794 u67 67) u97 97),(R Z2588 u122 122)⟩,⟨⟨Z576,Z3750,Z576,Z576⟩,Z1374,(R u70 Z1944 70),Z2766⟩,⟨⟨Z784,Z3989,Z784,Z784⟩,Z1500,Z2188,Z2854⟩,⟨⟨Z984,Z4057,Z984,Z984⟩,Z1589,Z2382,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3254,Z187,Z187⟩,⟨(R u81 Z1037 81),Z4079,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1635,Z2421⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3488,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1213,Z4151,Z1213,Z1213⟩,Z1830,Z2642⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,(R u71 Z2004 71),Z2793⟩,⟨⟨Z863,Z4011,Z863,Z863⟩,Z1529,(R u60 Z2231 60),Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3305,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,Z2481⟩,⟨⟨Z519,Z3602,Z519,Z519⟩,Z1296,Z1849,(R Z2695 u124 124)⟩,⟨⟨(R u7 Z694 7),Z3940,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u61 Z1432 61),Z2054,Z2812⟩,⟨⟨Z903,Z4027,Z903,Z903⟩,Z1546,Z2267,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3328,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4114,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z559,Z3661,Z559,Z559⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u6 Z1909 6),(R Z2751 u125 125)⟩,⟨⟨Z735,Z3975,Z735,Z735⟩,Z1482,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2838⟩,⟨⟨(R Z949 u67 67),Z4044,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1573,(R (R Z2326 u110 110) u125 125),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z427,Z3390,Z427,Z427⟩,⟨Z1174,(R Z4132 u48 48),Z1174,Z1174⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z580,Z3810,Z580,Z580⟩,Z1378,Z1958,Z2771⟩,⟨⟨Z790,Z3993,Z790,Z790⟩,Z1509,(R (R Z2195 u59 59) u171 171),Z2859⟩,⟨⟨Z990,Z4062,Z990,Z990⟩,(R (R Z1609 u64 64) u160 160),Z2399,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
