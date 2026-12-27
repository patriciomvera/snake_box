import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142137864) (lf 1612349146651181094)) (node (node (lf 981871590655615122) (lf 3342663) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 6375989323) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 3375473) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 119311307415701) (lf 132507192058031)) (node (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 5570601027) (lf 8523604059) (lf 136905708208312))) (node (node (node (lf 1679533) (lf 3424553) (lf 1679533) (lf 1679533)) (node (lf 132503030833321) (lf 138553901154406) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 1319069) (lf 3375445) (lf 1319069) (lf 1319069)) (lf 33539064487979) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 1026915284316102818) (lf 3449251) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1564735) (lf 1794139) (lf 1974385)) (node (node (lf 1053944579064430763) (lf 116560715481146) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 1843297) (lf 1720444884026638398))) (node (node (node (lf 5704491029) (lf 3375413) (lf 5704491029) (lf 5704491029)) (lf 12550824083) (lf 129206375243971) (lf 136905372803273)) (node (node (lf 1297089473536073756) (lf 3318163) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 102816351084699) (lf 123709085556937) (lf 139104127590573)) (node (node (lf 126455112851618) (lf 3441023) (lf 126455112851618) (lf 126455112851618)) (lf 1144019871287689374) (lf 120410684874907) (lf 132506789224625)) (node (node (lf 15906218155) (lf 128655746220096) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 123709622460577) (lf 3227907))) (node (node (node (lf 1261038684136964104) (lf 3375425) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 103916265447573) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 6644129827) (lf 3359079) (lf 6644129827) (lf 6644129827)) (lf 35738221977645) (lf 14295916739) (lf 69826572574767)) (node (node (lf 97318121824393) (lf 136350717116456) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421873) (lf 16980287693) (lf 16712130791)) (node (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (lf 6912794691) (lf 1603340847750594596) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3457315) (lf 1597603) (lf 1597603)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 119311039013063) (lf 135805726957799)) (node (node (lf 2214830107) (lf 3457353) (lf 2214830107) (lf 2214830107)) (lf 136902151184565) (lf 7449862223) (lf 59930565189709)) (node (node (lf 10773348927599370608674) (lf 3482023) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115557138589) (lf 778323) (lf 131407411994831)) (node (node (lf 96218878664867) (lf 1736788) (lf 96218878664867) (lf 96218878664867)) (lf 6644392003) (lf 123710025195727) (lf 25502392428))) (node (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328744) (lf 138554169589866) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1663051) (lf 136905372803303)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 1558297154224275482) (lf 13577312605488510795824)) (node (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 1585320401457250336) (lf 140204310388927))) (node (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 129207314800843) (lf 9150666052579048063176)) (node (node (lf 123708011454621) (lf 3440993) (lf 123708011454621) (lf 123708011454621)) (lf 846779546229620890) (lf 1008921229322191048) (lf 9298240007368015970476)) (node (node (lf 26940786663461) (lf 98967321215016) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 16980386011) (lf 1085498367919390896)) (node (node (lf 12684992677) (lf 139650862661696) (lf 12684992677) (lf 12684992677)) (lf 954875284611965122) (lf 6778806339) (lf 3350935))) (node (node (node (lf 155037179543579) (lf 3506497) (lf 155037179543579) (lf 155037179543579)) (lf 846777897163571348) (lf 14027432133) (lf 13355938164155175485482)) (node (node (lf 12013838499) (lf 3506535) (lf 12013838499) (lf 12013838499)) (lf 68723839311901) (lf 981901281160872082) (lf 69826438324303)) (node (node (lf 101716168319113) (lf 102266661453876) (lf 101716168319113) (lf 101716168319113)) (lf 106115691323553) (lf 1135030266031145116) (lf 3080313)) (node (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 130307766132901) (lf 3211535)))) (node (node (node (node (lf 145140367032329) (lf 3309861) (lf 145140367032329) (lf 145140367032329)) (node (lf 11216124835161333678124) (lf 128658162139236) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (lf 1116998273120764072) (lf 16040730831) (lf 68727060930661)) (node (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 123709622493385) (lf 140203773452495)) (node (node (lf 129204227498147) (lf 1884262) (lf 129204227498147) (lf 129204227498147)) (lf 14161584323) (lf 140202833862815) (lf 208915598770236))) (node (node (node (lf 10403094675) (lf 3457325) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 139654083887216) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 56628003266595) (lf 3416479) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 14967070923) (lf 132507192107241)) (node (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 11953940561512800755778) (lf 15101321425) (lf 140204243271870))) (node (node (node (lf 98966516703378) (lf 3440955) (lf 98966516703378) (lf 98966516703378)) (lf 11363464596172608782356) (lf 1053962173398221003) (lf 9150666052579047833768)) (node (node (lf 1335331) (lf 3539297) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 1728595) (lf 62129856929895)) (node (node (lf 10920724719606218145828) (lf 109962437656616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356162593) (lf 14698586269) (lf 811059)) (node (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 1026937276964864197) (lf 6913024035) (lf 3514795))) (node (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 15906480325) (lf 131407411765419)) (node (node (lf 801734203301724323) (lf 3441003) (lf 801734203301724323) (lf 801734203301724323)) (lf 95509714830349899919622172) (lf 186922681647124) (lf 110620845065368920025317422)) (node (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305118384) (lf 1826911) (lf 25233924152)) (node (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (lf 126457260597442) (lf 129757943210148) (lf 3326223)))) (node (node (node (node (lf 630829) (lf 3227943) (lf 630829) (lf 630829)) (node (lf 106114751783081) (lf 139653278580836) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 1108016365787996326)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 14966972615) (lf 68727060930605)) (node (node (lf 125905692598437) (lf 3252619) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 123159866671304) (lf 8855513644349823500462)) (node (node (lf 129205167055019) (lf 2064508) (lf 129205167055019) (lf 129205167055019)) (lf 945866985711370435) (lf 1008928926708908190) (lf 69826438225983))) (node (node (node (lf 14161240211) (lf 3309873) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 12175328519692063703115) (lf 132506789388457)) (node (node (lf 4362346525) (lf 3391835) (lf 4362346525) (lf 4362346525)) (lf 103916399648923) (lf 132505178595533) (lf 132507057823917)) (node (node (lf 127004935774371) (lf 3539325) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 14698504347) (lf 132507192074417)) (node (node (lf 90673421238059478307651620) (lf 119859653066816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907571876035) (lf 123710025113761) (lf 3162371))) (node (node (node (lf 172041) (lf 3211583) (lf 172041) (lf 172041)) (lf 101716973740197) (lf 7315497035) (lf 61030211084363)) (node (node (lf 2886000675) (lf 3424613) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 745555) (lf 69826572574823)) (node (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 16980386005) (lf 2023603)) (node (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (lf 5302198343) (lf 1876069) (lf 3211529))) (node (node (node (lf 120407194820755) (lf 3342661) (lf 120407194820755) (lf 120407194820755)) (lf 3825639465) (lf 5436465223) (lf 129758144315562)) (node (node (lf 29140078338083) (lf 3342701) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187741) (lf 14295916693) (lf 132507192090831)) (node (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869298094524989600) (lf 6510338127) (lf 136905775325369)) (node (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 1892455) (lf 3424537))))) (node (node (node (node (node (lf 17314627618) (lf 3244315) (lf 17314627618) (lf 17314627618)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614661) (lf 1612345298024710182)) (node (node (lf 981886983952629915) (lf 3375433) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120705081) (lf 7449731147) (lf 62129722712141)) (node (node (lf 55528894341157) (lf 3408241) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 14295802005) (lf 140203907735759)) (node (node (lf 58827831861283) (lf 1523770) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 69825364451407) (lf 1121531562716496056))) (node (node (node (lf 13691617436) (lf 3457321) (lf 13691617436) (lf 13691617436)) (node (lf 132504104607917) (lf 139653412798566) (lf 132504104607917) (lf 132504104607917)) (lf 8560262138234951729288) (lf 136904835916005)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 53331750412365) (lf 132507057873125)) (node (node (lf 1026919682362613922) (lf 3473785) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244527) (lf 52232909905995) (lf 62129856946257)) (node (node (lf 1053944578930204834) (lf 119859250413626) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 53332689952801) (lf 1720444884026638398))) (node (node (node (lf 5704687637) (lf 3391797) (lf 5704687637) (lf 5704687637)) (lf 837768498751226002) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 106113677910173) (lf 3342687) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844221098) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 126455515512999) (lf 3473791) (lf 126455515512999) (lf 126455515512999)) (lf 9371810785588751483038) (lf 999919527894007962) (lf 1085498367919587536)) (node (node (lf 11879686309) (lf 131954281152576) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 1013431976446263456) (lf 3260675))) (node (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 13758980293) (lf 109411845445267746617638954)) (node (node (lf 87650737709102135901454371) (lf 3408231) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738221977629) (lf 14295916691) (lf 69826438324327)) (node (node (lf 101716168335497) (lf 138549740404776) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421857) (lf 16980287645) (lf 17114783975)) (node (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 6912860231) (lf 1603336999258325028) (lf 3293453)))) (node (node (node (node (lf 13020446866) (lf 3178789) (lf 13020446866) (lf 13020446866)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 1946378261) (lf 3490121) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 14027448523) (lf 59930565189677)) (node (node (lf 95119098552483) (lf 3506545) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472885) (lf 680007) (lf 131407411994799)) (node (node (lf 102816082665643) (lf 1785946) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 140202833862875) (lf 208915598770236))) (node (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880044) (lf 139653681234026) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 50032947060803) (lf 132506789404873)) (node (node (lf 12819112095) (lf 3539285) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 25841275035683) (lf 3219847) (lf 25841275035683) (lf 25841275035683)) (lf 1432179870104240174) (lf 1558295504352788506) (lf 13577312605488510795824)) (node (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 1585320401457250336) (lf 140204310257855))) (node (node (node (lf 117108525670547) (lf 3522869) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 129207314768067) (lf 9150666052579048063144)) (node (node (lf 105563922088092) (lf 3473761) (lf 105563922088092) (lf 105563922088092)) (lf 855786745484361882) (lf 1080978823360118984) (lf 9298226494919463764140)) (node (node (lf 31338833174565) (lf 1376296) (lf 31338833174565) (lf 31338833174565)) (lf 35738356260921) (lf 15101288605) (lf 1085498367650955440)) (node (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 1026932878649893058) (lf 6778806307) (lf 3416479))) (node (node (node (lf 87421711769747) (lf 3522881) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 1712333) (lf 131407546245323)) (node (node (lf 11476983971) (lf 3539303) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 1744981) (lf 69826438324271)) (node (node (lf 128105521160357) (lf 105565196386356) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171377) (lf 1135030266031079580) (lf 25233924152)) (node (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 128108474179749) (lf 3244303)))) (node (node (node (node (lf 1376393) (lf 3326245) (lf 1376393) (lf 1376393)) (node (lf 97318524526761) (lf 131956697071716) (lf 97318524526761) (lf 97318524526761)) (lf 114912455598217) (lf 135805726941383)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (lf 136352328261812) (lf 13893198023) (lf 62129722662989)) (node (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 136904298930389) (lf 140203773452463)) (node (node (lf 129205167038635) (lf 1917034) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 140202699612367) (lf 16980484285))) (node (node (node (lf 12013707411) (lf 3178801) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 138555109113976) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 128108608430249)) (node (node (lf 14966841503) (lf 3473751) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 12396644407632502292552) (lf 139104127639725)) (node (node (lf 1324083581899038754) (lf 3441021) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200686117051) (lf 14967070875) (lf 132507192107217)) (node (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 11953940565911115702338) (lf 15101321377) (lf 140204243140798))) (node (node (node (lf 116558702747794) (lf 3522875) (lf 116558702747794) (lf 116558702747794)) (lf 11363446580124630417428) (lf 1679437) (lf 9150666052578913616040)) (node (node (lf 2617548835) (lf 3342691) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 696403) (lf 69826572574827)) (node (node (lf 10920724715757726105608) (lf 116559507521576) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738222010401) (lf 16980336845) (lf 679987)) (node (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 7181459523) (lf 3547567))) (node (node (node (lf 120407060603027) (lf 3195205) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542185) (lf 1941709) (lf 130857723322570)) (node (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 1531270608053633044) (lf 110621361578709332567638062)) (node (node (lf 8560118009301034123428) (lf 123157382692916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194305118368) (lf 6510338139) (lf 25233924152)) (node (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 126457663258823) (lf 127558718357668) (lf 3227925)))) (node (node (node (node (lf 147339658756124) (lf 3309863) (lf 147339658756124) (lf 147339658756124)) (node (lf 132503030849705) (lf 128658296356966) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013001) (lf 1071984270166769830)) (node (node (lf 1286299) (lf 3178833) (lf 1286299) (lf 1286299)) (lf 34638710399027) (lf 16040714439) (lf 68726792429645)) (node (node (lf 125906229469349) (lf 3375481) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 136354476007636) (lf 9372026984762365821102)) (node (node (lf 129205167022243) (lf 2080894) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 1144037465621479582) (lf 210015244632158))) (node (node (node (lf 945853788618653843) (lf 3195187) (lf 945853788618653843) (lf 945853788618653843)) (lf 12148170915) (lf 113813212455107) (lf 136904835899593)) (node (node (lf 6509830173) (lf 3440987) (lf 6509830173) (lf 6509830173)) (lf 105015911276715) (lf 123709085573321) (lf 139104396091597)) (node (node (lf 127005338443943) (lf 3359103) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 122610245066955) (lf 132507057856721)) (node (node (lf 11879686315) (lf 123158187999296) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 15101272273) (lf 3187075))) (node (node (node (lf 270345) (lf 3277119) (lf 270345) (lf 270345)) (lf 101716973740181) (lf 5436448837) (lf 61030211084331)) (node (node (lf 3422871587) (lf 3457381) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 680003) (lf 62129856897103)) (node (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238511067168) (lf 15101239453) (lf 1728691)) (node (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 59930162520133) (lf 3178765))) (node (node (node (lf 120409073901723) (lf 3162439) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 6376005711) (lf 130857655943338)) (node (node (lf 55528894275619) (lf 3162479) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 117112149942421) (lf 132507192090799)) (node (node (lf 8560118009301034107016) (lf 131953475846196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 8523620447) (lf 136904835801273)) (node (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477224663142154308) (lf 61029808365639) (lf 3490073))))) (node (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125765) (lf 1612349146650951718)) (node (node (lf 981886983818403986) (lf 3408201) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639529) (lf 6375989319) (lf 62129722712109)) (node (node (lf 10773132750418941878306) (lf 3441009) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021021) (lf 972894631594852500) (lf 140203907735727)) (node (node (lf 10994520702001000833058) (lf 1572928) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 8523604047) (lf 136904768684216))) (node (node (node (lf 647215) (lf 3522857) (lf 647215) (lf 647215)) (node (lf 132504104607913) (lf 131957099724906) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 1286293) (lf 3424597) (lf 1286293) (lf 1286293)) (lf 34638576115755) (lf 53331750412361) (lf 139104396091627)) (node (node (lf 1026919682631049378) (lf 3506553) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956091) (lf 52232909905947) (lf 1657386792662171728)) (node (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042021443) (lf 193520556818512) (lf 1720444884026638398))) (node (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 123705863954589) (lf 3375457) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221082) (lf 132506252353741) (lf 9298240007368016167084)) (node (node (lf 126455515504802) (lf 3506559) (lf 126455515504802) (lf 126455515504802)) (lf 1144019871287591070) (lf 15101288661) (lf 1085498367919587504)) (node (node (lf 12685025453) (lf 136352327729216) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 6913040483) (lf 3293443))) (node (node (node (lf 50031738724379) (lf 3440961) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 1679563) (lf 13355938164705535279146)) (node (node (lf 11208532131) (lf 3424615) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 14698569923) (lf 61030076833871)) (node (node (lf 101716705222821) (lf 139649252048936) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 1135030266031145164) (lf 139654621749478)) (node (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 12027736546106405347394) (lf 1603340847750348836) (lf 3326221)))) (node (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681343016) (lf 139653010145376) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 119310502125705) (lf 131407277777063)) (node (node (lf 4093878299) (lf 3539273) (lf 4093878299) (lf 4093878299)) (lf 136902151184553) (lf 14027448519) (lf 68726792478797)) (node (node (lf 99517145063587) (lf 3359091) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472877) (lf 778311) (lf 140203773485263)) (node (node (lf 129204361732267) (lf 1835104) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 123710025195679) (lf 25502392380))) (node (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880040) (lf 136355548954736) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 58829040083011) (lf 132506789404841)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 56627600613411) (lf 3375485) (lf 56627600613411) (lf 56627600613411)) (lf 1432213954964701230) (lf 12765570287405265141786) (lf 1657386792661942320)) (node (node (lf 3288703013) (lf 131953878499386) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 193520556703776) (lf 140203773386943))) (node (node (node (lf 117110136283283) (lf 3359035) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 981897982156300482) (lf 8855486620552901755048)) (node (node (lf 123156108132508) (lf 3490145) (lf 123156108132508) (lf 123156108132508)) (lf 1548349) (lf 1080987069898670284) (lf 9298240007367613317292)) (node (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260897) (lf 14698586317) (lf 1085497268139327664)) (node (node (lf 15906349229) (lf 119860189937736) (lf 15906349229) (lf 15906349229)) (lf 1026937276696404162) (lf 7181492323) (lf 3449251))) (node (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 15906513101) (lf 131407546245291)) (node (node (lf 12013854883) (lf 3359083) (lf 12013854883) (lf 12013854883)) (lf 68723570810909) (lf 46734814781461) (lf 69826438291535)) (node (node (lf 101716705222793) (lf 109963242962996) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171361) (lf 1135026967093543068) (lf 25233924152)) (node (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 130307497435301) (lf 3260687)))) (node (node (node (node (lf 1638537) (lf 3162407) (lf 1638537) (lf 1638537)) (node (lf 106114751783085) (lf 136354743648356) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (lf 136351858458792) (lf 14966972619) (lf 62129722662957)) (node (node (lf 125906229436579) (lf 3506547) (lf 125906229436579) (lf 125906229436579)) (lf 7084401006900703232156) (lf 136903762026697) (lf 9372026984762366017742)) (node (node (lf 102816082649251) (lf 1966192) (lf 102816082649251) (lf 102816082649251)) (lf 14161600707) (lf 140202699612319) (lf 16980476092))) (node (node (node (lf 14161191059) (lf 3211569) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 999903581619609754) (lf 3490135) (lf 999903581619609754) (lf 999903581619609754)) (lf 105016045559979) (lf 12396716465226540220488) (lf 139104396091621)) (node (node (lf 1324114368627269666) (lf 3473789) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200686117039) (lf 14698569931) (lf 132507192107185)) (node (node (lf 7315234853) (lf 109964048269376) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 123710025179345) (lf 140203706269886))) (node (node (node (lf 116560313417877) (lf 3277117) (lf 116560313417877) (lf 116560313417877)) (lf 11363464594523139899412) (lf 5436448843) (lf 1925227)) (node (node (lf 2885984291) (lf 3375461) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 6107603027) (lf 62129856929871)) (node (node (lf 10920724719606218145800) (lf 119858042454056) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738221944865) (lf 16980336797) (lf 203416228479026)) (node (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 4899528771) (lf 7181459491) (lf 3383707))) (node (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 1695823) (lf 130857723322538)) (node (node (lf 29139809902627) (lf 3178861) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 186922681532436) (lf 132507192090855)) (node (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869299194305052832) (lf 53332690034767) (lf 136905775456473)) (node (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 126457663250626) (lf 129757741613220) (lf 3277077)))) (node (node (node (node (lf 1417373) (lf 3375401) (lf 1417373) (lf 1417373)) (node (lf 132504104607919) (lf 131956831289446) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769540) (lf 1108013067185733798)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 16040845519) (lf 68726792429613)) (node (node (lf 125906229502117) (lf 3408249) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 136354006204616) (lf 9372026984762097385646)) (node (node (lf 837765199746654370) (lf 105565599039546) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 1144037465621381278) (lf 210015244632126))) (node (node (node (lf 1220629) (lf 3227955) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 53330676293661) (lf 3490139) (lf 53330676293661) (lf 53330676293661)) (lf 105015911276699) (lf 132505178595529) (lf 139104396091565)) (node (node (lf 127005338427555) (lf 3383707) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 122610245066907) (lf 132507057856689)) (node (node (lf 11611234469) (lf 125357211287616) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 15101272225) (lf 3195139))) (node (node (node (lf 466977) (lf 3309887) (lf 466977) (lf 466977)) (lf 99517816152213) (lf 7315529805) (lf 59930565173323)) (node (node (lf 6644097059) (lf 3506533) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 6107586627) (lf 62129856897071)) (node (node (lf 92919941079177) (lf 128654135607336) (lf 92919941079177) (lf 92919941079177)) (lf 11806208974138999439392) (lf 16980385997) (lf 16510501042)) (node (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 6912811079) (lf 59930162274341) (lf 3195149))) (node (node (node (lf 120409073868947) (lf 3211591) (lf 120409073868947) (lf 120409073868947)) (lf 8120639541) (lf 7449747535) (lf 1941613)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 14564368581) (lf 140203907735783)) (node (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 69825498701903) (lf 136905708339416)) (node (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 61029808136231) (lf 3522841))))) (node (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 13208364209366475784230)) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 7449731143) (lf 68726792478821)) (node (node (lf 10773348923201055662114) (lf 3457393) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138605) (lf 6376022087) (lf 140203773485287)) (node (node (lf 10994736874783114616866) (lf 1638472) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 12913288357932669026382) (lf 2072701))) (node (node (node (lf 18120032302) (lf 3162411) (lf 18120032302) (lf 18120032302)) (node (lf 864788446912544936) (lf 136355146301546) (lf 864788446912544936) (lf 864788446912544936)) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 1548445) (lf 3473749) (lf 1548445) (lf 1548445)) (lf 34638576115739) (lf 62127843434569) (lf 132507057873101)) (node (node (lf 1026919682631073957) (lf 3539321) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956079) (lf 1558297154224275530) (lf 1657386792662171696)) (node (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 193520556818464) (lf 140204310388959))) (node (node (node (lf 1243039680132513813) (lf 3473717) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 31339638579237) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 123708011454623) (lf 3408225) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 1384489) (lf 3539327) (lf 1384489) (lf 1384489)) (lf 1144019321196232862) (lf 15101288653) (lf 8892402629997261095088)) (node (node (lf 15906250925) (lf 138551351017536) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 7181475939) (lf 3326211))) (node (node (node (lf 155035032059931) (lf 3473729) (lf 155035032059931) (lf 155035032059931)) (lf 846777897163571364) (lf 15906480331) (lf 13355929156955920744490)) (node (node (lf 11476967587) (lf 3457383) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 14698569875) (lf 61030076833839)) (node (node (lf 128104984289445) (lf 1474612) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 1008926177527169180) (lf 2039929)) (node (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 113812943986883) (lf 130307766132933) (lf 3162383)))) (node (node (node (node (lf 4899282953) (lf 3227941) (lf 4899282953) (lf 4899282953)) (node (lf 11216124826914795126824) (lf 126459138850916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 119311039013061) (lf 135805324288167)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (lf 105565532881064) (lf 14966989007) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 3391859) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472861) (lf 188022797254726) (lf 140203773485231)) (node (node (lf 102815948431523) (lf 1867876) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 140202833862863) (lf 208915598770236))) (node (node (node (lf 13825851550) (lf 3309867) (lf 13825851550) (lf 13825851550)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 136904835915977)) (node (node (lf 12819095707) (lf 3408215) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 56628003282983) (lf 3391869) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 14967070931) (lf 1657386792527724592)) (node (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 11953868503918762827842) (lf 15101321433) (lf 140204243271902))) (node (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 1053955576194228418) (lf 9150634525732254580904)) (node (node (lf 123158188531868) (lf 3514795) (lf 123158188531868) (lf 123158188531868)) (lf 35738222026805) (lf 1080987069898653896) (lf 1957999)) (node (node (lf 31339370061863) (lf 105564391079976) (lf 31339370061863) (lf 31339370061863)) (lf 35738356228129) (lf 16980336853) (lf 811091)) (node (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964839618) (lf 6913024067) (lf 3482023))) (node (node (node (lf 120407194837147) (lf 3391811) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 1679557) (lf 130307900137643)) (node (node (lf 12013887651) (lf 3391851) (lf 12013887651) (lf 12013887651)) (lf 95507501207548606221221916) (lf 186922681647172) (lf 69826438291503)) (node (node (lf 128105521225897) (lf 116560312827956) (lf 128105521225897) (lf 128105521225897)) (lf 7121298999747529801888) (lf 1135030265628426396) (lf 25233924152)) (node (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (lf 113263121064130) (lf 129757943210180) (lf 3293455)))) (node (node (node (node (lf 368669) (lf 3211559) (lf 368669) (lf 368669)) (node (lf 132503030849709) (lf 138553766936676) (lf 132503030849709) (lf 132503030849709)) (lf 119310502109321) (lf 1108016365787996358)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (lf 136352328261800) (lf 16040714443) (lf 68727060930637)) (node (node (lf 99517413531813) (lf 3539315) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 136904298930377) (lf 9372026984762366017710)) (node (node (lf 129204361715875) (lf 2031736) (lf 129204361715875) (lf 129204361715875)) (lf 14161633475) (lf 1144037465621479630) (lf 2089087))) (node (node (node (lf 12013756563) (lf 3244337) (lf 12013756563) (lf 12013756563)) (node (lf 1378133375302656034) (lf 139654889193596) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 1318945) (lf 3359067) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 12396716473473078771788) (lf 132507057823949)) (node (node (lf 96218610196643) (lf 3506557) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 14698569883) (lf 132507192074449)) (node (node (lf 7315365933) (lf 116561118134336) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 123710025179297) (lf 1148553160883421374))) (node (node (node (lf 270357) (lf 3162431) (lf 270357) (lf 270357)) (lf 11363464596172608667668) (lf 5167996997) (lf 61030211084387)) (node (node (lf 6644080675) (lf 3391845) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 5704933443) (lf 62129856929839)) (node (node (lf 10920724719606218129416) (lf 123156577386536) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238779568176) (lf 15101239501) (lf 2023635)) (node (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 106993846205060452603936802) (lf 3178761))) (node (node (node (lf 102815008776339) (lf 3293509) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023605) (lf 5436465227) (lf 1071986469458493610)) (node (node (lf 55528088969251) (lf 3195245) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 119311307530437) (lf 140203907735787)) (node (node (lf 8560118005452542083208) (lf 126455917625396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194036617376) (lf 69825498701915) (lf 136905775456441)) (node (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 1062977070777794724) (lf 3408153)))) (node (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 7969930299079227113608) (lf 1108016365720617126)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 8781650092566125297862) (lf 110016382146554406048989228)) (node (node (lf 810742502202319010) (lf 3424633) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808193998979228) (lf 136354476007624) (lf 9372022478413690945710)) (node (node (lf 1053937981860438178) (lf 109963645616186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 1144036915530023070) (lf 210015244501054))) (node (node (node (lf 3557007381) (lf 3277107) (lf 3557007381) (lf 3557007381)) (lf 12550824099) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 6510092321) (lf 3211615) (lf 6510092321) (lf 6510092321)) (lf 105015911211163) (lf 132506252353743) (lf 139104127590605)) (node (node (lf 95668787273890) (lf 3408255) (lf 95668787273890) (lf 95668787273890)) (lf 1144019871287689390) (lf 122610245001371) (lf 132507057660081)) (node (node (lf 12684992683) (lf 126456722931776) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 15101206689) (lf 3219847))) (node (node (node (lf 2214764553) (lf 3350935) (lf 2214764553) (lf 2214764553)) (lf 103916265447589) (lf 7315497029) (lf 13355938164705535475786)) (node (node (lf 3422904355) (lf 3539301) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 14698586323) (lf 69826572574799)) (node (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421881) (lf 16980385949) (lf 17114800375)) (node (node (lf 7449468971) (lf 119860995244116) (lf 7449468971) (lf 7449468971)) (lf 5302181955) (lf 1603340847750594628) (lf 3244301))) (node (node (node (lf 837756402579759250) (lf 3227975) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543145) (lf 5302214727) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 14564368533) (lf 132507192058063)) (node (node (lf 58827831877675) (lf 138550545711156) (lf 58827831877675) (lf 58827831877675)) (lf 5033730115) (lf 6376087631) (lf 136905708339384)) (node (node (lf 35737416622121) (lf 139652607492186) (lf 35737416622121) (lf 35737416622121)) (lf 1477224663142154248) (lf 1612349146651181126) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x319e294852700ca10cc2178a7a8f430c943d0488f9252223a18cc38f08c60f3a18bc319003a0c5a632cc630ac22d82631c79518c3158c5d84c5f8b8a171c50f86f5144d2f6e2628bda96c30c3c5b04c5d88da11a42f74c5b8e0204f430c4c598aba2e043ca855f16c1315e232844c98ab1ebc3d9833715f1314e23980230abe1b2a628c46f0791313e23783ce989b1c043a54c4b9886312636088ec988f310c622c6bd11d9310e3ca830d11d92a8e13c800f00c123b62aa8aa28a471f54476890d0cbe148c3aa4c418e0612f43a54c3f861609a261ec3eb0c2d30ee3158618987302845d84c3784ee1dba61acacf0ed130ce3a68c3183da1d0a617c21f02f530b64a08c2b97561da2444c909111130a633e85ee984f15cc2d34c2596a22472611c1c900452cae59585fe9843235436c87d512761e9260fc7d5115a143a60ec78918372d0c4964c198dee2b8a60bc9330f1130563ea893b1795304e2bd8bcb18232c8c28748b1924222c2607cabb0a1d303649e88ac9817082c0ab4c0996222352603c027065630163f688fd10b5300e08d86390be130062e68bff87ba17fa5fec11b0c721a8c2f84bb988f62ee25fdc50304d92db61438b6c8fe308e417a82668f93009c3e487f097f30b6c1564bf7896216aa5facbe30f352fce470893d11052fc626c85730a512fbe03e854297db228c49888c697d72f044434be98dda1e6a5f3c07d05952f9635b8022904b1f4c4124821924220825f1cb4311a92f865ae8b0c97bf0f142f74bdd8d761d325edc6b70e992f6635a879497631aec5d84bd794a62112595cb2b11d12f5652988a497a71b645e8c5c50bfd2f3e2e28602979b171436c8600979715ec3cf4bc98e221eba5e3c79b178b2d0c4624bc383ea00ba5e0c7cd11912aae555893a977f18a43be4bbd9086218a5ddc57d0b562ee623e879a976f0a243c048439262210a5dac885176724c446b4bb18d7a008a3fdc8cf0ff52ebe320877c8c0f1b8c3034bad8ed62eae3e6891e8fff24a43ff4ba9923e24844324ba78c8e2d3a5d2c0b306892e8e3cf84890f392e8611c82c4973f009c03487e9100324ac4004b9d8d222c2a5cdcb9110812e663b68b97968a1e7a5cac50f090e1e6a5c9c6df0f352e463ea893b0f3d208e18082c48f9f208c1ab87cf10cd2e3e38184bf0e912e361e380229717134c2794b8985aa1e325c3c7cf10452e163aa8841127a24325c1c4490a852e06360802296ff18c45bec28d0efd2dee37e87b096f31e345bbc91d16eb24c44974b738f9624bc3c64ad995b224ea5b8c33314c92dbe2bb879e965f2cbc0a94b6d844a0de25b5c6cf0c312da658c824e96cf1f2c5b2c91d0ed92d8e225854290971f4c4254b61861a008a5afc76f123a24c442182528fa31f444544b5d89e6236e46d8909114d2d6e2798b5984a62d5e4548b55919e21225a9c88516a324c44514b4f85161e0a5a6cabf108d2d2e36c8b498ee62d1e3ce8b4592362d0e49e893a968317fc59fcb1112352cf6567876e9677247c490890496730f6c2ff4b378b8a178a59acb351275206648c8818909b1f544264b2f90461f3c5974b358faa2cce48d876e9663188c3be4b2f92461dba596c92516570ff4445c7d111152ca63558794964f14543be4b2587c6143c24485fe964722c4490894096430a243bf4b1f8fd621fe48c887e963b13642bf8b1b87c6143a58cc76f159b2b344214b1786161e5258ac3e30b9a1b942ff482d91fa20b2589c23105b6093a588c93d11c12c3e2378022961b0eac2f14b0b8b8a1782584c26d160f0c241838022960b13543aa4b0383a60612580c37f08ae10d41d88aff911e24a44384afd8be617c423886b900452bee2f985f108e20f2257cc49b15c92bde389849b005d2bd60cd867a95e7171c33f866095e304e4318861c95df1bd433d4aed8ec21d72575c5c70d0e197a574c92d15cf24f44764ae583f200ba571c75f0f5d2b862e3866895bf119c0e0802295bb04a40784adb8da2280a56cc93d10392b5e03d802e95ab062c1634ad386760ce40174ad18e061eba567c8d7159b24c448e4acb808625ca564c90911cd296652c8002958f00f42784ac581e617d2561c0cf01692b061d285de957f1f3c46d4abd875613ba55dcaab115929e607d8a78957311cc3394ab78cda1e5255ac2c50eb21ec2559c5951563164c0174aaf8ec61d723dec7bd00052ab63e588a309e12aae3ea88a09553010c1284a798006040c53c4aa789ce2a96272800a9547154c0114aa1860a299a54fc3050606008a54ec2c9153708fc54cc24100152a5e33a867b039a2a56233802295271d7c3d94a918e1e2a3e386802e951b1fa4545c01b15131efc3ee4a8783ee00ba542c6d10c012a0e3dd8a818f72000a53fc44b0cf129f60228a7b800629e600d87b914ef24a43ed4a75804e12cc536ca6d0fcd29ce3af87b094e322b43ea8a6f92361da2536c929113529ae1e9850e94d31f541ee88e10bfd299e35986b10045299611c82f50589298e3488a6185ca1e2a52fc3ab139d29761f38a5b888a0e6252cc0270f7a24ac3f44a578fd2009a52ac78914a71f344994a51921a24f448d4a4f871e19ca526c1390c39292e4c28a4985061db2523c11b0be5290e5218a3a948b09dc4c24a43947a046c520c985147f0a044a54a3d84e2099c51dc98504ee259a51cc0970045) (ReplayFast.packedGroup 6 0x39162e289e2980b30140134877918221da544c20d00362a2441a4e4380360ebc3ef8875923221d2439c92b10e5390617d87949c7f19fc4f34e3d81da03ac1614e3b8d9e0f4c30b4e399a361c9a497c931125e1e2a71bc1bd058538d638387b69c67119c3644e318dc61e6a536c4b514da009a717c19b058538b634089e69c57046c3f84e2983fa04a40b84e2787a63462712c0a9012a0332711c0c700f602d2710cb3f0ed13466250841e91c334644704e1f89b2277a70ec4c70e95386e3938e198f16385e5ba89029c2b0f0c2f74be585960b0c04c8a968d8b1ae45f246c38d8600843624e1380721d72708c20d0fcf009c3f3883290f724a443d4e0f8bc217942e483ae9c1b1e74705c3251309382600f801d0d8d381e2328022868315cc4b8433f868200a419f4e05926623243c68e038122169a700c75111ce1e726ffc3ef091a126c3a34dfd83e6067a6fdc5630ac2008a6fcc55d0abe008a6fbc57719e137d62bc85ab1be711e42874df1803e008418a4def89621b4434087249bdb1dac59f86029bd709ac13380a300a537a64d582d51381379e23684c898d717146354d838616360a6f2c64319a5243e48787549bc7043c2f84de1976a0ff26efc7051bbb0ce43d84ddb84361c143a54dd99342267c4d18abd89aa2af26ebc23113052c161d58b050bbe2afc4894dcf8202373c6824dd5800e374e0048d849ba317142e38a1a8fcf24a43f34dcf969a093a6e6c38f089d372e2ff8c090bbd33ce3aa8cf30a1d23ee49488fa9b9308c41274dc789de236c2f14dc587560fec5a984ee9b871a542f04dc1991a25026dfc4f11277015c2d348a5928224ec490893d114a23146dec5a71b77015c6644db985b636de499878e9b6b1d7c3be4db3925e24c44638ce69b63082c3974daf801e0ffa6d6cb891b57010c49b87d1199136a629a875c9b4f1a441d58da58f12368e5ea84ee9b4324844524d9f85821d726cec7070f5d366e28683fe998b33143c448d9924223626ccc79b07a630423fcc9210ff1239e47389429b2f1a445e98d1f0f11221e49088869b2b00dc03f4d938da217fa6c8c5c50d22321a6c7c6cf0ce935be4988d6e9b1b02fc2d64d8b8dfa35026c4cac91165361e5a2879a9b0b090c3ae4d8386020cf26c0cd6910cd2efe3b08bbe9aff02fc1ac4d7d817e0d6a6bdccfb0f3535e63488c709aef04e430c4d75859a2de26b9c6cf0f3935c631186188f971f2c5c4491f9242247c5244d6f925e1e226b6c4d918f935ae3698d1d19b135a648489069acf0f746b2c4b107f5358e1cd8d618ed230942774d5f847a1d726aec44d0cf1356e31b8bde9ab315dc6abcc2d0f35355649d893d118a339a5aac11b0c4e17ca454c8a916aa09426a9c3250f3935461ee8bd09a9f19fc6664d4d926205f442782aa9a971b641ee8d4998221e6a6a3c005001213a26a2c6370e991fae3f5802696830f745a087689a8718842f74d418ec61eba69fc77b06ed34f61ee8d3b8a1e22cc473c90911ce17fa69ccbc50b4d2f065e08772919b233c4664d378d021e2269ac00700fa332a699cae90cc134c63ad844b14fe0b042a14d2f8d22177a696c0f30bc1349669285a69a570b343c64d2985b61e323e5c92f0f9624745244d278cfa31c2692cc0d1189348e36c879a9a431dac3488a549a3f2c444964d1d8e4a346e49d8d19927a240268bcc1b0f19345660d879a9a272eb44994d118b4e1e34687cb75118d343636885cd0bfd342e33e87949a131b3c3d84d07809a09b21a6c34d0b4d34160808b0a9a072c444504b1f963e009a680ccfd17821da267fc04304a533f625885a499f72504472c92111c933e64a287d109dd33de0218c7998f21dba456c3dd0fab12c428788ad0faa23142d24cf58c761462679c8af1262243a451c8a30f96231c2d34abb89a60f741d5850f157613ba678c28319df02fc676c76d0b4e2f065e0891e981f303c6644ceb82022cda674c20b02a9339e05f85a699cb33245b3cb671145338e105872699c31b3c3a34cdf89a613ba66ec4b119b715cc2d24cd98da61e6a66bc5c70cfe2fd63698bf50bc1335636787ae99a70a2c3bf47bb8f761f9c0134cd18b8e333e61a85e094a31d54528876e97ef02fc5fb48d78eda24743e588d70bc133362e385e09997113c2a14cc989a613c2435cc8707562d723e9c7d310d5331e37185fe998b24cc3e6c7cd11b21782661c6d31925294e52988d8998312c43924cbf89621cba65ec6e30c0132ee142877299730ea42ef4cb7873e0f541fe4cb589b62a0a659c6870f1532c62e38689075a177a657c6290efd32b62e387bf8cfe177a3dec7bf074a1ef2655c0bd151b2a340134a77803629dc40a4ca9836606b41ae4ca797e60fea652c6690cc2116421a4c7598ea1dba651c03f04a12e2e0218b8a99430f743014c9f89fe09b264ec133102e326e3df87bc993304a43004c9784ee08c4167824e992b19f45854c938af61e6a648c04304ad323e31986168fb71f6c00d4a5594aa247a646c7cd114a322e2698c89808613c2643c3ab0bbd321613e876c95031eec07d8a809907010c640cb5d0bbd31fe19082cd06e931f61ee850e98f71a1c3c44c79924a1f442784c7785ca1e3263aca69123531ce3408c718f1231be49787cb18db24743b44c6b8756177c46d84ee91ff009c37887ef118223fa634c17f0306)) (q (ReplayFast.packedGroup 6 0x1f446454f2196a2322a78fc47f1e370f9400188809e2308c45a88843116a094c6e485c90b96011416b8a830fb63bee1d684ee9df3265c77c8f1113063bec4f1895313be25bc13d84d904621db43d9891d0ec622d42e289e49df7259c1188efb09aa3c6c4ab8a0104f61ecc3b68763123a3c645014f1b89aa08c478d895904f61ecc3b68763123a246c4928a0f16a221bc45a8c0d119a17442e685cf09de149c58e85a508b63c7621b87c111253c6e1188f170f661d8c77e876f12b6247478cc5c511693c5e118827b02021db46b0891d075a0e945a88843116a332412785cb008a3c3a77dcefb18d93c4677c8f131e223c564d2857313453c46788834112e53c461188f11123a3bfa789c9e10ae6277a788c7b51df6135445a8f110ae62802788c5c50b8e15cc784ca030e0e281277dc9f309a61ecc45a87630b8a27d277ccef51e223bec4f58a0912c228544fd8a3312fa37044d78b9b138a08c40808ef904e2010c1298b5719913bee7888ef51df626944d08969134613543b48d59123a246c4928b5110de2d0c4668cc90a52149c3cf85a5008a3c2277dcf111dea3bea788cef5146a28644b289b313de27fc4c0810109b21da413d8231123a35845a8884310de22d41d683a509e2093c29485cb01163c3e16b8a7a9e1b36846444ef989aa040413c8ef89e17368445d4ef98f3e3c2c46488c7108a21bc77c8dc89e171e7c19482310b4a169c5dc80b714ae0dcc44882cd16c23724229884110da202429385c90b8e10da5cdc325173623f2784c06708ee0794783c80114ad3c1652b8891086d3c0e781828104ee2522781c94f04f625aa77dcefb1e0325045d58eff8ed63bf64a5827b12cd3bee3cf89891296259c4c7898b09a609ec11881010eda2474421886f049e3be614f852891fb0b3c47e4ef59dea3bde2bd858113e13bd6506857313fd3bce0c686769de3123c24c84249ddf0b541ab4eed83362f92775c4af09522a32774c04f061209a2773c28512953b964c98687131d3b8e142800f02ad3b8605680cc9dbf1b1401183c70be93b760f981f701e13b6e09e861e9db3066c73786749daf39bc3394ed5805a1254769c67b11a60672768c62b0c2d3b3e24c849507313b3605f85a8997b173465e4ecb93063b26705879e9d833b04763ca2b0d0e2862762c99519b2264a761c6d10cbd3b065158ebb14313afe6e88ebd8d0e177a75dc5c70bbd3abe7578a250d0e284a6d7c4b11b5d166e24e871d005216722cbc59b0056165a75cc4e10eb93ade1db841e95b72b6c5024eb584761d72759c26904de08ec0904eb184fe252a757c6810d222842756c98f1226259a755c0a50a093aa611e8af189c61d72488c54d122124f611481c7126306ec33a492b871e0eec48c490f800a08f448749299a521e24348897492430b6c348891317ae1e2a48cc67311a61b3248bc675122b17d4460c0e71181244e0808b12922314c42a888d30045243e026890d84d609a40e4812092131454317878291fb08c41398101049d23de225839891a719cc0e0867a919f02fc13f835c918306f408f48bd949e0f1c2268672917303fc585485f8ec22bc200dc85f0035000e42f80029027217c40940279182009a3e2c8c10f89225e46088968fc323f43f047c791fa1f1a3e1c8fd0f85225647e88948fcb24643f247c192321f02407c919101d1fce48c87f28fdb24ac3f648b7925623da448c92b112120a64958828901b24ac40648579252215a413c929104d205649488149063248441848b59262243a1c5c931071521be49888b8909f24c44274809927a2022436c93d116d214e43688528ffb21b43fe483f919e22f241ec8cf116906e648481b881c724240714755922e1d5241dc9150ea920c64888754901324343aa47ef92261d522ebc8d30bad0e2e437838a846f20fc11b47ed907608da3f2c83d046d06e641881b881c7202407140278fde009a3f0c7ed004d006e3f2801a8fbf1f7c00d47c78fc2006a001c7c700051f163e280028f871f0c00147c18f82000a582c5c7160933163488cc49b9717146e54e13806e384a67bc27d19ed34d62738d349bdb17146f64ea78da23002303c5cd0c0d2dee3b18b7a9d4b18f45be48238472208a5bfc76116fd38ae14487f096070a1c71541a983522c0a6e6c4631b993a8e31e87829d43043408b819e8f7317142e785d10006041c3dc892910153a7e05f827506b13a76053856f1d37008418f4e99889219e274bc2fb18720de274acd1b0f393a4e35287949d2311243394e8f893a123c3a54e8d8e8a12443a64e8b838e0de2744c4490e1219ca743c449093d3a161c6861c91e724244794e739ce61db2741c15d08413a0609483d30c3939fe44784349cfb093c422c921108939ee26c8c1091df24c44774e7982b218623f4c7630f611f7673286e9004e1fa449587dd0f121a3c346801a9cef062c0fd4e758d5a19cc23185ee9ce724bc48e4e7181620b1261ccc390f2939be35386a9004539b60c982c29cd710f43394e698382067a733c0b70b593996176878c9cc700fc17682509cc3039c16147e3803623043f14e5f8b02397626c850e9cb71d3c2ef4e598cfa17d272bc6810f1539562e0874c9ca71d14236874a9ca312c468e8c92920f241c48488ca9c9f02b41bb4e4d96ea22ba70cce190e49392e66c8e49983634da723c0c906e9) (ReplayFast.packedGroup 6 0x3d762e685d50ba63d727bcc5cd0baa174c31d89d31ebb0f647b14f4189b23d047bd86b50c6a17bc7ae84fd177d3d7631a86b50bde0f141df839b1ef20fc47ae83dd0a1e22cc41e8889128a0fec3cd84a10d9e1d0a7a0c4d91e8225044a288b1119a143c1e98cfd1ebb3d744da89c1078a18ec35585ee9ebb3d7428a83c50c763dde00984229ebb3ccc4ea4f4989b208c467988b5101220ec1e9893f108220fc3cf879b1e921b3c0798f751eee3d747bc86d91ef7289479989c29ef326fc7998a1a9eef33643718f5d14393dd631187610c2d3d7635a8f538c6a17c2793cef51e4e27f44bf8a3312c628dc26c82311eb93c9e793898112e625f44b88f7512d63c0c7a94f759e6625e4632897b0da635627b9cd590da61b8c4bd862112ed3c9e793899a9ed327741058cbe9ec7000c4408cfd07c93c9e4a58ef51ed23d8c7934f718d6a17ba7b1c94117563d8a7b7c4e1077e0e627b2c68515153c9e7b2886f1086265c4c5827b0f3e0ca43cd874f0ede246c606850f070e121c7934f6984623da44b089551edb13647b5c8b518d93da61188f65116a3d9e26c898a9ecb24747b1cf55132d0e261c4898e9ec30c947afc2cf1d3d3d767aa891d1236210c43788b5181a2d0c287879f0f36121c1c383291e4f1fac7a480f50f810e262cb82991e4e0e227adc5e114ae1a245454f5985b23d5e1948a8c9eab09ec3b54acd91fa2b3461b4f538ed60c9460a891a9ea33ccc5134f279dea3c9c4c54f4f8ec23cfa793cf27131906e607f82d1040a05fc0dc4f2792ce13641188f2712ca258c7a788b5127e1e7c192894f1e6625746328cd912bd3d3e2e3895d1e66253c7a6c325059e3d1e5e58f2d928e1f4c74f4f27846213640808f471e4e28dc7968bca9e4f08c426c8f27116a24fc7a5c79f13353c9e08084d90b8e158c793879f1e9628ac6fd88fd14ce21043ca886d037e149c21486789e4f171c2e585c90b8a13644a0893f11b222c44378f269e8f08c426c8f47101220ec4628841107e040411884d90a52169c14f805704a93d1e4cc810109b23d1c421886f1e933d242944f4b94563ccc4e44f49853e09e46e44f47927e171c4cd8f4185323b2c79989929e7f18bc3be4f3d86521e6c2438b1f07c93cce2b185611df3299c6eccb610f290e2677c83211bb20e244d089a712d2268c26a8f3319ee26ba79ac12f025a2962799cae31e62375c4d089a309aa3c8a798c5c50b8e26a438389aa87130e244c68f098ae6262a1c4c3891e12278c50a8959140225d478bc27b0462134c3b6891d123624945a888b5181a3c46466850f1e1f3cac2d24f099e12254c4ef896f13d61364118827b0eda247445a85c51e6a35044f24f0989a63c24787897d12e21da448e891b124a2d4460688cd1e62143a787c4d31e1e255478b89fa9e1f08c42698f0f12c23c44404891b19093c4678785c51e2235042698a1f1e2e256a784c957141225cc13d82310eda247445a85c51e12350450143899e66278c500897513e62b8c11884d31e822d4443788b509de149c1c484571e7a143c60688c50b4a11dc7a38f3f141d3d1e6c587071426284467e85d51e8b0ec47a1c00310f13cf6277845707123cf4795847f119635a479f86cf141e362c3838a13142219743924f4189a608c445788c70a1e3c8c79ec5a508f20e1c79588a110da149c22a8f3d1e7f17442e68f1c9e7b0e1c5078d8b0e0e284c5088cfd1e73175478f4f2b870e11e427783f908b63caa799cf3313113cd62e285c713ca1c1c4f34f33931626344b384d304623c3c5718f231e2317142e3895b0e0e2572784c5c50b8e3c226eccf111bb13cc643784f10a4e13bc2d3808f070a115c1d58f331e622524797c2311169376677a89a11366269c4b489a30f3e3cd426a894116a221bc4588dd919be3324294852707ee0e940228f389e233bd478889ef13c6254c4ef896f0f3e040426c82311e5b250449f88d9116220c443785c50b92172c2e38f278a4e1f044498f2f0a1d3c4677a84d31e4e27fc4f9895512e21e7c080893f04f23c42793c4d31e4e28044ba8a1904621e7c4a0893f128a3684458883110de2334277850f070e149c2d2845707f23cb2793c4d31e4e26044a489730f3e250449f89451b4222c443788cd09de332428785270b4e0eac1d683a5011e3cca793cf270f3e283478789649e4f08c42698941127e3684458883110de143c293847f1e353be677c8a931dea3c9c4d089b3134e25a44d184d51e6a2d444378dd909de3324294852707ee0e940228f39107a25143cf879b0906079479dcf0700cd3ce62878f31116a019c11987c110053cd64d089a51346135445788c7127e143c2d285a70f3e1e6c23c81e50f921f84440889f100a3cdc29488bb1b4237642778f3507ee0eb436c84b49e6f02240334f359342268c26a8dd909de0fdc1d283e483731a2c0dc4f279e4e259a799cbb308fe3cc445a82350f823c7c44987df086e1a2c45c4f318b8a172c78f4f279e4e2622797c47f1e3e10dc1d484590bc93c9e793898e9e5b11fc795c3b110e221ec54185d107c93c9e4c58f2712953ca645a893e9e4f3bd4787898c9e4b119423783989e1f135479088af118e143c2d2827908f2040426a8f250b92172c78d88a1115621b442585290a4e372403284551e1d3c6e2e585c90b8a13bc1d58f1a9e4b13541188f239076))) (q (q (ReplayFast.packedGroup 6 0x3fbe0808fef1ff2310a7f7cfef01fa03d4080857b1ff53ffe36c89be9ff708c43cf8325137a3fec35586b51ffb270466c89c29ff71e541668ffa9f6b26f47da86350db2270a7fdc04304a221243e888cd191213d42d385a51f6e02ec22d87da9ff315546258c4714ce3fde50986d314213fbe2bd8fee9feb270436989c29fe315ec7f84ff3875613d27f8c82d0f362504422823119fe3fbe11881011b7d3fb6625898e905b15ec4164feb80863a7c5de82509e5b064433a482d905a3fac796894e9fd7311c4af86d31fd520b63cd893f109e25044228231105a0b5c7f6804304a93fb616b8231020606ac4ac82ab18960c944a7482d8f3625046d0882d1fcf01146644cd789a620c2416c82d1fce09d44a78c4b188e25644af8cd71fd73be44ae4fe7905a1e6c4a18d69128208c47f38275129d20b63cd8941108a3fa44168dc9059a0b3c3ca894f0aaa299c5d88c4b12ba257c66b89589fd308c416c8f07808a0942416c9431ad224fc427894111b208c42908fe7129e0c941678f07055a0aac01280d500d2200c402880f105a1f1c0838cb1030d3f9e6258c4712b2257c07d8fcf0fb61f7c7db88310b921f02783c9470fa624fc4278231064a0b3c15682ab06ae01a40e98f069fcb02b41ba4fe384a2022c1564fe1801e05527efc66108b219a27cbc5f30bde03947cb4fdd900220a40c38fdb80d20aba7ecc82914ad3f5e3518fd09fab1abc2fa4fd3801e10027e8c6210be13f3e34984af0e493ebe08085c51a0a1bbc7d74f5b8b8e1bac7ad4fcd82022c646e44fcb820217927e2c38913323f147e4c54f13dd3f162a789530af63f127e3c1df173d3f167e289e3189626dc796c325059e3cb43cf4fc582022e6c4db8c4713d2335c4f38ef98aa6155477c4fc394ce1e527e0c6eb0f393efe37a86169f7b09ec7c3c2311f0d3eee129874f09da178a7dcc27916b3010c5ac8c889f6f135c5414fb5937a188c4df4fb399fa25427d8c32505022e627d7c5e314ae117c5454fad93823eae3ca8fa98ac6299a7d3c6a1003623e26b5c67f096235aa7d2c4b10da61c921fcc3f90b49038e48e80e312453e8e2e98fa189ba22d2071cac90462173445a84dd1e6a180437387eb0f82060c07a80e29f3f1eec4384d879b0e1daa7cec4ab0b493e6e05b83749f3317cc2f78f978396047a7cac6b50e853e4e62e84c89f2325847bc8a2c9f17082c1ab4f8785ae3e0607e824e9e73055c0aa80d3026921ee43d8870919f082c4674c5798ae37ea793c4dd14b13c5e105872c9e23289425889d498af1b043ca81c9037e17d433a8679077e125c62b49ff8c4618d47b184b114390e261c48f2713fe26626dfc4d3128225146d088b11e2220c24ffc5d91dea27fc6df8a35141a25944f78f17130136fe6df89669e1f25045d58cba9b7f3bd44ff8dbf1f16262c4c682310bb23e0426c8941128a36844588bab106223342878f390ede09ec78789529f0313643cd86cf13123b1435a87430bde12841cd85a51ee72fb42774c1f983e246a786c8cd0b4936fe786897312fa25c47b98d5912f21b3c6df4f0d84623e0426c8f0d14121da448e891b116a30345a1850f0f361b3c2fd8dbf140628143108cd9140d3e064ef89fb09a61da448e891b116a30345a1850f0f361b3c2fd8dbf13ea27dc3108cd913f13c3611885d909b23e043cd8f0d0d9e17e47ae8dbf1f2233dc5134f8189b225044a28da111622eac41888cd0a1e1da479ccf0f13d53c3626c82310f361b3c6df8f0d0c423ce47c386250da63e027c3ccf714593e0651389d51a02289279cc9e719b227a2786c4d9143e33dc7c84dbf8d5619cc3ca84651f1127fe77a8f0d141a27bc4ff898109a608c47c08f8b14563ce42e688b51012231c4508dbe9e7308c44f784d314461d843be851900860fdc66488a1181a21b4404850f0a4e174c79c4bc78db22f1c67e4f0d9dea3c347c389669f23277c4f289e709b23d727c3cf8713153e3e1cd80f30be53e1e1188f8b1dea13647c38f8d9eba264a7c5c6ab0f2a17bc2378f89814e159a7c3c4d91dea3e1c1fb8f89115e2d4464489889f1326443b084d90462143c1e98f750c3a1b3c0fb879b128220c41c3813f03ee034407285f119361aac35a887d0e3611d41f24f8793221d847bec5190ef93d0609f800901ca2bea786c6350c763c344b789731efa25ec4b684d30fa93c3631d86230c6a3c344ef89cd13f227d42698d4a9e1b18ec311863509b23c345038a031a96273a786c4d9046218ec31a85d91e1a3e1c7a0850e9f0f22bc41e8b51128a1e6c36c8c8913d13d0626c83dd1396275c36c879b128225146d08831119a3c3a786c4d90c4618d44f28f63143a33f478688c89e4f0e247938f4113313e163e989469e833d044cd4f83894a2a327c0c6350c4618ec5188a23115a27727bfcc0d118a33f27a0cf4112cd3df6311863b12ee0f744b64f7b8b9a34f27a0cf4113193de6105827306ad3d8e311863b13a53d0677a898b1e82252a7aec5cd0dc622d47a4c93f0f353d067a68f491e8217342e985d51eba188c3b0877d1ec61ad427e85ee9eef126c1f74f638caa13647b1850f107a25147624f638c461d841e98f750c3a1b3c0fb879b0e36251423a88cd1ec626527aecf490b9a26fc7ae8c6514393d762e684d919b225044a288b1119a143c1e98f791eba274c28a83c51eed) (ReplayFast.packedGroup 6 0x210c6b48889168643cc13d8d9aa1f72ee424283fe9b37328c0078f870b0a43e43ce86e114ae42142568d9aa1f31e647ab84ad0e4a117c7e950f3a0de246c5a18c0d124622245c3891d13b628bc519850b8f3e1e6c19486df01bb295c421827b0462003c84284ad07fe419c28580f5116a03740a950f184f609cc4e250efa1de08c413c90f121e61dac4e28f91059e4272879c91d1236210c5a1879d0d9e1b4c36c858121e543de1678f8aa1e709e411890f321ee153c87c909900860b3c1298101137943e64db88fd13c543de4dc88fd13e543ce2a490f2a1eb279c83a89e4a1e727dc83a89f4a1e309e419289c50ed624745a883250b0226e4645854f136d43be516827b13860b3c118876b123a210c84c855913d143b62c089fd191615144f64f91938a0b3c7c850eb9e061daa850cf5702021a4c85050e9928e439e3e990e0a1cb0f74871c5ff0e9e143a870c27f1829437e86a90dda1b21f6c86dc6970f11436616f878ca1af23247028f9d0fb5435616e90d38d321e2a868c5a71b7736846dd50cf9b4243364668dbca197343c3c450c983b2078c0aa50c7836a1e2a862c2dd0f15430e347878aa183016c0aa50bf84fe35f285ec6950e4d42ee2e8812d0c0141d6355862520ea19d285cc325179542de1c78463079542d62bd8fb0a167115448950b1817e2722857c0bf209e34a2856c4b1212542ae1ee83faa12342441fd50a9895e117c39250a789aa13ba1eac3d5212d429605e85a6a147171451150a18712178284fc2db0462115484c509d90ca218c4308845109e2d0c7c38dc905562e8c3ce80f503be417652b86d320b9426e2f885f50c760f2284cc27915512f5e5eb825091cf137c77a43db8dda0f6c4738be8a12f136c2875095840e1a6439350939a52343c2d25091981a220a847c76113213f8e13a8fe2a11b136445a508b89a6143a844c6d31fba295a843c38707c924263b08908a10b09e46518f8715153de61678f78a1070c943cf5081891a133283fc54f133141f635185eea0f706fc33a50798bea41de4608678a0eb23042f850738c421ad42f85071944e171c50a506f9eaa28ca836c4ad0d061c92835c0650a5141a600783fca0cf326c26d88b5070e143a832c4290ce53cf62fd8f3ca0c7025c0188050a0c3010c7aa891d16a233227f7c2311fdd417e26a8cf6a0bb20a40c3505b8d5617d2651c23105b2328a7f1c231202d3f1e0be86749cc70ca452b4d7f8d3a22e260ac3250855017602e896692771e7c194878d0f1216947f882dd08ba2a3226ec461099110ae16a8d7e80bb01744cd41358856149a044cce71391017660a8089026a13744ab89550aee34a449b88cd00ba169a26ec279026b3054118808905b604d44ab89550aee34a44998937108a233449d8250826b2634044813520b63f8c7e39040826b04d422ac84b127234a209ac32904620b6c6e48f8701ea04d4694892d126e21b45a188cd1cc615dc7f885a514ae2a2c64d845509ba149a82dc5772081416660d879e982b30544cd505783ae055282ac4a507b20ffa829c57914ad305660a898ca08b2c641284c158112411460a5041a0821e7a7f1c23105b63f8a60acc151a513f8e7328933125a21144268fe29cc739945eb8e629f8f15f411882db1a5224b44268b43055a0aac7e3879ca0a309ec8245045a08a252a827c937119a169a826c05907fd412681c876ca08b022413c9044885b1b8c50f4135a0920b6c118884504a2398c6e480f51f0e20846948935125a24dc479884d16862334216879b064a0ca411882db1fe2169c2d2802714ae017c775881b107204d47ee442d865208c416d857d0f321fac52b87c115163f74216868d0ba6197a825c443099141264998d28a08b34a44998845126e23344968b43109a20848225047878a17da822c2311cc60b6c6e480f5046209447c38521064a0ca411882db1fe2009c52b881b10723f742bd85a70f36336402f81358dc6084409a8154a08720140345041a06e24fa60acc15125940fe56487eea07b33d43c04b958b0a2e52608c58518222fa281dcdab1a5140e648e903796ea34a281acd291266211411882db15513fc62be8ff0811302244b350338fb60e9454150318ec2187a817c5c712f140b64bd86d912ed40ae4bc86d312f540a60208060a04f12842d2502598921e523deca5720321ef427750239122295a810c4870a1d20b61c488090bc608d43de43898b96172464d4089871220b450580890a9e2782044ca0d12ae08c4290902113760b3c139808915512e7e3718a04811309cc167832504622104421884d1686218c15682ab0f3a1e7c1ac81df091202245cf50218462312c500810118863be433e8a050b8e178480fc8d509a6202280eca070da62812416c82d1331406e644901989ae326a809c8490fa2211c55f90089f8b03ac0ce482d9f8a0e24416896504f2404a80bc2cf1fd5404e4b2823109a6010c80989c9059e403a80ac7bb040a1f6a809cc4b0aaa310c50c8a67020228ac808c2530b8e2e12807c8a9199140361d584f2a0171db448e884319fd40261d584ef0e9e2c32803c1d903c60542802c76d123a2d441d05003870622d2800cc4b14290e863dd87eb0fb61f0426b83a109dd3fee277839b0be93fc65dc85a49fdf0ab47e382aa905b20b413c882d1fe23fbc416823109a63ee27fcc3ab0bc9)) (q (ReplayFast.packedGroup 6 0x3d562de8375044637e2071c32521ee08c402e80e320c228cc4e29107008609e46238fad13f6289c26a8bd9142a04048084c598b023d72416c58113e50c3e111837485af135429440e3864a43dc0718a3313d631944e240e3864a43dc02e827b061e3d544f689b70abe2ec40718fcd18b2278a071c9ed04f60b3416c82d701c6278c080876b123a2ecc2a4906713bd038e19289b704f60c844168c4b13ce277c2c18df904460dd42df874d0c421dac07189e49eab15647aa50678b06398c7ab83890bc2117c2f14f558a8a16044fe430f84f60c9419090f700ba3d547e6906713da26dc4f186b5061e37e411183750b7e1d24885c6cf1b0d419e02e855904f608c43b5891d1236210c6068b43049e1e6c07a854520ce27f2884c2230e91419e26c850f20ce121c7314f559eaa22ec14f910909b214a2884c325221227b44db8c4713bd44262ac854513f943de06e894a835706ac15550419746295a6a4c043208906ae06a81ab030d04d636f83d91a91037606e805d213e04d44c485451fbb16044c545098a122022793c851128243da09ad041132a09e419482db046234a4499892d108a21344368b43162609447c3879b19b203d436f8a571052061c157808b15163f7464d8f27026944060228f56a1fb210484c50f78556196c3ce50f38ffe01a2844c92d10da149a60fc4d3183d366e429893881bb03744a54aa98fa220ea430c20306ad148e13a8aa88a17134c4a940dd8462017406e85230a1628bc4e38325059e09cc6cd450b8a16152411885850b0226e419282cf04e643dc432886310c221144278b431b9209447c382ad1eb21e7407a808b2111148e2918998a1e3101c1c683ca8a47148c4ca500d91aa0a745738af29f63134c021900c8a4708c47d8898f1fda3eb44c986d30b8e19fc6a7852311a93fb62a4898a96631d845984fb18b0217647f6898a81bb03747d850ef8726124c1f74fb1932a26141398fb0a0bb239445890e481bb037402e899520ba26625adc3ab16b5417682e8fad1d8a250446c8fad1326263c6a7c1011a9d42165ab84f2a0bb20b4762894112864174472882d21de264c369906d930e30044c8505d8ec2188c3bf82710efa144c6b4882d21de0d242d089930da6261c83688450ff226240218ca3210a417455150ef8a2e3d3c87f898f02023eb484e8dd1128223642f0867f132542763cd8cd90db2286a06ec0dd12953eb62af9108870732b40efcbe319b103761c180dd03bd366e84e90f681bb0e0c4ca80dd21e628ca06ec05d01ba366c7d6506f853a1e72804cabf0fdd3eb62c0854913f53e466b487249eb30ca45c0c6e10f391afe35f8b809b3709ec3b5891d10863ef448d8b43124635a45d985850b02366c83790090da61e748368f590a9e3eb47c890ed875632b27acc27b13e63d647e650099b36160483790ed201215244fb50098b0240227c8cb511f213eb613d876b12362d0c7d6879ca01309ec3b5891d16a22ecc87790f102024022878cef913e543be77c89dea1db153c79989f6a0df160413d876b123a210c11889cd13a2153c0808cff1395366e625827b0ed6246c5a18581123a210c49188891ad2366c4e6505d900e030206ec05d01ba265a800c3a707f5037606e827b0ed6246c5a1879b0dbe1e7c48e8843176641744c74fad923a210c5d9905d13c5037613d876b12362d0c3cd86df0f3e0ca466c891d181a248c4448b87105a03744ea438380ba0e0c8788fad145e271c8378325175243da7d6d0ef21e23eb45168fb113893eb687890fd1f621dac48e891b1766210c5a18fbd0f3e1e6c66c86cf0db21b7c4e089bf20ea26f47e682cd05b23eb47ab8f51136d0e0e118838321da28cc2c089fb0a9e40044f5810109a609e40218253108220242e38ef9144d43b602e827b0ed624745a890ed22020172884cfc3220f0c346fc51018b02418488051058ed63c8448e51038da61e72880c5590a92277a87fc55f18b143ee0ab815303aa084287cc5cd1169142e2c0854913f10e0e2858383133143d625990a18036227a7a8c3ad0d263f2a416cb29061f0c3c62c438380ba0e0c4168f510f3d20b61c1882d0f363d464a08da10ab2322c4f5482d84f208c436786d30db21b7c7a88a27143e398c4f59075008628540808253108e210455f84d310590e0e13c876b123a246c5d9884316861e7c3cd8cd90d9e1b6436f855920ba08c45a883831f21417613c8ca31f0e42847314f919916278a1c1c27910862d442ec90f50086134c12984f3116a03d41c185d78006175a285ca2d145e142c3cf89411eab2eac7aa450b8a1624747aa450b87ee142a79ec0c706e9142e1188f55123630345a1879b0a16143c45a83871e79142e26984d913d2153c4fc41df8a16077c878823121f227144ec8325059e082c0078f9110ca218c4308821108a213c5a1815702aa3e1c1558ba30f3a03d40f1905ca1f31dac48e89231236249c4218d6911122d0c3e98f87194643e487b8d9b136943e619289b5001e43ec87c41dfa1e208c451689c3064a0b3c3b5891d1236210c4278b431f0e325c12882ad05562e8c3ce80f50116077c01387e114ae326c4178805030e3e8c034450ba1e243fc7d8850b13893ec619290f71f0a1e7a285c76b1f622474491891b136a2e1c4448c0d1686142a87fca2d21fb3ec44e150f3a0de276c48e89231236) (q (ReplayFast.packedGroup 6 0xeac3cf8ff10b4a079453652958abe37e45d8929386061e52948c62d251f04ec30c4cb98d3632e2946c991211e32ba944d28906e64a2e0618022a513088c1b8485785b60bac19588570fb512967ce85a50b4e12940488a8ca50f0cdc3d952858e260cd43d85283844a1d325d4cba90ed94a063ce8ba303b2295a93fc23d0eb208ec00582391da6119c1c783930c2e187c09f8b5524fb18b4366527b96ea31da93cc45f0d3f006c47c869ea4ef1dac5678caca4eb01148528bed1991225621b8895100949ce2579248a2ab109c8aa8422a4e31b444bc526f882a3142936c26b006a37aa935c2091519425e1be9096a037010c05f923d00c2406c3ec8010a4d3029c04d82c6a4cf45c46644f919f22248a6c9c6d11ef5329e2e683dd194e364a932c5810f35498e231844c845707141155261813201fa92fcc2d0f3d49760de819ca4b706f41365259813a0dd292bc0a10199495604d8080a4a70294029525188f6295a85fc20b217d493e3b1861ea49b09a4136828b0241492e3238518a49315ec2d24a79875a0e9453c52478dea186a922c5c5248649048039244a4832c2c45c9240a48b3cd452b815103622a2a803c12f200e1802921c0ff248303dc53d523f89a613cc080923d074a094c12b8751234a17843e081b70fbd48f607d823304a548a63209228a477145c7a74c25984a13ca91cc4d3210b010c84252378c861e1291acd130f1148ce321877c88ab115458952318e164672917c7070f6148b644e800f1fa647d41fe522b8b023362842c3ab16ba4212914c5170ef9489e170810304ad48961ee8e6789b215cc2874c058942399a196cc050659488e1ee83ab20d148868a9850ea43f0bb401f8256a10b0404842875116194876371879ca4370e7c2e485e2a4330c8474f521785c248561018eeaa42736ac63b5211a3aa1d4c644520f8a261e02906c5810f3d482e37c8672a41317443e05207893a19ca902c70d0b261eda901c0432359480610582e51c3547fe26d8a58a3fb0f8479a51f783c247da8fdc0db01a6093a8fcca77026547de0ea8356a3eb11e425b51f3873a29ea8f8c30104d947be10591ed89621cb27c0c2e11f0147ae170824f23d306b41ab51e78c5a18628f2c80f020d478e24285fea3c307e41a251df83320ce416551dd85ca0d5a783c2e31e0d476e3b78ba906b147662c283d90a1d475e1d287c0a3ab0b948e9c04304a221148e8c93318ed473e0f982caa39b190c14751cb8086403a8e4c7810efa18f414751c78d221e42809c043202547163208784a10b04048424bd797ae1e2a8e1c6d315e5470609f8618a37f04fc30f51bd8dd21eea8ddc69b0f11434e17590d2a37315dc3cf85290642018c16242f185e221563e38854a36f09ac1af826ca36b0dfc21a51b38eae1eba177c7c710aa0bba8d8c2f5058546be0f682289a9309f46a451ad89aa13c28d5c35b01220d5a8d4c45b19bd469e8d28359011e33228d2c093199104d62c28134a347162c3d951a185b639ca8cfc10305c2093a8cec1990ce9176e5ba878916a222d42ed84eea33712d405d85aca3333814546519784f604042e388d6a32b040446b5193816602c416351919f6e202c082518f8c2e463630e8701027d404e080901304a5462e0bb817b03d208aa842c3ab161a094c3a79084915322a427a51898202082c896886506ad22b626988aca30f2f1467e5185884642042135183817e228c6455181875604046e3517f8c32187c8bec62f07dd45ee05f82e50b5a343c3c8517986661eca8bbd0cb19f945d679a8602a2e7191c3c15171820603ec8b7c04520670eb4819516d901224b28b5c3251fc545a605b85a6a2cf173469d51658e123b4a8b1c0af067945862bd8ecaa2bf1a748aec2e70f2133360818ccca2b71abc3568022a2b3007c00e86ca9b13362430151578c82109a8aac395091a0fd28a9c3e107c629628a8c3110626008a587c79506220c4c5874c238f2a17c40538c22a29f1a8c3a1514d89a6010c45484f2a297131c2125149871a0fd28a3c6cf0e89451604d82c8a2871d6416282cb037e0c7a8a0c2c5037e0b2a89fc72516761daa0edc1db01b2061289ecba1059207c4734513b823617c289cc2e504e6040489651378b8e1b4c2ef913599c644ce5d98902a013171c8048d4ea2630ba405c835ca25f1a443c4512d91b22114895c5e122531d4412747a18f42346c671512788ae0eba892d0090bbd448e08d91218d5e1ab4133826b0146008a88fc5cb046620c288cc2eb0d3a1e2a889c5cb046622d26cbcd970d22444c6b78902a2271b6488b879b090a0f743ce91130b8a1a4439287bb1136446488ec5df22372afc49a8788a233121422d857b0965445e3488c1ca22b2a2c88751138db21a440f081d7179a4446470872696af0b6c1288b5709e1443e2428a56950b173454240e381c6265a828c58317d1038e82880e29f9b09ec7e6510d8dea18627aac21d005d31664968d2896b7156c36240e3a1ee01740718999064a08c45ad82cd1eaa316428b9107136a010c84c84d310921f44279839b075626f435a86350bdd3d564c48c651c152d6e1928231221a316428b8f55136a09e402184d317b226f40808b5a9eab0c847aa4c599c162efc1188991188e3eb44c5899309aa3162886c559131143f640490fca0cf0f1c6a150618b061e6a808c58517d1) (ReplayFast.packedGroup 6 0x185aa10cd9712f5507e3a2941d8376089aa0dc5b9019250667378748a82f354c60d931aa82b24cca09cda119bd504609c8176a81f01e401d540d8756372aa05c8b5127e1e92a04cd1518f5074e63d893511e62bcc6b4893311b21a1c2e3911d0bc21c9439383a501aa12a40e98a58a80f0414541880aa80b0724161540387ba50063718dcaa7ff4c6c9fecc1b21054fee5a193f990da1e7c3cd852703ca120c47f4ebd8b8e3af29fbc44927eb112c1f753f38c82131c28b91c5051a004c8ab8425071a313a9f8c3ab25d14fbe2698c6aa7db190428b841ca7d7119422753e989a625ba9f3c9bf138626f44db85c50d224f9626993e3a2da1e229f0c9a702022532756cead12954f7e139894aa7bb150c04d807ea7b700742b753d9935a1a444d34d65875635929ead3d513c94f5e2e285dea7ab25dc90889bea4e325ec9388976a7a7221c1fd44d789ae03ec53e53d18916118426653cf8632150c04d846f0add4f3681f8d0c914702fc4518c88a797028c18f53c98e1a1eba9e3c70f0f61424626983dd075612c48488c7ca78b07e438c5161866a00ba795c74f1e553c6e2698f1a90af0b9442b40e3848a038a06ec14701b9404e13c9012a26f19fc89b4b5789aa2d5a87bc34922c13afe3cb90f699df09149684ccd850233ba38bc6551d7d1c563458ccc8ad31c5401687168acb159400f856890af0bb442b40e3828e038a8c4c273231103763cb80dca7871a4470d4b5784622d5a87bc24521ed4b463cb805c887710ec968519584f64652963c5c7258d475613a91d49f0309cc7c050678d6e419a78fc3851e3d3b5624e8ed4998f173466352918e024a42907c75f241d493e383924ea24f0dfc89353c18ebe266a7e2c1ef1f894976073925ca77f3f8c5014c3d987a00ba9dec71115ee2f0c30e53bb96f21dca9dcc5cf07c217fa9dbc005022a37aa9dac4d326413a1674283c8a7670f7483453b1916e295a9d7c23f0eb94eb63c681b709494eae02d85aaa75324749d3cb5119bd4e965648bfea747174454153a18d1a2a329cfc0e50c394e7646082c2a5eb12c436892f4a73718142e78f34872f0e5c226539989a633da9cbc00500a14e562be8b92a19f24cc8678936a72718d45905391807a33229c7cd470eb94e3616d8bd6a71715f45f44a4d87de29329c4c2db0f154e1e08d9385850e099a9c1c0ed027d4e0631187610f054b9e2e292e6a6ff03b40a2485581ce0482179c85505e54df6775872ea6f703cc27a9379807a09ba9bbc19b0ce94dd617291391b6d396e5a88bb31cb54dce1ac835d03ae083a9b8c6f726df0ccc3d8536d8db63844397536b800a4daa7a1cf43075d4dae0728dea9cb7396c277536980120f3a041c08300754d9e4378526a6cb0eac88e53638b96034c2f053618cfe1c9a9afc5c70cfe333a61dc7630dfa30ea7d7c6ed1f5d4d7642e832aa6b71bbc3ce81e1269935d66ba876890ef21dc41c5359800e01429abc57b21a14d5668b879ca6a7003c13f80bf041612c42d588c9119620844438d6902ae3f4c2ee8cbea67b15ec269933d0a1d4d468ab9149084906c60d881b706b94d3e22e85aca69b1714300521184ea48429a5c6870b8e32cc2f09349859a03cc133534785021daa9a2c6950fb53a563698e9519c54d0e0f18a56a68313642c08c7c92570efc495533f8d9e0c843ce533d9ade22ba99dc4d31ac14ce6174878ca66f0e9c277526b840649aa99ac69904121c9a999c5ef0bea05ac3285331885219f4339532f8c461dfa996c3dd255a220a995c34501d60b2a994c4e50eb94c9e17386991ce540862449020972b30345a18b94a64b04541364c0b801e09fc605532380ce0dfc2955321928224fc6d08b7509de4c7e3c48c29873630a298ecbd523594c6e16a878aa633014c136531788f61224392531589ce014a989c20b06b90e461c8875ca6230eac986530f83620d5a986c769159e178a985c3f508414c267108ea6a60f01f416453058d0e1782981cb751cc9196629386590f354c0604792ffa14212d297ec89d09694476348911c9b4b1a046d252f5a5ea1c9297dc93311ca17fa97ccac91286324a97bc14502e94bd648288e51d4d4bce6f792f192064bbe5ba8d36a5db12c41d587252266177a975ccfb0f394ba61ee8dcaa5cf0eac88e52e5919a33f2971c4d31a794b8626c8f2924194b7e71e813e8257080409581548f872d0c5c942378f8608da96ec39b0bdd4b6e2bd8d00a5b3178c3a88252a5af10948a48426a5ab009c969c81b02654b4635683bd0ce6126c1cc52cf84722614966c2d513054b2e1128744a4fb189c93e52c9860208e4161522f8ec648ba963c67f0cbd4b164a387d306ad4b0e0528c512583001c02952bf833619e295bc26b04ce028c95b52bd8472099c95dc2fd05fe008a95cc23b04d6099c2f885f3014611c495bc1cd00454ad62bd879b0a1e121c1f252b383321c3c33a52b183320b0c0fc86749703075c5c04b4f8c622d3a957c759058a0b2c05381bf00454ab65888c0d21c6143c376874f09b645d2871cb11181a438a955c28b00254aa628c92a780261082952c2892547322c4b352a1907e251294fc20b0ee22cec393529d9b2e266a94dc473014e008a94cc86f0a4e0b5c3cf8483011607943f087eb14ae20143e0838900ce08d445a52978aee1da448d89251ab235845a188cd075a))))) (q (q (q (ReplayFast.packedGroup 6 0x56cea308ea6ab6328c450e8a252b521b8c8b355af941a27744f788ad144556b65188a1d29c62892ad5d577128556a650e83dd13ad569e5178a371452285c505867f0bbe56965f18cc29ba3374450885cd141d568e46c85df131d56860a180f0ab37566c5165599ab3228bc51b8a331452282cacfc769168a330aaccd5992b361da448e891b16a22d0cace879d17962b6aaceccdf13dd566e5138da513d556664f48d611459564e5188a070af6564aacbc57b14115656512895f142628b48cb897aab0b0444ac255939462289450985c70f3e2f8c2ef55918da63942ac7ca2926be285aac6c57b1401562e3b2875cab132afc4919484ab0f171c986558581e2183c3ae5583945e28dc5148383142d56064f189ef13ce0e0c4f4557f9402281493b8a08aafb35846d28a26aaf725dc4be897b12f24c244b65579924655de6b49575930e26544c989911bde2632ab8d571146555ce48e948497931d8c5e45571945e271c5148a1704ee49daab7c40f2adb11a41e4556b8cfa1e22ab4c0232acf110c76b5565847219d43538e6f288f4aeca2355638cfe171c892556187ba134c1fd888b10752cfe9a68b3f0ed5557e12082caaabb046c143826eaab723bc4715559825e555e3738600a79b17349e65555844a18b40bc555387562ecc5a88cb109af2c3427a84d709dd55460668374aa9f0c4435e8794a3e308e48f8554daa0609b2aa5c7490e86079c0dd8639044d50460869410aa9309dc6898a62aa6b1444a9a5547aa061d72aa2c6170c3e189c09f5543821e2beaaa0cd6911121c9461483faaa7f045c137553d8c4e1862a9dc06514f554e61408f8aaa6f07d409f55358c4a5192a99cd4f0cfe44d2a98c2db2712366c156552f8fb654b63ff8066aa571c143d8552985b6395aa93c5051d560142a92c58f0f5d479e37e91e6aa47112c3394b57808626745ab89c6aa430b941ac551f844654767708374aa3707ac3a44ae5893a02cc572551995060e740235029817240a2a8bc74b0e86071c11355158dfa1ed2a89c44b28e554461058e1a85a70b4c775550f861203325d4cba9217d47d61fe91f5080154360098424965f0a140078b2eaa17070c1145509891a0fbaa83c11d256e17d2a82c0ed01d205d2a81c23d2a0308ec00554ff89a633caa7ec47329fa0dd4050802303820b1c1618e25015209042a48080a9fb11cc0e38023013649a416281e7047e08a4352819ea37b0a341b88373043e028401150018dd646f27bdd1a920010d4e19b87b0869b1b8c7bd434b8af653f43c6834b0ede246c4928b43119a0d345e5434b8af60d2c1a98d39179553f62bd8933125a24dc5d58b43119a1dbc5e5834f0b4d476e14180bf23b553ee33d94f991a63f12a7bc4e700152ef61ab8bbd049d53d61818e6ca9e70a0c4c254ef85062702a6ecc6329ba53baa78c5150c8236d2a77c79529db15848a84f7387563dcc66d4b4d9a9e2d3448954eb8512483aa74c30b0eb2099c3ca81cb08e61b1aa73c7610c5e1dfaa72c10f0be5538e3718d7b197953862ad8e6ea9bf043413354dd8d7645425c2c8fd0b8a2e127bbc6191eee1872a6dc1150be9536648e891b16ea2d0c7ac90dd0dbe418286ed0d50f764372a6bc703005d5356009841e832f065c01754d38166163c8b054d18b321edaa67c75b02220c4413654cd8b9a2942a65c61f0c3218941f754c98e261ec2a63c2c9015e0202a62c2f905ee008aa61c625187953062178a8c95432bd433a8aa1039a119c36654bf860637eaa5ec29704cd52ee2e38cb30d0e34caa5cc3dd19e54c3e0db930ea3d306cc8f454b78102008c0578303031e0b0aa5ac49d005d52ce138826b1df952c637c86fb005d52be37c802ea95b06dc177525585920b0c0579254a957134c52854a993fa483451b54a7925a2d0c1a48ec99d92266aa52c5510a9a008aa51c23104ee2942982c5c7260952860e48124a93f45443ca81cb04d952762ca802e9f03326c54582331f01526e34392e6a93337ec3645497823644ec2f98471256d52563ab94648997170c23584caa9272cd49065491814e0c6aa47c1cd039609ba97fc5a5214a4bfaa46c62f254d522e5338674a9130c0c47654879c2e1c92a42c769132d39c60598e70a9071d64a40c61d0c2e51fe0fb813e90fb4c343b4874f0b8a0e242e4891b10fa2d0c60692b4a8fb155ca3dc55b004551e63d18cfb269951de2b98cf0a8eb1dbc4cb54738cf219cc0f9819ca17b082485e54718f5219caa37c1f1033951b64c5946b8aa615548a88fc2a8d3029413454678d6a38546115465878a17bc2f98eab28c711cc0e58022a8c32b244a186d91925517e3af8780a46f0a3491b545d89260e4c226545b8012111c0cf54598886515e2a58022a8ab1d843188618a8a708fc00554518e261eda94bcd5909aa1b6494b544f8c421862a26c3212419512e1d583faa893189430c544780ea0b22a22c6e312f12f165e28bca902b041409988151015510e28d841ca883019c295543f8b1e2b42a1ec6450e9950ee10b8748a873171c5285437866e4582a1ac0a5007550ce33e84a10e8550c62bd8abb09a6250449f89451b4222c45ba88cd19be332428787890f1a49241d6809307c61a7497f542f8e961d14250867d219616929a8d351285b05b4009542b89161372a14c6710a85509e2698da6a84b031c017542387de) (ReplayFast.packedGroup 6 0x538caee814b261941660f581f90ae20c843a4962f0f124164b2c56db8632313c00396d52db313942a156559ba21e24499892d11b22d0c76085df2ba61e72b0ac0072daa1394190854301661eb43d585930b162f0c017861f03d60cd46e887492c5e5b643239655142e585451756d9ac5e566c525891d2daf2ecc5ba87890f7d5b5604d80af00fd5b4e1dc800aada34aec13656cf91ca2ffab66c6410c5e1c72b65c449005d5b263dd86970fb55b1e0598ed5005d5b1650a8a352c9b28ccb268a1ead8725047a555d191b25742ac4ca152b12178ab60d30d131d5afe0fc8672ad6715c4b598b9111425af666f8988ad7733ec90e511184161b443409110aa5326bc5138a33145a54a44be56b994562774518930914455a9636996a4a34326cc51b896513025a6413d91a0ad6f2c1c683c23d1a0d2cae51389d9143e25842e686e307ba003c5954b2d946a27744b2898114460f74642800f16594ece4ea895d2766286a793d21d135208c416d8f2727115ad6b58899aad6728ac51b89dd1462288c9798a0cad63259cb57cebf13055ab677f96a6ad575aac51b434d89a60d32b55ca2b146a31cc51856a985b608c46a4502ba0562602231c463071e0f22b53c9af146a3afc4be56a5923a246c5ba8b430f3a26cc5158a312a522602b51c9b1146e3afc4bf56a1945627745188a2307ba134c2e686d11a755a7e024803aad3b28d451389d9143e48741ee8cfb198d5a6e4d5868113595a665158681146155e6abc8998ad2f26d44df8ea713855a5611882cf05595a4e4f589af144e287c4be823109a61734794921cad2327bc4d98a2b1392288c4c08a35046209dc2e694aaad1f01744d9568d859e3522b45c9c1243a26fab44c02d06795a1e2b8839b0b3a002c24e8499091e0edc1dd80232cbe4424adf56838ae25a0ab42c7490c915a0e1cd965aad030e3c005567fac9e0d1ab3ed3e112d13e964e88a1114023e945094bb5976a3f4ab3dd5d52c96572ab3cc9ab134e26944d6857b07055116a228976a80728545138a3313b2287c3439402acef1b8c3d2905d128159d63438e72ace701340055671880e59ba874c9a7137a28644ac8a0121d2420ab37c38d07dd59b649189350ed24c6c4e2566b945255c63718a20aa63259c6eb8a452cd255c47579530acd326ac4d389af24ee26b2b33c41108d21322b32c589005d598e09181ceacc301f4005565f8c621d848df4a45948a265ab0bca2b14623b0451189dd11aa2c4475355ddac2e3b043cf894117561dacaee55a7942e28a42e395a6a6cb28644f78a2b13ba28dc51885c726c959762b8965bab961e7c4a0893f17562dd43b48a15144e31ec5195659946a30d4b2bca19145632b4518561180625842b2ac75d045e4f9c4c785df224a2afcaf789352635566e4f58a3309a6566a3dfca1714521efc51756539d5e1e2ab28c0292c9f00b42ce564d9b2e28b2b25cc2d2c4d592638b898e9d833b0451b5647936225fc4e388fd12c55916208846907a10f36203838d0799590e2f59636ac8326f4172897497c72f8c9825601930a260c4c9894b05aa5802b1fc9db145228849848a2eac7b082c4de563b87de3b6ab17ceaf2c5e285ab1cc78b134e0b6c4ba5637847e07d4b1ac19501e158ce19d802eac6315c46e8899b131e1e7c4a088d90bbe3abcb17ca290cfe28bab16ca4b132d58ae92f899aa26f287450d9137137d58a602e8eff135d589e3cf879d2b6e1b64adc56259bae3c0c12880431311588e4d78d49134158860fc81f10ce9587e4cd879f12822eac77f8961135e03744be561d80ba260ab0dc965146e286451189b314562724518820b0da20b549e1442d9ba25754986842cabab575451a5619a6362722216c42d1431585e46a8abf1686248c3cf876b146958562ef88df0fa626144c690bf1295584eb06805d1366269c4d48d971359584604b807e834300740d055b38c6a18f402e899f136626a44d589a52b6626b2b07c97712e626044bd94612c11583602e89b09943288c65089dcac17285c5178cad1451329e2588ca691c323846f7560992ee25e4753896cac0f1d8c30f960581da1d72b01c2312999580610586d10d02386a612cc250ed157fe2e68600abfb280c4d489bf1ebe25daafdc9ad138625ec7f18a06abf3134c4c455f789a627a2afac9e70b9a2792af9c9e9171625eaaf8c05d2bdf134c4d055ed8ed2289aaf5c8d911ca579caf255e9805a00ac1a255e79ba25782af2ca11141e2744af1c3dd198d57862f187172bbf25e4080895cabbb289c50a8ebd1465576e1b2874897332e64aecca27142a28cc504930517c62f2a5cccee71731575e3439194abab289c50a8a1f146648745f18716ab9728d451b8769159e3b02216cdd12b96574c986842d144d574e50886e3141d57462f1898eab9f28d46b089eeab9b1da450f55c7ab8e2602ae5c79d128223645d585e30ed22852ae4d30d142d571e51a89651432040498655c5844e1d229ccca1f13ca4e644bb55bfab7e56d2ae1c28b29bd56d64ed95b5145d56fe6e88eaf280256fc84e894111b223942ef8a11141e3a9c4e855c18516099aadfca0d13ba28ac5118ec1226637baa00ceaf146228745128a132b525002addd5b72b7656f651b857b141556ee4cd95b91b2e5632adcc57b140556de518857b140d3e167c290beab6b28dc5148a0b1442)) (q (ReplayFast.packedGroup 6 0x385e99d89ec969348744f24419814a029c1364363829617ac1b18545078a140ca598b491c2e188c19f84192b65385e2a785450a060f1423783212c52194419f970b2d4a385ab27c02b2c9d5a96b2596b8ac53153c2a285030bd611bc1908627067e5b6c02e9629135626c44d696a513655b6eb5b9501236d2d26a5983630a06052c2a284df0bd611bc19086390c4218d45a4833f2d6e46dcb6a823b2d7d2d2602e89ab135226bc4a689b312d21b8c13d8b48a9670d8c2a884df2a6252ccb6d875f0eba36542a18dcd092e1ebab6dd6db294a153c281814b078a151426f85eb08de1944b6e970b2af3385ca94d5790ed1385e5138a331412276450f8a2d2a52385c6f75609ac1225eab87ca2913b628847538a2eae172c1caae56ddaa620c8419e81f103d6073c16696df132d5b6e26f95310ec65b6c19a8bc92db95b6e19e969183f21ebaa59c14b06c6137ca98854f294a140c2a885450bd618e431a94b32cce12443a0802d09161ebc19e85430eb201fc8db8005034a073c16689971dfa5b6c4cc54b3a94a137ca5983352dc25b72a59c4df2a62546c19e4363829617ac237832118a249bc84d84110c4a18fc31b8363296615246259690ae135a9cb83c05d2e072684af78d60ad232c3cb4896271282251c5d587d321d626bc4b08a2d2deb27147bc897ca96711bc19f94b3014a15bcb6696b5160e099c0199500ad9b0d9c2e154b3867e5ad420cd1b70832540298ac9a113de3afc4b7436388de426c1b188ed18960e6c98a899709a235844c45315aa620c8419e802d03e207ac6e681cf0a860b348a8806312ce375cb1182ad109e55ca5b3cb6719bd2ea66b089e913c2254c4db887d85062ea21b1c46f21365b342a5887d262a54c4b0885431b9a125c016833d0b861ebc1b383630eb2099c02a487d88de5b342a5802307362664b7a875b132e52cc3b596db123a0b345a8826d10f95bd6a98839b13325bd419e85c306ce0da41b1826f039e0694077899729663bfcb6d891d16a221f2b7ad531005a07c40f583351b9a073c2a182cd062e01fc01b96db04e209aab6dc78d173224cab66c46f073615bcacd80a50136029c4cc8769123a2d445ba878d10fa09b43ad823b047a5afeb40854290fb337c4b382db1341106611e91b68297052c20c85312d7e02cc1a380b3156110660a5839b08325b6c26f85450a06153ca5283b72dea5c1c43e86470c5e5c0c0158029015e5b34796800b007608f4b09487d8a8a153ca5284df07ee0c84b81802b005202bcb84800b007608f4b8586332d4e01744d389a52cfa21f44d9570bae161da4b86ca15143e1714b0a570b9332246c5a1891d16ea1e24b1393d9125228c2b84cf2d0e3a18cc3048eb52c393a660c88e99005d5c1e2a284df0c8218ac32287652e025872b81d621068d5bd60a584192db60edc2818411082a11bc8789703066e0cd454796f4ae07137cb81875f0c8e5bac3c057059d52002a6cdcd291b360aaab81d4a50a9e151426f83212df21ea48ed97019d525bf675a800aa3b75bf44d88a0b138e28cc4bf82cf23b55bf6b7e89a5133a26bc4b496ff85ca476ab7ed6fb0f1a2dd4ab956fb85b60b544b556f99e5a1ebc3ac94710a725bde01d800aadeb3a1c01756f38b8a4472b3ccf031d622712a3ac9a7171226f25cccbab28e91066237967907a1052e0a5854508322e64b3fc0b32cfd5bc65838268addf58bcac18789126624b446c8b430f3e3b02a8dc1f92a355bb6088800aadcf250447295e49733052c20c84df173254c41a3567989be42dcb3c83ca99a301744d589a7136226bcb3e868719a12e660a584df005a37345cc9679800e5962ad1d6552b692e660a58545005a599c6e6802908de137c2a884fd083252942a7839b07962e6432086470c5e0cfcad187770a8601fc4879612ab472edcb094b9983f200a426f83212b960cfcad18dd10c5618ccb1796790a86564c02e807f2d6e243c0798271173255fe2bd957eab474424b7244198296153c2a2841901661eb43d585932ce22f0cb33802f2dce07ac3a4839b133258bc3c495a312655bae3ae96eb1d520a3ab75c00b04760a3ab74cc351d755b9e30f8dd08833052c26f8419000e5b8e1c796588833052c26f9531294a153c2a8846f07360f2c203841108325b74b71875f0f5e125c2a18e1300fd5b8e19e96e12dca374438886332dc55b96b0a8c6d2daf58bcb6b56e38ec6581c8df56e18e064422b6fc769123a2dd43c68a0b23b6271ab6ed531005d5966b6a8542aa6300ac05787bf9b9a150a20cc14b08221064a52854f0aa2137c1cd802d005207e40fa81f103d60cd46e6854300c601fc70983210ec61d7c3a48dd10c9654c408b81cf02e20b3413887bf2c2b2854519911d14591efeb178a4b1ce624745d987be829711bc18c8c4f000e1394b6a814b2c2a150ab27c02d068d5856b0a80b3068e02cc2a4964eac2b139400480070f56569ead38794abbb1dbc48e8bb316a2178c66f89e2ab4f45446c254e393c64cec50a513791ba2afc3e8892318431da41e6ccdf13d5052e23783d1189e59141e6831906420e6cb0a96db0166052c017965d0b12190431795a72c5e59520a5c5710642052c320862f1336374489b8a2f0f7e30845105137ac5e0c84b2a505992b644dc507414b8ae20c8482c8a17145228dc51995830b8e18ac3228a2112c6) (q (ReplayFast.packedGroup 6 0xc84b6f82cd15361d74b9787ab2cce1d042459727039d5cbe199875d0f52552c07896d0ad972e640a5833306760ce4a52854f0a06137c237839b21e20f2c208972f03925b2cb9d97370c96048c11f8aaeae77072411c9739822e5ce2b65c6452d9608e4b9cc29704d15cbe6d4972eae6f18ccb9a9733805e3a1e2c9870d1d0d5b46b3082c8ad9718ac32289992da2064c37b96cb0ced5cbe19d83392e5e5ccc319973503262a3c33a57359ba25b92b99c3330672192cb98c22d2e3a2abab97c62b0c8a2664b68972d83265cae37b8674ada3265c793c769123a2eccaf3898e9b5308e4b684b99a4de052c237839b189e31442f584110c4a18fc31b8b991b52152c0118f272e2b58840c986750cf25666224871c9e4f15241908f27132e266477f891d12362d445ba8b432c522e2c5a44f27a57a5c54b6682969b53313c237839b1b523c9c26884e70a6a5664b94d2bf001556661908d9b2b315b1e0f88331005d3c9e79396212b665b1c22486792e4f0afc2a156c7ac421c7433a82bb2b153c9e6cd83210ade266400e80a1014e3c9c19782292cb30a541bc552193261a044ca4f27ae3e3bfc48e891b16ea2d0cb14878918ee5a2cb4c4da988de08e420c8b0f0add2e666278c510c6e18fc31284110bd649bc0a5846f06720ccc1168b991e4e152c01181932e3a19d433c87a91b513c9e19c8333045a3c9cb2c95210a6a4afc553565991da52240c981ceaa430cec19c856f00ea59625ccc46f1732162c2a4833306425b1c2e180b713325c7c77e8eff123a249c5ba87d32c525484b92c9c12e4734dc4e1571f944e258450f8a2d138a25f434086d124015c7615d82b3039d5b1e199829725792e665cc8c4ead4f063c0054b9986660c841cd8b991b3723b45d4c30320492e664cc959b0ed22ea448e95f706872dd469b8992829711bc0a585eb068658845cc96a71b3618f484d84df0a8a140c19f971d2c395a9e00496c706c5366e5cc8343029658846cd84df0a6a314433986250c6e593c38e4d9bad4e15146cd56a79732052c1cd8c510c4a18fc31b87652a8e4c5499d96a6ab6714c4339849d0e3949be27e926e9b372e640a585eb0642366c281854f067e5c74b0e86270c7256ccab98b752e3e25045d58769275228cab8fd71f2c4e26cab8fcd2913315c76aa38759236d56ce4c0964b12f9366e1cd8c510c4a18fc31b97132e112e661a1814b2c4217ac2378f2706c62e6431a863d21361d7c26f85510a9e52943ae822f2b66366c19b967e9b370c8418b822d039e05f44b3898313325bec6cd55b38ebe551a793c5310f5a19ca5ccc343029617ac237839b06c63c9c2a585450a92008c628926f082218fc5cc84e70a6a19e40c8800a97335884b8e971f066e2e644cc53a9935e34a44be4b99acf22e6449995b31dfe5c0c9d49721971226dab8fd6212cfe1d74b659470ae3b55e419e8b072d9a5be6133826f047a014aabcc0ab0b853c9e1a183632c423c9c26f85510a9e55e48ed83372cfe1d74a388449286d5bd65bc8768acff3654b2c51db8642476aabcc34306c63c9ca52850309be551c3d496f886c713941b14f278686052cb1085eb08de314431f86371e4e59fc29a86730e1a55e4b75c337005d59feb10846f2af20cdc625856f2ce3026cb2cd6cb0a8555e6190839b2cf22e6443295791342254c4f489b71ef225baabcd67917322194afd93a91dfe26bcb7a89609e4f3c9caa3875b0a6a106433c856f004606fc5944f278eb21064a35856e86c7001c22596588687052c2f5846f06420e6c1b180b32af20ee41df9671068618d4311863d2cfe16242a58549005e008c0f881eb039e3c9c583833eadb7259484c8980868759c40a59579077e0ee41b180b308de0e6cb7596db0a9216740168c4b06855b6e05983212e3a1944b6d969d2d720cfc1a3964b050e2c1c0f585b306f158962c485b12c495c76059964f068e16740fc81eb0b621d228c3d717146a27645168a09230e1e7ab8bc76912362d0c3cf89dd141a340451856ebace2052cabc83bf06c617ac237839b0c42189cb7591a10a925c22b75c0b3067e593c1a38b070b3a07c40f581cf28ad59c60a59579077e0ee41c68009000e0d8c059852f0ae217ac237839b0b161eb43d585930eba2f0c01796670486187ca8d8b0f0ade0294053826f2ce218f44c4899909a6337c45088a71b42303444489330a1e4ecc3c486812b5159c6138959b2c3f2d9c4c45579aaf2587c2a2967f06c555e6b0f854f09fa052c1e2854506c602cc29787ad0f56164c3ae96711786599c30f95790c7a1e048b096eaaaf31eacb8b97192af15c6e3b4891d12462dd4564970f2d375a94b4d8788ae333aa4a80571781665896a8d802eac3f0d8c0a585eb08de314484d86250c7e18dcb1285710642587cb8ac52f2e27540cac5571189a627b2b12c52f07361eac3ae97111896409458782cd12ce55cc421962529655c46acd97030ed224745a88b752a065a94b71ccdf13d90d8e1b1800709ca5b8a793d6a3262a5c4466f88a11b422d0c58889332c125a9479389aaae2328ac51896dd89a636925a4c9e7169227bab6dd69d18de5c0c70b96a59a5258a64bd8d3712f14686b5391a12e063afc99d896eab6726bc4be82db115152ce4f589af144e287c4be84d319be17341188aa8915327ac4d7896112fa010c13c82311151) (ReplayFast.packedGroup 6 0x11bc1cd83d10c8218bc27295d12c620c849499186ac87162424f5187ac5e461ab18c32111da008c03a96310a8557462728ab10ebe59725cbc2b3029611bc2168b972c8617ac311863d2136137ca5295d12e29590e5cb846f056610b40a590f1079e0f2ca5284110c5e590cb8a4bef97de002ab21c33906765cca5cbc46f056610b40a58b970bd618f484d84df0a065294a9895d12c860d1417b8a9b2caa14e4b3d565589be188c54d94a5068a0bdc2a2863b099e0fc4b2a85332cf70b240c796f6acab15a4a94564382960acc237842d172e17ac31e909b09be5294ae885452c85589615e8542aba30ce4199875f045a5b2a5cbc46f056610b40a5839b079e0f2c26f85450a9e5294323862f172e3744b1783212dae24fcb139655146d461eb2a8998972f0ce4199875f045a5b2c3ae87bf84725cea216c6350c820f2a159c14b085a366c3df842d077e0ee42f5814b09ca52d4a98838d071e11bc1cd9625230e152c01196ef2b362e5c3b2875d057a0acc2a195f32cc92e5e003854b004613941908627172e57cc01785892cf6150c25082bd26325742b3dc5890a86127c15e967aabe707c40f581ce972f0c8415b92bb0a863bf477f8571172e592aae8cefd1dfe592c48e892312362d444448b430f3a574436995f2addf152c272800706662ac42a182b7057a2abc98c957b2e5e292c48e892317562dd4564970f23a25c92b6fc6811385461e27283210ade01d42a185711562461ab12c42d0bd6052c3df84e5296a54c41c6838f08de5b7c2a580232c4a55fe2728543057e0adc0e787412afd5b7e216862108de052c3df838f071a1394a5a9531077e5b7c31c83b90bd60c842b78075014a150c6d4857113361e7c4a08bab1dfe5a72b6fc4e506722e64017848f097e58562a1809b0add10b60a587bf09ca52d4a98838d071e11bc190839b085a5b7c2a2854f076e58bc26786492c2a5bbcae595c90ed224742bd8b750f12282aa5ac38f09ca19e4b108a4f057e150c05994b4adbf10b41cd96c1a26e5b044f189e9195a279ab60d13729c64cec5138cad145959ee304875cac2b0ce401785930e22127aae4ca15144e171cb0a55898bbe2afc5d9893512061c9c5178c7b14492ac619c8ab0885b1efc1c7814b085a5294b2687bf085a0edca52854f071a0e3c272814b06420e6ca9895892b925a0c3b2965d8a86576615e875cab9310b42a7839b02961efc1c7838d0a8a52941db84e52a625624190862d2b920cbc17b8223005e1bfcae596832cb6150c24f82bf0942073c07995d90ed2248c44495d12b0e5632ae8c95d1fa62752ae4cf2706895626272833906662e640178741091e2f242a1864f1ba20afc15b81cf01e6045cac494afab9257449868933137a31dc4ba442d8f7e0e3c0a5842d11da52bcb26c1930cf152be216814b11da11bc1e8862b2c8a1efc1c6838f09ca0e6ca988c4706062e641a281f103d6073c07989971ba25b02216c46f07a218ac0a587bf071e0e34b228b9909ca0c841cd94af279e150c2a5807b057e0adc0118a7f2afe03cc216564b96ce27baabfc1cf2a361ce4a94c49f005d52be0a587bf071e0e34b228b99073602cca949621295e293aa94c3212cb92e6619c833b005e164c381849e8f7f052c2378321173215142a794a52a521efc74c957f078a189cb8a972f2c965aaaabfcb990a8a54a42a7846f0f7e3a64a52850302960c841cd83cb0c6655fc19882f7043e59ec0c981cf02d6564e92b83789a5f28645188d2f146d55fe2a7854506425cc4abf964b2c9a2852abfca0d146a272451b96ff13013a6631c864507951efe5cc854f0a8a54a4281814b08de0c843df8e99065e0cc4abf85eb078a36a432895932d565b7c51389d9145a282451997178da61a0472856df9dfe5c5c48d95b716861e7436996638af62812abfd52902963a645cc94a505ee0cc419787bf0a9e140c2a283210736192cabf95939d1200baabfd62f2dde572cb7295932cc641c477e957eacc708e413482712afd3a663df9529173252942a284df029611bc74c85eb078a1944b318193246219d411686092d975c743ae5663ac860d14a98c0b32a61590e01680292c86167469a800a9d3311bc0a58b990a065294a9485450a9e1efcb6f84df06420e6c3258e99032619d430495d595361d7274cd5cb2c5e259cb779593148a55fa3dfcb990a9e54a4a5281a70a06052c23783211d3217ac3108da90f7e0bdc11181cf0326266c4cb8eff123a246c5ba8b4313321e745d187890f1a511417689930d1a1bac54647bf9732052c74c85eb0c421514a9494a509be3c9c1a28765005601ec05997370f7d3c9e01696672a353a665cc854f2a525294281814b08de0c841cd83cb0c565cf4197833105ee088c74c82392d953a664cc8f2703263a64b314f279e4e5752b9ec46f079618ac20895291732529428184df0296546cb988765068a02cca98875d2e6e5cee11f8122ae6f064c3ae86750e725c72b98d4a52dbf08e495d96cb9b5206f408896d0aa532e642a78545029611bc19c833b2d960f14b6f86270c72133c1f897332a525cbe51389d9143e28b45198d371a3e3a9ab6fcb992d960f142f5814b06660ce4a5284df2dbe5cc432856df82962e64b6585450666140c23785eb1b52153ca5284df2dbe27144be8a3324f655cab6fc14b067218840a185eb0666)))) (q (q (ReplayFast.packedGroup 6 0x605cb655819936628d45158a2312ca5fa44c0823104f65332c0bc6e32fdd60563408726b02709ac1b5826cb0232c1c9c2580f807a09b2c06c94130172eac525580994c225a2c03c769300b2d14765450d8a1a3432c01d6251b0d600672889a4afff26b475f897aaffb26ac75f8978aff7222c48557f99336382c4c157f1935e5fc4b4e57f7946a28ac51187690b9a248c5648ca0afeb1e6c4c897f38dc6264aae7d7e92b9d5fc619289c4afdf26a419289beafdb5cec76257ebab2e28d2b5cd6b914695fa626989eeafcf5e4c3cd57e58b720dd2bf1c9410f395f86aa58674afbf5d5c6a98c9313495f76385802eafb73afc4b357d9aa0652f2bebcd5313055f5604a8d94afa708540e752078892481abe8c3252f9f15ec4d257cd930209dc4e44fff9ffe270abe5cc9313195f26be3979313355f1e3cd899aaf8b17448a9409981323652855ca1b13aa3c4485557c3933e26946b389a8af8325b44b98d6712ed5efe00a829302e15ef649188892f462652bddc9e1171625cabdcc2af055a07740c357b789620f7466f8b5307f55ed61ee8604af671da449188892f455ec666f896eaf5f5ab401157ad85ca2672bd5c9972f53261c4ca89912612264abd1c987131a12c4bd157998f665e643d84291aa020a42bd3c9872f4b31f44c857a3930e42ac4c857a193ca31f44e5579f807649660519258af3b01cc005579b80863092bccc70f15655e5e851802eaf2b3734bb185930f69243eb3d890eac47588c4b4563dac7a2562bb2c02f1db6002ab89c91b14953b267648982ae1b246c5a18ec4ad670a5c486490fad66243aac2c28704d5243eae8890ea4b7278cbb289eca14719cc0f98678921f5c4c1cd925b2b0a5c342b8890f2d8a1da448e90a3176634bcbc9c9910db22652851c91d12362ecc5a1879b1a5f28648518d2eaf1b0634bc6800a9d0f5ab4017490fae26243c92d95850c925c3420384111d0e313c2ca94a52f2314c4017978f8e1e3bcabc6c13701e15e0ebb0800aaf0327b45c5897eae1b5c4c92d95852e1a5b1432493cf0782140ca5297832a065e02bc1d6c52f0628bc5108a0b146e1b642bd8d56af17042c07857899362383451b578780521c72b86d71324b6561432493cf0782052c1cd8503294a5c343d987592f025e164cc970d2f071da448e8b752eed5e0608b826d16120b34bbfca4b2efb2474bbdcb752ef31e344cc5777aeea24a46bc89a6aeeb26b4694897aad5b1c3c0c68674ab0b18cc6f6525b921e5c4c0a5839b0c96313c28194a5245e192cb569585001608f475486090cea06fc92d4e358ec638d2b56d6ad2d46017448e93d9134e59f45d985e4921f5acc4875639ac5e1da448e8bb316ea582c2ef9638acd31c4c09d861e921f5c4c1cd9669121d5dce08b8266aee32644bb7c9992edb263cbb5cd9713295da66cb89c2aecf08641b8576593d2365c4f25753ae821da2b34c46f079618ccb9a490fae260e6cb348c4f0a065294ae8890f00ba5a8c4d389ab135a171c88e490f8c965614ae4800b121e09c4b9b5585847656140889752aec7125c6e65753837e09b2b34d7130ca6101c325839b0ec657243ae97530e261c445598dcd0a8600dc005823b2cd15d4e3b195c90eba581c005823d2cd33bf477f96692d4b24745ba96a513315c4eb599712ae7715ec4c6571387365cec23795d107963a64315971300ba26bc4d3894d2cfa25a44d4827b2ea55d860cb8674aebf064433c575d92621d22ba6c06f00f25d32badcf031b0d5d662bd8d86aeaf2724baacc9313755d4e3b58acf166d5d36ba68022aea342dc32786f50ce55ceeb9d846f21e20f2c2088e870dee313ca5297510b2a14c4779802eaea35cec0a5974f8dee1ed2ba6cf2d00155d2eb08826c8097012c0055749944231f44ed57479bae259aba2ca052d962f2aba1c10112955ceeb3d973aae6f5cdc3b55741923a5cfe5d99730ae7b3b9c3b54a45948a259ab9dc39b2e753b0650c8a2b146e3b045298c7aae635cc44c7573b932e1da4b9bc91d1766263c4cc973193263b9475d571d934e0c944de56ff92b626a40718976addf26c419289c6ad9726ac19289c0ad67137c6275687820225fab3dc54f189d59b610e8748acab38941ba55d18a8a313aabfc6870e2e3c9e55f89232cda1da44d74ded88de0f2a5cbca1713b6288451983dd29e637b2558d4750f1a31ec6f442b39dfe265a0a5c39b064211bc0a582b3172e13941c7838d296a54c455885eb07720efc31a86232ba215a4793801d2afe00bc1a28e4105ee15bc2c48543093e0afc25081cf03fa266cb12879d19f65952b12d6250db21b4c50d56558f3a250c6b4872d143a275c6008a24ac4b28743718a24ab47582468f9628aaff0c84af982cd056e0c0c2a1857113321e34496918796863d2a793c4e5064223b401180750a965acc2a14ab182962e5ca5a84e52a620e341c7800905660c841cd91870a8a153c1db8ab12c5e5744793802f2b461d84b2f875d093a5892793d62f064207e40fa90312b452ac60a582b3172e13948c394a50a061514a5a9531071a0e3c004864315623c9c1a282f72afe1efc0919631851209a2abfd187294a052c1598b9709ca52d4a98838f071a2ac42a28f27068a153c2a88009000e5a1cabf4b998f7e5c72558c33917322ac45718491005d461e0a58b97296a1394a98838f0566) (ReplayFast.packedGroup 6 0x4f4017460f8c1e002cc3dc18f01e161e66a7894a9a075c3c681978096a74ecc5a9981e9a671a046998e5697e7359c5f9970eb0ef057c0fd5687ad0e258a8cbca1712c625fc8cb8a28b0eb61d45189871139161d636991d1138561ce4778660b0e30b9472b586f8dc631d66498c74a62728944e0931312b961ae0cd82ca9c6f0a440a5823930d611bc28194a5257638dc6d4532d93aa286c4ae932d276561b6ba98a172b0e28a2c35c2910472052c2378c4f257617ac5d0826d083201f402953a5946628dc5108a2913b64e943b458699ba258bcc3285df157e2ecc49a89030f22258c5108a2f1452271cc33c6d119c561966e8962f141e284c4ac89bd14221b4410596d72345618e38b8a531965607651389c112ba0a04c0e5857942a25644de95d330ad61869ad8a8cb0bf2394542585d928224fc4728b752e1e32f472b8a1cb0b728dc5118a3112ca272451596990da25442c2cc6d3132958d6b1a802eb0af0a046c3585584720bd498c57d98dee55a2b51c67321461c72148cbc52cf62f1414897d92d45614e02e97fd2ffe269c4a68969133a1b4ca9956a385225a8c237842cae034384bef97451d961b8cadc56a3978a37b414886472de6614c5e2961305225a8c28194a52e025c663ac87772e32072413456499b2e269a870c9991282251c46c87d32c924382c29cbc52ba161464ca894b1ef22612c27c9832c4a3834b57c941132242ae44388e5131a42ac66395a9110e5e8ab50d6a113dd2f1614885eb2de62f14281984f0c6a151431e89672d5e5a3ac27d7192e03137cb8057198eb21ddc13555abab6a266cb1295ab2fbd5bce14897192de6188cbecc62f1bd95c66148854f0f2a11bc62788ed0392426a859c9832e32284c4af90b312f55c664948ead9266211475656f38522052cb8c97d92de56136507895b137e23f44bb583794a6177abecc75f0f665f0e3d885950b265ede382802eade726641cd8991132a5bcc4c757979d6a59cab8cc2912d465c644cc89830ebe17ac1e397b702961ecc2c985950c7618d43d385312f2e5f0a4ffca0312ee27fc84957c392ce34a4abbd57712695ede5db8289160e1404137571985225a8c3af84df0eba18f431a85eb02965c6418b94a52f6e26644ca89912f86090c01b85430b2a164c01796ad2c015f0ebaf9600af6f14c43db97630e1e19c411681cead472f146275501820249be2698dc6a347240c3934bc5852218ec628490f933e26944d489a12f6e26b23d3c75f23450a46148839b132e153cc1b429188de243c2f582910c4218943138c510a0615143d3926f135e2f14a80805c978b27645168a09096228d44d789c5064a2f1296dc7d31ef12f165048bc5249149be3d3890f052218843128c510a8a140c313846f0bd649bcbe1805d2d1e267c4d292db135949be31086272d46151431390b50ed224745ba8d2b2fb11e9e0a587a70521439e38389108f4f1d8c3d987b10b2a164c389802e85231e9c237890f0bd649bc31b863918a2140c2a2829121ce26bac25ccbd144d439e5048961146a28cc02e9501138a2e248738938aa035adca808b08a7fb4ff45c442918a8a52940d38769123a246c4928b751686233414897c300ba5a3c4cf89b1134a26a43c68c930af660fe37784a485231da448e8b75052242d64d88a3712c6271c85a8a0aa4df49bc4cb554d9712306c6a9526f8f4e11bc48785eb073649bc62886510a061514aa657c18db2354aaa6c7692a9a2474491970b2f8155363b4891d12462dd44448d671a565534c21526f88de17ac1cd83c50c7e49bab51cf030ed624745ba98432d4549be70b926f2e061f2c9d497c3007a1da448e8b5109ea2622be1d50316114ea699d89b6a4df4cec98a4c75939e280c502895712e6173463a47a7932e052c487926f27520f14a5285030aa211bc2f587a70c721da4be1891d12462dd456498470d9e1bdcc1f8d2b309328844ed8c01145160fe111837506e260fc14a5847a2121ed42479666b08b1c14a6b583f96121d6477087b2af8726643b4891d16ea0a46695984304da09bc11e82908f4f052c487926f27520f14281846f0bd60e6c32887a72e161da448e89232f832dd44448d672eea1e34be082db2f851e9e3b4891d12462dd44448ac92e6660fc6b3984512221e9cbcc58458f661d6413698429acf28845178a0b1ace276ac21c78d30835becbd68968b07f0b34bbc5733b0765c3a9d4c46f0bd60e6c2b79733146627ac66f8da1126655f49d45733ae061da470b891d16a22dd469497b12afb540c20c526fa4de11bc487839b0a8a314420384110c6e60fc2a289eb09a628b4519854b0046162cc2085c3018e55f4b569732b08315144f58a33135e2714a0a8b88b07f15141cd9836975b24cc7818bacb07b602cc1dc78d0f1237a43409839935a2e244e15837a6762622c05d80b126560d60078f38a74b248c37185cd274960ce3b4891b168660c67068982a5a72ffc30280270ba24b4ac17d0831ffe1e6ac16cebf1aa625aac15ccc707ba261a870c9ab145228144e090e112b960a6bf88a3498eb09ec63a56ffadfe609e37185cd198e32f43cd81e1090a1f8442d832b17fe2544071896cb04b267c19289b4b0476084ae68769144e27641a689eab043247448d8b5116861e6cc0f86e319be2792c0fccdf13cd60769dd8a28b037038c4be58178f3e)) (q (ReplayFast.packedGroup 6 0x52c5cb85931566599cb368f27932e1da448e8b751562282c67889c6996725f451989af05b6623a5cbc3b7077e0e6cc0c8f270c5a33445838ee12e6d0dee2a798ed077e0edc610838d0a6611bc0a5839b255e0dec32486530ae2077cb348ab283bf58bcae5958318e2077a1bdc14b0a6652948a082390a9e63b41df8545076e30841cd837b0b262accb3387052cda085c0c581fb058e04a41668cb30c5a2e5a659c993310a25f45198a15138a25843438cb3227224ca1bdd8ed029614cca529141047211bc95785450a9e0edc1df8c21071a00242b8839b2b965a0c1bd8029015a2de4316813f3156187ca6286cf132661b4b428a3296f32de4ae558ab8c9e04fc30f82950d9e0dccbad8a33144e5a16a048a1486f71514a52859d06f60714c55437b893a123c2a78721029614cca52914104721544c7683b7077e308423782c703765a142fc862d06f53086c7685310736293c90390a30d9e00bcc788c20ac97592c51a4c218b2a15c4ae7879b128236845d58c20b1e7385c51958f1b1da14c48519207005e165405698e1149e1b3c53f857102960edc28194a50a9e064c0df81bb037a63c41ba98ef04de266c1388ecb1b0e251450489d925ca28b2c78d8ed0a62428c903802f0b2a153c53f94a5037a06ec0df8193076e140c0568a4f0d9e15c40a586f506ea63bc137827120bb41745198d87146d417682e89b31392529ea538b88a0bb3b2c6c3894113b2417450f58efb1de28cc4bf8a37138e09dc6c358efb08624cc4968bab16861da43cd8a34b1db052c148846f0a664abc29795d4b1d7529454cd8e915324502c74c23f031e0b2ac6ed8dd12fd46be3af8375235e1ec2c73c053121962feb1798bf145d63961448266b1c7127438d58e18b12621ac6fc2390eb963764ed89ed12c6404c50b58db976655d64819574ad2f5a5c4e058d9b18e0024091864d076a6312c5fca2913b627b450b98bf141563561c680092cbe266cc488941127e25145ba88cd13326354c6bd62f0f1163564c6839b077242ac50e8cfd1ec5632611c82f505126322c69d62f128224fc46c8b753196285cc698a12b197632c75d8978b1a728444ba98711379634600483b90c460ef42b496a10282008c7629625031625044a181fb11ca35a40fe970f132a1c9cc67c681132563360c5864d0ec21d7415c87bf039e07b40f49030b1973aec7e5895cb1930b0c0f38370a47327544ae89792472279ac63c5eb077a6316a628e7f0045618e10e8374af871d7cbe15677b12e59dcaf58941302d4386c4b90e11d95606e4d59863134d5d2ec2e802eaae3263c4cc95eb12821e6c4c998b32ae159de51489db14425bbcb3b501f9ba208bc4cc898f2bc2407c4c4565b8eb20b0a930c5c7145142d6583926104da01bc0294ebd9d7a26bc5198a27142a565c4e2868727fd3af63b490b5123a246c5d98b432e8a606cb2d8ebd2b194986930974ab133171cc1b8cb2b0375c7475e96ee9e4f0e6cae596832e3a5bbcb6585c70d0e3c9c2ef58198736572c2b8968316f3500c9d2876931322de2b7fcb43181a605c4ee8a232fd231f2b49c58d069215c4c618b0730325bfc4d7969330362582b7fd8190ed2248c48d8ac9168630343cf96ff315d53263b194c8b03b34dc4cc557faafe37a4c0e5897936628dcc4b82d513915cdeb9b8372b18716247aa8374ae6f09c4b9b8996b02f605c3cd58c18cfe62fe2e386d325d962f64b7810112a5077e5138a15145a19fc0ef58afb15e2752c5dcd870dc62642c5cc7632cd15cfe0c5987703f60b340948b97b11e1da448e973f172d62de95d82c2b16b1efc16141df944e285451681df1d755c362b8839b0bd60efc31383bd2e1a08e495d826704e25aacacd8b351d895c364cd89970ae25c3477f588185ee39fabe9d33b13d139fe0c597d286f70024091857106f60e6c2908023034e073c0be818b005e11d42c496832b9662044be8a33144e28544ec896114121a1c2e38fcb11aa237446c8ae7119a435c3338f9d1cfd62063b4891d12362eac5d98b430f360794c4098831452275450286f111f6435ac40c76912362d0c3cd891d16ea620450858b3a88a1b8c51082e5137d62c64ea8a71315d55c6c319570b15f279c50d98ad89a631f2c3bc18b30ee073ac36ca412e6d5d4eba9986d2d0e285ac55c48f093a1d22c54d75b0f36289c4ec8a1f2d9f25042e696ceb14f0864c4d58a594262864af294611401628e50d8a2b13aa2814512962528c22ffac2ec75f1bbd56b6ad6985b213a61744c956afac4a5abc3cd58a18dce2a32c4fd7f30f35627654d82c49b3f367c33c4e2f847e38bac35c23f30d54ec69d886a0b13704dc0fd5857a1d624745d98dd12eb6615ca2285e30202256c371895cb13337443b4891d1246246c4928bb315922d0c46695e50f36177c38b81e50d3a27542528a04b12f28645159863146d6256875891d17663744c2b95e131275a1c2f15891ac4a1e6ab36c7052cd9623e5138a3330c62852c11d8232b9d61d611f818f30f60b0c09482f7132e29143b5891d12462eac5ba8ac930ea58944c895ff132561d65118981145628dcc3a95feb11b00bcc45c07b05955d46315862d2ea16226120875cb10f163401758858ed224745d9898f3107561c75d86872d0d620637589750fba285a71cccd90da638e2c3fc499093a187ac3ec23f2c6a) (q (ReplayFast.packedGroup 6 0x2a6629c8a989c2f088ca6281ce9b8f0efca5284df08de063caea9661255d329e311862f07a12d4e31a864107a11c5e0df86788b67278467e89ca8a5f5314163437b994e0dec297857108de052c1cd85b30ebe1e9c5a988ed0a9e310c58787950f620c0c0df86cf2de629fc38b875d045e371c1e886471ba2385c7b18cdf09a62aa27b1c95313ce278c4db953312dd385e4af89e9142654044bd4dc78c76371c70b8f63203e273c4da89cb230625b280fcc0111c623a45a888cd19fa5eea7b1cf631406279467e8bed19bd385e4ea8a05143622b44f34dc7944a2874afb95a922cd2d4e2d985950b26052c1bd87a7194e14cc298846f0736371c2b7801d0142029c5a983d10c8e18bc01791af214661946e8962f0bbe237455f87d1126a385cc1d96e29c2f6194b178dd10bbe2afc49a82c5047261a44cc962905ca31ec4e04b5382960dec2d987a71b8e16542c98ca70a620e6c311863d0c7600bc8518bf316a62624b6e89949b8f16cc0a58717194e16cc6e394a50a060dec2ca859302961d7c29985310a5e0e6c80f96f3000e00241db802f0eba1934bc782430516045c70b826ea03f59341cd802f03160b1c70bc2cd2c5e37444cc898f306e1e426e3c37b0ebe14bc3ae83bf15360a422d9cca706f614cc237814b073616cc47685490a9e385cb288009203e0f44323862f2b66371c0d28c43045a49be8709151039e03cc6e8898f24de2622870d8532d1d371e6e885712282208c11789911336263c4c484d31eba577c6e3501f8b66153c653837b0c4615c431d85492ca256ccb50839b2d5d16ce653837b0ae211bc2d9901f2ca243841e783d10c5e166cad998d4a1c3407cb28846f0b6643c4653837b294a385c00490e12a3e638cb2f551fa03e529470b83b706f6438431885b3194e15c40a58a4f14fe481c3678193037e06ec2ce80ad06ea2cb65968a31141a28644ee89c926a62592596d7df127e25145ba88cd165943a6a8f8a0a965b2cb4874951f93b633f451750e9a1d21e249ec869127fa270a870d01f294a385c1db85b3194e15c41cd859b21c256faa1dd8a5141d385e299814b1c2d43862988a4f0cee064c148501f8b66329c1bd85310ae211bc1cd854531c20f44851862f1d823744c4896d7127d16ce653837b0a6215c423786230c7616cc2cd96510ce6407cc6a83c8a03f14cc0a583bf294a385e54c82908b670dec31d863d0c46329c298857108de052c2a2854b0b1216342d983c900465a8c01780092d4215a4c488941127e23945ba8e172e6608541ba8141037e07ea70bc63d31a1329e1bd814b2f860dec31a846f0c820f442a2854f294a140c2a884fd085a002432186290a6615c40a5839b2ca2329c70b81a5203e5c645db90e0a03f59dc091805d0446073cb0682cd3035385e2b8914104723b04ab894c52a3d329e1bd863508de19041e885450a9e529421686290ae2052c5278a7f240e1b3c39c8193037e1674056837513363086bef8941128a22c447288cd130e2cb487285a7017e26fa596ca0b134a4ff44dd4a6f985a624238bc5930b2a5324017437b86f62cb4610839b2d822cb438b854906f63084c76857102960e6c1dc8a6f0b26165401794c9194e28244f58a1f145a22b44ec4ca7a67627a44f389cb13c2329c4f24a6fb1da0ee438b854906f62cb4610838d001215c4237814b0736385c80f8b0f2e12189cb5096ff14de5fc280fcc4b0e2d385e4768533255e2b54c7195452f552b561818ad4965b385c38b88ed06f63084c76853308de052c5964e178e2e152447685930b2a599c017870528752cb62b8839b165a0f4431586451c2e265c3b4891b188e2d0cc0b933b13dd385e6e883031742571c6239857132d2cb62b8839b077218e43108c47165a5bfc48d876930512cb61818ba1165a59e459598bb26591c5e1bd8c2107361c5c5cbd59b1c2e5f4c3b4891d16a22dd469b981e8e2f11bc1bd8b970ade029c0528c2131da14cc2b8814b07361c5c2c985952cce00bcb36901f07a218ac32298f329c644dcabf8ba12bcd407e1cd85eb0c721884c79901f2b02560e14b826eab0352cc8d0cc6f3085407ec798da9132e1da49d4891d16a22dd463b97b08e2f0e6cae798f3203e0f44a7191370c561c5cc1095eca03f0e6c1dc862130452e5e1bd8c210ae20e6c2c58b97203e560499d95c8a03f0e6c2c5837b172e63cc237854b004616ccc7698e1184215c40a583b92b36407cb8195830c4e46843e593a9042a2c1c1ba5583ae065a8432896251b0e4ff4109827106ee4ea280fc39b172e30841bd98ed0772566c2c5846f0a96008cc7085330ae2052c0c582c7318e0bf4b868a4530065a825cbc46f0a96008c2d985b131c20dec610814b0736085c3a486cf172e407cac14d858eca3612ac1c58b0b1a15c4c798ec10f3624fc5ba8ab10f1a0b34c61501f86f611bc5cb83d10c8a63842d8854b0046085c3a4870103e63084299814b0736450416382fd203d2e5ec7698e10b6211bc2a58023042e1d2438081f31842162c2d9837b0ae2052c1cd85eb077218e40e78b972d2663ccb7f892d1a552e5e237854b004663b4c7082170b621d240f985eb039e18e41dc87010d9e30842c58571318e0bf4c54899a86f73084c76838d07360efc1db854f06f61924329857103be62e4559437b9842153c1bd98ed077e15142a8857108de) (ReplayFast.packedGroup 6 0x13941c68543013601ec011964d2b0a2eb42a4899113362634855857b12823b125d6c09b0ad2008c2b78bad298a6314017849f094216fc1ba899503fa340c74c872d0e5e5894b4c4e99920a240c4438b751a6e4eca5d6c569001205045d6849f005e062c0fd81fd1332568c5d4893311ca5a5c172985b132a5894c678e1a975b12844ca8d032b462ea4499893511ca35a4b4b82e530b65894c678724880f366c1bd846f0296101c0118075014e0b143ad823f04825afa208c44b0015101e216837b02963a64203841107722a642b48bad093e14d471bc5392a012eb60a5842d1d320ee454c8e370c7e007415985eb06f611bc1cd8d3531e62eb4c62802f00f663a40054badae3e2eb45d44e99856611bc00e856f085a0dec0a5839b08c60f24328964d000e13942b495012b5a01ec74c957bab3663ccabd93a9175209dc6894e99871a007423794c5318e087c017849f1cef16fc1ba4ba98f1a1e24b14952905ca5b7a216c2b306f611bc0a586350c7218dc21683c90f6600249578e990282026c03d802f00461c1410b8e76885b0acc1bd846f0c6e118c1e4800709ca150c04d80232b5a2ea421655ad8bd656160298da8aae3238c5648b75124643ac4be8c77138954a64bc8c77138150ee11194c50e830a541b8442d856618dc231846f06f60f2427285430136008cb26807b0c7217ac0a5839b31e610b43a086cf079a287c80fd33b13c90f3680f88e315922d4449190eb0799500e93d891ca03f371c60089d92676272a6e3ca272676279a3a0c2b308de0dec2728543013615bc011807b071a052c3a08b2b005e062c0fd81cf02520b343c6893311ca2eac8758a1f309628d2595c4bf2c851d063a082172a5110b6237856f004618dc1e4838d08c618e41cd834904465314c63837506e200bc2df8271093e592c3678b2b0ee6248c48d888915922d0c9d9879d304e2d9c4f242b386f6052c1598a93085930865ba984296f3045c135442d86f62de42a2842d0a9e154426f839b18420a44003838f076e150c03f802b2d463744ada9401223a50ea610cb790a8a10b42a7814b073630846e88ec12dae24fcadd98909843529480f819314fd2de61598545085a153ca52855109be0dec237814b0bd618f431d83bf099e0a4454c85692a0201f429c807b07e256d45bc849f001663140c5823f2c6a0b0c09482cd132256b43c695b71266617c4c94b798ad20fc4a94442d85660dec2378635085a001c3208643216e15142a794a50a06154426f814b0736150c5bc8c2100fe00ac01496670e3e4424b8098969843308482e8dc7133541766d48239037a62da6e3c98f133257acab889330af631ec5024c218446371a5bcc2b30c6a190485b84df06f6150c031846f0c8610b42a2854f294a140c0a58a4f14fe428cb2686cf0df21ce40be81bf037a00bc054837516f209b482e8a0b146e15ec610505d845e2de49678bf299675f7cabf975697e71e344968b43109a5f7c15789b296f35834b47984318365f7a159c54f06f611bc0a5839b16f20acc5f98649076e0a44a01973497e72de4159854f0a8a5294281855109be0dec0a5839b0f661d645f9800700120e3c1db85430c9e417403f8029015255140d28cb3022e561413682cd311e56063b494af923a2dd455889989967374432782210736560418b8cb3039e03cca5755818c9e08841cd984706ea1b3c1668dd119661da448e892316ea2b243c689db17fe2882aa2c6f7149d41760a5837b16f211bc1598bf3071e3a64a5283b70c9e088426f85430a8a153c1cd964d00f6417401787052e7d3a6638187b497e72de40a5837b0f661d6423782b30a9e52941cd82911c6e3a64957807d0a725934005818f05860b34ba9988e85672de42a2854f294a137c1bd846f02960e6c1e283bf05220acca018bf32a025cbc03e8769123a2dd4005823f031e34ac1615403a94a593429c92af0f650ace2a783bf1c6e0f140a58b79052217aca52837b08de0e6c3d986390eb24abc03e85392c9a002c0c780f1058604a416682b3123a248c5ba888915924ecc3c689db14420f742e6860296f3153c0a5839b16f2500c32483b70522407cb9a551f826e5e2aa01cb790a9e529426f837b029617ac1df82911c6e2a64c3a96612a012a6654c964ca0bb08846e3d4c52ca92de62a78dc70a8a5294281846f07362de4a8f83b720ba374476093a528061da448e892312362dd45648b4315621e24af28687261a28144e080f3192631dc6d49444a0bb0e3c5278a7f2c9a1b3c0df81bd2a8a09bc138905d2fd6292c48e891b16ea2d0cbc497df2eae1e34abfc2d513655516c7797eb0ed2247448d8b751686610cbef8a36aa3f2de42a78dc70a8a529426f837b08de052c1cd82911c6e3a6480f8dd11d82540403e800b047e063c16182cd311e6254875958d123a2eccaf39892aa03150cc74914104825a0280fd4a50326407a5bcc54f1b8e1514a5284df06f6052c1cd9501071e0edc2a1951f1d824e94a018769123a248c48d8b7515922d0c3c495e50d0e28142bd8b791795547e1118a7f037e5952a80d4a508de052c14894c515360b14161807d2d4d46bea6281931c5e048c70b4dc78a9e529426f846f029617ac1e28639077e0a4471b8dc71c2e407c9d295d50eb20b0c166878d1266459e4728bab21d6287c51a89d92bc6289a80fd4a50cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77e144890c8297077c1bd814b15260a4220ad7fb1fa50a460d281df0c5e18c42378ca70aa2137c31190b706f6150c14883cb000e01fc054802900561d843ae822f00c6002487885450a9e5294314814b082a293c53f86cf02fa06fc0dd8375165a56dcade8bf3196624fc5ba87890d2251d220ac629079b1c6cb2f4291834a077c3b0846f194e137c311862f0eba42dc1bd8543079600242a2854f294a140c87886310c52052c1cd8d9f319a41743df82b9058258bcb2f8213039e1b3c38881fd1d8208b43c48a29142e171cac4422d926624d446c8d6931963e920efc14b034a0dec0ef87630f65084e272802f00f6150a0efc1a503be153c237829107a218cc315854904260e6c116429183be153c2a481a504260e6c3108627045b2c3cb84421383be153c47681a508de0e6c109831907a2593420a42139b36077e0d2837b08de052c11683cd0522001c272838f0a86026c03f80230152077c5278a7f2ea21b3c0df81bb042615141db837513365f7c4a08945175623343b489d9145a2824bf58cfc83bf11bc272838f0a86026c003807f01520e6c30785452b96077c3168cd11d7a2c1cb9b460f87360f4420ac62b2d810f361bd814b079a137ca528e37079a08b42a294a507361054b2681dfadca1d443a795c91d82077cadb958d2ac635e45144415879a137c1bd854300f60694237822d21e215140a594a50a0641741cd97510c5618b46f6800902461054a6282231cfe00bc37f849f09420dd405b860f12c228545198a09144e25f408085ad260a2d4e46c88c88c1f1da448e8925176623342d68a013106281220ac9970ed224745d98b75131e620ca948a28879b08b42378b96856758bc638422d86f6052c10984df294a0efc1488e37042606941df829109be52942f5837b0a8601f4a29860f0eb9084e1cd8bc4834b0dec0a58213152610541098c4306f60acc23783cd07a20f3c272864716a60c642a185490aaa23b400480070736416403f802b00525a8c11681a524dd41665d6841491532aa466f421385660f3423783cf082a23b41cd8213252622a485a96c091530f441e7839b2a8a19143ca8dd1161e0b345b0967911522d9caee98bd13c5084e15983cd063211bc1e784e506f610542a18555000e0e6c109807f00564164b5196c0a0b30acc1e6846f079e1054109854911da42d41e8864507362c3cb8394b284270acc1e6831908de0f3c272837b082a150c476964521e2052c181964d00f641643258569093e00bc1099876a0b30acc1e6831908de1054476964d07a20e6c3228b0f1ba244dc9d9905929c54ece50f8961142a33ac4be50598bc64cecc5e4bc593124cec4cb441588de0acc1e683cf09ca0dec0a58bc5082a1e9c9e74415a0b20acc23783cd07a20f3c2728007082a591418c837b279e150c2a593b2a0b30acc23783cd07a22f143238b53079e1394b22831921e20dec0a5839b279e150c2a5807b004659342b4849f005e062c82c98c931b141662b4962f1ba23b04b6b962520b2238c4818601025207ec0fe95890e4e284a5e2c46f05660f341e784e506f64f3c2a583190a86001c1e884152c8a2f149d9c07f0152170a5e2c46f05660f345cbc319079e13941bd93cf0a96008cb26839b31e644dcb984407938a0b944be43cd86f6052c1e68a93172e15241598407178a0ee41bd84e5079a15541c7854308de2d4c621863d000e01fc014822d001200ac47685eb07365a8c0d281cf22a2613cb474d858af627825cbc3cd080e2f141c784e505660dec237814b172e1e9cb0a4b9788de0dec1598407178a13941c783b9079a2d4c003814b0a86026c03f80230ade00ac05496a3172e132c3bd8373038a0dda5cbc99b133260ecb128933125a23945a197d72d2d10b63ba84ca879b101c5e283b905660dec0a5839b085a15246c28c4b079a2e5cbd98996879b0ee41cd86392a8a1e543da8b0f059a1b3c454933b079a27926c2c42d080e2f14004800709ca361285aca7f215706fc3ca4d85961e361274cce0b13350c3e2a585bd061e008a216c407178a0ee41c784e5000e0acc1bd846f0296150c04d807f004602a474c97ab14fe06fc0dd8375073610b274cc407178a0e3c1bd8e9909ca150c003809b00fe02a4159846f077217ac0a5839b2a8a1ecc3da87590d9e1ce42168377216a09c4a59876f12462b245b389e713ca30044e5442d932e10b4c794e99880e2f141c784e506f6150c003809b00fe00a4015846f00460acc1dc80090bd60e6c74c86512d460694b5c972f31e65894b81954d2752087c6ba81ce9d33101c5e2838f09ca0dec2a18007013601fc05482b308de008c1dc80090bd6052c1cd8e99149e29fc3678739037e0dd4c79842d146a26bcaa689c49d33150c04d807f015200a423780230736069474c822306ee073c1388b0729661dbc48e8b5116ea34acbc04e99b1e660a4216d7030f964ea2203c37b0296101c549842c9a071d6c29b9140885b10b45d6d29311d92e5ebe98a2c9533278425889ca885b101c21682b306f611bc0a5839b175a0ee45cb8a990ade01d40539269255e0b143db875b28512a662a58a9900452eb621685eb05660dec237814b0736118c1e48651000e13942a1809b00465934ac2957b298a262410f837104e22d9cb974407885a17ac159837b08de052c1cd84070c7a18ec84d8463000e) (ReplayFast.packedGroup 6 0x265cb0ac67d2bbd58360cd800aabdb19bc16455dfab8e1da2aeec6d91321573eb12879cab9b0bdcae5c1c10585572623986c8a5df4bbc3b555c7923a2dd4adfc789133156b6afc8c7ca7ab1da448e8b5127aa246c606891d16ea2624ad6908aab770e6400555ad8f1a535aacdcc771309562e2c98ad0ab130b344cb977d0ed1535e1ee89daa86b0af422285429fa7052c2fa8639040250d408e81152b124aec17a846b1fa6562c19c833b044e535c3a4558b84720b2c299807b308a1ed2ac4c2391cfe01d4299853700461d74235958906720ccc3d495c4ab130b0c3da8705033d50d631c820111825624a1a811f294a08fcac580a71d3a008c199846b059659b4299807b29ae1ed2ac5c23f05920b0c03a833906662b4c01182270e0612e625c8748a86b18e44608201038607240898b49260e50d419c833b001600bc38184450e9212347b7543591820dec2999434ab1318e4460858b275a070c0e4943506720cecabdcb8f005d50d616187590f650806100814b0bea50d4ab1c11911d950d6100814b0bea558c2fa9545286955c6198832f005d558e08988ec97232d0c5c895b9243a598a983c241260d551608e88eca86b047c0e49024846f1394a804201840208dca1a92070a625a8aa1ac201046e50d427284e72e5211242a08aa7033661ac33a96210e3950d60a58237040217d4a8094352e52551422184490336044c33a80230e3a58849345435848201f478085432e2a110ca1a8022aa8b052c005950188960e64339849b2d4552ce95f819b01e2112433a81f70e39080611b82012d554bbe5158a3125de2472a02cc1d0f390806100814b28090806100863f046e5eaaa2bca291a1a28ba780c07d22820b142a194a5275a029c148c4650add080611b82910296080403d85f511820dec11f82ca852358947808996840350ec0a582370ca2515c08f823f01a22304b12829905860b34a598a1f12c228b45198a271cae1a042e68933125a386c69988e51686081c100818505226244414910ea9670b349d696252dea258c4bf827b2b7a361aa2bc8c12c4a15a40e181c90226265c78082c30eb609040a081fb005e297652e800aa877052c2fa53d5a7aa2882780c3211e021e7211bc23713350dee460837b023d50a6b889748846f265c0a58237280b17d408a8239154e562a6cfd175005d183e03d8331018e02d211bc237233a45d431c814b0ed217d446086750cf21b3c5a3832108862304017807b0c1e367c9edd2690add467637d919ca75b151ca2b520ba80a047a8bac4492415183e03d837b28b108de307863713ba18e44b28a351456288c11b85712fee0f743b4891b181a438c1ea86e51e69183e11b85710c6e18e430793daa02b0cbcc31460f8ae2183c8ba8a2113a61da448e891b124a2dd45a188cd0a8a4eb4501460f8ae20a6430785890b1a45d44ad89d313ca573401784d3123a248c48d892503a22e545a88b8716861fec99b879f0fc2216c3f58819050a003c1958f39205240529edca1f13b2289c3718d7b180145d63b4892312362b245a18c0d0f362fa437189d512ba0f541ee917518f932ce17590c28c1f1da448e891b124a2eac5ba8b43119a1e6c3cf860f03ca1ba43718a2113a6280c70287891f3a32ca9d9c2eb0f194eb63cf879b03ca44dea52878d034e1292307c79f0f36079451489d5140a4eb43c442379336183c11b86370c72052c89b8b2d294944de89b8a1f13b2289c50493998dc65b3c6495137a74a1da448e891b16ea2d0c89b8a1b12ee56e4937c79b0fbb1bac3ee51378ed2246c6068b4312462b2489b89d512ba28142bd83dd202231f41ea91758e9e45d28b3c6ef0f753af611c84df000a01f40268ebd0a9a04746d450f1a28252926cfc2c703925292307c545046d0d363f588191e7108de31b86390296183c11b834d0eca266c11c90f109ce367a1a6c34d13de28d44c097e919ed0d369cc834d0ed2246c6069137140a15ecc5751378ed2246c5a1986ea1e3265c4c8876912362d0c8788321243a264a878c9231592299403e80750a72615408a800b07320f4c85accc713254166222802e969300849ed42378c1e18dc31c82991692091482c8a2313de28ac51a89652fee27744e495cf0b9a0a0409694ab073a08da82cc60f0c6e416450f834d93d6276451397eb0699416631c86370c1e1da448e8b75169208e49d2814b0f1a0b343b290591b3d41b620c9318a0b308e4002807d165a39fa7e9cdfd2a952d269d28b49146a26047d2c9c918eb500c3b44b4996924e6463a8a272fd61b8cc544c75a73243ac48d8b4318ea1e6437198b09d7b150c23292bb1cff2e8416481f1033d38de88480229b3f1d742fa84e5194f04540054b49ad3a31bc78190eb123a248c48d892717562d445648b43181a1f4c6538b49144628ac4b297f713ba28dc4c097e913924ce42e68b25025e298499b87bb261e1f6a668cb95151932ce3478a8c994f5a2c3ce9445194e48748e88a20994f47445144bf383920c7a5e2c07d14c9183e2a3854b004618dc31c860f178a08e408e92bd30aa147403e8d35228212fcb664bc5a8760c8419783312d3a266c77e876b12362d0c3ce86cf22122e5e25f802e8c1f18dc9d2814b0c7218dc2a3854b0046183c596c11d0be9183e8b389332a521e344cd9571316641b21bdc1c9058d0a4650f8cc7144d)) (q (ReplayFast.packedGroup 6 0x28a44ae97011766279c9a5892315924d6c6bf8b7516a2371cb67cba32c87295caeb8a8a9b8f279c5d98d7f16ea2d446e395d7a34a1e329a5c3ad0d36177a6e3c9e70f3217fc88a83ad1b8d1fb63f689909c4302f42d648f5890246d23f6c0e30402374437188f50fda38846c3940912c6311c141894e9c433884623894f050647f6371876b167e2474491891b15922d0c663921d090a0c9c013881b0266141c06d88b49c435bcc4b147ed9ba20a143f64ae197662dd49a547ed8dc609143b58b3f1b0e2474491891b15922d0c663921d025a04bc371910f15c2354c28387ec95c31214477812f004e21741958507116a0a9479a838515c123d61008959050a1b8c6e8876b12462b24b2140e38402374439095d70f0e038c5088a1b12f225742a789e7002f040413d876b123a2ecc2f183a5232a117c4918ac9170e401c71086ed04f61eec47a86a1002e4912710c10104f61dac48e8bb30bc60e9413d876b12462b242ff86011b0e121479a40e38402575c6e880e312b625dc50791950d16153c4f28c4712ee256c13d876b123a210c5078101309a26a44df876b123a210c5d98e210dd23d6c02282e304ad38866c392952b71038e10095d71ba247f41a48c6501c638844a486e32c87331caac95e1a176454a071d6e50a42038c71089530dc609f46c3935d998e121465e876b123a246c5d9884316861c54658921d03c244540138fe926b9038e371827b0ed6361c59f891d1246246c5d988ef15922d0c66380e3243947f6aeb82010a9e43ac4918ac9197a246c5a1921d03c21b8cbad8cc7123a23bc4218bb31e06374429091fd2bc225244b5896f221e42ec19290190fdb1fb445a55e183c2121438a80e312a61eec0138cb10fb6206c022923d0265038e38a81e1090a038c8ca81012d9d575e10096430692575c5108a171452258cb35897f04f61dac6c38b3f1246246c0978ac916865b8c66355d7ac860d241008dd10c9e0fdcb6e84eb2bae28444bc895d232a09ec34e869b0ed6247448d8bb316ea3034af097011cca006c84b8879075d5c062bd854514095bfe3b589231592361c2ff910f06fa21cc1d755d79ba2575c6e896e52de75afc63656e58dc625644ba827b0ed6361c491891b15922d0c66395592dc7487424280e3180d5b766e896dd142225e44ae89e704f646543b5869d0d3624745d995e1074a52ac119930314f5575e4ad89772bae283a8fec95913c61da4269892312362e545648cbd23fa331ab6fc10126095b7677f891d2daf5afc4c756cfa21e178c344882911220df40ed843515c15afe5ba8c7aac870804ab1d0eb2a0f247498acb75131e264c96dcc7b13313126010950690a326a437189aa8403266c42881a52c86080462486ab0bea4c5450f8a2d0db2558c96d56ab916262b296dc9af12c24b6c7d6954500b94b6e4d78a2d138a40946a983252d56251c96d897ca62b06944288c490d5617d4ab181a510a2312435585f52c860804b5f8fad2a8a153c98a805d12d257bc67b56bf81e61aac81282cd03925aac78188c1023e19d433c80d121d61b3c224891d1246246c38e884315922d0c0e8982d135225a489496b9a2a617fab55c1c90d5604548a8844328e559de5128a051e221c92624c997189221440d296ab0d7e0c4c8125539932a252ca9c89849893590c1008c490c7e5ea2624d6251dfe260c48d8b432ced08064288c4904015abe4798942ad5755142fa56a591ca2ffc4c3564390a20694a88c6b50bea40940e488ec90a321444cd539b88965404891c5430136456a890c2d52a21214642889969fbf046c89185f490a34e6cb218851034a5a9431f89831fbe5cf284ac5e922413f7e7ef89992f26246c5a18923159235a448e8b750f3a1e6c4a5899513220ca484a90bb0f1226444ca867d0d2e17d408e811528e6110c01180870fbe44543e085cf0bfd3f7e4cc89831fbe5cf2b53d317090a24144728cc69fbf589448e892312362dd44778d6916866244ae78993132a2644a9085cd1cae4c5c7ef56a5a73621440d286511332046c69385f4ad3b54844cc56678136150a562c84316ea4e24589867d15894e6e9cd8769123a2dd44cc8d2912cd4e6eb218982a613267c4d489ad261226aa5b4c9832d4a1da2428d643034a599c3518851273628dc4d986390d4606944c0823105b617d451a8965130209ec0798b68a73717d408e811528e6110c22580230016139c11e966890a3069442896670d4617d408e9643022a4e6ab49d69f00155a0e273803aacd301ccb4f539ba8e6112c3b289169abf139c6af4917954e357c0054851ac86599c3518639034a245c4288a329b1f1f2444f966890a325f44d7823105b62584071885104f221145628b1290a321444a082ab0f3a05f46c74917ac86599c35186370c720694b418769123a2dd448b8a211a5225da48bc769123a2dd448b89631a52252248bc769122e4e6ab42c2db04620aaa9cdc92312362d1c5648b4301c625b41ee8bff20224e6ab41c99f135225344b49683122f1b3c48b568384f61dac48d8b432022248c56483dd27362ffa82bc12f20ad59de3ce894b01c6259ab34c3fd07fe116c25b5667933618dc31c96669fbf0b7416f829d1fbe3d5aaf1c95d2bc62542b33c9972e7a248c56489913056264a0d2c5e70349592e4718c00ac87590c10056458592514e9839452ac87) (q (ReplayFast.packedGroup 6 0x1a6c88d934a81c735fc529915e802f5b7400b854f1322005c07185452332258c4ab8769123a248c48d8bab1c0a5ca45648b4326b62fa454681a72949466600b80e30a8a1da44918ac92ea626644c6891d176635fcb94891b16862fa45d59198a17744645464f0f99e226920ffc23925765ea2071c0170a9a1514adc80e3002e07fc5ccc6a9294907fe00b854503fe5d6a51cc91d1246246c5ba972915922d0c8af935b2ead07fe7878cbb0b8a080432780e3002e1514390892315925d4cb5c81ff2176248c5649753123a249446694a5034e56f45d18b7507ee5ca43c68a3914ae1eec545889b01225c7a51cc9a505be2a320ffc571298a07fc367879d06425ea46988a9a83ff28e4a6294a503fe46bc1118b98ad73248c5649753123a2ecc49288cd16ea080432780170a8a0fdc39096b9138e26ec6bf97290afa295c3dd8a8b113612d43c680910b595ae6100864f01c6005c2a287212dfe5ae43cc97dead730a04b7184eb0caa0fdc140892315925d4c48e97bb14165d44b5c57bb96ea5ca45c4975713495e2695d823906425ea2b7fc28112462b24ba985c5123a2ecc5ba891b0402193c07180170a8a13ac1fb978906421e642ff8507101208bcbd492bb2b7a35fcb9496ff2eae2cdc0808972af13038c00b879d0d9e5df6a528d85832619d251cd2bb047207fea5281931b0a19da00bc99103fe0804071864f1472005c4c7530180ba269a00bc3f70e42152400b89530ed2247448d892517662d0c4669300ae034f5c53c8b0aa603255c2e2879b17d21bbc66640178a92005a860c45f1f4d3ebe47684f10b4e16940d39300802f005c4c44d858a720b2200bc3f7002e1da448d8b430f361bbc3b4891d124a2ecc4668d84802f4d1c48d8b43002d36165f485c50e424304666c5a50f76226c25a83ad08ba177a00bc79f0b8a1e1c32a8721002e33346c24a398402263c0ff8a3912c6254c2e28faf1dce5c027d7c2830ed6361c48e86ed0dde2dd48af919a947328e40ff80e32efa27b44db82851f5d559e5f48f570f3d3ebe6c386cf1f5e007cab34faf9b0e1bb43b5891d16ea5ca45d98d7f12362d0c3cf97b313420c84bc4896f1cca3ebabd9d0d91ead5df61428a390b8a07fcb80c76b1b0e246c37686ef16863034b80570d85be3d5a51cd77d03fe0804071864f07ee1c849a3891d1246246c4928b7515922d0c4669753147227b44f0915f2e522fa452b87bb11365c32bd8c47914d957163768a8c94730d249a382810e42361c51c86cf00421a9c22184c32b8a1d240f38676aefb0a1407182010c9e131c2a381ff0ed62474491891b17662b245a197532efa361c5f497b10d9e27b44db97291afe38dc0438a8c9c6f39bc71b5789960e08e4bc48a64aefb1c844c4876b14730d242e2891d1766246c5a186550f3e5df46bf8a38af631dac4918ac92ea6171448d8c0d16862fa4b80d7010f3d5ea61629789858601d4b9f577d8692248c56497530b8a247448d8b430caa2fa43cf919b147328e400b897ea3372dd4b94966283ff466c0ff575b8af6255aba8c925119a24745d980bf269e16b422d93d6ad73248c56497530b8a15f452b88b710e624745d989270fa61a8454593d7161602f41d7837d0bfe180c3cc814906b536166c28972a3371524b9d50c1988e26ea6c2c321064a269411c94f511d907feb6e820101c6193c6c2895b144232ecadc90c1137e0a040ff50c192362d0c48e8b752ea21b3c39c86f90df61e740178321018e4106695837483ff24745ba915f13ca249c3e9891b1686248c5c38b510b0a4104b2181ff064e0d6c3ce81e3218141064f283ad203d3616b6e820101c6193c1fb87211b0a258c82089570afa1da448e8923123624945ba972915922d0c466878926b61a7452b87bb1516226c8cd504192a61da448d8b432082253cba893ad0d9e069cb81879ca083246c5a1892315924d6c48e972916ea4ce48af90409b0b1da4b5c8d852db95c7e25a85ac9b0b56f4b8f8d84aeaf15f4b31504195165c0c82056b99976080432796dd01c65ae44cc5753825e1bbc9a64a3986425bbc11c92bb058638bc1628193024228e413656e3924e1f4c48e8bb32dc55ae6b8f96b8ad9f5c0cb675751898e4eb43549108ae7f064c011573d94fe002ab5cc91d2e52246c5a1892315924d6c5d98d7f2d72246c5a1879d0d9e2e8c2638a571516021c7379735136e5cde88493acae6b2474b97cb7526715ae62e28923159242ee3cc90bb2d715ca65ba91baae3f246c5a1891d176635fcb818ba30b8a4d2c4918ac926b62dd45a89642ae07171448e8bb32696246c5a1892315924d6c5ba8b510f3217fc2429642adbb08044c754e38a9256326e3cb7516a2278cb2194e30fdb117c3c440e38402038c3f68a1112ba371cb8196dd0a9e246c5a18a2914361e6c3778be9123a2eac5d98b751afe15145028e0523762a32b86ca8b096a02f42d4570392ba286c5088dd10ed2246c5a19703188e270484189ab24be08e418083212592208cb84c07500fa4c64b83c1bd10a95c0e3b4891b1686279c514891d123630341428be90f3e1e6c3778b75176635fc9a596632e0352ac269850f10bb009c8a9885d046a0caab72c7891c0a24eca56878cacc74ce45464dc78fda286c1008a111ba2371c2a49662adc74c3c45c4dc7adba247448d8b431b8d5b7665d895c9b8f) (ReplayFast.packedGroup 6 0x407e73280fb0fb63edc404824d09e530d64b68b752e5244647328a8c869719545a08201002e1914390834b203e288450b89db13da30d44d885c507b64c443b481b5123624945a188cd0f3e0c84b778e63270a22dc5058f9d0d41407e1a58b410402005c322984b203e274c4d48769123a246c4928b75168623349bd879b0f3e0c840f297ef270a280c252878cb097091432289d1134e1da448e891b124a2eac5ba8b43119a1e7c84183212e3a4e145008f9d2dc94e162a393b0a03f0d2c1228b410b8a4e141ed901f0ed22474491891b124a2eac5ba972915922d0c466935b0f3e612c4d0985ba6f65ecac25c79f2e522dd45d985c5190e1a748cd96e52f135ecc4d2501fa70a0d2c5a080170a8e407c0118087185a17141ed879b0f3e1bbc19093b12f12268484189b6af1317143b4891d17665ca4643869d1eae5e2280fcc2d034e17141ed879b0f3e1bbc190901f2f121da448e8b752e525ecabc4c99d0ed2466c48e501f8442407a9c2c5c5069609145a080170c8a267c9c28547185a420c3cf89b506424ec61128287160e0dc29c2c9cb0ed2273c48e891b124a2eac9fe919916ea2d0c46696e4a03f0a1c18383708697080400b86450696276c4f68769124a233448d8b43142e30d451085c5262206d432a8b410e420f6c3cd97890dde282c7ce93b08697005c5a082010c8a0d2c9c289d313ca0eac80f434b848a1da448e891b124a2eac5ba8b43119a1e7c19081ff08a6151c500834b2dc94e165a0801730964e144c457898ed2246c5a1879f0a8e5e229c2c5c507b608e412293110ed203cc48e8923123624945d58bb316ea5ca45648b43119a321c9ad879f0d3a0c848cd81ff2dca151c4dd82f52709612e00b8b410c8a1da44e585c50e422474491891b124a2ecc5648b43119a4d6c5f4879f064207fc2a38ccd999a273ac10c71514a64462b25d6bf2c952d065a08996afe3335c49956cf80d25ee226bc3ab17662d4426b51918d525fc28b3c57d21b25ecc3ed91670f392fbe0c9930730952d0610080170c8a2fbc6e89191141e574c5a089d0a3232fbc1008dd1002e19140a385212322288451489db2cd61da4b54c91d1246246c4778ac9168632f4663921d03c2121488783d70fd6224440c8ca501b204ca8c8cbef23221da2b22c2fd022e08e4133537b8d3a43128c8c91d1e035afc4c94c35986a3c025f7c20117de19f48c88c71142d46465f786a90cfa005c32294a50ed224745ba87893041410eb54897497df2fbcb678201275a56325f7d6cf002e1914a528bef30410ac63a9919101a603549a687990dde0ac415587e1011a410a5f7c76917de5b3c48e892312362dd45648b4326f64eb43c68789036e5912c29d17530a54dee00b864517de5b3c9d68245123a2dd43c68789059a616c5c4857b26f5617e052841902d609a29bdcb511766280c4e789e1137617141d5828726f62c329bcc0f326f1544e0049512b0b71a6c48e8b51133e26844d289a9075628e427a809329594ea65c493a92fee0eac4db5853805e1becbb056cf97de080400b96cf142e56344d38769123a2dd4c298d2912e9614e1108d2b28ea611c5b656cfad9e1514ade8bef2d9e15140d3801730a61da448e892312362dd45648b432c8b1e343c4869b30ae15f4b228d2905be61844bb5857934a34a44b9564592d259144d45853822e1da448e8b751a56341c26f822102961914c29844b073245d41f956cfad9e2d22c29cd2b3097002c0858191039d5b3e5f780170c8a5b3cc278c6f3095613e4ed89ed12fe0eac3b4891d16a22e2ac25c769123a2d44ba3984b13ca322c4bb584b8b8a22d4af78d2927d1611e06385bf29621d22b67cc6f2d9d60de22588d2ad9f005c3228bef034e608408b82211a56073c0c691752d9d60864ed89ed2ff70eac99d56cf805e5fecc0196cf0ed1600e4d48b89137d5fee0638b6cad9f5b3cb90d72113415b3e4918ac912362d0c9ad891d16a21e2434d96ceafef267c5c489b497df080400b864517de19f435494a50ed224745d98b752ad65e2e50b8f019442276c4f683ab27ad2fbe1008bef002e15c43b48f0112ea5e2cac657bf88864afabc5c91d16ea285c2a393ad304e064c63b878d2f1626f2780d7f72b192fbe2b89827002e19145f78545294a064cbf88f01144225dc3b4891d16ea008463b878d137e5e2e16697fb1c2d3c06a5297f103260084780810b047e3cb4bc58e1730413c062b894a52fe208840c9802109be609c005807d04823c04983854305ee072422484c92a360514bdf56459cca61825f7d8030ae2609cb22819b29ee60b42b7844317dd60b60528075001660a6120803aac8b15c4c139645305215bab22c075014e5912c15d4473053110c33c5827889645d48ce8212a8d351a4011582380ea150aa23c239288e008ac01c0170c8a5fdc9d68221300560863678129148a2cfac0cd19d005d600e0c98a7f3032600ac0dc5352c99600e4ed89ed12fe0eacc018d61059a1d4c6a458199aea600e0e797fba60e042c00557f78a8e5fdc0b3816f25795fc617e82212fe15fde95d93ad2fe3064c08b81ceafaf429453d57d3a14a5f0e2d28a8b08f2295abddca1f144e5d6e3719408aa473bb4a91800a9ddb08fc776571fa57e38bc22194c4adff090478056e3864e598ab5cc6ed07c617fa00bc017132d46be95f9660a333)))) (q (q (ReplayFast.packedGroup 6 0x5cc3682012d8a2474491891b16a22dd4b948ac916864d6caa4891b168624745ba85c50f3a407cb8155498b8a1bb480f96429b8f066c0784a39802e0804b628dc71472284c50789bd0db256341418d86947328e450e8d79144128e63b495491b2e270c5038769147233c2aa4c91b168656f4bf34dc78a8a371aa01d4030ed5371e00b82012d8a5f046e38a1d141e28844bb9549137d371e00b82012d8a371cbe0801704025b14c3685c50ed2248c56496b9123a246c5a184d32cc628bc4e3897f0db22f4c889879d0f360f8464d8327221d598e2e28b751b2e5ca49ad901f2cc6270abe0c01704025b14be08a1d141e28844df986f85063482be0c01704025b146e3986f002e0804b62986d0ed22474491891b16a22dd45648b432f82365cb94935b135a270c9bd8d530dda590abe0ca2f138e5f044d85875813a027c134586f802e0804b62986f1b8f284c50b89bd0db2278c2698769123a248c48d8d6916862e5499a879d064e371ac37c201002e5b143258769123a2d44c3682390a8e4eb466492bb022e603ac36c9e91b2e27b2c34cf9f075d13763a484dd0ced619607d8cb4b0c71a9cbdf584b8242039cc15583f951a02f453685acafdf0e949214017802e266abddc23f30f55ece11f82c8af13079c3a44fe581663f92bbed57105895d6e53c85e0adcf07c416256e584622022b54c2f72759506e10e86fb283557fe46d8d04a1cb062c1614fbb923a57e445a4d7ba98a0cbc1ba4ccd9766210c7dd88b49683001402948b7850e045c0b84017802e265a26bd6e71c610ac64e98e3113a906d66168d52802f080400b8645036a2d046e881470a42154c47685490a9e069c3b489231592135caf2891b16861e1c0a387210a4226441588e310f3e2fa44ea8a0513ce26ac45b8e6285634e948728923159224741d593111ac235ec4278a05135633342be82450561135e3b4891b1686248c564891d11de374414c84d7141e574c4e88a1114021e74aff85ff1c6215f40f083d7221e20a444890bb83b6329226bc925119a246c5a1891d16a25b9485d8e3113aa28144f38f9d07564c4426b84f501e65aa44bc56e596a22ecc4e98a1b13ca32c41d5931109ae13d407989772d5300f46d450bba74a42ec872cd7b13cd42ee48e8b5107564c4427a80f3007a47c46668d7b8dc65aa2666cb51075613d402189789683265c87281b5002e19141008b411af6283c4e890bb134e333463289bd2b2f30b484150bb8d4a23b4298964c9af7191435288ed0a9e14c43b4891b124a2d0c466964d0f3e311c6bd97ee968343940da80170c8a08042a78b412176283a5a0c54f0c8a2d02a71ceed00152d064c88769124a233448d8b43168235ee2a488ed034e19543c387210f361e7c5f486ef188e6094a7190831cc626ec4db88b7916e35eaa71c9a5133a3e748528a8ca1cb06d487285492b2d439610081b5002e4394a7156ab859e09dc1ab50e58a9e4392ab3c9a5046225ca9d2c57b139d44de6a88986a1cb152432289870af65fec4f050b5815200ba6bdc5c50ed2248c48e8bb3124a23344448b510756321c27a86a109564d3c02f840096831a94c1388ed060608845f741b584022d040da8d7b142a5eec5194d7b836a2d0410080170c8a4e9485a95d31af6579285ad0b52de6286a85ad04307ba1da44918ac92169410ebad89d4a03f1a7466781b30f1530d6a5281a7186a250449f8945116223945ba88cd21ca60fc3c64c358b8a0f6c3cf8c35118e3e742d380bb1ead30d65d98b751972616a0dac9970402263c6169043186a06d45a0901f0ed2247449288cd16ea1e6c3cf81e5226e1e6c3cf81e517d2559c4cc5137944244dc5015567a94a069c5ba9729226e5e22a91c967207340e44c1544b92d2420c4b55043985a06d45a0879b0d9e410a9c2c7bb21ad410ea5286a92ef9407e2a281b4986b005c322898686975314bd441b58caa2d0410080170c8a14841a58a1f142a276451989eb0b8a0f6c0da897d0de222bc4f598ad13b11bc61d585c517662dd4586934b2232399407d87db0fbe223c7db84390f820f5c1c541b5946627ac32289d9036a1bc44f585c5135e19144ec83db17662dd49a5937b178a5ecc3cf41b5946619144ec81b50de322bcc5641b58c8a27642e283db07562ecc5ba8b0d2696177c0da867d0de22f16b5589408de31e6c3cf86cf0dde0c84b319523178a27121a5c6551682080400b86450e420d2c3788c35203e285c4f19043134d407e32a86f1309e4e1480f89a112de509681c8768a03f17141ed83ab26221da448e891b17662d445ba97291686321c3cf869d203e5ecc4b45385933e25b43b4891d12362dd4b948b4326f63994ab346f193a6283c4f28a2112ee1da448e892312362ecc5a88b7511122d0c88c8e650f361e7c0f2919b0fb623ec378848708fa512a8cdccb90e9e4cda61ac645186a42ee4e88ccd93c61da448d8c0d315930d6322984f0b8a19143908c350ed22474491891b124a2eac5d98b752e522b245a188cd26b62fa4666919b13c225bc70290baa3372d0c5f4972916ea2d445d985c507564c4464381b52336407cb728972999b33344e54c358c8a151c3b4891d1246246c5648b4326b62fa43cd879f186a1b3c4c4832117665ca45ba8b510b8a0eac9888c87036a19f48cd901f12d60894a6287490cea0dd425f81992849) (ReplayFast.packedGroup 6 0x367c3da85930b2a60626cfc3390676367a884c00b1d0f139cc444201802e193ca0396690dee23dc74382012fb2544c37b88f730a61d5c3ac867528de0674bce821d2f3e002a743c6f711ee442425e8e86acd3005c37b833326e241ec3ac86732fb2110c17c97a8a80f501c47681972cd25cb68759703923a2dd4c218998acd3501c4768197280e005c37b93ad1d3a59a4ac58ad30f615b7600f97d8acd31bdc3ac91750ce62b4c23297a8a80f005ca0390ab803a1bdc855948aa80f005c3278b490dee131cbae507bae5a005a0cbc1971732065c83d94072cc70074a5254078c8a005c2a680230442464437b94072caf06fc54b5583809a00eaa03c1171e5a073c0c68145280e560c136823d08223b4aac1c04d002a002c0b8825b1d71501e3ac867304da112cb39507b832e005c37b864f0a9a1514a52801d20f623dc58382232212033425e916106e941ee00b86f720f61ebcac59582a0f741eca0355838b2a5e42a03c7590cea06f4a5e536d8eb209a2100c7b12b1645820cbc017040239bc9b694070d5239bc37b95830f621ebcac585950a6219ec0cb946eab07029c3ac985ea80f08e417f985e9f930cec7e4536d84021aa4737867d28d602940538eb304e2571c3b548f7866e16543da485589ca23da3ecd66900150806100801728d61bdc3ec8b4910aa19d433985310f6a51bc19b985290ab0ccc3da853314c91f66100801726da27b44db88550c9e1da448e8b7517121f644d0536d8402005c42a864f0ed224745ba87d9267647f41d59475142d47f6bfb89da8fb308e43ec80a730bd3f26ac5802e90ab08045a480170dee19147e480a5014e19d442a95829f932d24bec801690bb26ec5c489a48fb32d24bec4201802e0804324c54b1cdd080637b858b0f5e1d6433a8201131113d6ba682bf067908069d681bf037a099c1368271007a339200bc0170fb20804511885d0c96051c324834909ea3f245188a2b0da2286433f8a350ed22474491935f176635a45648bef2cae1c9c54283a5035a08340698a83106513d632483490fb25b7450682011432288c2e28017146228d442e864b028e47f44c084f50cfa299c043827d190a333c49181031ad22fbc775936d227d2fbe5648d690dba4d340ea872689eb21742a787d923fa192400b8201143228d442e864b0ed224745a88843130209f44f78043247a154c4768cf709ea2d840d38bef1f6e0eb44d98ca30fb54d760c998972e7947f632482012e062172324c7d92dba28341008a191446171400b8a31146a217432483f70c96051c4e491fd145619fc368935d13025f3461b927711ae44fc48e892301f612bc2548b511ad22b243938d0d04060df43de9868a6bb28c451586d1143219fc51a82450a9e27bc3b4891d12464d7c5d98d691592595c3938a85074a08240699406a3fb2724a3597cd28d6260461b89250ff624744218b51141a28641fb814720363f22615cc2b11e11f6610087d9131d225e8da88971071396e3a98f068fb31f644cb4add8aaa299a51cc4d31e911f6610080170c9619241fb885d2cc628e433e81470a42153c47685490d6637443ec81471cb62b74c5889889cb758944bd897312f225bc3b4891d1246246c5d988ef1cb635a45648b4319624b1c3938bd331224e548da8b811122443a56ed62523fa27a41a4935c94df05f456e4a39802e5f041008dd12cc62174325854f0aa615245379625028e624cc4a8769123a248c48d8ac916862f4c51c8bccb1633214491891b15922d0cc588bd2a6bb289413e8c851246361c564935cb16333dc283909caf83598c42e8201002e19241fb864b028e5f043ecc97704fa1dac48e892516a2210c3fd827d0a9e23b42a489e5034e280c0218cf7247a13d480c8fb7075a1f643ed80110176018251cca391aad62564bd89e9135a321413e804304622474666904516a20b6453c84f4af831714b31885d0402005c32581470a9e154c4768769123a248c48d8ac916865f045b0821f312a1b645e68bd314721e6a5f7c19314fe2fbabe0c5c50a921da44918ac9124e1f4c48d8b43123a153c5d697c10db22f345e998b11472512ac58cf2113c226dc7b089a0b1574f4426684910ce528e6242850714712fbe10f8beeb153002cc4bc193260d62564bd89e904fa32140218cf7123a1d4c5a88843199a13d40798a79039e328c0c989acb1272a7c3ca588591da087c1b8588383de03ac0a24f499e5e3d22537d5b914dd61ee4778af2b0ef07240e28170af8328744e1897b13d226b42e282770ed20c94118891d1236249c66688b516861f4c07d901925025aaab31c99710ba598c1009703802e192cb7cc2870616153c4768555022e5be2b31c85d002e598ab6ec54910b95b1601e949eacc751acb12855311da45443ca81c11496246c5a195cf30620c8496451fdac4a28744e18a25050647f46c3564391a6529280fc283139121764cd801704025b1442e901f1426283c36c958d1aad407e00b82012d8a1da410080172d8a217480f891d16ea44bc4cc501f945e287450395b70b8a1da448e892312362eac5ba972915922d0c702901f2d726182aa4cd97140d2176b6e899110ba266251cc79d116a078406d92d490bb151451c801704025b14aa4876906922474491891b15922d0c606935b0f3e2fa46cb85c52bee143c42e88b4aa93005c10096c50ed2)) (q (ReplayFast.packedGroup 6 0x2ecc5ba98d90692051c3c682cd2f9a6064bba89290fcd5f3614397cd06e11f9e6b489a7135a26949ec8bef173a1c9c39281b3041a12a43f358d9832e62eac66c017032e63643da9437319963662a682b30e1a63562248918b1a3005c0cb87b30f5e07e4c67802f066e6332c67c70d05656336c5d8768b18f31bc98d58c3952e06fc18d58bb923a62e64c78b75316162de98d8984b16751d4c58c7890f1a4f6434882d5138562563488994b1130a1c086826eade30a1cb78585f934e35e44d6584581260bbabbbc78d059a2ae42b7985f2eed606650e892913512ae62218ab8af9b059c133573d843e0dbaa88d7751252260a6f4cb7511de1e2c6f4865f0da251664d6931b13854f56b1795de9fa727b455acc8b12fd065e0cb89968fe71c1419a87b4832f065c31b80170fe6366cb9e85710b261654a8894591fa61adc362873100ea00bc19c8ab5059a4aeca6293d4a8b351640175511802e162c6cd8637034a137ca888fd30d8a147c755573d802e065c3f9973d2c2a3f4ab9ec6f70d464accc13867522ea066c017833b2dff002cb2cc4e72dfd50a635c94a49e7b064ca5247f3832e18dc00b87f30b2616542c58f3d0d6a1e544768553038a5cf279ec0170fe6162c0cb86370b2a164c2b881a52cb21da448d8c0d28521da448e8b751e7a4584017821d0f1a1e24166867d06ea59b4264801f019959664cc858b0b2a164cb2c9663294a153436282232e7b1324c228748acb34684b31984f0d8a17d2a88c6f712213cf63b4891d12362dd460691fd2b5a600a3f9c197034a54440cb86370c72069400b96590f661ed439887390bea62244cc87b50dee1c1436787f3275a5cf4c0c81c91e795cf63b4891d12462b244c397cd16ea5cf460098028fe71d5c3b4891d16ea1fcc695829186ea38942a180a105211d0616687408fe71fcc8d05889933217d4c278769123a2dd4c4498939a561d02c44c769123a2dd4c2798428fe71da448e8b510fe6614e01e8cc91311613e08e94a4acb359644cc5819a75a1ae4111957a8fe71fccbecc7cb13055f369d686b916595966b2c8017032e18dc31c81a52fb25b84c0c97cc8fe709143b4891d16ea1e343f982cd04e24db2c0cc349048a3b9c3f9551988ca150a3f9c9910ed224745ba87890f1a06dc5a889930d1a17344c48b67234a3324a5587df0fb60bbc11a87f32a32261abe6c1a52dc218dcbe657f7ae6a2a32becc1a50ed25d1cb70891d16a2264c4c484d3199243e40218976adc31bdc35197c0acb315142a894a51332005c0cb81a50d8a18e43b4891d124a2dd44668b2d0f1a0b3436298573086088c19b8335005e5b8425085ad016e5962be9c281192e3ef47f480f520095f363b4891d16ea47f43b48923159224745ba8b5130061e343c481b71bd21a3460086e70dca26248d28a8caf835884bcfc67524ba17d2bc8c3392a561d644768533228151668ce8e6f00ea5162b33c24121e1590e22496671f8d46ce2249642a1571a948554fc79cde45d26cfc2d516ea213c98d82ab0cfa3f1a0cbc997131e367c6238769123a26645ba8c7b032d367e0cb8d9f2366558eaa788eca36746cc3b44197832e264aa83d7d30a1d367e6cf95070c8a554cab14fc986723f22a83cd9f2a0e554e47686bd2525541ea838769123a065caa955078a9e541abc5d70313a143c629990f0aebb1da4aa9891ca36746cc4c75563832e558aaf6c0bf26e5554e6e895ed2aa65cf6514897924f62702af6ca17137a49ec4ba555396ea2ecc63d89ed13b65e2c4bf868b2aa5541e0cb92dbaa0e1da28d9c91d16ea4b6a6cfd1b30a92367c32291b30a9e1da448e8843032e3744476954f1e065d1c4c194ab13c625bc4a988fd136d367e00b91b30c9e57b42c985952f6e367ab96d4ab13115c0e50798ad13c55b764e5896d2ce3134cb7256699352267caf78c7c9b3f23b435e8d9eabdb005c32791b30a9e1da44918ac9032e374447686bd2a9e2914ba393a91b3e1b3caf68a0f17fe2742af6c76912462b24a5594e393ca35444e553a9805600b4381833d0f6946ce8d98998a3ff210c1188277059e22d48fd91fea367065c83dc769123a2dd455844f595d6264a100c3ab1ac1065e00b86f704021cf47378197002e13d42c980a1014e50dc1ba44f591ee46cc3da83352ce1065e10086a9275a005c10084f51cde01d4a2c86f70d4a065c83d8ab3275151668ef87591bbd4ea68d987af0a861d6474e95eca0f72e64100504b8672538a71bc3a914f53086b7d878a89eb080473786a50cfa065c2a8907b0ed224745d98c212f15080627a8201002e4ea437b88f70a8a1544a528e37209612f4bc888f722c21ed227ac4f528b151c610d802ea8b308040cb854f148a501eb81876aa3b7308448e507b8c8a5cb227ac20120f65292100c0170dee080432284f5044a1d249d491db2097412c2c984c8a753007c01097d8a0971bdc3d787b528e245d482551db8dee162c5c794370f6913d600b90ab09e9367e4768553044213243a444f5802e1bdc6cf82010c8a065c27a91db0b261654017821b0e921374264818d2db9476e37b91db0f6913d61008645032e005c37b8769123a367c2c5854723661ebc3da875928e219d4b10844b09ea5164796800b007600f49d4984f142d4ea65ba8b5128ea33249d489a096272c4c4b350aba15623b26cfc0170dee) (q (ReplayFast.packedGroup 6 0x381449d58f1817e0182b25d7450dc65f7a26bc991133263c426b899aa65b2ffcb5f88e289af023c32086350c8663c4c8184d71ba2410cb2589ab140a15ec1ed857b07ba257499692ad075223544968d7f30b643645e587db12822394ba987baac97023c32099030c6a63c426b964b20874e94821564b811e190431a98f13206135c371964a89af2864508958d09ad3aee34383ab14a731ec5298ebab20f15ec55d590596a213baaf3c3ab2bcd640ec78808f0c6a19042a289911ba2266cbf9898713322ffc4718bb32e6226241d5898eb20351144c058ff93aa1b8c4ee58fd910a488ac7dd5d3143163de4f386e313dd63c604786350c821d7c549958b0f5e1b3c38298f109be00bc19b80af0a8610a4c7b98f99352283c50d8a21137e1a1c5758ae9263563de6e8899931eb5a944998ab0b1e3023c3af87af0c6a1b3c32098d7932263564c48999131e261c77293f0b19f23dc01758cdad1223dac0cc66d01e15cb611a9152ace323b429a86b32ebd45c68b884f09027204c082559395ce2402047c08f132d4f0e10186dd27853eee36081130be9342e4d6894d19c62672596c5cd132129be4bc8c971381225e4ad895d0b9a254cb38894886b326dc67f896a861b125c22742b3817e2812047c2b30a92023c0d288ed0d822cb41598549011e069418688ed0d82312c77f89830bea03ccc66430d91da1b040d281190be9023e0cb864b30320acc00b808f0eae0d6418687ae89db5d1c45a435989a21d6c26f876912462b2448e88ef06b2264c4ca8991131e2a9c3688a8515e6043453743599ba25d1c522898306b21da448d8dd12dc9023e0cb864b30320acc04784ed061b153c1a4814711da5b0418696f9034e1da448e8b510d9e1484c7b8d0b0ed2248c6b4891d11de2d445d9891b1ba2225cac98978912f3eec32f86610e4e1c9422b84770302225c10655939422286c4f39267161513b60cb98190c960acc2a788ed31aa0c4408b94f309d941168fb91fe9f7757dcb72897a811f023c0cb864b056623b418881170a9e60646e880170ed2247447784ed04e2099c1178759047a1edcb6a85430852264c4ca88b509a6278cc6789e489db3744c788fbb0ed1023ec0c81970566005c2a788ed208a1e4c0e387b50ed25b04190891d2e8e2d44c7b808f11ee13b4138959289db3744b96408f8ed2249c3e9891d16a25b046e88a4506b213b4b55808f04062652047c2cf011d41161598c4331ad13b64e189bd136e63d44e04359a95625ba047c76b124e1f4c1ac89231592247442788431236374464b9045011e63e4b728995055613b40c189e522a63432c7cca1114f2279ac7bc9a7135a26844d5896931eb499c9af58f38056001c222807f0a854d864ba927126c225eac67c6d1258d606615981973032192c62586ab034a17d4079954521d6260cc66c985123a210cc6658198566633c0d2981911d9633e1598ef90566153c47698d70622045ca7998cf31e308bc3a9826d131200f463c58ef931232244b358ed92ea17144bb58d991da14d446958d78566153cc6ad747148a633e4c48991131e1714a5558cd992e259abbbc9c3059e25ea159c9990ed2065c1599776b12b24745ba983aab77126c24b95baad1300ac0148718958b0734136474180565a22159c999002e633c3878ac505666254c6681a50e8200ba8edc11327591d069d68fd50386047477f891d16ea1e348ed83370e81476e8ed8efeb19f2b1415981a5319e63462a5915ab19f17d433a81bd2759633638698bba0824eb29c8cb5127213a463868e90b12b2b1415981a5312760649d64ac5958a065c4cc97c18ed25dde48e969f96ea1f9a999cc6f2eed0a465ba8497005a00ac0d28291154e1e2433e85f5022a5a6a148c54301362d246ca983b0f1a08a43ae82cd0f520a42945c51b29a92b164cc82b3251618fcbe080170e1e1c340d28197158a1d5c3ac87a90ed224745ba802f2ad617d492e950b14fe19e42219333022a0474005802300f25a7a999cb7526652b1656282b3251618fcbe080170e1e1c340d28769123a2dd4017956b0bea497453f86790886624c27385410016044c08a802330860cdc06180b4b1271d74aa380e91692047ac2fcb4922452b164cc801705660694be0870f251618fc0cb8ac50f521da448e8b752ad617d4a85984f2667624cc214ac5a666137caa387691dfa24744c18ac512cd4cce26f91230d5e3f540de8a7ea5170accbe08999034a005c386870f032e19443b4891d16ea00bcab585f50236610c00b8337034a065c32898190f1a1e24166867d266617d4087816728e60dbc221928aa247112c8919512b03304647ea57c1933231bc0cb87e7002e0acc0d297c09fbf0a1c7ef57c18ed224745ba87b52ad65f02761c5cd1d855ddebbb94a4af9b1544a52915b1faa06f433a57778f1219f42fa811d2d35410622488d28fcf54843c442b39332005c0cb87e70c960accc678769123a2dd4c5d916131ae1c3c01780c7275a087c820516183f25baa159c017032e1ed41598769317623dc8b042b3832e1f9c159854731a91f9e4cc81970c96005cc6887570eb21f9c3b4891d16a22dd4bbb87a93176617c3c687891a520b34c4a89e312ea3324148803d02ce604abbbc1970fce1da448e8b7531a20acc3ac97770c951f9e3b48017032e6344c6687a90d9e1d64325891d1246) (ReplayFast.packedGroup 6 0x1d6462494a496f3023c14884df046e3ad426b81a52cc618ec1dd8545132a243c4cc94a5023a1f64026800b31e617d41f9867d1ede10a45bc8ec311de55d25bcca2b13aa394450247d9823a523c2fa43bb834a456c3ec9616846f135c14882372086023c323828b07763a2cb178b792cc6483c3af84df0a9a529408b932d1d6a002cc7983f3073210a46f48a2f14525c3caad8ec29bd337446f49574a9ab1d7ca6a532da8be2c1c27f826e9d17023c3af84df1d6a0a2c323966316f23a2c0055043811e08dc323829109ae56642a28dd1314a628cada961b2c4a4cb4821561b94622774487932cab33023c145864709ae56641ddcded02960eec3668503291d566604786470516137c26b96631d162de4005823b021a570c2a694a5160e4adcbc6975f2b32630a5bcc23d009a2de4a524e8b90aa63cc1f942378522023c26b864d0a2a08dc3af8e8b20de535654987af0e824f12837c28928bd3a2e3af84df1d6a3a2c0a583c1076e1b340e681cb1a0e002a745c75f09be3ad428a8505009a002c1b187b2846f0a4404784d7046e598c2a2854d294a41bc1448b071d161d6413381c306e20de405580cca0df5dbcb0d4e8b8522023c26b864d0a2a1e02487d6250da228aa11bc4d70c9a137c047823702960f041db86cd039a072c683800b04763ad43bb92b6846f135c047864d0a2a137c2a2850500261534a52804d121e1d643bb8e8b04ce4adc0df98ab046e19e420f844907e93a2e0e58111046e002a487c4df0a0a013475a800b1d72096c3c04291933241bc047875f121e069426b94d505221e9c3d793c50e82151c2a58289176e2c1c011811d0b7a3a2c2fa4291811e18ec26b863d0ebe1ebc54993c5052255d2b8cc9e72c92272aa6ad06f011e1d7c487863b034a5c643d7870d07e62154c6894d4ae3341bc26b890f30021c34367808f034a26543af863b131a5c644c3580195c6023ab8cc3f310aa12c4a43867d29ab53542fa5649a5e627829dbcb07212b61d41b9506f93324254047890f0c76135c4cd8987130658944ca95211326173475388e315922dd447789431cae41bc33050959332135c48790950fb20694c689616a73708ec9db5095921e135c4cd96490fb3023c0d287570eb21ddc9cd8c49212a17d408a947308861f640115649811e18ec4ca86d9034a585c33e8987300219f436c9417034a59249cd8eb5122d5926268875b212a0a247058c131375585e2fa823729ab045448b541587562772a00c1c3038a09b2487c90f1331332e26983ab1aa26414471490f921e135ca0a86c302965004665898ea803023c3af87a70f5e5a249e28af90a8e1244a00828b0f021d04583854b0046087c2de8378a803193428b94d49997505426b808f1996191cb0b8d9730da275c1d59400ac2f27bc4ee83ab2c2d332e26b9415121e023c3268ccb2ed6586a665c51705122edc2a387570eb24eb4583801d2e32099c0e1837106f2593c06380532c22001c6655415931e243c04784d72c92191ca0a875f0f4e1ebc367870d22c22654b6e98fd930e1a449f856dd8d2226844db94e31a3e4c6ab24c90f09ae023c3268517282a1d7c3d38bb70f5e1b3c387833d0156170c25089950d22521ea438788ab8b254c89089b6a82b135c8b34c35986a26ca8b3d76b1335413650584d3145e276c6e2c3dd09623712487c90f1331372697389869b234fbc4eb490f931e135c0478dc91336243c6c84e2997de459a6c8c75f0f5e1b3c4c4898d132a074c4c9490f9b92135c04795c50c8e36444d0899f134e0eac4874d91933636444e88a1313c628041ee84d309623924a3a89331b42221c82684f09b230a2c7248e29282a2614348931b126623646c88986a82b275c1d59415316138a64f089e9139626dc258869107ba4c6c499893511b2221c4728d69173a0ffc5e78cbf01e6003471455c59306263c26b8dc9011e17144cd8e4913122654348898505aa4c6c9e18933126e23644669167a696171446c85df074a134c4188235129626349208c9b20a64292724c75f15261ebc547c335066e2a3a6e4c4d72ed930d6b2489ac8a13284c5088a011c92330a26bc991011e135c60c899b1332023c31a898f011e19044c389830a1215144c6857b186914260478509111b18d44c745099306023c32184d722ce1904284898713121bc64a58e0b0b8a488c4428883111a26145d98b5116221f4c75880e31972469cae245098b8a023c32085470caa190c2908509129a2684af7899f07ba304462c89690de263f262cc289160e2f82284c5c5011e19042a393790a125b7462c896c8a13171432183dd0a120eac2698dc912922aa61188aa9171537261d59223274e2212284c5c512a625bcc5e823105b609e46e488410a124ab29bcc289160e261cafc85c513122f861d58be1045e202446a88a1161a4de42794be1875609a4133803d01e62f82c86c0e50015640e4de958d27f9459e04786413206459cad6590b936a4e949fe5909864a304e1ee8c12ab5b26844cf99071349459e3208987131a459cc848933116256b2c84c98d321222bcad659098c86171486c937b176632e4c8451678b8a263447188e915922ecc5ba88cd128632e486c937b22cd56b62bd95acb213252cae2c5c52ea60f74ae285fea2cf459c49d5903811e18d432089d1134e2804ac69703115e22c45ba88c91282))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe6e2808f0efe1d643ab87a1046e15bc239846508d6150c3a1874d03da1c7c015961100fe00140ef47a1811e1e84112828d1fd64c2e05380a106f13fae737856f1f7311ac3a647a18f423712665d74719960174af789692cfa2d626e2d74719960174af7894d12d259f47dc4ccb80ba26825dec5190f091e860478b4916420a243ab8785279e146400982371cde15bc7e3951309864c2a11bc309014a4db2047c2370a9e023c5de86350f4208dc8128c4b034a23b40e48fd529a92ef611b85492f1a08dc04787a115c62a4c19086cf0ebe2ef432386432eee5d1ca6a85551f865ffc4c88ccb059a5e8c1388dc5134e278c4de8fe314013716c0098511fd63712c00c9a113c226dca7188eb0fa63d7a6e2cdc51369332e4eb89e91996284abffc97712f625bc4ba896d12e637162698dc4aeef023c5de87a10c8e1d7c14697a2a7df25dc4b7897527de25b26c8cd9114392ef6bc68237011e1e8454983212ffe6004ba394d5132a15547e182cd12ce260c4c28eb1177a254c7f18956977b082c4c7810117790eee4af89ad12f6270cbbb827304620eeac3bc9750cfe25e2709ce13061957eeafd89e8b0035ffc32687a1046e023c5498ae30ebe310c62a85551df20cdc9e2849111da1e4c0e398010ef6004c20f8c4f09ca63cac00c0cd06f15ffebc68237011e1e843af8641188e5f5e14797a38a321e02186c00709ce0c342a1578d846e023c3d0956328d6584ca6a575f8aa623b48a8967f83961e523d0c2370a9208dc04787a12b57312c31a863d0c7656b4ad597ff2d1e1b6402e894d133e26944ce83dd0af612c410590e312021cb2ad6d0250aa645423d0c2370a921e82ad2c3792c9e02ac5e154619302277480989648f4359fc11b808f0f42191c32189912e8e56944c794612ebd569650e89e914261714bd147a1acfe08dc04795ad0c825e34beb97ff2b4a3be43d0578daf1a2872ad6d67f046e1934ad68c471352288c507895b12ee56e45cd89bea2d726f44d389751432278c8b58a00a8c317143908c431df219f4b07890f28c226cc4ee97e9046236e2a30d80128c1614666589ceb00317149f8899f274a28e2a30c9e128c2538abffc05d13515f5e39089a712ea3afc50c55a5ab4a26cc4c089652fd228ac1189008ab4b1c84ada805d2ffa25344d295a51a9d5e8eadb95a929fd5e36b3f8237011e56b432089ad142625ec4af95f70b8a08c440488d51082341447e867d1886270aad6c2370a9259fcad69300a30326044ee89652fd24602ad6d68f00ba56b2b3fc237011e1524bc6967f0c8e2644ab1946b2df25e8ab3fd67f13215e36bc68236af476294bafc99b0db25e8c4cf975f13495e8e36c8e0d12822394a718987110e0eacbd1578daac62652bc3c57b21215d7ea308d50acff023c11b9563132a584c2a487a0ac27310c1448555061623b48b3c1cb291e459c13354799366269c4a689a5135626742bd820b0cfe38e23d0c983131a26144a5947913361b642bd87a0a8f3263c34a86930b8a266c4c486d91c16354c2bd84d328f234ec4a2812d07c22334beb51678066014a64cc63d1d7d08de11b899097f304346f544d78712177a11bc999046e5d1c0478c992c26151426b863b22ce59fc470808f09be1d7c54987af06424f1424b854300c6260c16d8bf910a624e43c648e192f625cc4b6960911c225e2b3fc4d7011e32648b382372c26137c3af863d0eba259cb3f8a9313060c8469489390fa66142b3fc4df15260cd419b85512cfd585e16d8982ab8b472c4c4503f8a16254481f895c9c5b38b4ae256139332023c64c82372e8e18f44b3898305b626246948933108a42644a555b580ba25a28b3c08f193218f4ada503f8b9a36e681f8bfe993326644c784d7046e023c64c86471b721514b098515132a1a444c19747011e517c138896705b6373c4a54c999332263cb0b808f1b72459c26b864d046e260c34885c51932308449988e5226e1d7c66a4c998a8a1d7c1468a930f5e005419b86cf24ae5294494821f12660de44728c9930ed585e26b8994a2cf36e426b9167145e285c4ed8a3707ba2f4ca3085451415459e26b9167131d36e611b84d71b7226644c7808f2e8e26544c486910b8a191c269880911aa259c6f4cd05129536e66f4808f0ebe36e450b89ed13b633546654db9931e37a4047875f046e135c3d786cf2c2e1a446dc961b134136e626b82371bd2023c3af87af0d9e585c348892fae8e24bc2e284d327de20c46dc896c925f25bca7182db125e238ab0dd3f1133d585e2e289ad2bee275c4bd8d51046240fa6f4c08f2b6a191c6f45101a75a34a40d38933125a36844438b4319923dec880879c9bd308dc26b8de92e8e26544c785c51b2e1a444f789dd2fd20eac89255b5846e135cb5a55abaffe28c26c8c9e91b22284aaccc1f5028955d651786d9146d556e50986d914314cb60159786a08717144c74e8badde3f8a6f4ca2f142e27b44ed8a370db2332a624c4730d991f668e589ee8777472c4f442919332365c4c74237877608dc0d28291011e135ca52811d1faa1f645bcc28929a91f6614894a5046e0694047811d1faa18ec1dd84df0ebe3ad4b3184d70fb2013400598f30bea0fcc33e8f6f085226544c985cd1d861b44b5288f08777023c14882370a8a598c31d84d707762de414495aa96f308dc0d2829116f2) (ReplayFast.packedGroup 6 0x1c644b3849108420e6cb0b905384e245344c44e0b986a01fc0478e0b2246414c4c851238d4617bc6e9961d21ef48dc112840f0e99414e61a97471c16414c4d295ef136626ac2bd8f5ca0a7023c61a8e0b00ba08946e2c28d1b89382e3af9053152530d661a89989ba7606483b4c3593062614047807f186a374c87b98a53156448c4cd89911d620b54705899512961b6410592c51aa5448e1459123292e145c3ac8ba6b157266cb129521282d629687b808f0de2617c4c19147930a0054c52899b1312134c8a38990b14b046c14592b902f605dc10d8144a28f3ac48a396dd13261d4437196a4a28f0c9416a8865126625041ab931b0f3a07f433e9146a1ef1d7c3d387af03f243dc0d0833cb147010c6d0884517163e3c12b4c29846230a44f750f7811e1d7c3be85170f4e1ebc0fc94d531a217bc2f8846321ed41de35185ef0be2118c83b586d8eae150c9d684630d7217ba61acc351331403e1678231008609d48074d8d89623632c2fc6a30bde17c4231811d022a51ca9ecc985171224cc9ec8da10d464b7466f58198d4617bc2f884630232043ca3957ff88c617ba614c04304ea4534614938caf4714646da56dd906217344c94dd39ba62622b25c11515f5448e08d949722762bec3ad86af2245586e2319513a14643de92e8678986b260c61a898d130a2e244968b4321ee266a9ecc92d1686592c4cd52a3934226944ce89b32a2625a26d1cf4d1b46559c8e94da3a5465e8c351874f0bde0e6c6d151d3adf626ec8e98972a547610cbd1892d0b9a2d0cba28a2a9e9b27844db89ef1e9a25ba61acc351305368e6d19842a53b1d043db4dd3b08624cc6d092a2986b30d43af807f011e1dfc54987af29aa07e44c4833d015e374c1458143253a1d6c27384e500160454c0c85f0a53b617caa34dd384e20a3c6e984d109ce1394005810f0be217ccab5839b1b45374e2a1866b308617c449980f3108a2c4a61ac98315261d7c03f808f0efe2b8c381870518320cf40578989186a0686549875f011e1dfc5718705183237940a18dd30eb6139c272800b022a2bf40d080f09ba754c43ae82590be530d6b7d828f125e139c272800b021e17c42f9867d07361e3c49b87d109a213ba497c54308ca113c1868dd280ff01fc4cc46f18a2e4d443c2407f931e01fc94e86f1011e24bc4d489a127b230d43af87af2dba1b3cb0d492f93224a7437897ff011e26546cb869113361d7c3d786cf164224babffc07f253a1bc404785170f0a0a2414696b52dbb145c3c2875f0f4e4a1c19a9611ad9a12ec017529d931e264494e96110de226546cb899b0ebe1ebc36798fca53b264403f85170de2023c3be89950ebe4a72b08c6f100fe023c4d089e513c627a4c3689b70b8a1a444f782d50ebe1ebc3c586cf126624d4b6e88d911ca35a428b85df0bfe1c941cd8e2987a6128420e46f180fe023c71489890de24fcc144828d131e5d1c8599379a6f225da378c9831322263c03f8e292c2226240478db50de24d4626385c301424eb4065802b00524d44bc6c74d0e961aa438f561180fe38a44c4808f0a2e5844378c99b21665d1c14586f1130d584660c8ae30d9e6352714ce2913054de64e9895b09a6421613c90849c534de4714543380860b6c11884d310122284496884117164e242ee8254a7cf08940bc817b01ca52840928379039639529bcc991131e023c03f87850a2e262485997470a8e4de28b0c22502f205ec072814503ee07d43a585c106ed42ce2e284d3116a238ca198986a0a7562ca1b4e29931e023c4c489910efe1d7c4cd97ff130901fe4cc8e2922c201fc1388289051a42ca03fc07f0ebe023c3bf4e29933226444c7916120a64f9c14589830b8a26244c298b1132a24cc49a89370d2223644668e28a7cf263c4c89161131262c44998da111b2414c9f3822f0ea613c401e826b01e62e744ca53e7a2c22624bc698b0a78736849085053931a414c4d489e5137e36b44bb5053a2c2414c9e1875131da47549f353c3a2c2414cc21893311ca22c46d088d92c221d4c9e189ad134e25a45ce824d09e14f0e3a996fb046208d44bd897512d6337c9e18b25074a2962829c9a113c626dc4b789e92df617145318231278624cc49b88d9108a20c44668b9d09b609d465180bf020603ec64d8eeb20a616aa8b0c07f0ebe2b8c549958b22c2266403f8a930ebe023c3bf8271064230644c68ab112721f4c4c1985188562612bb5ccd7128101fe03f976b2a93282c5008a032a922832bb5d76b132128e651b95bd14715dae4cc807f13366004bb588a5aab656344528c92b00361b44f14c15971224e43e98c14a3a709d48e957ff89a617145c4954d12661bb43778da110621fac277823523ad5fc626990832ac33cbc49f543389a617143f78abf07563544ab085df0d9e50ca04bc031012e014a563c22f0ea62b1c13457a3af4628dc4e48dad13015e8e98582312c225dda985c97f261625aa745ca371d16271a7d8cfb113695e362e297f0aeef56f4b6dd183138d5846bf89842a1fb134c87e4fb98eaa212cb6d407f8e4201fc7dc55138af6460a7dcc983131a3ee44cd95131332640c4c2943121ed544e4f689ef136e4c2e2bd93fc9f7326a45108a232b724ff44df4ccb9336261cc83898e80ff01fc1388289051a332a03fc08f00fe08946e2c7a1261615ba3d0c4731f71)) (q (ReplayFast.packedGroup 6 0x90a236c46d099922fe4d0899d134a15c48c1472b8c861d122c3c8f30fdd12262e885cf0b9a134cb678699041243544998935125a22c46b4884d266a143c24485870db2505a244c48908f61caa2c3c587117e230c40087c900d20c8cb4a53358bf64cd2b67c2cf046231dc496884d0f82200c41596ce97bb130c5ee591b8db23d22c8ccefb322a2a2cc8bc04509e1645634a810316154a6626a9298ac4f1e5cb134e958cfe3a52bf0c6a32fc102160028084a53f0a0494f59138b4233ba3c9c7931c81519e31b9466b2231accb26582989aa14aa487c721121d315e2a78c56aa9f553c6fc57df8e0e1d7c3d7858b0b1e1ec40598bc3206200bc0f8867b2c42119ca2e501b84ea406a7f7c4891fdd3d6e3748f5aa9fb01f4c1454b78f2e5f7a7b9c4d31ee523862fc88e0810b52dc04247c38b0a1f0a608c3e3182139fe11c8e7e861f151c1874aa183362a823c9c79329f9527e010949ea27b08e489e40dd848a0372b21c5932c85632619798c894bb2a9c52e4e178042385a82ec02120b958d611f9634aab31734aac54838012520a9dec76327794e36118938ca0971c3c82552878b224a1a45bc21f116d243e2fc890eab8708ecae151e78ec6479aa4cc473293151463b19450a7db131c9f648f588ae23d2a2dc02d28b546d622b91b4a587140c96152858ec64a1204cc2b901315f5605497d4a4c70e3c931529b839a4a6ac81ca8b0fb6295cc818a82a2db08c48b68d28a15342a41d8590f8d5617c2822cc37124e1f4c4918ac9123a09dc16789e513ce57d46868a8507c64112c84c5a32441640e36e81310c0163f636e91f70c015e1e36d8a56aed708cc8a9561b864e1bbc3d155fd8af638c248fc91f1281405e03f89968fb31a8c8ba407f80fe15243ec4b79b04a273c4da8fe312d91f663ec95fd13511f663ec807f202e3be4c818b792c36023cafd976b2bfb1f6403f90171df2640c5bc95fd2c355dae4d089a5133e5e1c4d3561bb1fa2872afdc6ab0bde37d6b0d85f096f3023c03f90172bf664141fb990316f23be43ec8df5130657f64c892fd8db25daa6faca07135a28744f495f7138656dc50985c5017e420c4a089451b4222c441888cd1df6143c11a85ab1bea0f8464d92fcabf7640c5bc807f202e1f6404795fd277f3be4afd990f32123d347ff902d0db20c949df590f93422694af7899d12d215ec45159098d5617bc1cd8ef91e9a38344a08da1320f2e2c4b355fdb2062de403f90171df21f648b5974713063a647a696271282251c26988310fa61714afe55fbabf626b2c82c6ab2a8a17c2c81cb79133563f650389ad2bee270cc8489d6b163374445a588589ca2beabb5ce0d128a23344c6857b0b4e02fc4c256b593762704b0289b4abf7270cad2c3252bf551e64c0900f1391405e03f854900fe023c2a98555202e1afc611501780fe23b42a987d916f2023c80b975f22a25694b0989912d6a51e2b62ceb1130951e6a3c89acad6b26246e88995121e134c4cd8e0d1282368441884f1045e5b12ad2c28b2b821d643bf501796f21f6403f808f202e5694b5a56d9942625ec4eb901312bd5186a308a18ab4b23b462181c70396154c5b0828d310a56940b950179ba22de43ec9016ac0b19fc9765017ae8e260c7a68e9909a622d4404893f1142589c278804313011f665bc807f011e1f64ad3841b8d4a1e5447681bf14fe59ecab18549202e071474683f50e8a1bec3a681c90aaa311c02a89832c0a19e429c805d0eb21d5c3a68a7f08361de4211816301e25bda20dc785083605eab02c77f0efa0a3c20d8175028a59c4b0247d980fe15243ec50178aa615544768bb10f2a071461ac74d1d1a13223ecc07f2ac65d1c5bc8c47011e260c74c95a72ac601746238f4d1ba215544768bb104421e543a28e8d059a0724367871f03ee05cc13889670fb25dac3ce4b7980fe023c3af877f186a405ca358b78a02f01fc047875f0efe09c454983212db23be42a489832e8e405ab6cc07f011e1d7c3be8c350efe2a4c571854929aa4f146258c43051a3154248849708e6004c28c84211c265b54b6c967a986b01fc62395632156023c3af8ae3152607e4ba3833d015e30d426895a7130637444c4898512ce0b3cae2d6e51082148aad3c5530d6a308a80bc9851c6726244b39017131930d6ac590ab0a86154c2aa8e13089e2ec400495a684ab17bc719839880ff01fc0478c3504aa0a24ae28b210eb262c4c6ac547160d62c613398ab823a4eb2ae2d8ab2b8a4d5c4c452b9822a4ae29abc991132a1b64be58941128a23349ab898cb157023c61a8255051244044cd53a38b9e4e8ac52c11b292e5f6e2f983b92a055716047807f186a09541448b21046e1b142b7950d88de17ba880c75f0efd2a3e6df8c9284ab30d403f8a8f13320954a86898312ce023c4c484d313362654bed828d1d4a1e1428b908f130e1b6409a83dd22015436047875f0efe09c44c1974712ce0b6cae24255811e0954705c6a31ba645d42f78517098e452487b950c84ab260c4c889892e8e259c269808f05b6264c02185cd0eaa202442588a104aa3e3c5c54a8f933201fc0478e0b151e62944d089a5303226cac52c07f1c162a3c047914d13122634c0cc4d32642585ebc98c92a29b27bc81d8980951f382c61a807f011e1d7c54987af0efa1dfc7528c55066a146454780132e8e) (q (ReplayFast.packedGroup 6 0x34cc31a93d9133134ce50b8a1927fa26f2695c8bf266a63b2572c07f0b2616542e69043005e34cc4c9488d9322260c20d8989111a2b944ca92fd13352b96446807f15ca15c43af8d2b1319372614586470efd34ae4b3946b2b5a34ac4c289951326263c4a5867f0da2134c69d8ce307c2241448588d9119a32c42f090a5248534ae145877f0c8e648cc924ae580fe15c45724ac796a22dd445a8d2b158d30a6458922095cb26644c68a8f930a36cc5c4488d80fe15c44468a8f2ac62604a2584d325452a3e2b88999294e261245fc981261625ca446c88d2ac6259a446c07f0b2a164c54788bf111a5e8a45fc07f0ebe19043bf82711332164c2ca875f117e54ac01748bf86422b9419e81eb117e19f43a24a8f8ebe2a3c4cc8c290dee1ec419e81eb03e2137433e8dc89853264ca4d8986951f1d7c320877f04e22a3c37b87b106420cf40f587450cfa266445fc78912721f4c45f4a8f933217643af8ab1127200bc3e9952b064222fec28898c89134b1c65884348837265c158d01708360ac44c1858b0b1215c4244899132661d442e285cd1312266c5478c29117e266416d8ebf0c7a26544c986d90f3624fc5ba878b0cfa5ffcb514c29848a30a431a8dd3132530a600a8245142e274416d98ad115e210c84c903b12b12a3e28b8a8f1d7e2f1614686470f0912262a48488917f17143a78a131a962742244c58b0ae2122451189bf27fa2882244c5210ae216842c588bf0e9e162412285c50b9a30a45e28489305e3afca3c89410c7a22c4a1998ad13b550cec17893f16ea0914610867d0bde118cb518a251a962752244c8bf1462272451b89dd315a1224b9788ae978b50cca3c86351ba65b2c5e289d4a8f35c744e88bc5978a1e7aa19ca19145618d46e94c298b8a15c42c588bf0ea216242c69433185260bc75f8941108a191c28b878504e251e44cc82db314551e650b82db147130a64e48a3714320b3c31d8c28a86717342e2943328f253fc33e86a314524ffc4e054ff986600baa3cc5c5142e36b44de5433805e286451586a318650ac620d82b128661524510543393ca134c8b689a8a6030b3c29142b1a02e106c2c585890b1a15c415895ef136600bc98089a1048a50cc4cf83dd2e8e53faa19d5ef151e26b436c879b1282375c418530193662684290854903a24c044cf83dd315a53fc60888af116208cc5a88941266e38c43e48a571132326c21c839d07154c061229301135a4f9e36c879b25474a8c4a05301933a26c41228c330cfa298449992a3ae8e20c2158c41b0a920ac27dcd3c10ef9382e14787848563405c20d82b113312a3e32091d2856316342c4858b0ae22a3c4c482b12546382c3238fb8a54715c4705828d0f0a145c7dcc23109a633cc1ee95a932362772705c2db0462091475f97e91f710ac61228a8f131208c4a1984d3107620f4c5682b10c6a19044e842b1a3a6134c41d88b519e620f449f83dd2f16277470582b0a3a7145c26392372247004c96b503b8c863cae14693e7246d2a3e45f84d304620914bf882db1076202445a883d125a210449f98ad184200bc33e8a8f1866649c29189c8986719042638c32951f26d484189dc9473148c4de472b84361caa45fc9b713de4ff44f6441ba02e28e420d88bf135264cc4df900f13c922fe20d89e5135240ec510441b8ea215c412285c50b9a22fc20d9933151e26844d289b3134e26ac6df879b0db226b431a9122951f22fc20d85c50b9a3cac4c487510ae22a3c9ab8a0c951f40ec51b9575151d3cae4c48c47048a3cac31a91231325393e14682251d1e16740598e4e9e5740ec50b441b917e091420d92a29d171b645474da38d56643c92e8674883722fc122841b2c9217342e28da3048a0174a3c916b0c7a4efc80789c09b470914b2485c50ae21d4412299211e56474a20dc8bf0b8a09146d193351ba24c04321841a9b470914b24805d0c8609148b58da31d1559267a689a0917f17343af85930b2a22fcc9796493267312c77c8dd0b25f57144d556498ebe59242e6802f066a1ec4387903b14515926afa95c5ae3200ba45fc5950b261d7c2e685c5131222fcae289a71356424c01755c58ebe17342e2802f201e27044de90938d561c3cb1087b0917f2624ae288be9e571d3c1229843212624cc6d088b11e56143aae2d03b32413d263a58de79bce1d12699c75f323a54aa51cc991202e57144c189891a6664cc2b884d314723be44ca890f1e92266a51cd92f2aea28e2699c5950b2664cc6999649135a00bc3af83350f621c3cc9b9053a0a615540665937935626c43409935991664c65ea8788ac9364cc2c985952c9234cab8cc335278d59262ca859332621554770802f20a7310c3af83350f6207b494d83749a671d7c4d0802f04620cd43d886cf03da1c3c6998c4b188615544f1867d019a0ddc1ba8271051a0b346e789529a67279c11889e913da0b6c69997190d0259243c68183126624d446c883111e632d47618871224e177c4f1863b20a64402c99c983188e2624c98c999325f134c8b6592d8b261654c95c02f32531d7c19a952ab24f5584c17592594262aec4eb5923931e42444c35921a01e271ac8fc6d113cd5716ae28982b23b1a8cb1057f1938e5fc451b4e8b9d16282aae2c989130a134cae256cf859e08c429155c5859e08c4ae253358c6a569a461c0070012) (ReplayFast.packedGroup 6 0x286c6a790ed2035413626999172e0134562698da1322e2364b808a1c8cc702fc2d38eeb0ae20b8c90c87b283a71ef43b3841b0cc625dc4b7897312ea25fc4bd8d9713021d7c97f897b12f249c40e946638f7a1d9c20d82990cc63454757ca212ede28da331c7bd0ece106c14c85210ebe3abc5058a2113da271c50b8a2f209a4bfc514962f24421b44478890503b71c9c3928209040612a436885c509a6295c77588291122011493a9917190223d445086631622076c5425357805e4ace19d9334a44321143fc8da111b20fdc50b8a2f141628a46a7901a9d5f1d7c3de8767083614844c492b3137a280450984d325fe3abc5088a611b4a488449952ffa5fe4b8a910ca13142261c449a8d6911e64882971cad3266a477e017904ba096090403e91dea44322c45078dd125c620c4012857904664882959c7bd13121d9c20d92b30d2264d2959c75f13860b949e1893318f61e44512867d25fe2b4c99a92b3005d4cd6014859500f65964c35800b2617112c109504b8e1e0664825844b0cf54bfe2c9920508921c3457a8aa70a862d2462482bf0ced496ec35800aa2e317142ff9147a17a0f8c7cf50bd8b8a2ffc2ff8fcf07c20eba697c5c509a634ec1f188c9120a2504939961b0f7642f43ed4d15aa9234bc92d9147141e26f4ac6955b1a2a31da8a3d1472b72460c4df51479b2e451a697ca2313de5fa44e48a1914620b943488791126623646d08d2f22e22e72971ca1314223abc6f78b011d854a8e5a48c488f7b1d9c20d95530f794a261208e7122824f2c01d514789a64a8c60894311796324c0f28c068f7b259c4cc8989228e4a2426987bd137a2804ac688a28f7b134c9718a03137e31dc499892d223e2d0c5ca8bcb064e1ef2971d2e313194bf63cf879b06421b3c77652e3930a4a8e2bd84d318ee24cc49689371162447c5a188cd2c361694c8485a6a513272490989eea28f1d9c20d90998ebe367ec2e958b293a367a84ac44930463f1a3decc77126636843de5093805201ec2a184651d3a2d242b782c9014a53f4849844f0012067a849c44b2c19367ec2e96331525316628b863b0f0930ce03f858d0b120a242c5863518661e14c2f85b70b6a316410e837703f21d2a62cc71f068e367a148c07f0b1631644c896130521414ec0089ee98b326444c4807f0b1230ccb09858d0ae23162699cb0706f1316682184d31332263c0178987043a62b41d588af18b24b8c5d9801f098a1b3ca0c973095cb2b944c14c338c82374a572cae5186656b4699501796ea2e22699d01700fe15c4699982f127e2dd481dc98520472e244cc501780fe162c2c486351ba6617c8a389989ba7145c263878525564b5a699c07f0b16266a619c9910a9201fc2c58c33052134aebb489bc85232654148899a9867262403f858b0b1216342b88e9913361e7c4a08985005e266445893ff315a19f4619898695cb01fc2c5857112d626042a493fd12fd22fe5a88b75263e337a456c11b25722232452c6ab2a8a64140d285f4911b05ec0bb81e90289166e33f86d1157e23cc5f790230911106e4cb8991111a106c57299331332106c4468ae5115a34ac45f99330b9a1d3c4528989131a01fc2b8903b0b365944144863b2572606451598a5127a3b5473a859d160e02cc056836e914b1714aa4899b114a278a695c41b111a2b9445688bf0b8a1d3c03f85711a5626944d98dd3134d34ae20d888d15ca22b469988bf0b8a1d3c4c7807f0ae20a2431a9393131a34ac99082cd05be4db401e84f116a2368446389331276266a699c8bf0b8a0a2403f95f513c61a8c3ec86350bde1674c2f83c301662c1c94448bf8b8a41bc144910119ea263a456cae532661d3c03f857112ee25a44b7897331da22fc4bf85cd12f625e4456896d0c764c846998981205a324a699c75f0b261654ae24c29a78e00ba572c99115ca30a46999017131140ee81d89951a96261a81dd5af1461405e9ab899a9ba7268414486350f0a4c84afe8c930f3e26ac36783210d46617c6cf840f0bdd34ceb098d331331367e31a828916421d0c3ac86b7276e1b12699cd9f00fe30a4b2883470b3a1274247849913120a242b88dd30c6a34cc9c94dd3931230a46e98641199626326e9c9891b3e01fc6149651068e167424e848f09320a242b88b211a67393c3c28e8f0e861d6411192a91a6611c416690950045367e4c49613051201fc05980ad06e60b344cc807f0ae234ce4c68d2ba19e1e32614c07f0b2616543af8289005e0cd43d881ed06ee543c1b84ae580fe15c44b4896f09a622fc4bd8ae527ce2602572c07f12d222fc4bd896f09a61d7c2c98595286e00bc3d8870f12f25d1c829897f101224b469b48bfb25a01743218e4e911b22344c8447988f24bfa446c983111a17342e287510e9e01fc2b8841b15ca30a445f8d2b131e56acc828a2b302e5b744a04d2b80fe166c2e2874f0ae226246998e991a5626ec4e489c71826606431d990a9a5717343a88e991a5628345028a0b2106367c49f48bf930222fcc7689792b564efa614c07f0ae2164c2ca8c291ba651acad68dd09ba701fc2b88989130a2634695c9990ba2173c2e282d50f1a24cc49b8da11162233466f98ad0b4a46a47a24c298ebe17344b598ed12f200bc0e88c29212625fa614c5d10e9e0b543c68c2912652b9603f857115ca34acab189890b8a)))) (q (q (ReplayFast.packedGroup 6 0xace4e082b3262546be11c83010f2a3824476975f03824c1c98c50b1800a1554476811126313fae2bd8feaa14726dc4f189e913de279c74a89529fd758943d142618ece106c00890a3056a09843af904b23aa306215ac23903364ca4ab286f9005e01ec16498632575098600890a32ac61e443b3841b04724ca415a90b109ce46bc3ae93ff009250cc1308777312e089c7f5543384724ffc01e943304cd303e2698c0e856b1d9c20d801121464ca411c95630516464485882b504ca4ffcae0803d28670b344c48cc91b4224ccbbc42b580fa0d1401782c5253645d2132c23927fe09949838e7105694ffe03e9682a1631d9c20d801121464ca400595f921614ca637d81992ac942c6225801121461d9c20d8239265200ac10985711ce24aec55c846f0d9e21541e9850f116223244a0898d0b4e324c8585329805e0d147e3801f03fd428e3c8876708360044851875f28d64bfa130c07d047209828d7d7070242072498350a38f221d9c20d80110472428c002819b235e03c4994814303ea07dc5f253298ece106c11c828b1bd5414e82989e4a35f1d9c20d80110f22428c8d7810d02223124c2551af8336001411c83012592570c164807514ce4c64b8a984aa1471d9c20d8011047251ac8d7932904da025c1648ba1032606641a290a30056002c38e80491572008a994d2bb05fa110c851800b09ce01f46248543240e5a8a8d7c767083608e48d781212e0e072c0e49715058546be3b3841b04720a2c08b90a300163124c1582b5240e1674b518e7108864aea15ac07d09ce08e4b2c8543056a110ca3450a3989213942259501214656cc9e747918ece106c0088239235e1e4431a97a3265208e49e393432786008c08a8418a6871adc70a53298c6a36d43af932920361bdcab797e08f231d9c20d8011235e4d0cad6875f04721d742738aa7022a4f9c31d81a50bea19f49ec9319131a1e449ff8a20a7b3007c9ec4791859a55dc3c853ff945e276c97a8a28a7cf17c42f984712b0a4f6600e86c8a7974bd44da53438ebe08e4825875d2432050c5539211847204546e351af8ece106c0089211235e18d49a1426184c200ea9a1c2392686045420c8afca6874f1c9a193c2a78f007408e8afca7874aec01180751cfd4efe11c92bb257a09a408e93b7812e39fa9a1c6b72a194cd626989991326264499095fca4932b1c49f523f841638e281ed03d0efd48463b3841b002246bc31a901b0d4617c408a811d08de07fc01194b50016139c02494fca35f0044ad6921088771ab422190a32d4656cc21d91af0a85486631e828b292d48464cc8989132226344cd899509a615ec6a597e7130e18ec9904fff847204540cd94b30d5e3ed635694469f0317d40a585f08b4714e41634011802226420e9cdbf212e4842008c98d0ece106c0e980111b3626247c089c712d63ed43af90990b46270c36889c09f6b134c2ec89c90af61bbc3718fff1f6a270480d88bf073622bc66f850f114217ec8a9823310114756ac5949c9f0326247c0921312cd3e063b3841b03a6366c4cc4c8d873a3e02008c1d30ece106c6468933128200444dd8d9b138e324c4e4875f0b46270484c97229ea300bc2ca87b28b47168c6cfcad30ffb164c9e445a3a096168a008c0111319198e8a0819e80231d9c20d81d30ffa366c0088c8d126624147a889491b3e25fc3908ce32c5219f43314f5183a6323449987672432106a3fec967131242448c1401192ce074c4c48767083600446cd8f5111422c445ff875123aa26623ebc4b10fad004600889888faf49ac3964011828e010c13a80bf191622844558b110ffa212c9dc806100221f5c54185d1046618040698cfea433366c63b89989ea3366c7a84c8d991a259a908c2331e8944d64669248991b32344c450918af6266a6d7c3dd1b5d367e3af8d9ea03718d483e4f51a42226626cfcd9f12f53886ac58d2f805e32862ca881f86761eca3ded26b197d168e90285a28db71c9c6c0835c8cc7412c74893568b474cd401741d392ce263c0e9898486a302ec2d341db9282241446481db0b55074e0e9899083b71e8c1a8872c83a726343de89890cc6074c3b3841b1942076c2bd86d924ea424469787f904e6406a0edc2990a422594139901b10ca232448281db0db615e440f86dd14ae168c34986950e46388454545a3841609cc2e284d31a0a36c446a88dd0b4620243e8835d1a2b092c664481f841609cc68a872d0cfa168c1ae835b059a0c84717935d11d91b6e139820b0202134c93a881f0dba1b6c89a8f51322a2a3289ac8d511be3034412850f0bfa054240fd27504e6082c80d8905020217142698d151f9e1cb469d869509520f8454587db226a207c471900714ad44d68898a82a03723646d088451ea2406a650c9890f7a198c89a923f2432171426989dd212248842bc888511062ecc5a88b11323232849a18d50a47f221c4c3922187ba359289ac9890f7a198c89a899b243315ec36c921883b7243c0ed857b243349d469741db920a243c4788a2b0cfe076a89ac3f7028e1fe280dc043247d1ef63de89949a2b44d46824663931e259c0e9876708362eb456e867d0f7a2614331898c8ff336843fc88452035198e4c48d1510ca23244ca86631321413610187268cc71d7c64588a7157e2fbcc8a80bf0cc616b268ac8d91b421fe44228d15209a) (ReplayFast.packedGroup 6 0x26643c58933125a2d0c3ce902d3146262292dd50100f6596492d5501805200ac9854d85802215240158d8513365894a808321130a543e3ce8941127e23945ba970f0a8e152c9d68c770f1a34d40299609059a08e408e826caa0301eca80875b2a0f45049d655018eba08e48e44d85805600a438e854b275a456c6c254b58056424aa59ca310d222862a10c977130225fca108974a94f007c00e86cca8f300ec05193b6a8d3238c6634d1f9a3e331aa19c28d0c861dfaa17c4730bdd4ffe015802900f6002c109819f08ca14ba9f5d80314414f9663d89bca7bf0ee47cc53b7adce0b229aec74d0e8607b4113533593da63744bf8a1712c6276c3a990848ff31fe44a04c09981232f2989c78918ee54a43438974a603266463b896688d31094211846909994bfe39284b113194bce4d289e113764c044b952a59016041a924c63d051622b25bccb79133d48fe5008a07139e43b45025205a7d6150a20aca2513aa257478883ab082a47ba267c49f0aa6133a87bd6252fea25044a188e51ad22f444df90f714353d8e7b189e8a3ab28045098a1113a2256466c8d1b23dd46beb5d8cc6a1ef28744ad867f19c542464b38993130a2654a99894aa07b270cb5a89bc9fd761dc4bd4f45931e264c33f89948147028c02a4eaf8926150a750c967130a4f7c67f4e8b932626144ca923f129538862aa88ed0d7e371608c85f0999707240934bad9a2e5f9a18fc1cd063d2b760e68c48956b11c41e845a395ba2eb21dec5a32c990986b8382c281bf5c1c6654011956a00441448767083608e417a826904c2632471580df077a2c6c665c09705912c6e7509706877b0bd471582b5077a0484354935c956b0044130876708362c6c4c88ab5131226344cd84d32fe6371255ac9911312263413080df0022311c3b3841b1332263c84883bd199619044b3899b156a1dfc13884d318221714952894b008622844538da1181e2c4455f8b871c0a46641f09244956b1d64269899b1b8a1b3ca1782232ad2007c1a5832100862ad26e2cc931b7f25045eacda131dd0ef662382250c863712130c0110ece106c1308e2b05ea0a241de8333220263241b881672a150ef6130801105121d9c20d823905ea09a401e80df2c260ef48298a0f143a2884348993119910ef606f801104c2584c829954905121d9c20d823905ea09a401e8e2b01e609141a48299077a332445088a71b422d0c55f893317aa2e743c4869b2b6e24cc3c687891c0a52b25eaca192ab6324a1dec01104c2584c4cc426181be00443b3841b077a09843af83330f6663343d885930e3207b469689891b7e263c4cc8993254a2f5463d4dbf86660dc41bb82f9019934b619982fb0aa61f668de879284c3037c1de8dd10fb258bcaa4905304c24f947108789126624b446c8b431b7e260450c824d0bc11f664c6898900221d9c20d8c4311da071c2aa83bd133634b4146879306423fac3ec8dbb128134b617d837106f20cc406647d98af634e47f543bd81be00443b3841b1df20ef43af92fe877b037c0088ef904c209964cd976d1321098675780df80221d9c20d8c4b04c238ac17a8289022a047469686353192037c73f93c300fa1adc2f783bd0015037e08e81150fb2406c35180df001609940174d2d802209841448d2d0ebe40f2696c01104c20a243b3841b04720bd41348e2b023a045469693b69c4333244508da1168624cc3c496991b7f15ecc484d2d887602940114ab58af61e7c5558cc884c300443b3841b04c22ad458dc75f3252388255ac01104c2312c3b3841b156a26244c68635266a266a55ac6350fb2406c351919d0be22ad483b88c126860ee4a629307005e002c198971e956b18d411290f71f261d32130c989132226340088c4b04c22ad43af876708360ccc3d985710f621b3c4cc85d9132617342698967132a54849798da527ca521c69d8233095e0f847a24ab5931200446258261131a2ad44c08a372d3264d255ac5d92c4a15ec3cd8941127e36845ba8ab50f1a58a4664824b1b7d09860088767083609843af8333209632843c8d205005d09864c48991133609844c6443b8f2210ea130c26100221d9c20d8d2d06423a2cb8f8b1b30d53a2e00882611a5a0c843b3841b0bb210eca6297a9045e15ec74589949a5b134cb138c1312824c846d0863b1992010c4b64b1b80ea456a21dcaa708751e4635697be8b37150c03a856e84c30044625899881bf0ef4a5a81fe802326242cd87670836426406f87910022166cab1826113222664269898d131e2c6c3c48933125a23646d08b4319be3bec66483a51a5a259402092409a5b57f44c94b1b8d0e264a06fc7910022166cab182610fca037c4f289e113c627bcc7b89e713da15eca0447e58ebe379206fc9910022166cab1826105161e443908767083608e414c85211ba246bc06f89990f1224cc46c8da1199200f4696826a886b10d447a8b1a81bf46bc06f8a050d0e282a06fd1af09a6374412280df1d8e1a1c34d869d0af627045639431115e231cb0d950681bf134c4e38a372b7a28a4b358c110f363d743458689128224fc4a288b111de233428790a507c21f7c3ed87e5111e037c65251af89a637445008a19142e63ec9248c928b3726244ca82610f221d9c20d8011235e58bc2908991131e26344cc84d313261b4469b8da5290e24d41d284a90b35)) (q (ReplayFast.packedGroup 6 0xfc41638adf8a7200bc59583d31322264c371940d131d0fc67348adf001200bc1f88b2a8e571c740d18011252a638403d828f016a03148a185bd0f01014e38e81a300221cac0298345005601ec6f5871f2a020ad40058547275a4aecc4b4deb8472545c26292bb0592507c0e093ac80a700440d1872b04721c7421692952cb242746f58ad7005e3a3437c9159275a014c82e4deb8472394c3a292bb03fe1b2c8ac81cb26311cae38e81a300224a54705828f0efe1d5c3ac872b068a00ac03d8543275a16eca8b978d0e3e19c40e282c88e571d6484e872b15ae00bc6f58e8ca6ff26dc4df89b527e226f2859c9ed1442285c9f889daa13b089c0dd81c5058537ae9d6929b2b952b5e015925b0e3d1caea8b8e53097e2b5c957471d8346004432180150e3a16242c6802f04361cac145878502f216d40fb874a8e57068c00892950c861c742c4858d005e086c00a842d26fe086c2c685890c864a54395877d0b6a1d2c3a68a87186205d411f81cb02491cae10d86430eb230c43958e531bd61d648a182cb0332456238ec0110346190c00a871d043642cc145909d02f542ce0d1871d043600a40088643085a4a54859937fa3c223ac3a550b383461c7410d8029005a00443218015252a42cc3be937f27362a1c0ba939d83964eb29cdc5bb0e954dfe10d937f00213b1e7638d84a6ff190c8e8c5bb0e9942ce10d86430eb230c43958e53255e37ae03a8023063e4392618c029005a07cc54382cb058605d403a8bf28e3b00440d18643252a1c7411c828b0f0a30c41a296591bd6427608b93ac986300ac9d685bb04425e3238ec0110346190c00a92950e3a0d14017854b275a088474681c103960c7c0ba937f05851c760d18643002200ac38e871f186216ec700c7430e96071c9d64c3180f6190c94a877d0a964eb43ac82210e8a070418f82c88e3b00440d186490e3923ae2508999131226144c88987131e259c8e883dd07564f4a38ec01103461c7400881a30c8610b44758221275923ae19087450d9e266c4c48991130e263c70090b28e3b01ec3219295016a03148a185bd0ef910b600881a30c6a10b42c4858d0e3a00bc4758c3123c207ac0f88bdb0e8a1ae4a234c31a13a01d404b86c520ba008c2628c3117b5427611c8ba105964aec0f38bda91d7163431a828f1c161dfc2da88eb23c2386e0f5874a927b00247cc48eb8eb24a54475807515fa2fcc9ce48eb8a96450a38ec1a3002210b42c6858911d510b60d1863500224a54216871d005a0d14b2c893d0a8e152c9d686c52ad23a3414781bb038a596c3bf493d8c6a152c9d686c504423a3238ec011034610b438e893d1c36151c2a593ad1a6a55a270dc635252a0a3c0178e0b0efe1d64c3680750d8a2bf45f988c1058616eca8d493d802223ae31a8015005e086c5ed854b043618d436280230e56046454381748e3b406c351982718a110b631a8011005600a403d986d0efa10b438f854b0b761b143a1442da036540462841a380221d9c21682b115ca259c14880110ece0ac45728967051201fc2c685890ae2312c00a939b2492262438e96a12c4a63844cc81a3127a07f41b8832111d61e9249ed6a12c4a134cad8909d1282250c4588d69302a62ba0d1c9892d4258942b48141059a0c1c0d1893d03fa07ec19087a5128224fc4588b7509a662bc72b95b0927b5a84b1284d32b62427470d89410d0222c4c57471dab461c7449e81eb2c420de4064915a927b0dcc1b880c903da079c8ad86748e3b0d1c38e893d06e1568e583830708861ab4a39556f851a5d9aa87c09d06f110b600885491ffe00442a493ad085a152c298950f277f064c8ad8678a21323644c9899521da261a68fd379141d23ae4a088b109a65e9a216c011085a12b62a48ffe885b347c008842d0a92151c9d688eb095a0a3431e821f023200540bd4a95a05a2a542f748eb85124e6c9df44ad933223ac4cd9625132a261ca9084ad290d23ae4cc899b132226544c389932a42259c4a583dd1d4e09e400791af11c623ac5ba88250f16415c42b4d1f802215247ff8011085a10ec2a593ad22b6064cb8a964d0a7214ba216c0110a923ffc0088549085a347c3ac91092a1d55a608e9584aa1f26644c889951326543c69b5109802244241a298d12c41442621d80112cb25ea40ff9109001661ac03a915b17e6426a884c44b275a4a6cb264d1f8022152468f8ffe9b0b288c4ee93f1143134ae69589be9a3f10b400893ad22120d1468f8aa7022658da68fc0111b0a44249d685490eba08bc11c82bd1a3e150c31e956588c640b2884c011275a36142a48d030eba08bc11c8d1f0c7a046481685f1073619f488489ef2fd2556e5188a2b1b4a28da884d625132226544c985cd22121e24a87c93311ca3a9c4c3510993da276c81fc4d31b71347e4cd96251332568c4c889951326347c81f868107ba48044da4d1f932226544c98d1f1a6d38061ee8e009b0b00442a4854b275a456cc0d964d2e2a4ebc22596fe885b00442a4802b00f636143ab85430a8e4eb49578463015610b47ff902d8be6072c2f74d85802215246c28fffaee2266a6c2c0110a9200ac6c28fff205a0c844cd89852c4a543a816c07b0b7a02d27ffc0110a9200ac014871d00f610eca8083c93126050c92d832122122614758899b047e066c7ff8675059203c433e82cd0bd2) (q (ReplayFast.packedGroup 6 0x3142a4805303463ffc19783310a2e3164b32832f06625842187c517178a448a0d1c0c50022014c28b8bc50f263ffc00880c500a605b628b863b0efa1d645e28547298a4abc0d182c300ea0ee446080232b9a426a062c01100a6145c0628641098e1e14187816d1ba616249a8430f88761634abc416d861e00440298517018a19043be87590f0a4a5426384ad0de216242c692d71c1619040b6802f0e961d340f99159063e0b0a256c6410de216242c688eb29fd0c3e0088053018a1904263830f0de2163421dd1e11c360d12187c01100a6145c06286410f0a4a54263830f0de2162496b8e0b0c8205b401786fb0e95031600884ad018a10ec32480530022152439593d90e624aec364956903824c1a398c54700211cae31d8ba88c9300442d187310e56151c95d86cd003a625c9cd443b8c92031421d93d306023ffa21dc649018a004402985170c76152421d8ba917ce13041e18013084d2f9e11c92bb2b961b225d4c5f10bde045408e83c327852cae2e68660887710ec0ff4ad7946e285c51789c712c63a545144649818a004402985170c8e0a2c3c240c5818a192239cc20b129503160088549018a0c844cc87391336573c49f8b75175129a6a2993b68e7300440628731b1a21caeb8a93ac818b0314324c4ad0021031600880530a2e18ec705801100a618ec062864909ce090403e94788c9300a40168649001604dc08796348c930ee481693ac87e324fc5ba898504c329844b340c580a600442a4863b04c2031401785892cb20fc4324810f27b216fc2f98e3d07865eec01146499bc60fc22dfd3d9063d0fc6b698a5c818b152431d85170b1a01ec05a80c522861df2130c30f04c200ba187c58d24b50ad61208be684c311242a593bf2759068e2f98f9911824582029c0110ece068c02982b115ca259c619829080a700440d1805304c208e471582f5051209a41878015012e0b24b83864305690c3ec558e2a84c3014c0d18011252a0984198832f061e3cac4cc802f13120fc437c8649288d0fc64cd87390b7d0c3e0088635005e1c744758e8c84c3068c008929500a60c3c1f88f2b266a262413086cf0df616fe6e88987131e4de4af38a6911a909860d18053061e0fc40088f2b005a4a544c4933507e6087413085bf0cfa266c94d837104e2388c56b87310e5604a40be81fa95af574c37193788e63261c398898f26f23024af34739aba65fcc9bc473194364fc450845bf843a1d2426285bf1af50fc610e80110c6a4ca45ed81f3298a35ec16180c90eb21b1472a877c861f068c008929500a60fc43678b2b1e562664c708ad7005e1be418787310e72151ca62837506e2032413880231c4636140be89891d8e1cae6e8872b11e23b943304d85b16a385a187c1a300224a541f8805316563cacc708ad7005e1be46e889990d9e1c74746867d2d520dc41388e231b0a23c4330817d05861d64187877c9b0b23944c794e31b0a1cae39589869c4748e45084b2b802218d400a82b520ee1c7c38e8bdb1d1a531472386c487e3068c008929500a64ca4795939d283e6384b2c8e23005e511c33e873d22b20fc42a394c505860dc4117823f04e2002c82c8b2b07a626244cd8dd1130e503450798fb207d50369bc92390dc65032a23c4bf2e6d507e2a3834b0eb6638484a925b005d4e7600898e11c4600bc39dc4bf0e753cae32180151e554ca60088635002a0ad439d84c5298a23ac3a28f530446230408f9161847e0b0a475c6b927591cee3a5871d84464eb215ac28d22c248da029c01100a623ac11c82b503e607e4161842d8a8e4aea15ac011034610b438e88eb00a6074494a82b5064207ac0f8941f26524e74262873b2576511c0d395f301e626644cd8dd1131e261c4c48b0d11aa237455f8b430fa224d4b458ba309a64ce499b8a8ca73b068c008929500a623ac216871d056a4ca4a8d915903e208e494d9307273a4c62a0fce530e8a4aeca239307003a4e6a15ac01127a64aec26282b4a7a708e45d09709058523ae02981a300224a5421688eb0d9e1becc6b4deb8f3e306c3c54b978eb206645f24261833219d43538e6f07a201d4aaf82608e57236447295e72bc90ad69d6818b042e1d240fd929b1c7a0502130ceed10aa002a029c71d085a068c008929531c2014c3958239172e0ad41a296590a8e152c95d82612b090ad6398814b00560fcc38f82b50a8e215495d800b312e4eb25cbc011034610b438e872b31c2014c5cb84c5097e00bc95d823900f60b242a593ad2e0e064c69a9318972f08e494a8b971bd60d14b2c909d0e92151c2a593ad2737072cac24deb847200ac6f580ab0b86151c2a593ad0ef634d4ac2811131cd37ae03d82392a0d2e5e15a85470c924aec3a498273152089a395c01103466384029872b11d61cdc3988345005602ac38f85c32a02152c9d6877500aa606c9d794fd001523ae00881a3252a10b438e899911d62e5c9d681c7037626147588675130e26244c7923929364de2475c42d0346004494a88ea972f1d2433e89871312263c97393788e5700440d19295085a1c74c70872b15ae266401786f9130e26244c783ab2bce2b7e46e87d119bd1cae00881a3252a10b438e899913361cac5cb8227038e07140dd8675058e261c4c48adf131e0eac34395eb126654a25cbc011172e00443a4867d0c92261c4c49159063e) (ReplayFast.packedGroup 6 0x395206fc0df2aa6596403f86290ec20d2c015802d0dfe0a4461e861707da1234005823f1dda04e40758e3d059601d4561874b06d61dfa561c3d30c5242746ff867d0d8a23ac4f789dd14320eac76048eb9332262499e898c869701fc3148761069623ac11f8c5b005e01ec162877f06da02d2475d5532cb201fc314876111d6002c5a493ff0e5600bc1f4821d0e023d221a5c07f0c521d841a5823f18b600bc03d82c5014e2b0a1a5d5532cb201fc314876111d6002c272834b0726084c2a1870100ea18642b781e91ca523aeb2c8fc91cde002c03a8aa716c50d2eaa98b4900fe18a43b0861d0c2e002c3808a8709ca067c03d90b31d3a0b1a116ca05144a23ac50840df80fe037c83b96590ec22d24116802b005a0d2c81f8ba922460a44318862f045230cc92b8374a247002462790771c7a04e4a62846b18660faca464c3398664d925d4c07f154e002c9e78a5b87da296a1a5c02d16921d843118291069657242f885ef01ca11bc0cf93da86971c247768f7507da002a116c07f01be41dc5a496590696572484c822d001208fc5d486310c5e4d941f78c3319220b0c0f9871a975308fc03f87611a621c6c0f982cb0a6e2bb2116c34b00fe037c83b96591692572484c962f00164ffc272802f216608b4318862f26ca62fc2848ba90f1108b6b1787611caa0f4c1f49365056262fc2848c7b125a08b45a184cea16708e4576422d9266236409290b3045a4c141d598bca1670a3409d821902e542663b086230be217bc72a838d08de2a6c00594c51cc10d2e03f80df20ee0d2c9518fc8869741dc7e486ad22b60d2c03a92690eb619bc2a1507796fe1e4a619d8bf0a1258bc16682f50f1a2ea6496822d1686133c1d589e113d2330c4f344cf939e275c66189d48563279c502933d1451037e5d4802d0056037c03f8761099e18bc1f58c3d09220ac4b2c8c330012217c627948c98672a9c9e78a5c856301fc5d48761005a00ac267862f187a1c2414883f701be23b41588d03028e1d7411c8c32a0b3556c4f744cf9752037c03f903f099e58bc9b298bf0f12142449a892d11e62d0c82c83ed15362bb42688537059605f476295b7274a369c8e189e6a0b3037c267807f207e4d94c5f962f0f1224d46b49659005a00ac83b84e520b24f3c1cc50778ec22a6c005875d0a6e0b1416582cd02fa03ac81886cf297659da267c07f005a00ac3b0855311da0f44681875d047e090454d95bb07da4164267503f9d120ef4951503d8af6384a745d62f131a15ec745501d93de27744c08965210a28627b1c6d31ec62f9c848958d23a92ea65d4965901be01fc3b092a3203a18bc7e48e5507d22a6c005875d1a6214dc8e7871aa03b037c5d492a3203a58bc9b298bf0f1214244968b431d8a56dc9d294271311407603f8fc9a4b63b1e918802e9cab187430b81f70e35391ebee8eec9c470fbc604d7dd2ec92ea65d4807f0ec223b4681875d153630243178e1b87d2520a604c3bd00fe1d844768d030eba08bc2a980df17522a7c9e98f451811385e36989e69c2740745064d859432171c8c04ae595ca2652698c619027a03acc464c918ec240c4bb280eb311530266048ca7192227a436989ee994f27047588e229923518436996d898133d8c57296d897532ea403f86310ec223b4681875d077a2a6c1f48c090c3a04ec10943bd8aa62a7c476855514ce064c1de4c33932a26144c4898d131e266c4b389930ff31fe46614ba980fe18c406f87610aaa23b4681875d047e090400587311752302647683930a72185c56a871a975301fc3188761042604ec30c86cf17512f9e4de89c10b8e40f25d4c9951e8a2b964c4898d130e264c4c785c725d923ae6b289d48ecf278c50c958d21151cc65338d308e57187454386168c930fbc42f800a81bf01fc311876101be1dfcb2c843b0c920a3c11c8aed09ca1bc40ff83c3285d1bc63118ca727cd192606f807f0ec2596421d86231b922d2474e86492b9217c42f7810f2da51926b2c8e2f001612b61f483b910a910ee03f831f8a322cc20b6c3ef02da2bea06fc07f0c461d8406f8291005a388415842b7892e124c30b42b18aa62a7c96f42918c32126c30e40df80fe037c311876111da40b468183b92ba9037e06f807f0c461d842a988ed1a061d7481681a3879259bca41416db21a187206fc07f0c46388203fc0530022162c03f87a706761d7c8bc80df0a2e2b4c25d85c30a96032a06fc01100a6162c03f90990022014c2c5807f0a92037c3af87af0d9e1e9c8bc816d15a61c346e8962f26fe42cc2a3854b275a3644709958501e6045c0d188d90bc2263a0d1c9051266338c69b895c82db162c3d786cf15a61c3424b962f0d864dfc85993ad27de0b9453089331272368442287d304ea26240b6854309a232220b6c321057e0adc1ab81fd039e03cc64840df8022014c2c5807f0ebe1e9c0b68fc901bd05b602980110b1601fc3d3833b06721d7c3d7802f092e59742a3854b275a139cab440df8022014c2c5807f0a921e9c3af91790f5e2b4c3868497275a59743ad84e5154e14dc6288113031e17d42df82c8818b63fc4e9405380221d9c02980c505622b944b3828918b20a42062c01100a6145c06280df238a1904263828923a616249f996cd02d9037e00880c500a6145c5e281a3047238ac17a828918b2037c13441a38022))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc07280e70c320ae639882c282d301fc3b080df0132002402a8e5507de145c3c18549057210b4b1782cd04e21d8411f8169199661f4014871b1a620c844cc81270f160af449c87d30582103451842c18696264a0b4c23f0272515438d81ed1dba1cc40b48c308573037c00480050a9201fc37885bf23b617c204ccaa701be152402a807f0132188c36186312166048c15c93ad31020bdc017807b06b10ae606f854900fe015404c86310c4642cc09186c32c5e18bc15c8f6313320d6416093ad039e07f44ca8789125a2d0c49a8d691266236439382bd31962a8485183ab15f227721acc22b001618c431190b302461524361854307264eb41e6818b2be60b1a15cc0df0a9201fc85980550c4658bc3178631059a3d8c15c8543085226643c68933126a24b446c8d6911e62d0c27a8359057913d64ca872709ea58f21acd8cb15422ef4851409980aa037c2a4807f0ec22a9c72a90b30456002c1c6839307d2151c9d682130a8600a45618c09205a1b0c04c9881298a46f4091409981be1524361962f00fe1d8430c81ed275a062c55390b301320b0c0e7822f01e6048c00a817904e237ac4cc96410f1224cc46c884506b20b944bd896f12f243b44b64deb93321e344998845049e259a04cc07f0ec200a404c4c09831600a4859876103d204ec7cc86c30246073c04cc0990eb92ef61d589dd13ae2be636989d49543265455089ef2fd2369c4ee4aa18f323b1215ecff71431015603f876100aa001400482bd0c5e0fbc604807f01be015415e862f0c4618c42a48af9033608fc004800500f60b241668aa10d9e183471e80f125360bf4c254535847e2bb215ec07f01be152402a8af9033608fc3b082bd158601ec16482cd177a1b3c29a83211bd5049e09389811d3625d2093c98f1d3628c44e4812712c93a6e3ce893f132a2dd48e34deb9bd6266271ec32100fe192499a8deb93361e7449f899516ea1e2c5fcc691131d14d6c688535257d2ef629a8af495f3496c72342bd9f160156553807f057a188c06f85490a8e4eb402a8bbd2fba2be25ded897005e4a6c9184af98016112c48c4055a75a007403f90b300a90af606f854900fe1d845538547275a42cc00e82bd00ab5404005805529f90af656196591f92002c357844b005e1c2c48c41278d22462206fc07f024e18a406f8761057a002462d8af900561bfc61e86172a120d143a5836517792be603f8761024e18a415e8c5b047e0024aa980df06422b0c198807b15f238f41f78bf91d364aec17e929b0986089c6f586150e8d37ae16687610c321b3c6f54e9b847e001416480e720d92fe6002828b17f138f611f86290ec2185c30e86cf01d60b241668deb93361e7469ad77b127d0f7e1ef8a8295f30af406f81272aa608fc03f87610c522b0c198807b06423a7416480eb1c7a1862246c01f1d350af603f81270c521d8455382bd0dfe0adc30b854307da598215ec1272aa6037c03f87610c522b0c198807b057a0c8424695310a8608bc120800b0726185ca41861d0d9e262457c899b0f3a263c4a0893f09a620c42ed926095f318a43b085f302b61dfa15ed55300fe18a415e8aa721290af603f876115f22b0a093c12701be0c8403f82bd1bd634d481e8e23207e188c3178ec0a07f01fc71184d1005a00ac3b082910272039471590591d820fac61e86cf092252341cd903ea0b3134403f8761310a17cca61839b0d9e40fe82c8dbf0f39388e2248e22a07b0af47c5c23f1ec72bb403f4ec1ac5e4d94c5f8789125a2d0c3ce903d0f3d3a2e3c48933125a36845a184ef0756133a711c70915e937ae15e823f00fe1d843ae853715ad34d606f95e9024d2b5e11f855311da2a7c15fc18f05910af606f812700fe1d845538e870eba50d4005422b80fa546469a412781be55c415e807f0456188c317863101be0afc11f8009000a0c843b081270e6258bc9b298bf07de14248519765206201ec07582c9059a1e346f589332b6e4e9446c8da1075643b4c0f412780fe08ac31786230c620afc11f8009000a1d840cd8e2300f60b24550860d01e20724093929b305508ae06f82bf047e002415e832100fe1d84561833100f61df43bf827104561cc472a861907de101409c80e501d617cc164962f15ae0b343c58995125a24e45a187d30566440c206c9c91f162592115c07f0ec22b0c03d8331005208fc190819b059208ac206929b0cf1103603f8443257610345508e3d8d9e266c3ce893f17532dd49808984881b1d843bf877d001200140b6828f10be04e4087840d02e9123603f90b321250afe06f9571057a01fc5d4862f0c460afc9b286311d150afe553807f0c5e188c15e80df0ec2123403d807d057e388c9518a7e891b0af42464ba9857a037c03f876115862be472a8aa700f601fc85994b50a860e4c54d4af980f6540400584e709192b0e3958bc315f21862246c54308ca112cc16856e857b037c03f87611d0e0af4004823f15da59c4398848d0c62188c31783ef2eca40c4198807b01d60b241808ca7132a3d8c4cd448d81be01fc15e823f15da59c439887610c322f0c03d848c8e6307e438d448d80fe037c15e823f01d65224164434bb0b2424215ec7611d0e2a943b08e8706961d7415e85430aaa12340058393079a07e40fa9030891b1cc4005434b8ec2002c272875d057a15542a187310726) (ReplayFast.packedGroup 6 0x345c3cd442d931210b421d8a2f142e276c5058d650e632fac67e443b8f36250449f88b116ea13d48978766885b28345188a3713ba2864208c69122ed0f4623783d085830ac422580550246163403f80df016641dc5a48c490ce61b3c2b883e907320e6c4c4899b0f36504c4a042b180aa048c05980df00fe0ac4014802b0e361d84004823f058245f469842b180fe037c02a8123016641dc056858d00520ac431886230c5e30cc8c983750376067a158c055024601fc01480b300f616fc54d824101be41dc015858d0ae21d8472a83d307d226245a495c9213258bc4cd98bf05621424a048e8b0da657da1ded7070591048e06f81231df2015403f83bd0822188c216843b1c4600ba21dc07f00aa037c0918ef9077a1044311842d087600ba29ec4b1290d10ee77c8623085a18c43b086f088231d84093859c877b01fc77c87610b120ef4311842d005d0ef62c48ac31c8e162420898868247037c02a807f0ec2048c83b832f0a6600bcc718ad70932597c093412381be015403f8761077a18c4311862f02461d6c27284e70a7a002c21d987f0b1203ac61982c8824701fc29a807f077a18c402a876102461674b2886f1827e61fa091c07f077a18c431190b302461b0c06f80550b1200bcc4093ac877b01fc3b08055024e2b0c01785bd01be16741de83750b6e1df21ded6a901bf01542b8807f0ec2037c3149553024e0ef411f8c5b005e02cc331ce711a620b34367899b0a6f34d43cd43bd80fe1d8402a80df0c52554c2b88aa721660ef47df83d3175222bc1e6d5f90a1d0ef603f80df154e42ccaa98055077a00a42c68b491d3a067c8c943bd8ec218a4093802f0b3a1c042de85370e95049e24c849d0c2d037e02a807f0ec2037c7438127001208fc576853d087600a4059986b0e3634c48be8c90824f01fc3b08e87154a01fc09380df00aa15c485983cd0052163405983bd0e361bc4b2f86310c4618bc1e98553153e464c0be866313de361451546f1824e015406f83cd0b1a01fc3b08e87001600a42b8871b1caa18641e983e9027e38842a98a9f232605f433197e9141a28c43ea89dc8cc73b144c78941127e221c45888ef09ea470c11689e689eb57dc28743cd80aa15242ce412781be015403f8761024e1d6c272853d079a10ec01480b3059661ac075871b22fd10ee3b0802f032a0b2c56181f90c5e58ea1e6caa7024f01fc29a807f2166037c02a81270c4610ec1e6842d005e01ec378800b08964a8c339814b0c16215221dc07f024e188c06f8055079a621c216d2310e16066433d853f08962b7453443cd80aa01fc093862f0c4618c4859857112ce266427a96532c8258bc53089b7139210b4762412781be01fc3b08127079a1d74120800b08760fa41dc88551ca90f3609380df00aa16741e6812700fe42cc02a807b0de2002c22592a30ce61b3c03f87610efa198c1f485188de302cc94446638ae221541cd8989132a198c505977712fd198e33187890f1a1a44b204663926624b46d08b430f3656721e6c12701be015403f87611caa594403f80df00aa15c4017807b0166266c762893f16ea0f34307ca9b0b7f198c16543cdac5e0fa43c498be824f01fc85980df00aa1d842c6872b1586621c20883f1079a0ad4005838d0bde19f409344118e16066433d82b5082116f60f681e90c3114de2da877c89eb24cc49688d916863b144f78a311456103650c90ed13b90fc60f781f30c310f3602a962f00fe42cc093c5711332266c1f88ec481bf015403f8761005a61fc24c849d0c2e18c406f93830eb9037e016802b0eb62a9c29e932a80ab037c03f8055024e18a437f84bf1c01049e06f8127079a13d4206435f86be25ea27ac23f0a8e4eb429b94c5057d10361e680df00aa00b4015840c885b58bc49f98d316ea0eac53089b4881b4eb41a28d02879b3e2c093435f93d257dc509895f210a275a1acce1713d10ae628b8425178a004a093c07f00aa2a9c06f81270a921d8415c86230d86052c52d95d48573037c2a4807f00aa2a9c016876105220adc2a18547275a01f400583ed0732185c248813f0ec20e6c4cc82b907a204642f8867d0f1224cc6d096bc8573145c21281630f0505a664589ee824f1c24c5d405581be01fc3b080550c52049c0028009047e316c017807b0efe1df428b864907de187407582c905960d7c216828e824f01fc06f8055275a049c0b4860f005d049e06f807f00aa049c553822b00164eb40b482131b9a0e4c9f682b882d318a43b0821702d2313215cc07f0ec201543148aa701be049c115800b275a152485986170e561b3c380807b04263734816877d0b7a266405a83211336259c9aa879d13120b94b2089411b423ec20b4c5bb0ef9049e37a93ad0133064c354867480ab037c03f8055013200240938b7f02d2188c31783ef058200bcc3e98c919960ae2160c23f0012001401483310e3632420b4c7611caa1df428b83ee824f026411f800900aa01fc0b4862f07de049c15c987d005201ec38d82c901d640c215cc23f01ca039c15c9030824f0264004807f02d218bc1f7805501be1524311962f0c6208fc00282cd06b261f4014871b19220c8485189990f1624cc46c842d024e0af4160941531950d6606f81c927590d2e6b48725132905a604c823f00aa01fc3b08169069661f4014807b0e360b2407586188697)) (q (ReplayFast.packedGroup 6 0x26f4b7d84b10d2238620d0c31710ce07f40e780f3185251d4bba8691034130a6ba38933108a332c4b348679852218c4338b751ad251d4bba91fd30ae1a4465f4c29a3ba259a26ec75f0066164c2ca8c2909ba00ca0d2c75f006606945fdd04b1942367c3c841a580661d7cbcc875f00a22b145fd808f07e600cc3d681a50a2a3026147878097f70a3c3bf41a5851e1dfc32681a52f992b16019875f158a5e625f5d29b03962fea562c0330ebe137c26e83632a8d13763d689108857072c56243f380661d7cac594f10dee30642ca858b07e6190ca388f4887e71d7c0198c190b2a562cba580331832162ca78875f0dee1ec4190958b0a9e01441f981f103d6137433e8985133210ac5ded31b13050686610980880671d7c26f80330b262a4c3d784970a8657640d04b27851659123f2c9c3164e27020d0c0330b2601443af958b29a900ce3af803303421c64a4e87ae834300cc3af8d2f006601443af84df07e606843f28f510db70cf43d680af1baa48120d0c05100660fcc3af86db0c6a1dfc1478f51067a1eb40d046db80a200cc1f986cf0a9e53c426f8dd1133200bc2ca8a93015e150c21498f531f10fce3af8ae30f62165419e403380a2151401994f10ebe377c382952b03d60fcc7a4442b9d6224e43e98983085626321f9c54f0c6a26640e8854d0992546c33e8dd1156224cc46c88e5131e0fcc4c889870bbe0e7c1ee8993179e1b949b18a5887e724ccb52899084ab61344d4403380521d7c12a87b1178607ac19c80510ebe137c3ae80330a2a1df43c083f30c8e096c1474033806601442a78c0913fe1b6a019c54f00a21d7c26f875d1d5200cc1f9851517d527fe4ca899311c31b444c843f38efa137c2a78505177a324212ac1f303f21b3c3af84df13fe153c3ae82550a2a11143be87810d86052ca93825b0a09095601486cf03f22a1c0f681f313fe0fcc00a875f09be1d742a787b300a223846048239047e002c12a86c31a06052ca9383990ef614fc0b894a1058d340e00a8175294214cc1634ccb85ca093a12ac63d077e40b412a4c098a9e0054665863d2492541412148e18db608e411f88e11812002a36dc99913061b6c4ca89930d022c9c2e6912112b5332eb178ccb051605c408b94a49997260c4cc80512aee30824ffc75f0f6615c402882b50a9e3aa44ff8beb18631454323877c97d72664abb984293ff153c14787810efe266428a864d13061b6c4c985cd13fd2ef626f877d034a141236dc983133226544c98681164e0b5475886da964f26fc9e589ba8db7264c3408b2712b6280c4df820b017e1b6a593c993131a5a944828def130d01460288b271707164c5e44b2780a24a143fecba9005d111631d8b2680a32ea43af84df0eba1114002823f00a200bc2c987af092e4f72028c75f175211143fe84df0eba153c074823b000a2ef419a87a70f6230c436781ed00a22fac3be851511c213f42f94051a4b201423fed7190ffa00ba222c75f09be1d745d48445006e2e0c66585930f5e15341864ccb89be1d7c5d484450eba00dc5c1854f00663aa40038bbd005e481419a858b0f6230c436781ed17d61df428a88e109fa3e625f5c4df17d60694648c6c302952fae28292571a7d2e0eb8c802f0b262e0a222cba90ebe137c5f58593001611148bc93dc97d71d7c5d495c517522fac146920f005e30c6146875f066a55bc10c87b306ee027c7704beb8ebe137c3ae8bbd175200bc19a800b0f4e1ecc3d886cf17d60fcc6188b21048634b447083bf1f3123864cc8995131e58bc470895712b6257497a895091c3324447098db1a0932464e98a1b140625dc619c4b11a9e44cc3924c318c9a30262988f6e97d70edc28a906f2a4d2ef65d4875f2b1664aa5d4c595066e2a4a57cc70b251d2b761f7872a95af0adc1c9872a954b139422593dc954319f42f7962e885b01fc3b080a3194210b2534c9c712c6276c9a98a0a94b7002401783ef0e263b6a216c0a3085a01fc2c987d5005d257e8998db08fab0ce4a6447678e26002c1f486168cc7171cb02442d80fe028c307842d005d183e19c9450885b1c4457143edac7a0d5a160c71107da185a158cbc915a5048e94d8746814701542b8807f0ec2028c3149553024e048c05982b10eb6198c55342b180aa048c2c6807f014618a406f8e4f016601ec014876105621bd4c3591c0856301fc06f80a3024600a402a858d00f602cc3148e4f05621d849d780290c1d0ac63148761001204fc30e83e90a322efa091c07f0ec201540518629024e037c2ce8127310e1c0410e8c4d1ca616e46bd40a380aa048c03d80b3056261ac5538055024602cc03d82b130d601fc06f90770b1a1d8405186230c5e1d74120800b08960b043058b49189219ca051c05501be048c059807b056261ac53280ad0b1a01fc3b080a30eba090400584ad085a0e342f985ef1f32456c94d828d24d20dbc3368e78885b1d84a41828d0a323a8a051c0550246037c158807f016641dc2c6802b0ae2028c3b383d307de0e4c5a48c490ce61b3c216476780aa048c2c680a301be02cc03d82b130d601fc83b85710ec2185c36789890582002c120803b1ce200f416687d508762834518876713b91f5651789db14161d9e6648bed19f90b0622583d10731028e02a812301be02cc03d82b130d62994160800b048200ec0518e708877) (q (ReplayFast.packedGroup 6 0x28a44e3897f1362173461b83dd123a248c5648c010c061b9c71e4e178a9e096cb8d822b8066096c72794a50a9a08acbd58333032e088c3da87b30e061d6426495cd0e9908ae2a694a500663a6c281822b061b08e495d97391b5108ae74d80330a9e1534a528e4f04b6137c70b81971d1650a41df8e87001601f4115830d0a86122c3a381bb038a4c1a74dc0330a9e1534a52825b1c2e065c74e833906763a6c7579429309e17da757ca4b034e24744918b7515922664754899318f63abc4de4ec1802a05d2757c78d18f61e2417489d1005e1a34600847531413aa650d8c7b141d3a6e12d8033032e3a6a745ca3b0ede3a2c48e4e9d84b600cc0cb8e9b04724aec161818b037a06ec0c7801525ee52f274dca3b0ede24748168e8b93323a2c4e096bf13793a2e51d876f123a2dd49894e87822617c273cc9d31406340450e4e4f8b16164ca528e170066096c2ca8197005e1c1410b8f489c8f388c0174acf8ed22b3c9eb4e3d8dca47fa711c705043a3d2264ec9c5143e285429a83dd144e1734519897d080e2984c478933073e23644729139260a180c0698c9c832b08fc017819515a60b0a70bc03304b65eaa18bc317138d37be48e892316ea2b24b994d95ab261c92589ca1712fe46544b145e780f2481212dc25b0e0e1d8c2f387ae8c931c1c6a045e7a1ce096e12d8d8b0a9e1d8c58984df0eba179c12d864909562a542a18551294a00dc6ca902d00560efcb37892f2706187254ac2b71b9a17bc9ec8a9494d32474b164a4d8ec600ac70b492f949a002a2f3c25b0c921d8c01984df16261884313875d029615442f38711294a137c3ae8a690cfa17d4c278113125e00dc1214a698d9e15142a78a690d9e15142a78dee8bcf12ac3b184df0f6e388c9c1802f1b2a3abc30f414b8bce052a589c25b1b162c4a711c763005602bc902854300120e4c8df4dd5ab02265a589c0330a9e1514b178dd50d9e2c4c6f7c769123a248c5ba8d690f1228bc5058cc113b5375612d8d409a6b563c51744ab8ec6375212dcd350956188412d44ab8a9e00cc2c585950b2615c4324802f294a069c0e8928509561da44ec8a271412285451989c50b8e2ac4499893711b2233465c85a70b4a02f47c144ab923a24945ba88cd23fa2ac450589c70b4e169405e84ab1f0536164218b751562591c50b4d358066162c2b88d8504b6153c69a42c18ec61c4c947425b8ec6164c2ca8a5b04b60efc1604d85806615c42c5854f0c9234d431387630b26165452d84df0eba3614005823d1bdb37b44ec8a09145a28cc4d790ad12f937b677f891d124a2dd4466969b21d1361669a83bf1b0a27645138a09145a28cc67e86812195361669a93331a5d34d6b178d3513b228245169177146534d63b4891d16ea1e24697ca2f141634044ed4d2d8cfe3e443b44d038672599c0054c29877e5752593c5ef205a5262324cd350c912c4eb178a6993b22824516853d146519263b187af0e22183c6974535944e28543438a3284b716542c98763205a17cc395984f023e2acc57b8241827654f2028ca1513a2340450040338ebe014428a8f3f0065084e4228c2916262672028c03300a2137c109824104b61c1c3af8e351bde0d8c1f7924f0c2e581c0fa965e84b7084c8738032848300cc26f8aaf0ebe4ebc82582410fca002c559930a842700cc028875f09be084c311875d04b634fc1df82c11bde4814b378add006e1874014864927050b062c9859515b9096e3af84df00661d7431185350482002c1df8d3e842700cc3af8d2d0426096c68180330ebe137c7118b271bda001c004875d29060a2c1214213806636145df825b216e00cc3af8e2314d2183c6f682c10425388e0a5854f0d85361627e825b80661d7c12d8d2d8c521bf471e425b89be388c2828d2d1a0600cc028875f14d237bc12d952720c6001c902425b89be096c3ae4a699c46153c6968545006601443af85711b0a29a2711cd2d0a8a340c01980510ebe1dec2a7962f132a388c71ecb830f5e1ec42ca8ac29b0b18c43be4d17847236a417e81bd0591340e68184fd28bd340e0198d8500661d7c6818d169c471b3c4cc8ab1126a24dc6b488cd1c4626ec66089b49c47263470ccd8d130d385e3db80af240a150c6f5c3930c2d345e69680331922345c6f5875f00a2483c26f854f2c5e26544c28a930f5e02bc36785430852385c4b18a29142e338cac992c69c2f2ac449a8d6911e6338cb3b8aeb12b137ae3af8051006637ac6f7c711253937ae3af802f1bab1c4c3d74c918ebe32ba534d62f132a29a45588c91126e26ec97289b499232ac44c68935126e35a44668c91041632fc4c34d178066345c2b88d2d241e2acc2a781d100a252940d38985132a3754534ca69142d3756558898d126e23346cfc5a70b4a02f47754d858c4634fe81694a49a5b34b40198d358faa2aca698c6fd15c534b6019860f0ebe2e0c6974d178ebe340e318877e999713fc01d4c919f66255a5fdd14908d12c9e1c68dec958b23645ce4867a3662b4a3f2c70d2365137659394a487e7001c00482431d710c5e4e189c10d021f920d2c51528c9068628a8ba6806706843af8bfb006506863af81a518620fcc019805109be153c56284dd15261ebc04783210d9e1c3c3be877f067a144c13880af0a8652944cc866b0ce2154427e8a950342270c4ce89bb136a) (ReplayFast.packedGroup 6 0x34d650b8bd11441327ea528551306e002c1fa823b0222064420e8a97193d2a962a780bb209634d212dc0bb12221924a52825b011e40b4019854f04b6265c3b4891d16ea54444cc425b81762444552825a9fef00ac22493dc9a6b02ec665c7e526ad2a9605d86490a9a52940fd84df005a412c38784cd011e5f3455280070f5e1d6446983f50a72332a552c0bb005a00a4825808f031a1c3c0fd8033154a002cbb083f50396071c79f989b026e0cd4149817298db263c4cb899129e62cfa488c0bb15661c3c4884ae98016063411d951e9233007c00e89190d9a112cbc143178c7e5392089c27d12cd02ee2a28033132e07ec05d83c50a9e31b205dc317022602ec2a78ae903f6137c69a808f1a7d34d63b18d351d6a2a04b824ccb9996107275ec62520590c5e0198317132d2da6249839324090c5e2a7811316d1063eb4480af0f6d044e05d818f062e3af47fb8239294a0bf47d98fd5022600ba18bc3170a9e4b6a7eac33921c92976388802e831f00cc4cb907f2a423f540fd83c520fe5294816863f14aa3bfa089c02d03f60f1452e902d0226063c11f863f2b413fde0fd8b27878a18945934fd595d20c5a7d9c33b00f64502574c54f27a9102e32f8ae92ca502ee18b81fb01760f14a52854f08160474b0a85f48817153c5b494a503f602ec1e285950b26137c017833903160ad4a938531294a07ec1e283391f6240b42058f6e9a6b1d8c3128a9481770c5c2ca8593017600ba636c39b1a6a31b20cad2bb032902ee05d871303a2153cb1786cf09d61da448e892316ea35a45648d670f1234d47d98a2f1416451c50b4fc9847243c27d8c533294a63a4681487194761dc205dc5950b2600bc438853309be02ec7c8c23d2b0534d6b178d348177153c438962f294a07ec05d839b076e140c005823b022209ac1388771123a34d65d98b750f12582a05dc54f03a221c4b1794a5034e14c42b881fb09be3e443b4891d124624945d98b751ad22b2446687891ace28a469a8a2f1416582c3688a850b4e3d8c6788727017605245444f918ec62a04b7e48718b2a164c017854f03f63e44b1783f709d621c47d887631ea121c6b178769123a2dd43c489b112fe08c44384fb3923a248c5ba8ac90f12515a7d8cefd0ede24745ba8789232d3e46299854d06724abc3d84f8b8b8e6194b724f8381e6333c4c74f6388b616927a8c633251d3c0651485c7142d21c66e88a29145e282c78084af10e12a061f4839890e31da4b1c891d16ea22d41c083af10e25a6c69a8a17150225fa79fc64b254d3c065178a21142e1b446964edb9e02263a74ec97912f6395c4bf4e4f8c6605ca711c98d31e22612697c3350e1e1ed20fdc03303f6265a694d04b04b71f942a7935683f715140fd422b9e5a00b42248ed283f708ac0fd86f704b600cc0cb8d2900561544a52854d1cde132474e86749a5308ac0fd84df2c8607ec1158551294a39bc01796ad0455219e08e8fd483f7219c69781fb04b6023c83f89291c9e0e6cc2785f280f301e42a14929932a35e44c7486783f6153c12d8d2f011e219c3678e230ed224744918b751a5224a43b4892311122b2448e8b750d9e023c2758edb0ed224745ba98572eea1da448e8b7521b2248c56488891ad212c439286910d2e3cfc25883dd2a813cfe4ba83dd27723cfc1fd4edb8d9e26944d683dd1aa212c41fd931f134d391eab585ee9a532b2450589db145e0f746a884b12a82285a433c1fb0a9e096c11589910ed224745ba899910ce24a64b68d29133d219e3b48923111224745ba89831a5225ec4b984b107ba0fec1cd97cd1251085651d940683f708ac2a781fb042a1c349ab4215845634bc43387b483f708ac12d870f0a9e085419a94a52d5a19f43b4891d12462dd44448ac903f61e244ed41fb8a9e359c3c481fa9acf1e24510421584561c3c697904b03a2261c3da87692c42247433e8b7520fe0854a2c8769124635a448e8b75262e43744c142158ed224745ba98b71ec507ee6b383dd07365294be68215031a285c76d81fa9c47096c4c84d2f9a5e162c2c9825b0066391c5598f51145a065c7114f518066391c4ec858b141208ac5598d2f1e6628cc2b894a50a623d448bb4f3fa1aa4e243ef869110ea0eca723cd2f0066162c12d85950b263cfc0cb8e469e7f16542c98f3f005d3d4633e978e9e7f15c42c58f3f0456153c7a8870f0ed224745ba94a50a621e240c6867d0ced3d8e3b48925119a269467e89ac9ea31da449288cd1246222450589db145e0f7425893ab07fd3cfe2c5825b0ae239e276ec75305593b6e0948bce9a5f08ac2c9858b1a5e1bdc12d8033032e1544a52854d0a6239bc2648eaf8cee3a760dd87469a5f00cc4cb858b0ae2153c74e89871a5e1da448e8b7510ba3404c1c4e9d8b2a164c8ef822a9c9f5ef43b4422b8a8a08aa70bc2e51ce508ae11583178066265a115ce170a9a0c5c583854f0456096c727808f294a137c74e87f3044630d433e81cb2d6e3abc3678703005e0cdc1b882710ede24744918b7515921e24c244eaf8e963d2447b848b27b93a76b1f8c710cfa58bc6f7c11d0be10c5e70b825b1c9e08ac047854f062e41fc6378dee9d37088408b817a9bdf52949e38ab099c312846704317862e37bc5244e178a9e08ac12d8e4f011e1534a528e171c7a088c4cc8d27186938f68d08a2113b6)))) (q (q (ReplayFast.packedGroup 6 0xc1c028841b26121da4491891b15923034b4b9609315e0b3c1188d4903f5014618380330ae21d8c389805103461ec40fa953d1bd9068e2c987630b2a296c5538571006623b42a986c10eba08bc0d1814b0c4e0c342fa89d9145a28244be89af138a25840798cfd059e09cc73e88c883470b040d18f98861b00cc3b185930b2a296c553875d045e1b042b8814b0c4e1da42fa891d124a03cc42188cd07763a842d94051861a1da4b60891d123624945d98c0d119a01cc2d28f11078213d402885330b8e0f3227ac9d707f213d2299c67f00a10f363b4891d176614c468083cd12d914c64eb8c8714250f363b4891d16a201449338cce87832a644f4430d93b2289c5168a09142a27ac67e8b5321d90c1e18387132f550c1e6ee87632f550856476853315a907ee4f489cb1d4e27920c5ca0313c262b44e74073a47e278201dc91b181a0f32019c545007601cc37b81fb006606242a894a51cde084ca52803b00e61bdc2a88e6f1e5a60dc2a684df042a062c005974d1f21085603980330a9e34a410a8996831701cc01981fb007606240c586f7294a1544737802f097a1124757422b8ec630f20c5c03b00e615342a8818a8427088c3a2418b9cde5eba085c1e70ce902ee003853080e700ec2a781fb0066137c0c480730176042c3f9818b078a0edc1e08213160e08ac2a194a50446310429890b52daa0dd20c5c0730076042c3f980bb006607ec0c4854f09be52941118307188200bc19b837506e202dc0548271050e40b42a1801316d21084250818b144e282450a8a330b5a5afc463418b8ede249446685ad1319042e05d94a50a9a07ec0858503031600cc2a783c51ba9062e019830c821752942a880bb006607ec01d818903161b14085418b8066153c6ea81fb01761534a528033007606242a7823925763ecc7ea802f0e0608e495d8fd5005e12f40c58da90856070c3a3418b89fe109c00982210e8e19f4ae3962c817701cc01981fb007606242a784df031602ec3f98213294a088c620802f2a621f92115d7631b9a12f4620874304461b2a109c03b03f60f0426f94c506665e542a194a50446595205dc1fb0176062e01981fb007606242a7818b0456084c29f8703294a088c017833703121f964cb89990ed224744928b75119a1e243c698570cfa0b343a68c0506e914fe01d81fb11ee52941118c41005d084e01981fb00760624a52902d042514c62f3802e84b72da42a1422b80e600ec115821306661ecc3ac8551294a088c17b8fb32aa108ae019803b03f60624a148bde842700cc2a78e8b132d062e019803b0a9e01cc0fd81890fe61544a52818b1baa1b142fb80f3023259e44cc9843042624ca0c5c03b294a085c03987f30e0a00cc0fd81890a9e0ce43db8759205a3f54166929b0e8e1284bbf8a0912fa28cc29a917b13890626315819680e707ec039803b0c6e164c2ca802f0e0a1544a5286c50253085c3a240738076164c2ca802f0e0a00cc2a894a5042e01cc9428335032e04a20b1d195129501ce2c9859500e600bc00280071a0615c42a780331e4d01ce0398ab2821704742fb4073acc600ec0fd80730d8a356a039c0732cc6165406680330ae200ec2a794a5042e042c7938335060e0dd2085c3391f9101ce2ca8593005e07ec03983b7078a00cc01d854f0e0a002ca528533042e06240b1810b250a0cd4c5381971ba21d1433e89971dfe2954589410b8526042c6c28a688217085c3228137021605ca0b1c33931d102ee1e2839b0066153c4cb89992e82292a039cab3007607ec03986371a7d01ce01d870503f600cc26f8551294a14c410b8073032e02ec19a81298e8a4a6ca8e40bb8066153c2b880bb2b0228244be89af146642bc4e240bb8076529410b85310a661c140fd803309be0ce40c58fb1058e2a041cc929b032e1d1c204952680e72a0461d813d001500ee2a280bb03f6137c12d83c507822a9401d823d009a153c64f80730252503c017870d04565292094c1fb04b60f141e08aa5007602ec2a78ccb00e72ba4366403b806607ec12d83c50076244455283c1076e02ec03981630d9e002ca52823b0322044407895a102526044636416384b62a9401d8073017607ec1db854f0fca244401792b300165294047823b003a06440888a9704ce09b407895a10a02058c5fd4073817607ec1db83c10a9e1f941e280290e1e002cbb0823b17d61b3201dcaa503f6096c1e080bb09be164c2ca8919047a0134017870f007614fc03980231de62ba60e681cb1a0d246655980bb03f6096c1db83c1154a51ac2ca8593078a00cc26f870f00165d8475a823b0d9a071c0e681cb12321eac95b8ae9019a0dd414b4aa58a9e00cc12d839b03f60f1455289110176327cbc24ccbad5a529264fd04b19952a9612d839b03f60f1405d85930b2a00bc825854f0066439cbc249118c9202ea12dc0bb03f600cc48894a50a9a153c324825b154a001c11e804d193e023c816842b1ace3cfc386822a9e7f13341fa8f3e9acf045cac48d06993f137ca7e4aa583f6096c05d89110c92153c2a694a50066137c552808f1fee40b42668c9f0d9e359c20e84ff2061359e1e98d67145a28545198a1f0d22171497d87889acf1da448e892316ea2b246b35031a05a21542108f3f0016045c11d819104d6058c0784d679a6a359c82185fe9acf283c50e86911acd) (ReplayFast.packedGroup 6 0xabe4b996e513490a4e48e8977135208c4ad398b083131c844f089e7136e26844b78c37124a23340c489e3032b409c7ca418984ee0b3c61b891d1086325c49387d31766246c47e87151f1620ccaf64125824a0fdc03e803b032e00cc39081d10ae25e440c48a271412271450f89eb14661734269829312fa065450a8c7b126624dc6d088b1119a3bec84585a507c629b2149ca1f18ee24cc4588cd72ed6422a0c4c03300765e44092807d032e15c40c481950ed20a4c6e881d1123a246c4928bb316ea3034466908b13323aa41f182af140a270450890a52696457cbe142af96ea2d44b5f89bd14024ce466f878d1ec60b9c546429393ce27b4b7989e2832b16542c99343278e06549e1418990e200cc2b8803b0e4201f4bc88189024a0fdc0e8891d123624945a88c0d119a422c4c68cdf0b4a3d8cbd8421b99620c1a0c4c9e113ce57d44db89e512de27b41728277186e39cc48e891b124e2eac347868d108630343e98e050fc61f6c41c81891012143c119818b87c22a0a0c4c753196a093c07a95ec824b1484019857100fa00ec09295630312106c0c584d30ed2247448d8b75181a47f463e93ea831727844f389b713ca26844e589ed05aa0f743b4891d12362eac5ba884f181a438c702878b2f42196c3478753055e43cc86b418980760494ab1807d03a215c41dd81891412271450f89d9146662b445788b116ea23243c682e7094906261dd8125053200cc01d9563048a01f439085711496134c48e891b124a2eac5a88b75181a2334c57818b21165d2466f8e050f1a1e242d28f6307f21a3c23c94ac824b01f40198125083638f4092803b00fa065c38285931e92086cad385b2824b01f401d857100662624bc88125143e27645198407315a39343c6412590e200ec09280332f2201f44c48197123a246c606857109a622fcba4412580765e4403e81d1024a32744ec4125806600ecbc8975d00fb00ec03e86210ec600cc2c985950e560f4c2b88989183e58b203ec763007615c409295630526062462d876700fa3c9a091cc1f0edd01f6382833900fa0ad45d081e72576130c091429380760494ab1803305820a4c21a8a1520f6285a21ac4f52b0210d227ac9eb13ce26dc4d089e312a627b414082d52ce910d64ec8a330a6a0eac5298a26852710d401d41258ec600ec01986cb0312377c09284f52e8e260c4c78293138a270478185c729550a4e29f8a2712f22b344ae41258ec6316c10d813b024a0a4c72741258e0a04940e587448d9700ec16084350b6700cc27a850b2e8e329c29f8a1512ea5a344de453facf2171ca5589968a1726bc4d589a7133e59f42e3931089eb27ac4db89a113c625bc5668952886b1d8c6ef42c18c5a0b0201dc03b09ea26544c9803b006601fc1dd8571086a14fc4c2898f131a252ca64867f0b8e0c8485f886510d22364466850a8a7f00ec019807f0e261d7c7a845339306261498d8998886b10d44c2898f0cfe261c4c6894b21da12c44af44f5806601fc3af85950b26188c56194c8886b18c4160403b932e264c4ca84f5165a13d41dd85710ed2246c606908b123a2dd401d81d113220f7c4c18d9b30390f7e2698769086a247201dc99309ea00cc3b4891b181a15c401d82450a7e24745a884d303a214cc1fb8925119a248c5648b75176637441ef8a07143a284c63d8b2519623ebc5174435ae5a22d21efc98f09ea00cc3b4891b181a00ec122853f123a134c5d98dd10a4232c433f8cad074a0f7c4778983116a08d40018991113210d476143df86725afc1ef453f8ed2248c5648d69123a2ecc4f089e7136e27a44f289e30cfe4d7c65686d1150a42f4671872726c621e410488128a671da449288cd123630344918ac91ad224745d980732d2e5e2c73c98af03f6422c8528cb12b5219fc3688a8519c61c9c9b1820923f113d627a89968a1732c42f085df214a5fba27ac3bb0ed2246c60685710ec61c4c84583d30b2a164c30f8bc3299113b61ec87bc8077265c4ca84ed007600cc27a87691236259c28589c1201e26aa285c4d30a161734b7289828a1726fc80789a889eb26dc4b79045134113b64b38993130a1da448e8b75067261c41efc21513310eee019898880a31da448d8c0d12462b2448e8b51176637440e8805113d257dc512897b142628747f38efb164a0c1e38a8a8c80a31da449288cd1236248c6b4805112f225cc938896b12ee25d49b08fcf21c642941f1926a80a31da448d8c0d123a2d445d9805113ce284450d8fe709a6422cc8a83e31df62a32028c76912462b246b48051131e4d7c3b4891d176632b45a8926680a327844db89e313ca09dc93b86d122e100ee4cb87d50e261d8c02880330b2a164c2b883070c4a512409d872b21d60f4c01d43078ed2246c18395f7144a25ec50989ad061b171cb7243078ae21da448e871307760c34183897912ea134c2e384ec860f1da448d8c0d123a210c5a881d1060e28444d58a6f09a63f9c84580fb02063bec3ed8a8b07be295a183c769123630340e88307124635a448e88431e060f344d389bd12b249d47c397d31dd61b5478b43cd923a2ecc48d85c726be353c9f0850b2dc90eee3b48925119a24745d981d113c2279c4db896f13c61c546cf430d9236303448e8bb303460c1e26986330276143c1e9861a8347281450089731a9e255a028c0330ae2)) (q (ReplayFast.packedGroup 6 0x28ec4c480690d9e259c4c9876f12360ad43b789270fa6248c6b4891d10862ecc783822d23d60c1a15ac9bd056a2672183c91b060e248c6b4898f061b19fc69692150e4d0c1e4d28a01056b134c186422d931a263c4c9867f1a5a1c5439381d71dd501a601989890ec6014401d85210f6e0c8419e8069045a26144b38a3b0ede2474421898f2d9e0f344d5422d8ec618cc5268d77154d01a64c48a3b0ede249c3e9891d176601cc116896700d2051c7bc850a845b0ad44e0406994761dbc4918889124e1f4c48e8b5100d226ac1168a1113aa134cb5583d91df6080c183406994761dbc48e88432e8e3c1c49387d323d6213c5d98195063a5aac1678c9704060aac7758183200a01a436a88031a5a4792365c87d1295196e3138e208b2b165419d85b380a229742d942f38d061a1417945b3807635022cdc3ab184916563b1803b0f65164e4f08a5f14010146019805100fe00ec3898ae28a7f0c649e89442863b28ec3b7891d1766213c0ca82b52d2a25b48768974856b26d487689bc832b267c87689a680a3265c019803b00a2065415a808f063a26244cc8535917e55ca18ec03b056a014418e87f303110c76028892913310ad60ca803300a200b401d904b06720eec18e8705032e1edc3ab82b509ea17bc286cdcd08de166a27ac6c50d6e01d495742b5a096374401d87f30e42134c0e880330ed22474491891b124a2d445ba8ac9181a233415a8b2509ea2814c0f8a29142227041d583ad22be60fa27ac769123a2dd401d87f309ea4f944e344f589a61da448d8c0d2096374448e8b75056a248c5648b2503a2266499c878d0f120b9c9d044078ed224745a891a50fb606dc0d98cce863b0144825803b06721ecc3da875903e60b0c16689930ed224745ba82150f1a28ba15acea914410abe57e81190045065601d84aa80a300ec15782b500a206546258984832b0abc01d82b5132a0abc1dd831d00760ad402881951df226120cac9931ba2134c019841b0ed224744918ac903a226440ca8d0c863b00ec15782b500a2261419c82fb0f661d6418e41498ed2248c6b4891d16a22ecc9af867f1962034c3938149035a083454488351fce203408242b58e0a065c15a4051880e13d4028899489eb1aacb5688ec80a300cc15783bb00a2106c0e889911306264c1efc76912462b242e683df1a19101e4ca81d100660abc1dd80510076106c203870f131a26442698769123a2d4449387d3069213d42bc8983131e3bec3da832129e60c1a27ac1d100660abc1dd841b0076263426987691236303448e8b51124a23344918d691766023c28790a507a60f8c4c797a70b8a3bec52b926b15161a542ef872f07361284a214307860e295a203c99513260eec2698033055e014420d876912462b246e8891b181a14844c88b25123a2ecc0e886d1150a009c3e4881b1132101c4d3867f26c64a7c099405180a2265a23cc7c910f242a499d40519b36014221acce31e2e1a14775405187760ce48258349055e00cc0e8847903e64b240288dd10ed2248c564891d17662d44269891b181a10d4592899509a61da448e8b511766295c4c7991912cd10d650d8a0f196210d223cc769123a2d444918ac91766412c19c834903a200ec01987b70eb20c7454f830108a6014421a89930a1a265221aca1b1406283c4bb85790e2a3f9c54642b5856a07ac6228744880f1b443b4891d124623bc5648d0d277232940c19152863b3f5447642b58e0a1ed2157d285130a1d8c389803b28a207d4014860f055e0eec6c5898d056a265c2bc802d0ec61c4c0fa94cb09a60c8494281d1132a260c4c78a570ed224744938b510fa63beca798307a34e0b069358a8b05a20d5a157c007055e187a15ac3bb0076134ca2881f50e261d8c30f83d30a1e20f44929484855f13941c993dc8527188c39541f18dee453a01dcab300760a4c019807f245e00cc03f875f0e1e16542c981f503e22b0c927867b0c5e4fd2149c3bb0ae2263410d9484831326144c18a49123a2dd4811412599e2263203ec6ab2876643a01dc033007601f4942807e80fb265c092803b066a15c403e8c470e0a08740cb8e530e8a1d2c33e84a1013e09c40c4876e813f0dc41bb94c5160e073404f831c831326644c6891d124a2dd4466878b0b560b347cd407d824a00ec0e8857100fa06241578293140d0abe10a8a0505271da410dc91d124a2d4486642158ed224745ba981c831300ec092857103a201f43b4891b181a422c269891d007604940c48c4b1ba207440cac983116a08d48a9899083130cd410a407d869200cc4f089e713d227940c48c4b00f9062636889e30ed219fc9af891d12462ecc6b48ac9195a1c9c54290bd035a052443b820c824b4a1401d407d98e627b201dc593006600ec382807d00fe1d7ca95862903ea07ac5df861b1e921024626407d80fa00cc092841b0ae214840c481950ed2247449288cd16a22dd46de885d141506564f089e72bea26dc4f289a113da292416a891d12362eac5ba884f181a381498d868f0d1a1f6c0ca88b50a1e08d40c541958ffe1d4c65a81831fb5062603e8033024a106c01d956314761dbc4c980330ae200ec382807d032e049420d95630312134c48e891b124a233414985cd055e0ad40ca821a856b2674b72896a8437303484583e309a62ecc0e88967214a1734b72821b134d) (q (ReplayFast.packedGroup 6 0x3154549807f15c61c1c57b80af04b62f2427283ef13120c843678d8b13062634203c985132a3d147f189671b92252c6718d81217d0f7e671894c863301ec902419d8d721d1a03cc6210c2d01a64c9898f258e2652001c9970076000c03480790e1a01440a4c7af08921d5c820867b1fee00140ce40798066000c034807902920c644cc803b00a20f7c047853513110f7eb758e348633052403c8069063200cc01d808f07be262218cc003007619220a4c07900d201440c496eb0076000cba7892900f22662068c0eb027d01e600180790e1a00ec0348ef90e821ed203cc003007601a401981490e0e023c03c8c4b0d5622942f78a3b0736587a03cc0031df2000c01d90ab02921c1c028806907761da448d8c0d12462b2404786cf130a26344c88995130600bc4c780d51aa24d342e289870bfe0f4c03c832317de53cc49387d30d2a134c48e8b511df617144918ac92772246c60680d5234e640a03cc03b0006134c18c898d0ed224745a8898f1df6265449387d314ae1fac3dd8819080e01e4140843480f300cc099853f01a2002c5538078886b082c94f835d0d2a02f454543199ac621520a4c0690006014401d814906c60eec18c808f07ea368c034803b011e000c77c805122c610d485580330ed2248c444898d132226544c792210a7e261a18cc0690006014418c86ab1b46052cbcf431980061d8c1dd84d30076052477c806906c60c848558985131a26544c78769123a246c4938b51181a1f4c77d83190c32185c1e9908b0af210fc51d8a3f0272245a21fd1a724d635f218cc3bb000600ec855806902920c8477c8363132a1da448e8b51131a2614269843f0076000c77c805100d2458c21a8033063242ac9e88363249e122400190ab00664a2c32944898ec600cc09c891731dd10fe1f786330d9510d6c6c8542829300ec3da4069800600ec03484350eae1ea40a484492e4e19ea21ac00300764f240a4c069067610d2034c00302921d64034870d1d224a6c55c97a880d301a401d800324b610d6028802e829301a401d800324b601443c840698b46000e4cb8069086a000c0a48521077626644c9843f0ed111e60728144887f134c1a4891d12362d445ba88ef131a303466f8cc90f121e34346868f01262a2c00d88991322173487c80d51bae46d452b94ad03021b9c3344435806600ec001814900d22624199965900a210d421f8995032e1ecc3da87570e06122423c84f50bdd11e619987b30eb200cc23c82f514ca0b0c03a8b1b30a91226019850c88f3134c6e88769123a2d446648b75116a5b5c3c6824b12f110fe0018149086a0d0ca4244358666014401d8a29042a28bc3d987b50eae1c0c017807b255e481421f854280d300ec6c5806913290d0e1a1891c8837171c7b543e38bde40b4ae44149932e05240018069132a065c1dd92db07bf266445f83cd923a292a179c9932de6263a0a4c0690066000c2ca8995131226643b4891d295e188445f4069800608544c9400385e6000c6238994800700cc028806900760bcc6258721319a0f3420d8769005e11d448e83490a42000c4c9876912462b2439086d1150a26247a2898f17de0522001c9e5000626a21e6c33305f61ecc3ca87592b9a23b219ed1ab1dd5000e4778bb31436134c50798b1195a08d41d280030f82226424486d70fd50c360de819e85e7265c4c982f300d20eec1868991132a1734ab18a3b2e8e52aa186c2f32aa62652179c2f3132503561f180d485e701a4019852105e626242698769123a248c48d88ef159230344c886d10b9a4ee45928983116a08d43e08893194a06041ef430784121a1439342f3860e01a41868985060208e452180330ee624744918ac9123630344c484d3124e1f4c6b48b51048a0a643c3879713221b442e68b25079a469c19e98fd05e60c7219ec773123a2d4449387d3234e248c6b4833c861b0c1c03489850e4237441808239061a28f47a28f82861b1da448e8923159235a45d987211ba209144c886d1150a3d144c788d717de338c393936304122052183c98500d228ec01d876f12462b241dd829900a21e5c1838475061a0f343b7891d16a2249c3e991a7124635a423a8ac9132217349dc831d0d061a14c8143cd93222a140f0832c867b295c18e86831ec90c763938725235249aa186c06911c10c1e3908719005e01ec19d87b70aa64aba034c05100761d8c03482b58f662f24b75422d9df6236c65840698076362c4ca899700d208b432d8a40845b2614116876f124e1f4c4918d6900761d8c03482b5131a264c32d894b10fa082c190832305361edc1ae86cf017a10d215ac22d077600cc3b789270fa6248c6b4891d16a2246c01d8d8b00d20ad44c689932bf2469c404865b129654e410582d1060e47bc67189870cfa337c31292dc860f1b5c32b937c856b1dbc4918d690bb200ec3b18321131a0c8c3db89930d9e52ac2e9865b129647bc78b84a908f108b62ca898280d300ec6c5899500d2265a06ac579211501a601985950076362c4c48993130a53cc03482450a4208b4367898f0ede248c6b4891d11de19fc9af92771a5a26343938ce3095206b410187eb0f92203c44c8105236a0354332422d80761d8c3db898f064226343b789270fa64d7c8f4891d176632c448d8c0d124635a45a884d3234e0c3454586d72042295a034c0332e8e) (ReplayFast.packedGroup 6 0x62723c8c98d12ce26147b08982857f08fc15f4767aee6008a39dc69326891cae3598df88e3b220c36dcc0d24491b2e289877c8ccf0404348912c8cb71e541818df88c17338c68d8e0c8b670adc22745a387d20ee4210459d80461afc70a45998eb60e622cac33706e5162e2e28cce8af31664001859c8a7f11cc2b344f5916e008a00bc003002d12ae09d821902f11246583953f004510fe31285ee8873124424e85c288171384271800a880f0a2477443df8c761454a4a43bb844e079c0f582c287171e541bbc55d22a10a863b08cae832b3b2c60d984282db260c9c4896681df1d64001867b01de3b4ca37802d005253420a4d15b0bea047408a8e0728e5043e2a78559134615dc4d2408f830a199a037d80d2fe901a6001899a806727bca0a8a18800701a403780030b1600cc03f8b8309561ff2034c03300de01fc001858b095634c421697df0a921e9c3af91630292023c0a4800300de1e9c019842d0b1601fc2559163080e043c3af87af0d9e2e0cbef85491a6258bc1dd806909ca139c3be8517125e26140b6899480d3000c019806f085a162c03f97df0f4e12ac8b184070ebe1ebc3678d310a8610a4034983a8293000c03780330b1601fc69889950066000c037807f2fbe10b42c585491a621d7c3d786cf0f4e12ac8b18407021e18c431181492c5e18bc4c2816da6364484499895d12b2254446c90ec829313d44f4410f80de1d7c001858b0f5e1b3c019807f1a6210b4bef8549134226ac4d686810292023c037803300fe10b4001858b1a621d7c3d786cf13425f7c4d589ad0d0205245c1810f09ca139c3be8517032a24bc5d989031a15043e019806f085a1d7c001858b0f5e269c798807f1a621b3c4d097df135626b43408149133a5afc2a1890308520f7c2058cd305ca043a0a4c9ad0c62188c3178d0b22660652047cb31152a145c2a18547275a13941e4902c80df265c03780030b16023c016870d06ee0522047c06f02da000c2c586490716023c4ca86f7275a065e35489310e8905b6037803302da000c2c586490716023c2908407054210e43ac85471a5e10fc29f87a9077600bc2bc89910ed22474ba381968af3000c2c593ad018e00cc58383750386604c04b80b48a7f000c2c58521006619241c5808f02da0a8469798ce887f0e2c4c144398a4200cc001858b0c920e2c047816d05425c6429f438b82da4b8a1bbc4490e1a000c2c58af5154e4eb42a198372cc1065e5ba84d3032e437a150c655133226144c189912bf21da448e892312362dd45648c0d2636437c86d867d0d22223c4c781970ea208d45928a8308720f842f7839b0715065e9d188b481e3189c89d406f932e264c0cb80030b1601bc5c1808f01e20a84381873a854301bc5c18407032e26441dd84d313062654a9086d10ed224745ba88ef054243e2078c1970006162c03784070f0e4ea4078406f9326065c2bc806f087e0ddc203458782322bf21bbc0030b16023c017898507760cdcc6680c7132217342c382710e3a0dda2c3c0030ede52ac48e97472d7e263c9e393ac8af310fc001806f0ec6261429fd287005d10fe20397d9032f264c037840718e610fc29f802f132a000c0cb84bf0e06380221fc53f087d0a8659582a11cad14fe001833b00f632842a392ae887f2e0c0174415822a3e02037c9970006162c20384150956023c21f806f0fe62652037c78701e21c143da81eb0e8a19f4037453596ea12265de8984887f264c6398406882b265c001858b06721ed43828407132a000c2c583390f6a07cc3d987590586264c1668c6f1cad101e4cc816d8a92000a087d6fb12d103c6c1e899880df2614c63898280a3171c791403b8c6e1322001c03300061d7c01d807f1b3a00cc001807f082a00ec698969d000600cc03f8051080e05b421f848917522614019800300fe105401d8d31080e188c0b68051087e1224037875b154e03c42688ba9085a26244cc878912721f4c4c182d507c6265475882b307363692078c139021e0c5c2f880f108e2070436444898c461d7c61e8af7052505b601d8003006601fc698843f0066000c03f84070c461d7c028802f00de1394273816c80df00cc001807f0ebe10542038623152a00ec2a18b492b9201bca868022887f00cc5c1807e880f000c21f8ba9082a1d7c019842d00fe00ec54987af064212243af86fd2c5e26144c689950d9e262429a8999156224d46b4840707bd14d6317875f0efe09c44c28cd32e8e38cc4c144898066000c03f875f00761ebc37e8415091114363188cd28a1757e4c774069926a23cc03444f59c5a27b2244c6cf2c5e2b9221ac39307dd1056019800300fe105431190250aa64a6c6114415886a00cc001807f00762f246c584150eb61394273800b10be154c27a967b099a523424444f591da0c4485844898066000c03f843f1752105427384e5001610d442f875f2fad105601d8003152610fc0578ba9086a00cc03f8ae30e0e1b3c5e48d8b0ebe10b402895310db648142a188ed0aaa5d7c003842927a20c4498c8795045e19f420a8dc9291910562448be7131a14643be8631131e134c20a85c70b0e197a244c9e713d2278c1e08d95258d10fe01980030b6601fa21ac033000601fc01d8ae30e0e2f24549875f15ee182c057877d04b613941f78405086a3af447644358066000c216875f0076))))) (q (q (q (ReplayFast.packedGroup 6 0x1d32698c5171e9e3eb46b386470efa3ee469883250b8a48344fa4d67848a0a3c3c0875f1ac73afc4cd4d578abe3f0a51cc245059e093c51c96cf317934c63958fad0ec21d7cbfc855900fe0e5469893c11bae157c6fc8fc314ce06fc33a86cf10625f8a698c76100fe3eb4395875f2ff2157c6fc8fc306224f04ba392e112e128e651c89e29a3b410c4184777b23e27a2088c1110ebe37ec698949e899b1d043d8849d0f650446088834b89c2138c0058dfb09f2533a088c1111bf6358c2fc8dfb0042133495592d70eee1d72088cd571bf601346948d1d0016570c009811104ce0a242a785031dea1e542fc867d0d66263c4cd90f71c4e17e476596250696250a68ecd57009e0f9c6fd8d1d1ac759fc1334d1d9a520a249558eb709421e547e1867d132a243c4cd8d1d3061355ea4f8dfa810700ac0414d4b9282352645897a69a83013c5334d3f946228ac51192f513b934c627c875c9a5334c46948d398006153c0514d3186021e542398d03047200146978fc3004644f4018949e9a5f0074052924c9a530c043ca84731a0608e492a81c11bf6008c83680a501ce4932685c2390602531c9644d0790de2d0c8dc4d0384720c043ca8b290d7e1b0404d8419022a39fa66bc99321da263a665c289162e0c2c8378ccb21fe145c3264ccb99960dcc54980a11dc1332e19b833524ae0de40e38228995f15dc8414ca786221e52650c9d10cfe275264fce3f13c50bc6346878884a7094c1278093036e0bc264ecf6309dd32060078d8e98f71d4411987c11e6a1fac377860098e71aac83c4c6d96a23fea62cc76318ab189c30e472b8e56196a622c52b08b21e22620c4d90b02149c2878385086d02e605c937296b313545ac4c37844a191470e4c1f8c5a491a538ca712681305631e86ab0cb657ea5c2c2311709301626c85811a952fee28a8bae97cf145c320914a97934cc42934bbd803a064ca454bb585160a8223cc47902f52ea640a85bd0e02379a5bcc9dd12da26d427585a116f2028c4e684d50aee228a5c1d2990f352da61d584b1176a43b25a9c7611eea51fc30e4b498db2355a596c30b17b12c6e237826d0832140c2b34af7a5ae00ac7788ae98b862b9605080ca959b1d8428b863b098e374c62c802d05124aaca8b849b08492ae621886e50cbd2ace28b8bc48e2f4a6c0538716954b4a6c05385f50e2f11bc1c7871700452a661df929b0be92a56143964494df120421b4a698af615cc52fc99b14bb000c4c54a5b9e1a2512443c99113361b642bb879a8e3b1c746d745fd841612c400780bf0b5a23244658821110e35a467483ff0bfa47b2529c6d9149a15ec3a78d4a949b4be45ff4a43a25a36da47ec98512ce26246d68043130646b4216898a891f01544c688fd091e15c4698899a891f18a43b08b21130a23f4150828b00aa18a43b08b21017e169c4638b751712266c4c186fd30ba123c3d848fd84be23f42bd898f11fa0a84145879711ee18a43b08b21130a02fc2d388c7118a2dd45a18c7b147f1e7c3cd8ecb13260c8436782391dda28f675c970492bf0b3421d4957885a3bd2498cdeb056e508a247cae32a2e0cec2478578925f55fc4e44919871a463a48bc3ab130d24464f0859309dd23de47b842d04be0ef402a86290ec22c841ca8ef511fa261405f85a7118a2d0c4638b75119236844c78989133626645ca8efb22be5b8c5e543bd84720c043ca8bb10832026c1de48f780aa18a43b08b2111ee558c4c68983130a3bd405f899b1a7242e247bc6290ec22c8447b88fd80aa263247bd7f913362f2c49f8b752076260a274c4d313c10156aa7805481bf160484540558ec218a466980550012463c1c980df0dea186409f83f10cf50966bf480030729037e12f86290ec21df428985171642037c21684e881bf097c47b825f0c521d843be85170a260e544cc8259164226244c78987114a037c1d58c81059a4b3cc07425980aa1d843148cd300121dfc3be825f04b123de4c788db8b8e264a274c0df04c72614966899880ab18a43b0877d0a2e334c59084e900aa4e7c3b0862904be334c590877d0a2e13a402a877f04b3098c12c81212802072c8e8486985920b0c05791e08fcb0c8416197f889d30fbca84802d0fc90156314876119a601548c740df9312263c4c98987133222941d5989880ab18a43b08fbf0efa144c669825f1642001411d86170c3a1b3c37e86ff150e037c43484e90b1a0154452898513362664a0b8982914b3b944cc44e98c521d843be8513000a08ec27448778b021e92438c9db0756285a434d25304da0c448a884c526b9037e37e823b0c521d843be85130a2e097c590867d01be1aec8a8826d007a2624269898f1326261c42ec5c710d5037e11d800522b24c640e6831b01be13a62748aec90273f743cd47e58dfe545a12fc25f022a18a457e823b08310e562698e1e84bf097c314876119a61dfc409838d072a17cc12c8aec84bf18a43b0800b047a48643be88130fca145428b84051ee2097a3f2d50907de205409f829084bf1d84314800b047a4864409877f04e21df49e38b210a324d0c011840507d6102480d85f304be2054017813f00d630ec73f87e4902b16f46264813a31a01e2401c0bf136d1ff601682268fcb26344c2899b133230544c147bd946e55d43cd47b7a71a5eb45eb47a9928e1f4c3c847a7953e) (ReplayFast.packedGroup 6 0xc4c04ef198e63bc27cac3d31f293ec6145811b01e205ec0e3811b23153ebe004964a9f4326944ce894d133e3ac42fe4f9ba542149a7cac6cf1ee93e466a38eb49f1702cc2bc4f899f1215cc4fc4f89800656da7c3c63d19a53e0e14494e68e7b0c2c5d886bd0e7a543c7594f719f121e527b2c2270e8d3d863ca86bf1ea717a420c437786ee36520a4cd030d562ca458780a7029136566ca8794809301240054f518d8237ba79fcc5d26b93cc6201956c9dd3163c7744f279a8e4eba786ca930f625a2424ec49d0af11f3e13f820b05aa0c943e78c0a9e1308e411e968128e522b63518f52882f18f44568ea30be6105c00a4f03813a3bce1b9837903d608a26e4c0a5051208dc6e48eb29de31aac59480a700460724552909a98e711942378c729a37346c3cd459d8c761672774c591005d3b3e0048f769d6f144c7dc4eaf9a1e3372754d263092e19d2023c04700c124f6148861d1eee59bc49e4ea1a44e48f412b82e320650e8e64d83a315153a2e3528e8b13313a6e11c82c89d171bdc745899a9d230b6c6e74e8b8d9e19f4190940498431e7460d8c2088cf19d433d8467089931a6784850e912717141d283ad11ca13545e686d917a620c43cd80db127e21bc477852708fe1f044158893086e19fc71c8af318d206a2742c3771aad3a064eb89db13a2365c4e94e7d93ae2af4509434585920b0c0578344912b1b649324477a4ea250449f89451b4222c443788cd19be425c16b852724e61694033847711290d6e4c6898906b639f421685651a52261473fd18312cd2ade55b91929c33351c57649579c121e52483c9070b490d6e2168f130ae239f421685651a52255c3af87af0f6607e4190833b005e2b444c6839506823864323877f04e232244c288ab16a202fc3e988c7132a3a7c2d6835b05c6485a70cd8ef16a2231c4ca898d1c32261273ec42d131610b42b28e4108e60bec8de83331dea262421685651a52390423982fb237a0c8419996c309aa2f523ecd4c50fb139ee2a8807e9ca70b14ae6809b00451ef63de8a209a83278c58589e4985f4c743c44b8d89aa46b42779337008247ca5b1c4e516c52b5e0cd97b286531bbc194879c925742243c445cf8b9e3e82271c757287d138627184e100160c5e1e28316883b0fa41db841c916f17c42f7811d1719215662785b1083d1bc6378802e8ecf072c090471b8c4e525a30ac75b24d91846233945d185d18363c48a368b2b273c2bb89dc86df1d64133421f86620b0a0afc61702be187a10cd6c728dd059e185828702ce08f461f82670092518a0b3c21f06160a1c306948f04de5574134936d311208e400584732df237e424880a116da0de41b98e090432059c190836f0b2a3bd4b1589968c1b027c929436f805e2b5c8b2421f8ec218c4590409f813e11cc09d41778da628b209dc2871dd22c1c3b3409f850e08ec11e836f001605dc09d809f077e11c48ac849104ba185204fc47302760dbc0bb8b550d8608948ac8759047a08ec005875b050e2c1c0118e9b002a2a0404f8ad682770dbc0bb8759047a08ec005875b050e31943068b5508e61b1c0e586c7043e05ec0b9801502760fa45408617056e1c6c00184508c1b0a1c1df84711c121b1c0e5861486df0a1c31686330c4e0dbc238860d0c22382496184908c233504729460d8c66189c23883cb0c5a1b0c93e892b0c1a005445b436f88e6189c319862d047a08e411d8287160e0dbc36186c70016087c00a88b70c2218342cc88551cf65be42284e7bac9e0dc242ac7590eb6000c2288ecf0f5d0dbe58386310c6608f411d8759050e19f4729804f14ce008c00a821f116e04ec308800b10aa1664223836f005d027e1bc80ab013d0dbe2b580c7250e0dbc19094851cf3247448d8b7516861e24a5441779ca6097411d87590eb6013c533804d050e002c30a81770046087c0bd801507d22a04617c66b0c2d185623883b70046005461741778eb22be43ad802108ce49fc1cc8a810c2a00540bb4e539cf239f43ac8af91ca611cc73d4e7d850e4a6c1344e7b850e523cb8596f10d9a1bd493f4e53850e394a73cc6270c5a0a1ca478c491ca7523c6fd4e4f80665672726c6f50d4e1d1c23086729c7f1a9c262874288f35314198837482f3190c00a847902f11bfe38086ff005d38f637f87630c924dc424a987f29f22bba719c3eb1da138b63cb8ef5048a1ea47654e2793f225ec5038a2f0ae6387e05f904f18ed38760dd82288cb3246c5a1891d10de196270acdd309493806072813e9bdb272400189b89bd7326c80c837d09e5379e3a78b7510de1e2432ec65d0a4d37760018ddd0cea19cca37802128b9377600186ad0d5e5174a37867a9baf160473d4dd58eb21e026e9c79b03ca1e7a6dec63d220136de31f8bde9b5f13646dc4da58ebe368e94397191b3f00bc2c793c89b3b261c03f898b133630144c84ccb8ebe332c5904d9b8cb636562af86be9b0b49944cd4ce9970e22246748e8107f936064cd898504c65fe496298309afb0a243c24a3f8b0248ac51f4d7787be11126b3c5f10bde056c27e846f1d0934c63558c238bde11bc61148499f5a2124698898490933eb46ab82cd0e56375c6b388490fa2010c7f989869acf148c4c24d319aae0b343958dd70a4621045a184eb048a3eb428b8f4f00fe260c69886a50c82131c6fc8e0b0442)) (q (ReplayFast.packedGroup 6 0x190c61185811a3e13ac63e88af108605344ba89a7137a08c413a8a38829b31f44598ac9111222bc5d983dd075617141e88bcf07fa2c340a680528e7f0d6c7b347019846263a1e8c5c5297101461ad805086cb27444b6899f12a226d45c289d286b7004431482438a9e01fa028c0110c860a3c314864118460d943c0875f07a20dac2ac835b048621940284365802219043218c2306ca0f461ca83bb931e0e464b3894b131242144c3436580221dd432086290c86308c289836b06ca133435d849b0d9e1bdc4c58dd12e8e0a3c9468daf130d0daea5f8c6286cb260c4c7898512ce252c5cd899a86b7017426c89a2838b00ac014871e81071bac52c4053929a08c44a440518f22266a008c0110d7a1a946118c531bf6014c39a80510ebe1ec43d7849b0efe0d940f58579044e0d6c266405180a600445d880a50d7a37ec4768c230d4a314c94d805106b6089404181c50721020e1ad97f9072a308c3ac8761010637441e840519846004435286bd18a623b46fd839500a61cfc5d880a501364a6c33e805106d63acc9558289038a1de4113802d25ae1c021b5cef506d637441ca896707763c8c4f143bb8fde2afc79198bd1a810dae117974707760b14164832106ca05f43bf908f0f521e844c940519846004435286bd11da37ec0298761054223dc02885bd044d01461ca83650f265d1c4b3898f132601444c440bba05e25d2029c0110d7a37ec4768c230d4a314c02981c506d60d6ca1980bb0723259c716899a8177004435286bd1bf6308c629836b06b6014c0e297470f2e0e4412c86bb09361bf46e880ba89371ec405987ae86d7014c0e2877f1846004435286bd18a60dac1c8849b0d7700bc2bc870515c5126e5d880a125360a3c209c33706e90e467478ad086d700443528c230826014c0e286bd1bf6314c7be86a5184637443bf86bd1bf62ec405088ed18a64a6c35d867d072a3bd43d48013051e0dac1ba8d7b08f20c8401784bd0e961b3c24d940b084208bc1c88c4e8f5326044b28a19144657fc0b447a5936608c44c0441380a607143bf877d00222ec405086bd1bf623b461186a518a64a6c147841306e916664b3898f1296261c809898888271464209874b08123b42209c39506421b3c37e8ef51336103e6df87a4838b1df400886bd1bf623b461186a518a64a6c5d886bb164234a46f2840f0f2e133412c8519038a11443ad823b047a002c20989191501104e6e8822f10761f4441e898d1312337c634839b07a61662207c8f71ba23bd41ca81c5045e20c44a08ec8838b4e3c697405380222ec405286bd1bf623b4611929b0d7619f43ac8761072a014c0e28d2f04d2020c380800900261de41e79156838b004435e8dfb11da308c3528c530ec21d645d880a501364a6c33e81c5081d0f46ba383d1133507161ca8c231ba20712029c0110d7a37ec476839518461a943b08bb10cfa014c209870087a33ca41e847a18dc61e94b578b2a8e0326244c7899118d6261a209c0110d7a37ec476839518461a9462987611ba21d645d880a501364a6c33e84bd038a103c69782690012004c3bc83f50845103e1ca875f0ec21d641b582c505920c840be899b0ec237443af83d1128224fc46c88ef131e423c6f48979320219821e8c75f1dea1e944c986e3211d0dae6e880ec838b0d6c04180edae8e02ee41d87d131dd020e145826880a70e5462987611ba21d64050809b25360e6c55a8c4f081e12f400487851a5e4f04029828f06b638b44b3405386ea0864164974711522622008cc230f2a029c05d875f0ec20044587846f00462d840df81c9038a1d343a28e8d00a6153c27e855901da1e1461a841302ea0a3a029c46f07a2014c2638566802302ec3af8795002200843d0855d0aa61584235874306d62c5c9ae899b0ebe1d843ac87571a52154c2ae8ef5162e5fe436787a5128222c46d0828b1a5215842a983950aba3bd42328795014e143c1e98f2530a607b41359513021a1c7c041800a86d70e543af8ef518461c04720836b044a1e14847898f2e8e171441d883d1312422c1e992a88e03029c9ae835b0629004605d87610ebe1e540538c23004645445b08a9f037e07240e297f92e8e1d343a28e8d0d9e00442ac8549098e0e549e080ed1d82090c4a087a5105a16ec2e288b511c644da2ddc58113e9090eba388451a3a0952076c1e9028a1c7c0048d5c80231d14367875f2ff2004477a87a9278100463b0854f002102ee3ca80a70efe1df47ea802322a22d8454f81c50e9a1d1474685bb0d9e30d428a84091ee200447df87010c3a02ec076875d154e217c14740ed81da090a05dc00309ce02ecbfc857113361ea63d487a49fab1dfc05380210f4215742b0846b06d64d741ad8de50629308e35a8635184507a60fb81e90e891f363af936e834719fc671890517564d1c4808b4311b254cc2ec897d12d21f340d189708f9b3a54193867f19c6240c4778af3258e10c452b88290f9a03fc07b8184834719543cb81470146151466181a29f9325b4876896e890312047e1cfd903091f362e3867f19c61f344824fb98142132a729c63726852c6e239929b1ca50b4e13e894881b7174445a80db0c050b4619182d105a501f682d807d16353ece1e180149e1308ec784453f8a7e1e524abc31312ad37261858b171f861acc6e44a5b94b6420a1a0c3410af6) (q (ReplayFast.packedGroup 6 0x1aacc68867d0efa266428c97f9133612b400581150be610143318f7496d30c841b945e98bd2265c001899b03fe260c35198d1132a26343b4891d12362dd45a1939509cd2d5e35794a50d56000cc6881ff0cfa26344cc8b57229a26ca5abc57b0f1224dc466893321a2262257ccaf915852d3e52a8c8489cf3d6486e41ff8d5e07fca52842c83ff265c2f484e703fe000c2b8867d161f266c60e879e83ff07fc2f4867d06422c3c166923504e228e451d4b0f8bd219f4586cc6f0f1517a6355899889cf456c03a84e7014e2b5a273d15b00ea2d8c00580a509ce53f20ffd15b00ea1abc35692bb161a2b5c33781ff0a862d8ca7b41ff8d5e2c34336915b00ea1ab495d8ad704724edc0018e71005e2a9c0ff84990eba2c0c11b84191c020a242f4861b0ec92c367da982a83ff000c90386ad2bd207fa572c4d317292b0e0178709187901360528dfb0a9e01340de8d0a956b1d4c2784aad86161e54052975f0d7e072c533847318a652642b34a3988e60dcc1b880a1038e008a50bc5a11f1127ce2398794937307aca8549a39b9253a2454d4bf1f5521963b0932e90bf02cc56147f994062e7c50645e78c860a3491b82250a2a05e40168f4881471b8c0518990878358bc6e88d3f2c4a3a045268e511439028e3b0863119a61d8431880a30782145400a85e7051a50cc00187f902f603cc4cd8003006e58bc289885f0a2614544548865132922a64e889d517c6133a432c51313261b4c4328e511401219688d930490bf58bc5148a171e0228bcade8bf48ff3028c1e080030ec2179c01b94332c5e144c0fe899b0ff228a451795bd1c711fe6001899b000600dcb1785130ff2384c5038a0514025afc8d147f9806e58bc28a8993130e56444ca47b78dfe186a331c6cf2809179e1e080a30a2600dc4cc88a5131a259c4c285b3017e413c530427592ce09d44c245b394d22632272c4df09ca150cb409526881b151405143c18c621d843be40a380fe1d8420694330782000c051803712ce26644c49747130a09d40218ee50f6d10361e08003014600dc2d9899b2c5e266433197470bce10340218ff504ea1eda331c9b713de26841ac83251841179e4b5902b1302505c4b445b396fe01fa272c4e7000e00ac2f3440daff230844c143c180fe1d8428640378a9e23b401b866306220f0408b828b2b8209bc11e92528783153c01b8549002201fc1e0862f08190f0601b854f002201fc3b088ed0cc60c4427280030146152443283c10eb9103600189b911510f06001822f0476540ca4083e9134610341e040378aa615242aa88ed0022153c03f87610006028c31186c10bde3a1c7108aa70eba1fe45538003006e0e34c798e54806f2a9c2d9800b006e150a3fcd65131c64702331c54f0006028c034974710be051c4328549000600442a780a322d627cc51c8aad135626844d289690da6198c3fc4aad947221942a480030022153c05189f32ff23d342698971127e251c42188b50fa64bcc7af80ba9473153c43285490006028c8b589c1136e25ac2e384d31e4527ce4e18a312b4a26b242fc8650a92217a432c5530a9223b4008854f00fe000c0518c4b18862d840e38b7f139a0a244ca97472be2219402e97fd134e25348048968939b0de41b880ab24ad103600184d3132610344e68a1289cb1d6c27284e72dda41b21e0c9b7078226844f0857b14b5268e5158a31081b268c206898893472ecc481898f0cfe268c4e48a0d1ed22592206c9a308192736bfc89950b8e3ca44b849b99326268e4c78989132a2634c60898692e3440cba248a993de28ac4548a3092331d845a748a9941a277450c8b6912c9219651589811462286480489648567270475882b290bf00442a780030146438241dc01113290ac61588a928fb3390419984730fb120b66fd86c12525199e0fa814284e709cc53182e50cce24ca3fbc63d2a851f464bd903513591ea669589c68f432b9421c40cb81961de605584ca8eeb40a455687f68197132c7dc80ca8e7f1df48e687808e7b26dc4b58b5713711c0603682ca8d7725ec7e48974877b0ef44f3459597da36321e8c5771c610ef64fb920312f10d9621894c086b713342bc405187ba362463e401180225374028898880230144008836b131100460088629132201444c487010e7e0044321894b1306259c5c28c651309095627583ba80a31c0402884eb0e7e004432086430721014600880510c86308c144830b0e7a1e520a6cf0b0a4d014639f80110c52308c0a6875f06b6095426680512a9e1aec4c7849b07561b3c27788a1162235444c84255829a1d7c27580110c82190c6119295077a5f5a028c73f002218a43218c2300a25d1c2b88ae318321b3c6e88809108236e412a435b802219044c3414d86b60044320814d136a27344ee8365139e165405f8b790b4e34a4462899f168632ba1b2c0110c8619040a6862918461cfc94a954f06c905360a6835b131505360a687011a520d6c00886410c52266c4c2954f1dea0f4455d8a0287a313ac55e88a1168630346579668829b13ac39f835b002219043218c2307a2053480e43d193e625548428970829b004431484eb0e7e0d6c32086431846053494a8ef507a225d44ac89bd141e5c0c50083dd115e22cc6098c1124ea2d444218889064e337c7bd8c8d14ad0f4655d9378829b0044314873f0c82) (ReplayFast.packedGroup 6 0x24da674c5151e9d30f6072811e8faf12c493587d70e5e1b8461e427f84fe003c5c38ce91f1e302a5c9c585172534fe6458aab112934aeaac8cf49a4b18ec5ef4d238c6a1df268fc46d17bd34768978d0f9a1e363268dc5731a4a4892685d4ed1f5533d61ee8885115e2c746c74ccd91ca3cd45e74c8d8aee135444a89411b42224c2774c89aa263e02631d225133d277e07d89df2225312e37b855f1bf2595c6ab4c4389623304397931703b21eea61ec7bb0e75307626a80670a512fd611284c70c8a1d3435286b50d7a314a5f1c1191bf12e7e0208c788fdb1dbc48e8b750fda2d9a5cdd33905e21f6cb718b79a0021e725abd72930c12bd65658a8c85c31a54170810322552b2e3708ab9864e1e724efc74f0ea633324dccee90f650e8e1c485e10bbe03ec1d149a3a2b622da47ec40b0eb923de2e28050909b3fa47f747f78022268a3bac0410ee91f466cb94308f7b0044786418f8162063a39ec0090fed1c3600495428bfb173455c422b8e0e08aa299cbb511ed0206383867280e33be401b400b80e2002a035c06b001501de03b800a807300e40054035806a002a018c0310015001e0038080800b0014040423d84fe17f20c3c4ad0d561a8c33e823d01de1c3429980e11332061c5598967130a29844998da111f9061e4cd83951371038633e86a30d56456c04384ad047a03bc38686550a660e5431e8db51b4a3084611851704ea0c84ba3873d133261043c58933125a24e46d08845106221343e9898313120aac1ab87d101c2080c1048187105e1f8c99b852312d914ce29987bd13da277c4db89e10f1215cc6d947bd8f7a2a3c3c489331b420e542788acb19120d02547c9fd0ae6282a3dec5330f7a1e244bf96db14151ef64998da1072a13c48678aca8a670a346de8ef50f7a1e244968b430a6627a44f78d2313c91ef67e98aab0f7914ce77a89331b7614ca386d15b0ab603bc386823d095a1aac3518a8f082e26344c584d90ae65e9c45888c919ba261a547c6a30d5612b4077870d051a36f45cd8ef50cfa1e244968b4313361a8cbf349b99fba24066a597e68e1b18f40d2c4e1034914f6480844596864992077c0ef133619f435186ab088a2de2299c937119a169c4c64445888a14cc07786a3173d111611e8445064218ec38689b90a6603bc25686ab0d462bd428b853c93731ab4a628e2f151e26e257ac63b0642111411e86a30a6a2a3c578d6b1278114f629e968e951f1d648ad86ad298a38bc1628f9900e25b4a4dcc75d27be2a6a386c53301de12b435586a30eae18ec29a851716ad14f64dc89988a6b18ec3be453385761a8c8ad855b01de12b4355867d0a6628bc51b8a2113fa55d44ed8535141514ce299899a8a6b15dc68d8cc08a6726544c6898709625774a4344458d4603bc355823d0cfa26544cc8967133626444c286d92402252a077c79701de0964355823d0cfa2fd4c7744179c4e270a15dc63b0a2a0f140099155034903be20b875f0d561a8c33e844501de2a4c3d885710d9e26644ca8987057614f450142bb87ba438c48092fe81df1d7c20b823d0d5e1aac351832105760cccb8c8337005e1c343d78571092a2654077867b0eba05f426889990ebe1114bd388af1162213c46485330a6a33f44b94535ad0a260a299c96d2d0a267a15dc75f088a105c11e84ad0d5619f44cc82bb30821e2c7b38c1c85771d7c569870d0f5e125424c8af50cf63dbc00582bb15e1105e11e8da5082e0a3c9074417847a308c6d2875f22b6021c35586a30cfa2a3c8e4423da2b61aac351867d0a6a19b411c823d1b4a156c3af84cd0f2e021c12c8a8f1b6a18ec7dc8571130e14cc20b8932951f1e5c12c875f0a2e26142998933126a36844588d69132226544c3898918fa15c498b87af0d9e0c7220bc8b12f4908f629a875f082e19b411d823d001608e43ad84ad0d5e456c35586a30cfa2a3c02783bf0a0a145494d80a1170a26544cc8f6717c624cc4c2931b1f4226a25c2c2891de52a3e355866d047214d43af8a8f20de33d45904a8f8b6626344c18a8f133119b629a875f095a1ab43559219170a4aec611866d187a04549088eed2c6e050a61eca3d0ac919b6387870d0cda00bc19d82c298471d7c610833b0672367a5c2d15b1ea62e1260ec93317c722c44c6898713220f746344b8597c62e1490c915b0d561a8c33e8c1c98431d7c54987b10e1e3ba260ec289130a266460e80f3083130764c182d50f1e24cc4108987132a302c4a54be38a6a2f8c28b8db497eb36845f6c9332b7d2f8e29a84ad0d561d7c2228564970b440429acb850a6a08e490c84ad0d561a8c33e899b131616044ca89910db25f9c49f894316ea35a44c28ce30f12258a5c2c5350472486435692bb22b61a8c1448e2b30ea17a229ac6ab095a456c351867d0a6a266c2ad8ef513323074bf345358d561a8c33e85351709105e145811b082d14d629a86a3164218ec5cfcd9d13292e6e5178a37144227f460289da970b5fe44cd8b7993325e4ca0245358d5612b48ad86a30cfa1d6494d80a504d20a24bfc899b132a266429a94050db216ea5abc999133626e677a83952fce198e99089888bd30de44dc83728a6b5f9c29a893e895b456c2f48e7b0bd22d5cc6886af0ec2188ca528d5f0cc60a249c092b9001612b428c46638d5e07fc5ab85e90ec252946af86230006)))) (q (q (ReplayFast.packedGroup 6 0x20963af805918111c663af80590f0203dc539849b2a4a00bc19a828e881b03dc02c8db50c821d7c3c082711306263c0018967081a58bc6e884d910122354ba185e0881b10344aa46b38ebe5d1c1ddc7b10f5e0ce477441538ebe01643c0827124762efc4c786b3028e054c4c197df0006259c4c58993132a2d3426c89990ab20eea359c0591b6a18c44a5440d93fa27e45a689f687fb0cd419b802f1dd20ff21f1cd2900b21d7c5db84cd0716004477487af019637e491d86b30e3101661f1898f0a260164bef840d07c6262402a85170fab261c4ca83ab15be335a2d7c23b1c310f8e02c840d00aa5f7c41385af0a2e144c3af88650c460ddc14488250e8259bc1f1440d80b2215c64882710c5200443ea882713061e5c28982590a2e1d7c4c4898712ce1034842898e90af1f5402c97df0a26145c3cb82591312261c7a2899312ce263c021885c8fab0164bef88270b5e144c28b88650faa22143a0828f15a2266442b899495a3188c37e91e71eea056cb3785f2910b188c3af833516fe244a3eac0590c46219428b875f21fe0a3c6fc86c11acd0ff63af8ad080b3209c4c187970a26096428b80590faa221445788e32f4e15c457097a70ae21d7c0018989130e262c4c883dd0afe2e244a5800f07fa0e7479a8cd50c092e260a38f870c7a3a9413a840c95c3209c2d785170a261d7c00887af21fe133457093c48fab016441389830f2e144c12c851716ea26244c389910faa264c6d2898517122664570cc1510e11f56001898b21f21f54ba38a6186ee2662438c1491de101664c785130a2e01644388b51130e26241d58cde90e300443cb8259115e5e9c2b88c191326261c4c48ebb133101664c885170a261e5c12c89950b8a26244c383ab07ba21c444288e307f60ff46a880590e4621aa438c3ab274d209e611815314c2374441385af06760ce4017875f1dd21ebc38186cf0f2e144c12c8517131e21c4694865b0cfa4fbc4c4898715bb0eac641487193da28844ed962f10e24ba2530c8271b362662413c5af06760ce4017875f1dd21ebc3818c23104e5a7c47148278b5e0cec19c802f0ebe3ba43d78703104e26520fdc1fb13cd209e0a98c23104e264c7538990922f245c4c748df84f2259a42bc78713061d7c138877b081a1d7c0a3885711be0a4e49e8913005a00a409e8add05260e347cc48df91be29844f18b4d12dd298675d903512e9244e7a0893c91bf25b481a89ca90af279c4bc909f12b920f648b8988904f145c4c345af8b5e2a4a412c50d1f5e52023eacb5116ea43e411a8b8d05ba430a206c9991312252c81a82b199a6259a0ebd85d03ad0986a6481d79dd22a4a0a9c2b10faa3ba207bc5170c8e36d2071c53d19c5023e772898f1326023c0718d5d0a26264491b801301ee266c3718153130e131c5f3915707a60e6c6e540f78a2648dc4a58d5d132253ac76480f7241d054e0718513246e004c6ae899103ae23a441e85452682262a071c98d01c61d843148b7f054233a4590894b04e2261c4b385b3001e0404b6f88d511ba237c5a188cd104a212c0a98157122607544c187e91336290c5e58f9d10ad038e4c8898d0b8e038c4a58643246e0a342f3851522021b3c4c38a4d1335038e4c8898d01c6261c6b788af04c23c944cd4261800648944c540f793065d1c4b382711d21038ea788515238a266c14489671e4a2eccb6f408f931e264c772898504c2023c14780e3131a02fc247899101ee261ca78899b1ade3c9207bc98d1ade3c944cd80031a36262a071c94b002635744c280e30c82261c00789910b42261439080f71336000c4c58d6f11c634aa07bc3dd235e0c9c78040e39aba264428985c71b6a266c37180e3282e075c4718ac9176623bc4a193050cbe2cac718921d01ee077424041d78dc6331c60083d317ce261a047c26104e226144c9898f0e423b940a386430516259c047898d1aba10342898eb71322262c6da86e32d7e24fc6c2408f85ca171c05f982114c224cc49a893911b2211489688f30fa6177c07d8e9f26e60d74419883503ae209c54183a306fe328c0474261930a263c4c985c71dca375432182a113223ca44c682610a2a3c32130c7831b6a1d644cd95fd127e2dd457082609e53144c3c24dd592960a84794898526ea259c4c889871326171c1ee8f0d131a144c9078dd513362b84a344f0d930e26444c28993017e346c4c58f0d00d13ca632085150f093c9649f95fc9e1b1b8c52646038c82131c28b874d0f0a50b457b41e38c06078c2ff4f0b8dde2ae2780c3dd198e3be64748ac91116250c8088c809d931d7cc2e8ee922f1380e2b9891d124a2dd4466878d036e21bc26c8e03116a14a43ed82a32a593ac61128eb09d831a3c7189115198d3ac6263943c9d0313645284e7b9bbe3ba43d74e5580f62992716c771168a4992713c6ff1786186a38fc7451d1a1c7a591cb23192512e623584c886c32c1c1b084b89c432c1c1b98371019237a611180229b7f3ba43da47e98dfa0ccc3f44dbd8ec61bf43108fd1289e07a47004413818e104a6d9c5a50b4e117465546ed97d21bb48f14daf8c4e005a5bbc76916ee39926cfc6ed1671367631692ca9b1f17145d98b75116a2e746c6c2490f153626664916f09dd357e45f88c69abb144c5df4d4b9b1a09fc4654d1f8c4614541e28423084e0fac68f4d41a26a) (ReplayFast.packedGroup 6 0x188c51487052c5e3c440018a2b1a821e22387c70f13251c663c485770e274b9449b470f93321c144c3870f132a262c38c805913191c3ec2c899a8aeb144c5db41adac4a26542ba8003035915d64878a22835b06b438289950e2615d4b12870f1446286c4fa805915b61c667578d368e1f18f436889f7121e016456d86d112ba1c7438941ad8e0a265438985752c4a58bc6e8864d028e1c3c1a487190da2243c0d68a108e330d246e887131446283c0d6c05915b644bc0d68cc48e1f58bc38985752c4a1c3c51189bf00b22b6c68787888e1f1b4448780590e1e2b6a389c9d30da22752387ca111a3a2702382c995132618bc47045839f3e449a2baca21145e1b44514455faaea28822aec995132634344c844a38c4617ba21ccaff086d107e37a867487c71b4c96343bb85d6431c89443b58ec64a144dc43118f764004830426b84d60c44137420d8ae615ec6f641ad896224d449b8d69119a1c9439781ad03b2083467e8c4310650e6644a8cfb17990db636f85831b0d0d9e54d8aae86232a64a8142619bf60c442b18dfb0d7e0474130826d0673540c181c3bf0be909866fd811d0ac61afc28185f483db15d425185a4807f292c1678a3b05325d1c48e8925124e210c46687d3192e09444c68995007e3a7c05f832319523bac2d641d79dd2207c017416b93f2480c4bd40f7823205d2070c985129626444c9952125e2619a065c1c1058d0166065875f00b21e04001928702d63ba407083390f9a07cc07b80c906da0b0c16582c681ef032c0b58ee901c21f340f6833900b203dc598875f176e348c6da863b132a43fc6d2899906ea0b3417b89930d021e3c4998da111ca5824a3e81b9991626220b5cda50ebe016407b87811662348c3d78a93278a0d9c21c40e180b203dc065875f176e36946da863b16623ba419a87b10d9e2644ba38003132617347b38db9130d032e07b80591b6a18ec598875f1a4605ac6118c2101c21d04b108ee9019505ae02c80f7166226444c280f700b236d431e894b01ee01646da863b130e264c07b80590ebe348c0b58a6100b203dc3af91c882d726548888ea682a71b74bc340f780b21d7c0a980f702d62edc0dc80550e261c4477480cb0f6506e60b5875f00b21e041458db5176e03dc0a986cf131e193400887050e061bdc39b8ee9005e37442e180ab03ae260c4cc8ee5011e4dfc16a878f1266236441e85de82d703dc0a9805902d61bf4389871104c23ba4017802b0ef105ae0a980591b6a05ac54981f903721c0c39b9579005d06e63af80590f0236d407b81530c9a0a34065802b0f4105ae07b81531dd21c142c8875f00b21e046da864d02d60a3438781f303da1eb4367898f037258bc3618999060651f40e782cd0f1e24cc472913713210c0e4c48d9126fe4fbc6d58a628373054c38781f30e0a03dc4c780030f0e15642af8df90e7206e44c1830315aa0b0c165c007153506e64c48dd105325d1c4ca87ef157e261c876899281ef0f8c4b382cb0ebe01643c0827101ee0ed40a981b91dd21c3c3898dd10e0a163c4c7800325561c6439c89990ab20e2c4ab867d1bf215742288729258210ac3ad822f224a0e6c4ca8993073226441e993cc85971d7c02c878102a606e477481f30e261eb42c785910006107c1dd92ab04720b0c16582ff000e1ca61fa8854883f0f8c0a981b91dd207cc3d6896704720b0c17e947c881b210467f43e3848a0eee3af80590f0203dc14783b580b21d7c5db815303723ba438787131ba2263c3c08271076a1e1c3ec85590e72260cba38809131221044b38fe9077619f4883879487771fbc55f975b22490ed60a981b91dd21c4c02c875f178a2edc38781f303da1c143d685910d9e000c3cb962f0d860ed4ba3840c876b004c6e883bb0eb608bc54d87bf076a007c0648d7a876b001c9ac98c5058e13041da82cd083e14141e982590fde2024564892d0f1e34d21ddc2c305960be4003800500721d720dcc15300b21d7c0dc8e490f0248a47a787b32d9a12ec9e241b982a62a4c0fc80590ebe1e0407b81b907c60a3a0dcc059152606e4569833b09762ba20dcc75f00b21e0413880f71e9e48a44c787191331054e39481530ebe01643c0828b04e236d45db83bb1306263c4c3894b130a003c3ea8999104a262442b8993011e171c3268827132a17e4774820b0d66074449989351272236441081b90fa632e479c913114ed215e4c7805902a61f544cc80030e52261c3af87810516252c0078f671b6a0eec4c185a12fbe19344c887af0e4217141ee857119e6143c69d8235115e22cc5d98889197232dc1ff8c9b08fa227425b4825930e0eac66f8ebb114e264c44497df244626423eac1530e52263c00885591d0a1f544c4473980060e542ac84d913f91ca63af83bb00b2054c5db8db50f020a2c914862f131e09c438c8ae31dd207442b892ab1306000c4c88995129626144cc8f670b8a082c1c58e850cfa264c3688d3b07a65cb44189125120a0e6c68c87288e33260c38c83211322265461096008e3326141fe89950d671a4498d43fd85aa24e43e989950e720d5a0a9c15313221c643af80590f0236d43598153131e000c412828d0c9a00441fe8c21130e262c4cc8993114a023c5828988904b263c38c875f00b236d435983bb0006209432188270ae23d9c2e294b9130d209e3da87410195)) (q (ReplayFast.packedGroup 6 0x3bc01c862f1ffd00e60778fff132a04f40ef8ef502d603bc4cd8999067e00e41f6c70f0a1250244c9403993321d8477a899b31be16bc01c86cf0a6a1e6a01cc66d0c2e18641f48039027e4edc0cc82ff152d0cfec598c1b1d9504f60b581df01de266c03f842d0ec218bc3368995067e0fb4367870f0d86186457680eb027a53ec33a8ac30886150429d86cd016a007406741dfa476077a29ac93f16ea1306897898e87db266c4cc96c5085a260cbfc9831127e251c5ba87d3130a1acc16a83ec87275d4c377832725d505ae077828902d6145c91d8bb70fee3ffa0b5c0ef02d618bc03f8415072512ee3488789125a2d0c3cd8dd30dbe295c44884bb08ae0e9421b44bb8712447220ac30b1b920ef64ab853e872705ac31781df81de3ffa0b5c0ef02d6077c3b08ffe83bf03bc0b58fff01de05ac33681df128222c41c986cf0b6625044588289077a1b0c576936b09a229ac30e43bd933626541de803d2c620b3429b43bd872a24fc5ba89411b4213c44f6912f13c50e4e33682890c2e18641e9936b0d860e5477a850e83bf19b414483930d9e185c30c83d326d6077c361803d1dea303c4c443938b665f1a0b5c2890fee2c82077c99b0c760c4c07080ef02d60e4c1de840f1dea26642ce9890881f145c6be43bd81c205ac1448393072a18ec95c80ef13361c3c91d8ef51b322d4a1c9c63b02d6038414492b9062603bc4cd807f24764e045a983d3080a2a84475416b882a0c4c077899b081e0e4c91d8ef502d627a472589e682d71c3c77a879b128224fc6d08b75077a34dc0b5440f9336259c4ca8989131634fc4c840ef81c203bc207841580fe10b420a8982881f038420780ef8c760a2495c84c101de17c42f7811d07860ee47848b070976008a260c63b05124ae4336938116a60fa420284c1087d103e20787610c7610544c18f271f322d4c2028534882b48ec02e440f8c7603bc207439393fa28bc514922b128236847e940e1872618ec4cd8967051e3afc4c1842d01c2103c4328186881f17c420785ee81c30c4c1c9828f0026266c20a8517270203821c9c31313365b141c9870f0ece10b44c197f91c1a24fc4a38b750fa626544c2899905aa395c1ab820b12b903864cc80e113291d9e189899913363f741c9899b1d8a1676b4f893e882b1c3c31d8999072a3bd47628941127e36845ba8767132a34dc50243938c760c4c2ce866d0726159425684150d850e4e31d83928b3b03bc31d85f10bde047408a87850786008c1dc95e90b3a4aec0058ba08b3b0c4c2ce478580fe498cb51459d9306266cb628999130a26542ce895b0db255322cec20b2bba36022a4d25d005a498a207c8c107860ee41e74313933618ec189854910061c3c2ce840f0f09200ec8786ab118217bc75486788fcb337c1cd85a51c52422a0e9c945119a25044588da119be49cc0e947859dea0e54009878513e227844b98dc124c91e163cd8aab0ecf1e6c4a08945116223342d385a50a1e12841e98421073613bc401440f8ece16742a483130c76266c3c98d3106421c3c1ca8ef5081d1d9e189898300ba167631d90ff072515261898549085a5872189c63b0626641401b43138c763d442ce83130be60ee4abe43138c763d442ce83130f0a0ddc31d8d290e521d9a3c2c28916422ab49b6476793365fe44ca8971131a251446689851dea339a394d90f0d56544c2f7926307860ee4016925d079d1b0e03f8aa715d9198e331912e8cdb386ca814663958a24ca2b4c1d50d361a743ef87e31072084417291fb0f8114f6348810111ba24dc485921b0bc23f2c3948e650b9638da260c6ad22b62c1c25dc0492c61125e1ee884710862b240f18cf487fb378459b40af815e00121fac239147a066c54b8ad6879f19d433c849708990e4e3ea851707261df41e7865b07162bc21e7d23b0faa01641e783f500fd0f3e02c899b0faa265491d95dd1316207c25083fd138e258c10583ce87fb48ec1fe83950faa016493286631ffd0ff63ea805907eb35dc7ff43cf8a7a1cb21c9d29b0026207c25d84c10a2e1e1413887d524761df47058759079e108c1fa839307fa40b40778d952b910ff6004929b0cfa01646978767004609b40e092c10fca156436188d310d2260c4cd89990f520ff498d43cf8eb248ec94d84c100b2209c41285690cda355c1e78beb1891209e94d800907720edc6978767258209b2412d23b104a15641bb8c4e904b12ec26088251aee03bc03f93d90ad920963618c492ba21134469481f8a2e004c91d8af68b3f00b4014859e8fab131c320851700262f9c213838d08de1f541e78d5d15ed1f5632085171a462b3470547cd85163a8a3dfc289061627323d6c70f035a01644cd47a197aa24ca3c7c8730761183e01680290af2183a3bcd08b274e22ba39cc76115c6217c53941ad8e721b3c0d689ff0ec22b8c53980b3024e15e23a0c98517ee261a39cc70f13351cde24c8ae28e1f1c3c4ca4729840e1a6465f470f8da6264a0d6c99330b227fc3178987132a06b44cd86cf14e61d7c24d8ae30c62188c02c85790e1e26344c9898f12961b3c571857112ce353c97288dc8e0b37ec94d87048e1f00b43af80591a52255c6c184cd1dc21e545c282890e0b071c4e641ad8e1e01a4c2c81ad0c461c3c00182bd0e0a28945148a2b0e5228142a28359284e2752394c70f035a) (q (ReplayFast.packedGroup 6 0x1744608e8703925b444c1404b80965bda24bc30f131a02741ef8987211e1d7c9cc899a861f05344ca809d061e2d6c187814d132a0274a70808e861f05344ca809d0ec2125c2ab8d25098e180c04787430df20c3a2abc4970aae259c0a68995013a423c3af899b130e0f742b485ef0be221041cd83c7077e230432089930dc6300447188e9206e222c4c186430e8612841fd46438bde0f1c1df86410be251f43af87610eb207240e1886905860cbc38f46418ec22a841e74569930e125c0a68995013a023c2ad85691c7e065c0114569a11e263c04e83dd0ebe266c3678bd11592250c40944978aae259c0a689950b420274847875f1336190c31a86410a8a263c4c383fd93163d9c2c083dd0b8a252c0808785001e125c1fe88f7255a487c1d4839f11aa2074920856902ad155e0a68995013a1d7c4cd908f0ab60ae44c7808f0b8a155c3208545130e262c7b38581268234f445786cf10de3b5c21485268aaf05344ca809d0a26156c15c808f1cde263c2d0875f1336423c3b08f291afa0a2c4c286030aae252c4c3802307260f740cb86cf1df22f4215cc6350d8a22da0a6c09d0ebe266c84787870e425dbc1ef898714a626343b0814d1542262a0a6c09d0ebe266c84787870e425dbc1ef8c05130d02763af899b0f0e423c3b0807f1312262c5308987013a5dbc4ca863b276a225204ec75f13361d8403f8a61130e262c2c08989072a423c04e8967029a263c2e28c11057226343e8916d0f3e374c2078c0685732624320807f1316131c4fb804307a630bc15c867d0c05053653089870c821d8403f8989072a4c843af899b13161604847876124ca38c436789932036061c1cd867319be10a40a6409d94c2261c320875f13361d8403f898b0b0226243ac809d130a1de44c792190faa26346af8ce68ef3423c2e2809d130a1d7c4cd876100fe29844c3898913160e54207893f0fa22b1c4c6828b0fa9103e60885810f3e38c46e987c91132103c607908b0ef222bc555c3a51705103e2e2858107c2466421b892b0a4e1a7441f89372dc5027653089870c821d7c4cd876100fe262c2c08989072a423c1a4840f05122634608809d131e17143e88ac70f3e374c46383510b4e301c6dd89331275027632082890ebe266c3ac8e53278e4c8458380230f3e58c404e8b6894c31d7c4cd876100fe262c2c08989072a423c1ee8abb315a2aac3bc88af11620e9c5ba886f128214a40458581180a1e343c48e3114c12aae1ee8c0e9027204c649854513192a9617a821e95473b9491a4aa18a8a01fa54cc9af024626821dec00306160ef254bc63315f1033600e80cc94ef4da40904a6b86163bcc5358ca69103079c70e43e591020f92539c00928e512ee26a869112561e244968b4319b212ea535c379038e3bca531c6f91dd929860db869e82f7046c14382250c7205ec530890f002929861438639023608940bd8b070d6e3ecc2fb4a35a08e04646fd49fd830e406c3a184bf24c619ca4fcc7890f1a149c29481b708b2023434f485f873641f2429c529053e1e7a0f5c62b189a07ac5bd4341868225ca3aac19b032601dc036844100451806014834487af1a940088b1712fa18043aa83d713fa1e523aac85f0dea1a946ce801112c227643008b1712fa3ccc4f58721188e27e426a90848c031a9458b8011142a2ca46988b610c7231ca1ebc0110d4a27643ca80111e6627ac1d58a1f0b8a1a9458b897d0e420bec4d78c47046227e426a860107ae0894404896111aa33aa300c46b16c10f5e00882fb135e1c845b08c4713f23ccc4f584d50d4a2c5c4be823108a60b3450f83ab0b8a29843a48a350d9e3cbc404875511c623544298d9f0bfe18042f183d701a6040ca9d8c9b1cc60ab24fecb610d4a00442619467142a27f44b086452505217e37a885e94c32d8435286f713ff119433949fd93fa3ccc17d82cd002226bc11890fd13d527f60088c5f0b8a171c50f8a2710bf18ac35292cb10bd27e64fc801113f527de4c4898b0086160460749f5902610b4c1849f18be60e3457d49b98c621c1c39b4971864238d239ccb7510de149c21487890cfa020239bc7610c2e1cdc39c4955923a246c5ba8b430f1631fc3ce47038c8a131c6ed8c371d620894381802f2536104a0ebce7b1bbe1c0c0eb490f8c7e046cbed826691d70bec3ac8b1b0f29238616288dd8016008a469c30b18722db2452c63917b522760218aa2910b026cb7b487b8616639220fc6a3083d21cec8795451ea21aac2f795130e5237ec231485f8dea1a9433a86730e8a1d0c0cb81e708c2089c5b08e9290bb28dcb358d3490af540c09d4855936650944c0484783260b223f8c2870fe11676256859d17bd091e123876e908317bc2f883c7023251ea1dac763076a20943889436907b1d8c3838824906727a434889e2904f1ed4a1b8b8f044651f2412c7b129a61eba40fc6392595200e24a92630be9049e093885e8fef0a347514785848a237c4a5476793121c5e5a8920287030e0480146d5804200742b646cd9d7259ca359c2d52775161ea5285510b0d172e14289648b5f1da459d872e8b3b189400b454187ca21ec1d7453b8b9614de11a88088a6b12a436a8d2c8797141438b83ca8a132ca4698905b154a18fc62840918f8e1f7c40293230f810186048809300c1077e6a98ad9181504f63468ec08073) (ReplayFast.packedGroup 6 0x2400b854500f600a426f80030662395415c85bf0eb202b4a52825b0a9e153417b852f038206ec18c84e506e202dc1388383051a14543bd8c3529020c3a1c1c383054e24cc49b8bab119a1dbc504820d0b4d0e0e51995bd19da282a056c0ad06330cc403d94a50a9a14bc0dd8478861f0f04aa442b9866201ec2a694a5032614ba153cee50f11052e03d854f294a000c54d91410662052c0c98601059a1514190899b13321e344968b4302ef16cc3cf414b89be2a6c0158319016643c2065c177144d005e03d814b002e63ac06581ff1e7a29fa065c3bf0012052c00b807b005216fc11c94a5205a36bc065414ba94a01b426f8c2909be01b49d7807b0296450411c902d0c7a032e1bd85f5039a032a0a5c003133601b42a284df06420cc4816854f0c4618ec31a932d2f9a573c4cc8b91128224b4c6f88e52c1e31dcb4b4017a94a0a9c0a5902d002e137ca5282a7029614142a282b8829701eca5284df029654c41df81ff15363a1cb7b42b989fa3af428f42a780f60cc405994a5054e140c816801709be01eca528503205a13fc2a8939726b21394aea86092f990a9e2a68d17023a4af414b85031b5e17ca14dc6dd20990866347868d0fb5083650497eb0ae6000c4fd41d3b0e6240a0d4c33311d5068e0c88022830f35dc07741799c8a27920a6c5611bf62d843608794813b08344dd406d8ec201b44cc8243013904464b39747201102763af899b13161604847806d133200444ca86d90ec25f9c4a088b111ca02744c383dd1aa262b42ae898f18ae262204ec111131a1d7c4cd898b0b023d9c04e806d1332423c0a683770c765d1c3948f8c829b01b44cc80110ebe266c4c585810ec202744c197e7127e3d9c847898f0b8a05347978966829b01b44cc8011132a423c3af899b1316263c3b08111131a1604bf389411d0a15644c9898911260e0a088c06d133200443af899b131616043b0809d13065f9c49f886f128222c47b38995211e1684912906b130e05344c7818712ce04446468988822301b44cc8011211e1d64a768515022105364c5806d133200443af899b0b021d84bf389411162423c91289871b423d9c3ac83df01de4864c77409d80da26640088995211e1d7c4cd809d003e00740bc898d1a72262c44a8941116205343af899b211e01b44cc8011132a027469c898b112a25046d08d2912ce021c00f801d02f226347b3818707be63ba0c3c995131e1b6444a894112862364472911f1ad264549dc8fcf14f505e6008865b0e56366c363414da44a261a04ec06d133234a44b3829900222654847875f133634e44c58f67013a160444a8941127e2394477814d13263a9c7ae8433130e08cc3e08c9b1056205c0bc8e410cb626144c681870bb20f7c0e98988830f264c4ca889512861b644c78f450732068c5f7813282f3265436c867d165606a471c414d80da26640a68d391ece1d7c4cd898b0b02423c0088995112a34a44b382990caa1cac5339911131a3904011898508ee15844c4414d80da26640088995211e1d7c4cd87610852090c04ec98b1ece16047cd889480db423c3af899b0eae02740a68995061e26342d98187131e023c2e282a70572262c7b3806d0852498c29388bb10de20fc4588831127e24dc9128bcb19261e344c3829b0d9e14544c180991d56381a036c30f131a0ae44c58f67030e263c04e814d132a023c3af899b0b6605e44c18497032601b476b80230d9e114c649843b127e2dd443787890a521a74046952e80db0a9c04e814d132a061c04781791306125c0cc802f0336064c3ac806d0aae1e3416682c5043226141728967009e49322abc30f131a0ae44c58f670ebe266c3ac892d168621b405391b8892f1d6433c867b1cde3a2c38094b082f30c3c0c3809d029a2654047875f133616cc3b0875927fa26140bc805d092e101c737867882f3179c91b828d044a1bec28a8178892f1d7c4cd875900ba5c1c20382891dae099c367895e8573061c4c7809d029a2654047875f13360c3c4c68787211e0ae424b86cf1926250449f88e516ea35444c385150aae19e4a52878d0326098c4c18bc5238a0a2402e4557813a05344ca8187011e125c338898f0d9e423c187898d0ebe266c649894111ca35444c38515127e2dd43c387590a721e3416682c91306098c81b91c50512259a24bc2b9030e02740a68995011e1d7c4cd830f0b661d843ac86750ce6110c225849700463cb40de81bf0326260c2ab826d00ba179c0ca45579306266cb39896700ba40dc2f388630f21125e2a8809c8573061c04e814d132a2e6404742a7813a05344ca8187011e0a9c2a88fc6854f02740a68995030e023c37c8475211e263c2e2875f13360c3c4c685b313163d9c15c8ed70ce6021c33e878927c624b45a1886d1796374c29482a71e750ae6187898d13163d9c04e814d132a061c04786f908ea263c3af899b0b661d642148447087a149c495886f107e1a6c49f893717961e34190985b059a260c04c8a6311c1061e18785b3029a265404e875f1336423c3b083df130e125c4c98187057245d437c898b1ece19cc9a0842926ce22ba15cc761092e264c0c3814d132a406c04e83df130e0c3c4c6908f0ebe266c2b485570aa20ae22b4c98b117a4d043678b228aaf02740a68995092e264c80d83bf0ec2061c45686350ebe0c3c3ac8587294a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c84457898b0f3638ec06f42b18c5e17e414583f7131a266c3c384eb0b66148c19f8039085a263c20b898b072a44bc34889331256259c158933c8a4717e44cd84eb00da14cc4c7819509a610b44c587bf01be0f4c7df8ee5054e24ac4b389330563447c78f428b85620a2c323806d16f912b649f8b75094f13044ca42b180da191c158435f92ce0a2e90989848487243c5aa83c3160d077e25684c908c6128a095d2c1003a3c0a05dc999048602ec1af85230aba15644c3896700b23a1401b898b00221eb44cd834902560e544fa894111b222c44c48cd70b022194bd3412b80b23a1401b898b00221eb44cd8983064a0d24138828b132626244a584d504163a5400787751aa6182c4a186850d0635a43f18a8b0e5a20440ef8b87094e04240958a568abb20ec4cc452386be02ec4cc82430aba01644cd8983059e08c4008863b0cb657ec3d68d531282211429189888cb732644cd463b80b2266c008806d19321b2a2aec0bb06be26642ac898f1306157402c80371316266c118832511b64b822aec849131110c6602898a86bf2664121835e8177266412180bb06bf34e44c5865b0cfa1cac6cd85591a52264c4b3898f130e26242e3855c817726641218985017643fc4c741fb9326261c6c98990830301b475286230d960a4a05dc07113163eb4008806d0bb202ec2ba8289072a0604117887b187e26244c38f4501e600f437d418180221eb44c18993132a171c33f8180817715640388983017625bc11883951f5a279c2e3801113d2402445a895311c62dfc0fd40bb80e2262c2ec80111f5a1eb405d89d712da275465082310b8e13540c0c7ef11e6060205dc071131613542ec80111f5a1eb41d5835f16fe374455480ba86bf01c44c580111f5a1eb42ec84d506be02ec118908512ba19fc58240bb89aa17644bc80bb1fd61aec43588d5008205fa0c0c65f0cc210c4219818082ff2b9c404865f0cc208d4219842f02fe29ea2aec4d515b9090e4cc806d0a2e1e04138877d0c8e18ec91d80110aba2edc7d687ad1322090c190879313065d1c4ca89931e8a259c4c7894b1a0a40346e74243802226542ae8fad1326145c036877d0c8e15744a5851700da1df431d898f002248ec28b824300b201b45db8fad0f5a262c4cd89671a9e1d8446a455d80b201b428b87810efa191c31d899b00220a3c6948e8513061eb44ca8993131e19fc2ae47bf915e22c45a8894119be2aac278407780ee0b123dec3ad19bd1e466e98a568f0b2ee45364569931649942b489448ef301b428a91728ec32d0c43b475f919223144588b431cbe3e54932418780da2ebc3fb81868e7b000c38386190c2e0fac1f4846701a307bc068438f871e17ba11dc23b264919960368ea500b90aa615486648e5301b4a194701a5a2260a37dc3ab16ba3fe21b1d50306c62d8cbea83728df3285c5034423878a145421146dd8d02305a36dc769124a23344918acf17de3d8cc3446c983c2301a363c6db12351b063a882331e86178a042c5611bf6153c54f8085057d1ade13d810116bd130e32284c3084d19c619292e0884b0fac25e84248b07160c761464985ce06c473946438c561bf40f595168c832e5c6df453f82a63c5a24bc059162e125c29f40af84723ae427582cd05ce0ba43ef88751c1e03cc136804f2ce60fd40578e2e8c131b7c52b453f80220a241858a6b014214fa301c06d1a11108e81685ef084e108c62e86c8884717bc21384230d5a42022f3c73d002a179a2abc63b0a2a155a2ffc8c12415179e08d863d05163ec444645bf8c92049c91743f38cfe30ca1e7c06d0f2a029c6f883151ee206fc1f983ce8b0f08e48d842cb805a00a42bc418f800606a429782c3031e0b2a22bcfdf078e04ea21cc86f115d06b61bf8457087206b22b4c8cd19b915764a5860b1309155e1e2915528c90cf6987833c8a0719fc4de450180da01643de801107be4f1424d44e58c7e158c35f8a34899312b464444978f7e071c6fd447f8962241c6604291805a1d749c1829088ef26344c78985132a252c2d99353130d10eeaf990e487bf01b42bc802f2d222a4a1e0c5051bf63eec20543b3a6ba30d43fe84c887331d5c18c840a819f0f1c067438380da144c69140f7838e03da18cc1391d9d067600e819d03862bf2187c11b12320a2c5aa850104d50ae6a8985f484b718dc82341d3a89626020c1cbc119f906060c0818314b106b622b83b2829f053c2e686d92d4e1e6c4a0893f11ca23bc2ff847f1d85053e61581ad0fd6206436c8b2b0f1224cc49a88e5175635a465e876b0e4e03640a78132835b173436c81ad1286440c5c081dd03a660520d6c6d91ad22b2439381d51979052e36c8923123635a45a18b810e4d032e3d680ca819f1adc2fb40a3821a1fc200bc4df00f6005c18780a3047252942a782fd1d361d740de806d06de09c44cc8aa3132d028e2a7830f0296002400b80290572033c2b880a3262a24fa051c003133601b44c997f51d8a1e6c051813f0c522daa067c07b061e0ae4001899b00da02b42a2801709be096c2a889991dca0a9c49680cf016a0c84a028b910d9e06b4314861685730ae4187c14b2a02112ca5281932c9a07348c942b98006151400b80ad0b6626647728997148a2cd415c89811c2e272215cca450f36264c4b3876f123a2dd43ee40b78eb20fa476840ad8296) (ReplayFast.packedGroup 6 0x23402c899b00da015403f898b09aa042c9c98635264227d436789fd0b025fd2085c4eb0286023402a807f131613540368de5007201644cd810b05122edc150867d06be22ec49989410f1a0b341fc8eb304aa048471589830b02214a1fcc0210446388420283211ae61d2212ac0a51681042e08584a10286023402a805909d601fc4c5806d1bca00e44cd82a106be0fe44a08dd313ea1bbc2dd410b821611140a1808d00aa01b4275807f131613546f2803904aa0a8433e816c888b050c046805500b213ac03f899b0d9e27d41af89408217050c046805509d601fc4c58059133600a408586cf29620a9c207c4451259042e2758143011a015403f898b00da379401c810b05122edc10e84050e9219f415044058b821314699410b821600e4036808d028613ac02a807f00b2167c0e880291316379415083f9080a128457443f9811a01640a18055007213ac03f898b13360d7c49989410f1a27d40db898f0d360fe41d58cdf114e22244c283fb2672121c5464405811a01640a18055007213ac03f898b13361dec1af893312821e34166898f09aa0fe45f085c513210fe626a89d3081e26d21afc98b09aa00e46d0891709dd042e2758143011a015403f898b09aa01b46f2803904aa0a8433e810b0e890a8626a8789185e24cc46c8da109de263c1d283ad075601044a8924113a509567728987131e31ac75d8a1a82db19d4a0e8748828702341af814300b21e1c0b6825516fe3ffa12ac16d011a0d7c1a4814309d601644cd82551d7e260c21683f884ab134c01c896d12f6369c4ba416d82860d7c01c808d1e5605b44c584d504a905b601c814309d602341af8f2b00da01fc21686290542260c13884051d5a3b940b644058dea44347df81971f8a4fdc57743ed80da1cfa0c3c4d5011a01644cd88bb126625041f641438286262c26a803909d6023402c899b0906061c2c097a7115e22c45ba886f128210121f6c3ed0f11120e0368ea506bd0a4e2c08b4310da2e543c885291002019a0efc0df1141050e01c84eb00fe050c0c3c62300da0a4a0a1c08d00da3a94275842d130601fc01c80591336061c15081df0d9e050a0efc62300da54f47ba815b13e1061e275842d011a01b47529841130600e40ef805913361eb40c3893f3061061e3c38b75206e3a720a1c9f5127e40dc4b340398f0e023428b80590286061c0368d2309d600e41af4143811a01b4914878709d6023402c85170072259c3c384eb011a016428b80390286120cc208983094608c40218dad137a1a4413a8bd6894736b44e144838f0e13ac04680590a2e00e40a18ab309060ac66b18982828702342758299085a050c158834907f1120e02c923b28410fe604680591316266c4ca898f0b021a443c4892d09aa037a158c08d00b2266c3c384eb0286145c01c842d13160ac44bd921313850ac64c781e98b0212ea01cc06d174e00e20a1c06d245105060a081430cce07dc776408d811a000c27582b0832b0f4ca4640df968621b43cf879b1ba6149c2418c06811b13ac046898b085a260c03f899b00da037c299805d286616cc0ca40df8b6613ac06f81e9011a262c0ef807f0c460fe44cd41df80fe10b40ef43f9a76a3b12046c1e909aa128c0468623264102364c6899b094624fc5ba87890aee1354437852708b21e340db8529011a2514466894111ca07a42ec84a70aba0dfc00d8879076233f41fc8a1d198e27e22aec4a31282368485344a78946250449f81e9131a1c844cd8b750f1215dc26a886f0a4e11643c681b70a5202342ec87db13f21ffc6f388310546019a251c98d133615dc26a81e9094e128c277839b2f92406cbfa44a3931a07a4253899b0aee13543cd86cf1eea0f4c2ae867d09460e6c277455da67a266a291c08b00cd129e4cd857709aa22846d0886d126610163c4878d07db06dc294808d0a4e11643cd8dd309062a320f4c0df131a266c202898b0aee07a44c3898f132212b42e292e71142368470283db0d361a745a18a8b0f2107a64c6840513160fb406f84a703d224cc6d084ad930e2af44c741e98c5201b43c482a70cfa1ca437a910d0e8607a4a15813f01d619da253c4a7133615dc49989371b42233473e841799fa261a202c4eb00fe1014299898f01be105a202c3ed09d6263c06f8405082f261ca138994880b10b4ba387290b310fb606f898d133613ac1f68405131610b4bfc8bca880b0fb44cd8577131e261c55e8b511b42231c49987890f1a06dc70a43ed927e2dd420283ed13151016275878d00fe10b4c20853331650fb64cd893f16ea0a9c32a878d0f1206dc4a288cd10de13542bb85270a52116404683ed13a233f434f43ed933615dc4a288cd1282368455e8ce713690cfe3c285a881bf037c275807f05631e1c2b2428bab36259a06fc2b101be18bc145899b0f0e13ac03685b3067e0fb401c8701085a10141f583e9082e1e6c97e86cf0c32119c0cc813e882f0ac419f84ac880b520430b861d047e03ac3678709150e257c10f433f856218bc145898d133613ac036853300ba260c2168395067e3efc3d082a6867f0f4c1f583e9267a19f47729231221a1bd409f80eb08cd0ac606f862f0516266c275806d01de061c29985b30cca260c216839526421e6c36786170c3210147cb40df8c5e0a2c4cd84eb00da0ac407785330b66065426988bf085a)) (q (ReplayFast.packedGroup 6 0x28fc071813512821b84410834c84ff016405d80391312144c4cd8069129626140368783051e0a344c58a3f127e250c5ba827f09810a3605d80390a8a262212fc0bb0072262402c899b132a01a40368909051e35dc4c79117147e07fe2a2898a81c3038409581a1133226140348477025601b431781ff15861c2c1f8948b0cf619d400e88ed0c2107fe4ca8069129626343d68f4519c6242c46685b319cd0386095898d130a2654034894b00da188c0d28d4b130e03840fdc7370e220f7a0d2c069132a004c68f8623130a263405f8069129601b44c384b104fe232c2d985aa834326340348985132a004c4a5806d0f0e00e44c481a10c46108c6a58986834300e44c4898d132a263c67484a6825701a400886ff133200e44c4812b02b7023c0368629221a03447df8bfb00aa2bba095c011133200e44c4862900d201b412f8bbf19d23dd4a278f9709ee0a44b3740ad81be24b2034c06d00d204ac4c685b3015a26540088bb5286607ec4cc40ad80da02b44c38c3100d201b40ad850d12cd056e4c4806916fe261409585b323062632056c12b131a01a45bf8985017e16cc1fb84b10b5623246d080ad2bf2146448c98ee815b01a4056899916fe0684187827512ce18c41fb8399025616cc4c684b1130a02fc2d588d10fa6231c477886f0e4201b43bf854f1a62262c7b389930f5a1d74416898311860b3c7af832320d63ddc1ae815b041217c41b2867d055214b20d0c06900da02b44cc8b7f025614342a781a111523ea41e741a1825616cc4c684b100d22dfc4c280bf0b56232c6b487210f5a3d1466040ad8256263403480ad131e06845bf84a6834300e44c4806d186102b601c898900d218c405681a5130d02b601c898900d20c3c4b38721025626342d9863107ee12c400a81a1133607ec14684ab19fa1d7c4c588c7118a40dc5a18983192602b43d6802f03fe3a220fdc9671c3e26120d0c12b131a01a44dc8b7f2a4245ec4c2412b80d218c403680bb00721b2c4c4406980da10b4034898d0176016428982a10f0e3ffc3fb87cd0256259a034c2e5130a02fc03481fb13321684216806d0b66169c46488c711622dd4bd381a105150b9603485a1085a01b414694330ef226542d989871efe5e9a034c5a1085a264403682e5051a50cc3bc8995130e16cc7b38bc700d10b962d085b3130a02fc0fd8999085a3d9c688826305ca13744b341fb8b4200442d981fb1ece000c038899b130a3554bf341fb8b4216cc25d842d002226541468f330ef207ea25dc42d0b4216cc0368985017e169c46488b118625e9a256c54f131510b64c4807f0072262c05d84d5131a10b44c284ad12ce16cc45144ad931201fc4c5842d130a12b40368cd2895b00e44cc8011132a02ec4c6863d0c8e261c2ca84ac885b262401c80bb00da0a343c0924b0efd00de4c48039133200444ca80bb131a12c47b9898b006e10b4a358966895f266c4c48039133200444ca80bb131a264403f8ef7178d10b6001842d133633bc4c144a7930e34744c244a38bfa160a057c00300b2263401c898929e2265489789390fa624d46b4893311b21a441fb898500da1e1c1398ce3119e36c44b386cf0f5a098c25780ae8907232449989411c0a16943c4878d12761174a56444597561dbc525813b1dcd10d63a78b7510de2f243c4435b8dfa126c1ad8d8a884f1e243c69339036e49e2207c8bb12663112202c4bf098a4ec45838b6d015603245e184f487f30a147f043ed823644eca4b85f308e2540cb8583b925850e9e2588a5a872b1d6441241ed803207b47e78693095e16bc2d681d9017e38421c0c4c70a2259b4774947d0b86088c063957a86c718dc1e28511098e51f4213811900250bc65a78a2085d7321413e891d1ce65d645ba930305d61bac37482f115190d7e5f1990e856f10bc293426596a21d3cafa84ef09e20e041d38a7d0baa174450d41f59ba6301a095c98503ea04ac289824507d907d602c81f504c90a86036923284df2d0c12ac70f24c907d6095854500b2266c095838305ca262c2c08bac83d341443dd4187a43631ea0a1d341139504ae01c8988811b16042e28b1110da4ab4ba996b90a4e0f847824055856e10d201cc1430072023402c899b09d607d4144805510ca01fc4c58395025624cc45885812f4d04ae3c684eb028602340fa828900aa219403f83951316016401c899b0b0235240c34055931e02340a181f500720a2402a84eb00b2266c095898b072a09543d6865504de24cc6d08cdf075607a44eb426f8f1a1e24166869113ae0eac5f0858109de17149fd88a084ab13ac1ca840f0f121a444eb83ab19f24992095c1f500aa050c04684eb04aa01fc5bf842d00da2edc14498d5025617a406485b706c658c45a086c284ab015401c910904a904ae13782670256540a12ac4eb028600e414480551266594c1668993130e57e42e38be083eb00e412a81f5131e509c4c3425580aa26520fac055132a023402c803902860a8431184eb00aa179c7d78b5313e203cc4cd81f5131610b412a898283eb134c046805902860a84311899b03ea160499082391d950a86275807f131600e402a808d00b2266c26a8581120109564c3894b0f9e26120fac08d00b213ac0a180391f5e01542f3899b00da135499089f50d9e1eb46b8813f03ea07bc5f2810baff2483202ac14309d6) (q (ReplayFast.packedGroup 6 0x1a44a58017132200dc028898f0b8a01c44cd800300b2262c4c68011133201b428a85b31ece261c91288f7001e00e445788b3025a023c5d9886f1112195465c8527196e415478e406d8022266402880711336016400180171322263c2e2803700d2252c036807f20de259c0808663132a53c4047898726e216cc7b39747297101fe038899b0006262c02c898d002226640288017132201a44a5898f130a02bc05f8d1b130d0046038899b00da00dc03f85150f0200444ca800300a2263c00b806912963d9c0568f33176e1f640888992815b01b41478d291a161334280407f80222654038899b00b22634001898b002e2644034894b0e3a261a038c051006e01c44cc80bb0022265403f8515026901fe00b899100d2252c028898f00e226640088995017626343cb807f1316221c4a088e52ea6251c3e98945119a3bdc01b8dfb034e02b44c2815b119e3b346948eeb05c6259a056c01700e226640088995017626343cb807f1316221c4a088d900a2263c01b8069129601b47998bb71326353c4b3407f80e226642a7803680e301fc0368071002e264402887872ede48a44c380370b42263c6cb80690aea259c2a283fc80ff01c400b8aa113161604034894b002e2644028898f130a0e4c03887872ede01b491489870b42365c2e283db07ba4ab44418c8080e3014401b801713221e1cbb7806d00e22fec4c34071931a014400b8991131e01a44a5800f0b8a0f745348a4d255a0f6c37788d5110635fc65b8ccd2709014601b8017132201a44a5805113360aec4c383dd00e226342d98a53132a4ab444190690736406c9cc899280e301a400b803700a20aec4c3899b13220e0c2a284311329014601b801700d2004c0288557130d014602c898d0006262c2ec803709d6005c4c880691296003c7b385b307ba489445788b310de2224293905520d206b400783dd244a22cc44490551592173402881e3025a10cc52c403980d2252c00b899100b22634001898b0e3a265201bc01700d2262401c8999002200dc03880ef095e261a038c017132200dc034898900722664038898510e2264c2e6801100fe262c26a8ccb0fb2259cba38f2280e3262401c80bb133200444ca801700fe262c26a85b300e100de4c48039017626640088995002e01fc4c584d50b6600dc0388984806f005c4c8898f131200e44cc8011132a02ec4c6807f131632344cd80370b8a135420a87d901d900de4c78989007226640088995002e01fc05d898d131613544c88069129601b44c3864d072208f45908984802f02b40158069129601b400b80bb00b200e44c48d5d0a26265407180c7176e48ec265896711be060405880b30562263c348810114860b347f28881058d005e03485b301c21c8400b80031ece00dc4c281a1133201c44c48ce9034a11da038c98b131a01a44a588a319ce259c46388d11a5221bc3e989830a5242fc14f88ce806f005c0018f67131603844c685b3015a01a44a58337245e264c0388989007226643ec8983006e3e0c4b388df31de5d1c4508b5910da03f407a8c66806f26342d980e1002e01c40348987063e00dc4c740718e4202b419b8603245e33a44c380711332548423f407199d2000c0348787092e09ca00bc0e10e4201b400b899900e204ac31181a5164233a413940718e4216cc034806d2bf206541a480711316077c5db816b0a31077e4cd806900ba077cc774195931226344c2815b1a5239fa0adc985133601a40ad894a8257005c4cc899b01c216cc4c68069129604ac69481351f0626140add7f91f0a3b2a09ac721131a01a44c384771e66264c7a2959082570384390806919d209cc23b4017933603842d9898d015a00e44c4812b131e1a4400b8ce9130d005e01c89891ca21c6436f86e113161c4c3dd801721be260a095c0391312038439081a113362634056802900d201b43118d77130e5c5c4c9812b0512268c95c840716a604fc11c80551ae213243678568825701a4070898d13361c8401c89891aee261cb8b89930c460684056802900da017449e89831f2e04fc19883c7298a38ba070c06900da265400886291332123c01c898901c22efc674825e81c32654008899900d200e40ad8988815b02b44c4803901760384036812b12ce3e0c28c8bb6825702b44c48039017616cc4c680e1133201c44c5812b132a01a44a582791916229c4558b51157e212c4638cfd19b6261c250862f026a263c0fd8312826b010c08092d9181e0e6c0ca40ad99d203841a4812b132a01a44a58987026a259c46f827304fe263c3488921051a263402c899b0a8a262c7b38581015a1e22146c12b01c2261c09a827300d2252c4b3899504fe263c2d0853d119a16cc67e427f825626544c3813501c206044c684b10c4601a44a5800f00da16cc49e8f9707361cc4200427392ce2654034894b130e01b44cc80bb1e6626344c987ad07e6263c3118b3104bf24f427e8f96826b0384095899500d201b42ba898d026a26645908f3300e2188c4c98f45092e56444cd413582562654070806d0aea16cc4c684b1051201a44a5800f026a188c95c948107a61cc41ff413582562654070806d0aea16cc4c68411131d038609580e101c7097c4c380bb0072262402c899b130a2654034894b04fe188c4c7869104e6259c2a280691296003c4c2820b2d8a17e4036898b1ece) (ReplayFast.packedGroup 6 0x15c42da818d03e20b9431c89970f2e0964001898b14821dbc9b3891c80ab0d3402a80ed863e1bdc35193770ce603b40018333103e2dc4ba7837b100501561a6824100aa1bdc351867308521764001898b0f2e1954390836504b2292c48e8b5116ea21bc2938a8f1e26027421384ee86cb1bdc099434d8dee1a8c3398003063e07c431b862100aa262c3b4891b181a261c4c69225132107c635185f10a9241f202ac6f70d4619cc001805508c2122ca15844d0c6e0e3a02ac6f70d4619cc02a863703e1015600889d90852000c4c5820d09b2015450f8c7d08720044001898b09b2083429340558ec601e43108054863f1a8cb95431b9ba21dc448e88ef0cc22574508919512f10c5e3f4909d0e8d01de54d8076862719d40768672861f19040eb430d89de13c40209032860b15f486e42fb9942275a12ec25d0d990bae2ad89a281cf039c18642e58ce6293c2208eab00450b466eb920c857739ac01142b5a0a21e42158cbef11de128a154d2b106890a8613b919e853f1b5c82642918202465435b824f01261cea147c20b31fa0d7405e8eeb0a7d0a3605f8ca882671a8c33a8d5b0ce650acaa540d9826603640008ca4851312d42d2427f87aa326c38a80fb214a3d6a13ad34f0f1109ce3c78a5684bf02fc43e88cf05a216b2121c675032637ea120c6f70d4a1e5454f8305047b119476b4215923a246c5ba8b4324dd07ee112862d1d1d077e9428763056906a617d833303521ecc3d8849d1fca1cd472041ad85f60ccc0d491790f622adc24e418f98ca0bec79983330f2a37ec2b085630382063a0d2c67328561d1a059cdd30165068617a823904da09a41438120832b1a3491a41818d1e0b74739416b86163a4a042c563010905969bd8b5682bf064c6fc415992362d0c4918ac902b105766b080450bba3a820add1d709e5056636c8b9307ba4b4a09ac26d04d2046c14b412b84664b52093c4c70c85044611288a481fb131c31b874281df55642e686ed180e4872076c19903261d54017843d28b62372074c4bf098a00bc58387f3066a0874bf240e5844a0a1c1b840e38d362a2a070c287048501fe2e286ed16ad016613b8b34807f246c60689231ad2408498b8df3227d00d63b7891b172a1fb4546401780d61894001876300fe038437e93bd066e0cec00b8a47023644ec7c883c30772540c3ae803504da45440e693d90635005e035862501c24ef419d83370e221bf400b80592e8e265c4c48967130a5a344c14017802e01ac001827501c60f4c01f40e380d6146c312846918b205742f9839b132e1dbc48e8b51320e2622070c6250ec6049c3d7403f81c2259c4c282cf007d038678a8a98807f5d1cb11803f132d02d663a896680ff1d8c3128707152e54f430b833b02723772035c62517be0f1433e85f300fe54d4070831700d61aac8ad80e501c60c8405a87630e0e0d9c6ee815e81c703943128bdf01c201ac8ad929b0d5a1aac1e2807f2a6a17cc33e80e901c503963128bdf00d61a8c03f83c5150219ac07240e38136028405a80e32ff24abcaea40e98c4a2f7c03586a300fe519428a859d01c20c5c3b187070c22090407295d51da501ae1e286251d7a2f7c035949881cb038431283c50be60fa4076815d0c35038e1b9816506e901ae07083c516aa189403f94650a2a17cc0798bdf0cfa1ad4362929b00d61d64072809b058a26644cb811301c503963128bdf0d6a01ac3b186c500fe54d433e8321016b154477a8b0f133101ae3128bdf01c21b1403f94650a2a0f145aa86b5062e54d475e85f30cfa4a4407480e507d2102403594a5014203bc37e8597132e02d4089876f064239e2077d44f02b21d2a074c0e10c4a0f142f98bdf00f231543998e8281cb1bfca6140e18c4a01fca3285152a6a0f142f98bdf0cfa038435a86c50d4603f408a80e701ca03a461d80ef25364512077c05d01dd03f63128bdf01c2419c35a807f28ca145433e83c51f3219b44cb844517d90386312807f002603b41e285f301c219b408a8b27134603d6027888481db01fca9a83c50c4a2f7c2d18a81091611b2070c62500260f1475e85f317be30f47cc88c1001203a4a4c862500fe519428a9535078a2f7c2ce80e10c360fac23340e18e121d742368613084101fe1e28ebd0c4a17cc5ef875709c2038426f8c3d1182512427c80f500fe0f04a3e949908e615ac38380ec80ff144431283c50be6138407087571d7a30f430e83d309be13444c6807f181a31a207ac4e1078a3af431285f301c230f44608bdf0d8a30ec07640ef935e26cc4b489b113560bac4d240ed8eb651f494d809b00ba0b244c140e3a46a25f422a89ae81c30f1420581150be502ee14383ec816f1bd43a340b3924a23347f88c068163089437a8e4d027602dc42b407f923601fa056c5b3131a264c05680af932a000c7b389930022265c10a89950022265c001898b181a399c1fb899309d602bc40480b1131e3d1429a8769123a24945d988cd195a0df47b186db0a8102c641682612e8d02be4c985c70b9a263c5938990815b000c7b380af133202b440485c728ce263a057c98d0022265c001898b10da16cc7b38527085e023c3b440ada9ba0dacba3408f923a21bc5ba87890cba380a03fc011290901c6008851e80db17145e781e325a901a63b1944e80a3263401cc5b319e100de3b185be8023)))) (q (q (ReplayFast.packedGroup 6 0x266427ed521246913e64b3827d01d913de26c94cc89eb4d0418442c989aa21bc25182d71306018c16444e38a6e2a0a270cdd30621137e2128427004507ce10e81f30e9113760038030893b10942138de91d1a1d34ab88e76842f174c24e41bb8376085c1a244cd898e351223cc639044a031c5ed8478893b175453e44038736350a0fbc639044a207c00a871f03ee05d203cc0f10ec618847e880690dfa17bc08a9537027e01e424e85bd0e8e100c7c944cb9686202432b879a82631e542188a9e801701ac8338621098653147e8800b06620cbc37f8e010f6e54243a1400b8c42130c54d8fd11cc2130c54d85ff058a002c45b40d98b9a32f4b5c813101b113260be8586898b07747e144c3877e17ba25dc6271b8912c621c84b080ab2d0c5ca8054896b0c0cb3944838aee120a258c4310045099e1338269012e12be74d93b701cd12ae3ca843116c10196437884f20d6019476e44a7846219c2251c86f094610ce2198526894721bc45a82d7046a54ea24fc9c30a06270224ec71100f21264a8a4497993e27a2248c317024627b2247c0d1027e19d433d80090d621254224448d8b9a47dcaab447f8b9a1b9459c436386c651f435c825a82ff05fc48d44778bde17d431f88c088db1b1c3b9408f89b22474047868d1add11a6393845d0e59119e4db84d31ed511963a99440843715ec10d44618ab21c121ffc01d07fd0c4e9bb8312829f1a040a74455803a4efa228c5210acd00162908004800f1484003444d8a42351a225c52108a11126290844c888b59844c54443af3a262a220c54d131510f62a8898a887315544c544358a72262a03ac075131501ee03d898a8863154c4c5442f8b1a262a216c5891315109e2a5898a884b151c4c544238892262a210c44b13151056221898a88232a9c4c5440989be262a203c02d1751100611e8e228243540c09040b18c8a02c2170c2dd2e1909de13b82e087ff07348b343fd96260c5a1f9d53901d90abe31c82ae856f135415b43f18ec61cf210fc21f0c0106a694a81a887db18ac21243e784722a921efc30b13e50f6e94d8a38879f0a1c248423f8c4a168a034c6fd00d1021611f8084879b1abc6f743c18006266a1cbd4ef06a50e361c68f3085a70b4c1bd41358a86262a090c02300922c24b7881208023004409a420d802208321cac0112d650e4e008907087230044aca438f80225b021c1c01129790e060088c5e852f004414b437b802225821b3c01114110d9600889c486c3004428d43538022289a14ac01105290c7e0088a2c862f0044519430980222762120c01113d508ae008897c83e300443b241ef802219420c4c011143d05860088a1481d7004432940678022192a02acdd30f75000e001898b0312090402a830901d6058439080ed0f2e019c5058a8f19e1019e32a9477140217143b484d905065bd448e892312361acc91a82e905ce21bc5648c0d0d361f6c59287ff111e23ec03381ef086e14aa0f7c3e103e24ee20b0c011140651dc50f40eb863e1bdc0759377246202043b18161126243bc316813f249d0586008831f01d648c437b937701021d8c1848349048206240018e33187618ac768822b07d22b4c931945d153601dc726848d08c20c5c0b08a3d0a36130a075c31f01021bdc33a876300060d4c7e281ef01d60084a2e8fbf0c5a04fa1a9c31f010230ec1a6d0ef249d0c7e076867d0482577a187d80b0f110c2600882410612265a120c6f70d4a1e5412089ff16c1090618782410dee029c18a81bf29150c3e35286f70f2a27fc8a8430980aa000c4c5831f06a626f44e38309061e26fc2e28f6d0ed25bd4124834d0b150c3e0c48353013a000c4c584d900060d4c4e3898b0ed21ce448e4309863e0d4c0c48055137a0c244e38299013a5bd43b4891d175635bc702830e86a70c7c02a82e50006262c4c8898f0b8a1da448e8b7513321e241a6c69b1c050c7e0c4898c86130c244c1430f8d3652b2184c003131613640c485b30dee000c4c58769123a2664437852916ea10d43c682a311690b960c486f70ec6362c71e83530af107c60f186f2831306344c28c4b133203b40c683cd0dee06241879017130506260088997031a07c45698c4b031108f600894f3132d07c637b818d0b1e4ea43d780990eb24a5425f84e328fa07c405280a10136029c2e18ad7047a127c17283e72ded0b96008851c847b163c0c693a9252a1bdc3d7809928fa07c404d8759014e2b5c05284e3088e5bda0f8c6f7000608f42b6418d83e20634a708380831b063437b83b5132250dc17284bf066601547d6839500061e5c12c80ed1dce1dbc18f83090daa0d32184c361061239ba1a6cee70ede24745d98b51131213c401e831f131e46dc75980f3192a576a18fc91d2e8e3c644c741f180220b940c683b5286e12fc37b88250f560154327874b032e0da40f842e580220634a1b84bf0dee20943d58703044a2e3c73786a9019207c62e1947d0a39063637b8dbf2e9e506c10e8375253616c4b3640ed8022265a02ac6f700061a8c18f867300aa063440f80ed2e9e36fc24a85912cda498c074891481db1bdc02a818d104a03b4351867301fa5b843d5882708c5063602a86f70d4619cc18f80032a9612fc931818d323a00bc19d96e0831b004402a86f70d460c7caa584bf0ce6000c2628397089a10a418787b51b7e) (ReplayFast.packedGroup 6 0x35c5008e670f72454c1918f7887a71364a51428f99362a0c14792a4870f00342ac8a3b03a601944b38a5d0bf20e6432a81ed137a28044d382310ede136448e891b108622d46068c9701ae399c1c385d683db019452e84d9073200340e980652e8e156451d8967131a261400181ed13290e9e249844883db1dbc48e88b50b92444c42182a1124a23344918d69109e195452e87c5105e260c1678fcd2f7207b4a9d4399801a01940e98a5d2e8e0e644c7435b8ec60d6a1ccc4d90713106c4c941d383a60214205436794ba15cc1b340eba49e1c1c09c80eb0c2d0e062b9818283a7074c076436b81f64c320e9c98f03a60e641c483f71152019452e836b09d6264c7a282b11321074e2ac800d14761dbc48d8c0d00ca297426c81d30a1e0f4c1c4898d06d60e043b780af12350e06307838087330dac4ca43818ec629741c08707249e323c2474381955e38d41c08a9a85c70b8c39d43818702111c569438981da074c0068559147626341b5899506cf060c4c34309817a309a0e9c5590b650196032899a82e760143b74065801a0194115836502e6260c16783250ab23d1c1b34065801a156451d817300ca0fdc3b7891d12362d0c60684ad03a64834932971d0a9607943cc886f1cce1364889820d22a60b4a168c421070105ce0b9899a84871e6c367824282e703b4256855902e62632156c1e50f3230345a1886f09b2397c5ca87eb10fe083495a85f92ba609fe8899152841b0e142934173801a28ec3b7891b168648349328799181a2474437806507ee22a4c4f899309b210cc169410b801a259a038c55913190196006855900e205cc4cd88e7081213440858365061208ac0b0898306ce0c9402e82cf195e0b44609893f128625141ec818900ca35a446683991f3a18b43eb831e8217042c2044173933603b403884090532156447384d1001a28ec3b7891b16862e549068dd30fc2216c195855900e2102c4738409001a28ec3b7891b16864bf44c684d114761dbc48d8b95168630346e98a5724ca2494466891d1766259c4c9898704fe263a085d807147615dcab389bb140226944b9854b059e1dc448e891b124e213c5a187d3055a5aac292928107123cba038c99b095a01c41d3800d0ab2129c352810b06ca08ac0b08983041a08c4167832521064b8449f8d4d02e5042e2568071001a28ec3b7891b1686042a253c4ad00e2156400684a7147615743b7891d12362d0c606858124ca4834ba286e9304a1414b8e454b8a9626ea282cdd3079713641ea855080e322a44cd80ed095a1564006854f14762cd490692650f3207943b7891b181a2474437829900e2141426c9021073614a452b88010a460f2a2a7c4ad001a28ec59a920d064215842b1906326b21e9a222c44500f652c21e5ca3b0ede249448d8b43241a49943cc81e5119a24744218967131e26144c68993244e1ba46d996e8874f15644cd800d00e212b42b0854f0aaa3eac1e5803d0aae0d94184831f13060d9c10683a68a9f12b42ac899b1152153c184831f02c20d4c1b3820d1ad515562aa84a68abb25ac4b485812b2d129e1b2899b0456260c1c984a683a716040e9455794761dbc48d8c0d1686247442184d9241a16045ca98252e3a0f546e981d3247a29620acc159087515563b4855392362d0c2a0899a8aa3444c52c454f8aa2292a262c4c515e5152e50683251349112ebe79816887728c419289ac88031dcc48d8c0d06da277412fc3d90afe397212ad20d146101460288984801b53b4685800c837726fc50e8a031352097c4ad4175889219ea08bcb3d0bc9003600685590a9e03b40569712801b003425680ed047a045c2a541458ee6247448d886f1686022626c920d0b020c84294806317410136c0b920d2fa20272006c0ed1496156448d892516862334256800d131a5fe42b9920d011100362ac891b168612b412a8c6109fe0d2c2b08dfb007a153c11c8085009a06ec21d967307061914225814502ea003420044bd9796266a200c9250ff61002225c41d070212f4225455192362d0c12ac2551335153e076823d29ba15643b98925119a12b44ca898d0ae61d021cac33b000d045e13085611bf6021411c8da9022e0e522a6c57309b25e9a2a5c76f12362d0cbfc920d133515264e89225141d151e3678d848a8b26947098d528a87420c7fe45418a82270491589c28a83160490690832d9648ac4d6453f8ee609be137891a8a7b3ae4bcb826c8a73270c9af89bc848f23645d58831048e17821dbc5771b0d0e061db8a8081ef013c078862716aa0f1c1df80232ce604e407b436981920da4a0c4379884a137c58382230d52611c1bc4173870219d20b8c17102e6191400a45378eb6537c2054457882a19e219cc11b0672115a29ac31314c914ce17a8513246255c4017807b1741111603a852f1db21112297c4210ce512e6b2783470972546a21ac1932c9a55c421a852e8a5b48c49bb86730846108420a9571005e531403b452b8dc21822289c7090a25148628e86728a3f19cc04c851d882a008a28dc79b19c216920d7c1af0f1514663b48b3b1981145e38684108a2b08949658e8d2f6d144e21186728a2340dc4c142b18ed22b3c48e82b112450b4e26c92651ba64ad48108b1e84f7091413d82d28a031394280450d8b022d22281c67d24691406280863f078a291a280c0ed09f2)) (q (ReplayFast.packedGroup 6 0x3d6452b8397101a469c1608019075a46a40f6811682fb05f4b8e8c2d220505f636983f70b8e0574141820f08ce26743b482a530f624720aec6d30ee2361c93b913f123a246c23d845b096623bc5a1889b07c6150444788f482a3041c00689c3144a27a450995f7135a10ec2e3876924be3dac48e891b0b0a08d45d98b430bbe354c041c3a50105041e08585a1001a05f401f8107145628c433f8a18820f05f400685a1021600fc0768feb1476125c24f83f702a20574076876f12362d0c4918d69123a210c5a88a11057a1a143418ae515962a3452b87bb234a3c1c022880d1136095c11984b31e2e041a0aec0ed0ede2474421891b09a61a54349815d16862b9457a415181da1dbc48e8b5109a62894509868b22263622038c58109c100fe14c80ed133602e401f89b7138226f44b584d3083614e42e382330206091c4788905128201c201fc0b907ee263c124815109a61da448e892316a235a43938725040646a451d803e82a305444f3424986b240ac51d815b8ed224745d9884304ee2d4426986e10dbe277c29587eb02b601141d140b9938628944f48a13072225ec2e3814714761dbca55891d124e2d4442187d31716010c1d28ea1244e087c1248a79106e02e2026c301009909be28689be807f00fc53a417d860208e40068fed1bf2069c137835313360c7c12080cb02c20e4c9158581127e21bc47782b715e605f4164426f801a09bc51589ef146228649af876901e624749c891f084df003412d83211046025c82e425b8b02497a026c04d23e1083e7fa825a83a7226c107415f84720c040af82a8821703b4085899a82b31354bcd410b821605644da81d304de5fe4085876912362d0c183426f8d5600343b4891b168609bc3ce4281981a134c1ea853b1935074e4de800d2ff626da0acc10b03a60a341938325132a00343b4892312362e1c5a183072bf6267c3e187eb10320a042fc8159028e07ba140c9a90c4e2534140820b30690c1e7f692650d9e2ef46fc42fb8f761cec18e42b3801a2622155c42f005d0a3e3de8c40851b042c00681d304b61aac137c6cf0cea19cc231905b037a37e212dcb470ed1090e87a872c841f1cec259926b0e5d074e00681d3131107b66d8810483a7263cbfd89868377299c2904183833601da0a8cc9f13c625bc2e38a3b0ee2235c48e89231236040c07d88ef1ad22d0c038406593d2289450985c700c9043e1378768821703b406bc99b0ed209bc7f64085873a2962032c76912362d0c4918d69123a23bc5d980651ed60bec988824d0b3501962f0810301f6019403889d5190e279a038ccd922061b4c98b84c480cb14c44f4404d9682025c89e400d81da2614006804d12ce1e5c2ac8a3b00ca021403883c500d6035c08586ab20b636dc23b80f30cea1dc4367891d1246249c4218d69170e1f4c64b89a9134a26b44a6820b19c63c5c0a884a9025e0cb419e410b80ca00342ac8a3b009a29744b3808500e2035c087810b0a0201ac2ec876f123a248c4928927108635a456488cd0fa6260c11882cf192e0acc7d181bb0da22a142e6830723f60a3a087c06b144a26b450e823109ed042e03581d281af2f6435a8dfb0392096a038c085001a01344b38a3b00e2042c0c18771123630340f68771123a249c3e9891b181a297412182cf01ae043c4e984d91cce5f1445a41ed92ce29741188242821701c403281ed0d5601340018085001a259c51d89ad04620b3c3b7891d1236210c4278c0d049e03cc82d8303078e042c52e8707010219d4224817d092a25c4155410b8216275a0f6c00d009a156451d80850ede246c606818303da153452e41ed94ba074e51d9567140613dc502418380e200340268a3b06ce0134042855906b62652087c38114b9042e52e8573244a060c50e40f98c4e0c62026c04d0ab200344e48085137628ec3b7891b168612b42bb8eca810b20b4032404d80ca156400681ed009a1394b47805d021e3c3a026c1ed021601940e98721010a00342ac8a3b095a013450689dd13665a3c3d28a23059e051c31c8769123a248c49388430b9e2b243e98c9701e6643c515848d08fe1fac01387c1107202fc07c820f06b901360068a3b166600342ac8065009a2d0c6068caf0487318c4d4404d9476559c4d282cf19de1dc431c891d1236210c5a1824f009a03ccc8741ed80ca074c35a8d5b095a074c042800d147601940f686b50ae61dbc48d8b43181a0a341c383230d6a090a1c3c28d0ede246c5a185730486288a146c76f123630345a18573051a0c241e88323a44a2772184cd6d13a90a363b78925119a246c5a185731446286c4e992650dd23e741848dd3151a069c6fd421f84661f020f6c4ad010a00342ac8a3b141a280c4e781738ee2246c60693408217156403281d3001a1ad44b98085147612b40858d5b12d9042e2368976810b00342ac8a3b00ca074c83980f30216021425681731632325a0b9ca3b136626942bb8172810b019431086b5098641cc833806b001a2a7c54d8dfb010a12ec0e181bd0bfe087c6ff95e91c4d074e0068559147601944cd8c57105a074c19281ed123e12f20f6cb350a89074e4d289ab135a1b4c1db84ac81af0c8c430406581da074c006806512ce29742ac8a3b070e07b44de8a01134e283c1cc800314261dc448e891b124e210c60687d3192e0f4c1468c9714ba) (q (ReplayFast.packedGroup 6 0x57a044c0ed1336015400c800d019602244db89bb133a1354525830104722474683891a8197015400c8e99028a497a044c03f008a02245fe96c500aa19543908019001a1dbc48d8b43131213544c6857702be4fea044c055007e01143528019001a022406580ed133626244c284d5131a263c94b8577195e264449f86f510de040a0a2c5771319022604480ec820741942934089933613e432a87210b021dbc48d8989131e02244c640cb81da260c4cd823d0602051402ac03f008a015406581490032260c02e8639321e0464258405580aa03b2065c431008a00fc3528445153e2b5c2088103019658845d240cb953e0b1c0c980ca82071a942228a9f096204d40c984211539032e21c802280ab266c02286550392032c02a97f9130a28ec3b7891b16862474427884330622e8c4c886ef14ae260c41481ab12cd01564c28045007e032c0068019039228ec3b7891b168624744218b51131a26240ed8991064e259c9c587eb14ae263c0ad85c513be406480288b50206015410f41db8d4a1e7436781da8197072451d876f007e011432a87210bf2080cbfc80ca8407011401f86a50dea076e21c851e839300fc02281c90ed2246c5a18ecb00325cea0e4c6a5088a0c0474d843908625cfa022c04501d9057e2bb8b6f056a200409888c7123a169c1a7876e826313545a8813080df26ecafe89be808b266c00c80450b6601ba022c2b3007e011435a8d430736057c51d876f123a2d44c83415f807e1ad46a1839b01e25b145b34045808a03b2053cbb3014e1c545a885c713be3edc45a903309e60934ac340ff8b8e1a2c07f4045808a266a098c86f09e2148c16b408989aa4a5c9fd4057924a233448e8b51157a0a2202ac3a5261901163b48045137a27042e38019137600344db8089007e1c8448e891b124a2d0c466879f0f361ba45a18dd3181a2d44269908b116a3bec52b8c07046a0a046f5878500ae16aa022c98f0112011402a82b281ff03fc2f04055807e1c840068a491326249446690a5123a2d4448d8b431766171c6e995f91df6015464380bf067d029e658815e811300642d9403f81da00fc00c899b001a02240a48b291476029c0ed86cf040626ec4b583b70262267418a991303921422101c019007e02240ed86cf029228ec3b8891b1686266c4c683b71aa604c44c141db8d562ca405386750ce606fc703415b9cb6645a05cc6ab0cea19cc460846320b502264c28c2d0112011415989950ed22474491892517562d446b488cd131e00644cd80b90afa12a40ed40b98b661e8c852832705f502263b489950566263c49288cd13361b8436f804501121a543498723195616b2044c91d10de266c022803f2172260c0448a3b02b6259a044d46d06020222026d0871581011600c898c807f03b401f8019008a30b405c4045923e266c2a2974519861be42a189ac807f0a6400c899b0406013426a803f1a06011201fc203009a135400c899b053200fc0e5804594761dbc0328c791236011414941cb86021e5201fce0908e600fa026c04d026304c421c86be809b10e42188a9f0f2a00fe1018019001a19f401f80230396003402640558af61a2c02a87da8173266c7fa975480cb40ac1a08d86807f266c14c896709f226143b7891d1246246c5d98b511ad222245a1898f00ca00fc05c820d9986264a032c4d300e6133c0328efb1fce13b46b242038032266c00689e713c2567c4f441ed83260aa20d5c231059e06ac64b41d9951648b20dac10109aa171c3b79439123a08cc5d98b510e2a178c085903282bf1c543ed410b89aa645a082c0412141006600c80ec818b1b3c07e80c48197246c4938b430fa660c45d1898509f223fc0ec835712ce0b3c4c140199336032c27c80191fda04143b7410793ce171c4f1410592362d0c2c08eca80334a5400c40cbaa9e006611e80ed13362cd400c97f9241a3fb200cc99b019600647f6810504de270a082cfed02160fdc0068989020a265200cc0190d56057c0858625087e643c1e183b9153e0d7c54d88c10551041626a876f0b022d2448e891b024621bc5a18ae51596041a065c99b0a7e3fb200cc99b01da032cc19898f130a032c48f80190caa00347f68581241a420c21d89a10dbe04120bec4690485032e06580ec82bb1b243ce40cb819630b46c28fec82a31dc448e884317661eec14892d526c60b8c8fd41178a0e09fa065c99502160fdc36c86df0dc2032c15984d314763fb43b78581123a048c43781078f9208341f241058a5622443b4891d12362d444378c0d051d032e00c8fed047237e4a7a832104b50066083810b0b42003400c899b020a0d9412080cb072608ac4c18d5309a65582082c105137a0af40da89a6820b0fdc08281171382127c51d815c822f045c4f3897913565b2c3b48a3b059e497c48e891b0b02210c4278b43109a354a08bc1050cfe05f2082ca252bee25ec4d685c704623daa00cc0191335020e2d78db10412041200cc0ed020e0064041800d092e127c3b4891d1236249c5a88b4315ca1f4c56587bb022e2844b8e9102822f19fc39d96cb072e469a041c019001a125c24f81070876289450985c7135a134c3b4925f1ed6246c2c282351686354c041838e8033041c08585a1001a0544122817d1382279c50889ab2d961da4269891d1246246c4938b511ad22d0c572853b0fa6) (ReplayFast.packedGroup 6 0x264ca668990806f00e401b800d029a13e44b38a5d009b1dbc3b3891c806f26540068039009a0ed4039800d007201341da80d71ba200dc4b3827b14ba063cba38e80809b2654045804d1ba200e40068a5d00ca063cba38f6c809b022c01c8967006e09ec0068f33035a0194ba38a13009a171450e408b8072259c01b8a5d00fa3d1426c808b0ea2058c4c7408b8712263a03ec763001a077c9428a5d0e0e126c247987f005d00de01b8994809b00e400687971e6609645284037809a00dc039c03900ca035c27c896701362972032c039131a13e43b8891d176601945a8896714ba022c4f2849702b61ddc28c4065801a259c3cb8259035a5d1c79080ca806f013427c803912ce297401b876f123a263c0328988806f1d8c00681df250a0ed43838037035a126c319802f093203ac76a404d80720034799804d031e5d1c6e884f91d022972026c4f9007200341da8f330ede246c05684f9007200341da898d0ede249446681df0ae2105a01cc99b132a00e40818ee70ede246c5a197ed001a02e4185803902063b9c3b7891b1686013435580730962047403e95030a5e1b3cbe54073809a003405c86ab02063b9c3b7891b168601cc2bb8b6f0f362d2468083210d9e14d443989910c4a261a05cc1031dce1dbc48d8b430172083403940b9820600e402e804d001a1aac05c84b10862260c066c4350846115205cc04d019a040c773876f12362d0c0bc85770f361b3c05c9075110d05e601c897302632784021c04309aa31e2066c04d04c2040c773876f168a05fc081804d00723bfc48d8b43131a2f2c19084ad0d560a5400692650d9e19d433988c120b60c0c1e38b61089237ec1b9802b0199040e026800d02060c2c0bc955d2a06098405292c08207040c27c876f12362d0c0bf4103807213e402680730ede247448d886f1686072435584bb09621aac2bb926509b2029e367810280e700e44c64065814e264a026c995131e00e403280731dce1dc448e891b124a2ecc5a18c0d119a260c4c68f59272a1eec3f58a5710fe04c44c485b3024657e41a88b4905024ad439d804c826300e44c680651dce1dc448d8b4300e6260c9ca8f5914ae1eec49288cd123a2ecc2d984ad181a0d4426c873b0a76296484b84d680e72654098807300ca3b9c006898f13261dc448e8c2d11de440c369832109922bca098c99500ca3bfc48e8bb300e6263c4c9987912cd01ce03981310b0251b2098c06502621da448e8b51131e26244b3894b00862ad435b413180e616042564073826251b44ca803900e601943b48925119a24744218bb3131a3b9c4c7898912ce252c021810106a21adc91e92d90ea2370c8194131807201cc3b4891b1686195414c92fd0f3e0c84098800d04722994a7a8097034104c6098898880e73ccc006406580ca00e42d940658072019403989890ed2247448d892516a22d0c60688cd131a5f9c1b086330fc9059e2108134826313e43b7891b168624744c68577003204c43cd88010a5501ce01c80650ed224745d9816700e6246c5a1857b1d89059e01c876912362d0c0e081d3132a5f2c36786d902ce56e4bf34167801a0a1c18581670a5e10e4a8197730375076e4d389a1190e267a0e9c655007201943b4891d16a2249446681d30aee26240e5801883a7278426a89108397105c4c641c9af965f9c3cc9626838301943b4891d16a2142a0bfc0392fd9019603284ac821f1024168406582fe01940878c2d001a00e4932920d0d9e1e64bf3863302ce19cc2b1856127a20f3c42b84ff08390196032817f07ee00e427c9747132a1dbc48d8c0d1686499490686d90f3226344c784d905a617247b54065801a019454a8dfa80cb05fc45484ad007213e43b7891b168624741fb9265241a01941568e1283571d6454d83e9191d05fe0bf84f90ede246c6068b43123a265425684f924ca483420081e50f32263c4b383cb130d05fe006803906160a1c2568dfb0ed2246c4928b43119a499490683210f325cf48b4898c82f30034185938682bf07841fc410b8b0227a471694930246079424388fe81af3eb40064039801a3eb406b400d81da00e4006896714761dbc48e8b5114ba480c15940a796a2042c053415b93d2278c4f38497056105261268c24828b173c90488b4819705e445a409b8ede24745d98b511312022e085898f1e8a5c044c8403faa9e255c01f408984720a5c1334039807203b2022c7630e0e0204078867501a2493ca2490ee807326140228377007201141bb898c808b011402840838b8e247448d8b5110de303429d87bd09de13c429485271cba128c1d5808b1e3e1a2c0bf86e722a50156180823903962ec420c809b095d0116742898f130a003452e82b32a9e255c01f8983071619f42d08045047a1354100876f18f22474491891b16a221bc4ca8d690a7613bc3de82d7074a022ca9d8a830412074c2d7847d0e4d01160068a5d0566553c4ab803f13060e2c33e85a1048a08f426a82010ede2474491891b16a235a427787bd074a265498b89930a76171c9af84e31016226c2598082807f0e2c52e8301047237e40e0842b25923a6c19d800509b900662bb84d5123a246c4928b5110de2d0c9fd88cd193a13bc2938dd320a20dfc782400d81da266c4c28089008a015401f86550e42006400684f90ede246c5a1898909aa26342bb93fb195e))))) (q (q (q (ReplayFast.packedGroup 6 0x12e4cd804b132901f62898ec68097040c03e80c912ce00fc31680190196012c55186f50a061d0ca15867280971dbc48e891b206e2d0c0828aa30dea06ac0258107887a39ba025c10f0dea102428f831326ee012a082d7cf1d95040e006807d12ce040c51794031385040e03e80c90196006491a80ff8cfa3b9437a86750ce603ac315942b2f1205b2075c675032e1d140f3822681af1bd4045407d8192259c00c89950ede247481b9235130619f403e8ee4819707fc01f40c9931e266c3b88019123a246c5ba87890d0e02ca061c0a1130d02e649288cd12362d0c48e8b750f1219f428d40b38bf202be5a184d90b024fe2056c91b09b2160432c93fa81570c448008ab8806703240194071968601c4050cc0d16861364906926523b2079447f408b898e18ac3a1403f807e03b2041c4d5028900fe01f8988804b00945c0817c807f259c13e898f12ce00fc00c407d8dea14b203accc7197a48740f0915280e71da44918ac912362d0c376891d16ea44645bb8b5680db454c036406796ea44647328b5680af136c02b406585da4eea02bc01b0fb621e454183af06d5015603a8e6f0889014e3b4891d16a2134c99b83dd12462b244218b7516ee09f4bcd839d150629643ed83bb03c500fe3b4891d13be00fc3a787510bb500fe3b4891d16ea44645d98b7726961f6c7db8f6b2066052498640399d62089461b867d1cde1b3ca5880c312a900ce17c803e80332664006c00d006643fc07680390066553c019855900e600340198fad003100dec2383748033006401b837b045609040b0839304f200cc94a898300320dec269810104625b94206403780ca00cc00c8efd006e25644ae89530b8e1354528929500a500de00c8efd00664a5401b8a1113ce25e44d581010462402a01bc033252a00dc4ba905f13c500de00c8efd0e4200cc2d0803707ee1dcc48e891b17662d4407f805512de25a426a853b061901563b9891d176603fc42185c7020206d42f185e113421a241188ca31f46390a01bc0191dfa1dcc48e892317662d4444480ff006e25bc4b684d519620eac00791f5020a13ca01bc773123a2ecc07f8923170e210c2e3800d069204040da80370bc6272c65183a900cd00de3b9891d176603fc4918b871086171c00683490f0e06d408085e3139617845978ee307520e7c0ea821104a6087c41b403381da00cc0068c65007100ce076800d00660c2c00c803900ca05ac02a80370f2e2f6412c8ee71326263c4c489830b66020c3b94037806e00cc0068b2d007100de0068033007205ac0328721006e266a02ac00d02d6015201bc98d1326263c4c4857709aa1da46ac822d0dd2400444d8056806703b401b800d18ca259c01b80330116003435a807d2e8e019427c801901422f646de84d9059a2d84229846f015617bc31b876f123a246c42188b5112e3ef412895f504ca085c4ea40ab935653344d440a193362634006803700ca13e400c834932260282019c00d006e319401b803300c9026e2be86e91b0d00ce01b84f9001a13644c680330352000cba3809b03be2dec19b857908ea1dbc48e80ab020e22d2055c91d12362d4445a8c0d1cce3c6c4c7403393362634019829909f200341a480a08117003400c8b2918e62d8203ece410019019e3f1800f107243ea019c019001a0d2402e896904f6028200cc00d003243fc006807300321ad431c9283044a019c5ee8dd8803301cc045954f00e60034045801909f201f426c8033133606a41da9747013603b2019c00d17ea0f5c632818d0065022e039808b11a60032045c073003201f41e084d9001a13e4076808b03525d1c04d81df16f607ec7c5409b9ba22942045c019133501f652f801980e601f494a807300fa553c00c407d81da1e5c039800d069201f427c808b01360a644c680a18b021dbca498b350165026e039879700fa006627c80ed0116263cba3801909b2236c528407d801a0894185828716da03940508e9701562ec403e84b88033035c006807318ca05ac32a80ed0e42022c00c898881170194039407d801a08943228bdd16c22732032c065001901ce01c80ec80cf1ad42358c34803313e43b78019131900ce4c089ef00660562032c4ab0d7a12c201fd57106e900e600680390f2e00dc0458065076a43fc742803f0ab237e46e88983034e0964773876f123a2d4445a8235131e0c344c440658116003401c803707be0c2c52e879700e6114400e80a11de609c412c806700fa019403e800d007201cc01b8067077a022c1ef8a5d08a202841b0879704b2004c185801d1de609c458b822f1ec210642f691850ede246c4c68c0d0ae65e9a03ec037007200341ef8a5d00e6114403383bd014a0c2c11d801d01164a140ef87630452026a033c0370116003401c83df14ba01cc22880a106c21e5c12c8013061600747798271162e19f4355807d0ede019c48e891b17663034056822f0ea210640798a77230a17842a48a00815b2d441b080cb09de0e6c8c297a70ae6164a039c08b001a00e401b8f3300e609c40568a5d0ede246c606898d09b215cc05797a6815b003458b8dfb038e0d2c185928503be1d8c75a809b9fca1bc2045c00d006e0f7c58b828700e6022c1ff80228117003401c8037162e0a1c1ed8335066e00bc199830b046e0294aae98891c123b5454887ae80e700342308b1680cb) (ReplayFast.packedGroup 6 0x1b3c3cd879d0ae215dc190844100aa4abc0b395d483cb00e44ce894d268e246c5a181e4834b06944cd4067923a2dd403341a58ede246c5a183490202017401c8203040a032c0d2816c840b040402e8205131a00e41a4876f0406246c5a181a5041a5114bac420d8ede246c4918ac9041a56e410a8a1a841b2d0c10680ef13aa0f742bd92ac841b57f44ae41a58d46069422080cd041310f4011420580720f1431b907d020201741a4876f12362d0c4918ac903f62642101c91b16865f3c4d4879f1ba62fa460342019246246c5648b4301dd07ee4c980ef129506962bb86a316de1e6c97e83210d9e0264189811f06063b7c54d82f90589040601c81a5020226044b997590d9e04cca2241018ede24745ba81a503f6040405c41fb80321dbc48d8b43123a069401c903703ca07c40f48c7500dd07a631c86a30406130c54d41e5a96e112c367813282db03640b68e31025501be03789c0834b00e431c822503ca26044b997590d9e51143518d5b0349079e0c081951515079611280390c72079405c80d902da1dbc491891b11122d0c718879b02561b3c351907d0e8e356c1cd84a1014207041fd41e5844a00e431c81e303ce07c40fd83c7077e2a6c101899b040207a40f242038c721a8c3ae8de3081507ee01c863903f508061128639186907ee3b7891d16ea391c01c41e7933600e431c83c520fa08940f381e98ede00fc3fc8e2c83cf18e45ef81e5887a1b120f1d0390edd077e90e86c91979075604c82ba83a74834808935b180d00dea3e822305ee00da01cc03901d90036006849083930034a5341c1801a535a0ddc00d0f5106d6006860c83630034b8841ad801a098a0d5c00d1ffd06a600693d8831f0034a48418d801a414a0c3c00d2a9105fe0068fd282fb0034c614179801a2fca0b6c00d2b79058e006978082a30034b77412b801a28a208bc00d062d040e00689c681f700344bf40e3801a27b206cc00d1441032e0068a0a8173003451b40a1801a276a03fc00d0add01b600689b080af1a7407140398072263a01fc577017100e6006804b007e259c01c8a211a4228740018ee505e100e600689990072015c01f806d1a42281a036ca5d0ee224745ba85c500da019e701878880af00fc00180ca807f006401f805700ce266a036c69b2469015e01c8981007e1dc448e891b1686248c5648bab003225cc2e28bb316ea02841a08e0500fd00fe00c8039009600fc27589771446280cadc876f123a246c5d58b75168638148dd91191ba633443a9876f123a210c5d58e0516ea44648dd87db196a03ec127874f12362d0c6e98925119a129402b403996ca006401c806d0096259c4c88a5d09b226543488d8e80db012c01c899100060064772896714ba2d942e28bb316ea2c2c6c6908c80730034025806d0072508469081791461019e0328771123a2dd488c891b1686248c564807e807301b401f803901b2266c03381fe81bb1dc448d8b4312462b2448e85c517662dd4050816100fd019e3b8891b1686248c56485c50dda4d6c48e972917662dd4050816300ce25aa06cc04b132101ce057891a8073266c01c806d00e6259a050c69d0f1606cc2f040938ed6246c5a189231592247402f82df2775017e5ba937b00fd00e601f81ff00da012c511809300be19543908771123600e405089d281272a8c036c00d009628842e28a3712fe017c0a3803f0ee2248c48d8ac916864d6c37680d901ba271c0368a2f179a04ac0a8406d801a271c32a8771123a210c5d9897f0e42024c2e2877112362d0c4918ac90dda4d6c03640938b8a08cc07d923d0542093c58585e301264302036c77112462b2403640dd801a28843b8891b168628dc4918ac926b6247406e8a2f0abe2f4c08b8d8681bb1dc448d8b43181a07fc006858124ca13643678c372e9103660068a21146e1dc448d8b4312462b2448e966b145221746c3910f11221bb43f5881911de499406c915280bf259c081805f009600fc0b680dc820331dc4e440dd8ee224745118965123630344918ac9170e195427581ff176604045ce85c5200e2dd48dd911909b2399445a87db01ba23ec58e86f282db017c0b6896682f301cc6908a1c82db012c3b8891d12362d0c4918ac913222dd488c930300fd05aea5887430e8a12fc7aa40738b8a01ca0b1c76b12362d0c0f487db02c30ba49dd41598426008a0abc3dd1901040e02f804b02063b946e88771232a2474b5f895c82073b94025898112ee25e44a494450ed62cfc6c3831b123a246c097812d17662dd44778b4311721e2c575879d053a120206ec5c517fe4ee4360405f801a012c51085c5146e5a1c4b1897f007e1dc41fe891d1246246c4938bb310862e1c5648b43181a1f4c59b935b0dda040c02f8a2f01ba157c5e88b4b179a0df463d8151180d017e00686551442258cb438b3708be1714376935b12fe1c840ac89c70f9223e435082050362489c02f815682b300344bf896314425a1c59b845f0caa1c840ac834904a6003451085c50dda258c59b8161030e276a0b0c4eb07ee1b041be8e5f03fd05660ac8fbd1f4d040e0068a21146e4d6cb3595e110b9012e4c781030032012c3b8891d16ea265400182a682b71bf46ce415985b23f320a6d6c92469012e025898e82935b243c4410f859a4eea025c04b0207348400c40cb95460062064c6972469)) (q (ReplayFast.packedGroup 6 0x156c1574037845602dc4c1400d81da00ac01b800d0142010c4c080d712ed010e0809403137e05cc4da400d806e00ac00580390bb20fdc1b184d9001a260407d897712d625bc2c087ed29262d9c091832700e900360068fa5017100361b184d90086036408180e30b02524c608800d1b0e0c9c1f085fb0fd6087ca55404386c6500c02189b6810b117c173869e809b253c65d892312362b245a18084806f0304015800b007200dc026898080ef2c74036404d944601343b7891d1246246c5a88b8711122b246068b1d02d2288c4ee83dd0b421c84088896500db3204007812f21921812026c4d906c633dc4f74037818200ac0058039006e03ec4bb817300ee25b201bc0c10056002c065804d0ee2247448d8c0d006e04ac9a08717139500de036803908f21dc448e8b751cca246c6068b4312462b241a482990e4204a419886a3006d01360158119009904ae38b89e4823300ac065806d0182002c01c811106920a64390876f123a248c48d8b7515922d0c6068e65023204a607789d300ba286a077d5e301de16041844119a9620264a3e411182ce156c08886c5004604640fb411fa0be2622065c019001600e4060802b00ef032c0058331007211e406386370ede24745ba878d0f120b3433e837501fa088c0e28e2f00ee047c1dc85f6822f0d8c1a481510b021a8c88580fc819718dc06583f70ede247448d8b7516861e2433e80c524c903060608983022e08ac81b88af0312266c015800b09ea260c08b822b05b608c401c836323960902060c0c110aa02e2060c02b0016030407d897712d204a44b784d50fda1dbca498c11123a0b845b9412992ee00e41b180d782e625b2060c00b005600e406080d72092417c07140d786c6412403640c18182010c4d040c180720d8c02c40b7848240d408b40a180da02e203acc1107c209ca036c0d902e6028202cc9a914e2267a029c9b3206a27ba015c0ed0072014c310800b00b201d4217807b005601b409a81ff2aca137a015c07b085e00ac01c84c700d61dbc48e8b5116ea109421384df02fe1e3436282cd057e104409a80b70026035c11f844e816f18841108119016e37342fb40758c421bfc21384df0d8a01d4094802e80db18843ab84110812316c28b806c80eb188425f819d09bd01b63ab891280b3259c0f1801880a703b40b6805313021dbc48e8b5102d1014e4b38059053205b4036805300ea0364a0189be80eb0304071812b0ede1734491891b29562b245a18074818305aca0189c109a61fb43b785cd0dc6304448e8923123652ac5ba8ac9168608cc7328cb302ba1f6c0c5860680eb08cc03a4085936a270423f81de80a701b402980d918ea26fa029c00b007201b40b685a10e42014c08180e303621dbc608891d1246246c5a8888915922d0c78587c9113e030405081c101b63dec25b808507f5030601c86a30c6e4b740b1405382d603043b7891d1246246c5648c7500a626d2060c16b0c6e03043b7416ba80626da060c91d16a2217c5c5406d80b205b400585a1007217641a480cd00da05ac06c8a1b12b6279426987ed0ede247448d892516a22dd44778b4315ca1fec7328cb315161f6c00d8035100e400443c80c10f3a07740d3889d13a5069e1fb8b8b16020ec42e9866880a7134c1ee8ae501b6014a0b5c03900160164066806d02da0a641a4910502a3254c4f382010ed503363518425019a137a036c1110c72531421386c5093901664cd80ed02da002c02c80190b4200e4390876f123a248c48d888915922d0c036896f12ee25a49f4896d06521fb41ee8c1114ae1f2406d889f096e0fec1ce8c9a80db1dbc2d0872102d6080c31c81e880b305b400581a7041a03ec08180e300da05443b782cf00b224748418d531086213c426420db08208344b7897712d625a49f483250ede5cd4739891b124e2d0c3e98329261e00d2106d049280626720d3c039034e03ec06c81b100da0814b01812a840b1a8c266822309bd069e5b28b5116ea14444b7897712d24fa43b795d712362d0c1948035034e137a101c6a31bea41f20abd01102ad07a63b7891d1246246c81b8b8711122d0c4d4899f129a40441ee800f19021bbc82b879c82db07fc005416b923a248c81b8ac91352267c4288c011355032e351816a8017002c07640718dea03aa005c0190016259c63a898480bb01c401fc2190f11002e4c680190072032c01f81e900161dbc48e8b7500ba27bc4c08a2b04b231e43c687890d1a092c0db8217116901763b7816d0ede017410d89e680bb29a410a400b807e00e4065876f123a2dd402e87890cfa002a02ec039019600fc0f4805d0ede5a3cada89ab2f9e08520f4c41f11823f5a01fc03f03d2266a01fc2250072032c83382af13361dbc01c8621007e10f20dad5230edd032e07680cb007217641018a2313de02e4506898120921db463a89b3123a24944e48b5116ea4c0c46681b50f1a06dc1668d15040a28ac12c90f8840b1c8432a869f08ba117c2d284ef0ae2134426a81a48407263406581e98ede079610d8988834b015409a842108462a6cbbe416d843625ba065c0cb01d9059e0f881e88197069406580b913020406a0189c881970694080805d007207943b7891d12362dd40b38973019649ec4dd4167968604cc037816d02ce31d44bb4167abfa54a2099c1330816239c97e41338266) (q (ReplayFast.packedGroup 6 0x436c3c690d90f1200f416687df0cfa09b4a8989910852020c151982881270d24049869918e1014e02980df0142007407189950ee2002c1a180c303de0baa071c0a101be038c07dc01d09f9038e00583c510ce51f206fc01d01b32654690898e8143028400c40d7935a1acc4e140c5803a2652050c98d0ede24740048a5d003a2dd443787890f1a06dc3b7891b181a260c4ca869709b215cc7338bf11c06149c4c883850ba254ea049c9ad1342436c05b401d803a006203bc3dd00ed007600e805393061acc4c2401d9322002c00e817b0012000c39080930b4202844c9876f12462e1c4448ac9130e11fc02940a180160024049801d02f6000c52e836309b21dbc48e892312362d445ba8ac9181a260c4c985cd21f208d4592898912963324aac80410f760e8410c90c481270024001898d0ede002452e800d1325007600480031545002600c80090d66260a004c9850032266c4c18009003a038c3b84049804251f200ec983001200740ff8771123a246c5ba80399686262457284e7132900d64ca8991029e264a00fc2cd1ce5007601c80099306024c2ec87210012007400f84d90ee2247448d8b5116ea2d0c6c2898921b21e243c684ef05ba117c34f86e901f5007e049877112362d0c0f88d850d9e156c005801f078e0efc05095030bd62c2427d875c803f002c36285f5023a51f200ec3490ede2eac065898c8013002c04989830ed6247448d8b75168607c402480c503fe262486c84d315ca00d400486a3003e007406c94db082251cc3ae84212a05002600586c501ae002462894da81af002c06f8023023a31b201ac4d30fda264c06b81810dd600d2062c9830ed6246c0248b43123a2dd404983f706c608144c490d90fda2b9406b85030189035e3ce8f570302264a024c00b03e21dac48d8b4301265f2c36789910dc601244c986a30a5e19cc33a9503082a1d74208840929b6064406c40498016264404989830c6e035c35185f11ab60454208804881f70b743ed869f05c22de2024c00b0d460f3483e8e530be20ee4784807f022a012422196f681c753644ca40df8042456c20a947281b3118c53983c881af1dac48d8b43065224745ba898d21b24e2c52b81e71325032e03a84828187002c143811b04d6013c8ad833881831b6401b40938032263c4cd89910126260a021c04313b9017e4f084e900bd02e60058ee5050e0de205bc0750f1a61148d640b5aeae169a03ac245001501865658064801703b40058985016a006201cc76f123626345a19616804b0bdc736400b81da002c01c83b50049002e00c84f9001501763b889250ff6248c5c3891d16ea0174007807500c21e32047cb4304aa13642c08b9503e901d648d8b4317260324545891b1686248c5c3852b14ae1e745c0815e8017259c4cd800b011e01d44ca408f80721dbc48e8b5103fe06e203ac7710192247448d8b751686434c7328d85151614aa02fd5d70069017634c82070f1606cc771404b94de307201cc019004a017452e896709f2012c2ec805f0ede01d401c898c80bf13e40258a5d001601ac3b7891d124a2dd44379037119a265402f813080731dbc48e8b7521a629747328925119a40dc437803880eb002c48e8b751cca24944668a0713ae1be49d987891f3a003434f405d89f200944c6876f009601d4035805d124a23342d9841680eb07944cd406d8d9e5d62033d395029101961b6814c804b00644b3827d004900de34c81af0e4d00964b3899100ba1dac48e892316ea2b248698025019239943ef806509b200da032c05d0ed624745ba8e650192434c5458152806f4ee410f8144804b29744cd805d0ed606d401b8b4b053216841a4806512362d0c48e8b7521a6248c5648d69004a2a2c34b90110296301a012c6d910b20cac0f097b5004900de00c898d006e259c52e811300ba1dbc48e892516ea21bc81b88cd00bf3994869803980721e2201bc99b131a044c02e803713210176005899480731a5c3ed87ff17e23cdc61340378db25d62005c4f9001500ae86c805e8017002c07640178dfa049c263801703d636fa005c00b0ede24745ba828b0031002e076802b00160ed4005896714ba047c01585a10016000c52e80390e420d8c01b8993132217343b7892312362e1c4448ac9181a1364592898700a7252c021c3dd00d900de01580390016000c52e8993008600dc4c840438c720ccc0eb84790eb22c6c28a4037ae8e13da015c0190016259c0018a5d006e1fa401540378e4200e42ec800b14ba000c4b380370086280c0068772808726343b785cd032a019a01bca050ae613643b7891d17562dd44378d6f1c0a4ecc29384590d3d00ae3b7891d206e26944d5800d8ae6023a005c99b01da002c14c802b003202d407684d90ede160406f891a8017002c00685f900561c8401b80432e8e13643b7891d123616040578b7509961e2400c40438172014c4c0400b8072003431085f90056002c390906700d602dc03a804300ba021c3628afd004605e406084c3037a00a454d834481831bfc03590670c421b1457e802309863a1c0e1819d153637fc25f8e270bfd01764cd80ed1496247448d8b750032261c02e80c280eb02dcbfc802b1336160403a40b781da00e4005802b001a1dbc48d8b430a8e419c310855b01431b140ac4075a30e246c3b780ec808700e4006800b20ce) (ReplayFast.packedGroup 6 0x5a4c00540538196278200ac009002a08f201dc6730cea03ac20a84230076552a00ac01900120054773402b885a0aaa00ac00b00a605ec00a899b1322263c0158d271d6100ae02c8769123a248c48d8b7515922d0c0154015801605ec1128053001209c44cd80b9002a131c32280650ed10056005805302f602e4004899b044a09c400a8769080a24744918bb316ea2b243c582cd16da0394063964f068e2f0c0fc817106d203cc6e885e12bc9019648e891b16ea2d0c3c582cd0e964cfc1b8405380123b9c005817b13061da44cd891d1246246c5648b43131a2dd486c8991131e4e2c0b2404580160a1c38d4017801603c404f8092801300646898009008a1222004c00b00ca00240298079002e19f4078808080cb002403c8053246a002c33e80f11b79014e91a800b00f2002433e80f100a61dbc49387d3008a021a029c76f123a2dd43c4800900f2014c03280450cfa02c2032c0450142002c03c80170012188406280450cfa03c426f8f3f0765014e022805300d201942a987708127002c0788b55035211c41df80150046540c07b81cd00210196022806500d2002403c801f0ee224745ba945900a602b4a6c9618803f002c3138b550236268c1df804f003d021ebfc80fa80cb002c0348079001219f40788053008a4eec0db80d7125e1dc449387d312362d0c02294d9133a2534565820b22620192034c00900f2419c31080c50046021c02987210ede247448d8b431336024c6c2900116ea00fa029c05300d201140804069808a01e4bfc899b00d210f48ad401faa06007c13640698016002403c8045002e03c4220851300d21dc41df891b2a062d0c3ce83ef0d9e19d4068861b0bd60e0c0df818e80a7002407e8078808b011402980090ede24745ba809d107a1f9a05dc00b0c4e02ea04ec0530ee2246c4ca891d16ea260c4cd8b4301390116029800900f203d491a867d2a42011400540f580a6266c4ca8983002e1dbc49288cd12362d0c48e8b751eb2072c182898c815b005c4d989ad133e01744a64081aa420204383867501a20d32034c00b10ce0822029c00b001201e400b862101ea3ebc029800b020618843b180ff00d1014e91a800900f2014c3b8862101ea1c842fc867d0bde0e6c26c8d61015a27ba082c3211e95014e3b880f5001201e402980df8c42037a081c00b0c4202ea07fc13f0052101c074881481eb002403c85030016419c5838621018a008c027823b0016188426195030816031483380f5004503f68338621018a0822059c00b013e056a03ccaa300f21dc448e80b3317101e6059800300f226cc35989c880f301e43b8891b0e42195404940b381b20024172872100f219543b8891b1336024e059800880f301e406c4083812e0f3a03cc079002e020c3b8891d16ea03fc33e878b0e422ecc5a889231112024c00480fd0b4239bc0438103133e26844d381db129a466c7fc85c92485040e16a82dd136a26f44db894f0756466c0ec40ff8016002403c8083002e1bd433986750a5e43bcb83950301a2187c20c817d052e0dba07ec0ff0f11024e03c808314ba07fc049408380f2002452e80170c5a020c07e84271cdd03f637a862d0ce619d48778c1f032e3f1203cc5030016002403c80fd0dea19cc33a852f082a5c1ca818b0704da00f4672898881fb002c00b8009050e18b41128e4d01c21aa400a955528223f1457784210241038637a8d9c80f31bd401c81070016110433a852f2e0e540c584804f034659ca01cc00b0dea027c6ce40178012005c0708079007203f4080d8950ee103f6005876314ba189438383cd1cea512430b8fc507d60fa40ba40fb835a0fca071c0af1461038600580790012005c01c862501c20fc427e4079802e036201cc079002e1dbc48d891d16ea260c01c899a813b2e4c273408b80161044086861480f3002400b806b01b100760858a30802f0024315801d098e027403c80030dfa005c045874b038e314a058cd430736136405840df89be03169e3800a81631dbc48e8b5116ea13bcb9040a1835a39ca04ec01d00120ed403cc009003a1dbc48e891b16ea2d0c03c956b001618ac9e380fd0d9e361426f4079801200743b7891d16ea0a9c37a956b011500760058009003a000c91a867d00f23b9200ec0090c560074050876f123a246c5a88b7516861e2433e80831a860e6cace85b31d95020e3b7891d16ea1e2433e891b1686020c49387d32ff2002455886f50e8a0f040fe8ecb1dde0272050c01d2ff20024035876f123a246c5ba8b4301060284772931b139202743cf40a1803a1dbc48d8b432ff205dc1e040938ede246c5a18083123a2dd400480a101262722050c76f12362d0c48e8b7500123b2c04e809381fe4c6a041c1051365007600e805b8ede014e4cd81e513190076005800900d61dbc492891b1686260c4668923170e24745ba83490e4217e44cd898d131e16cc9bd97cb237643646e98a8d15161ba45dd8817106a264c10880b100b63ce44a540098032007404980df00a6002452e8797014209643b7891d16a22dd443780c518f213bc3c690db3076600c3c48041073619f40db87c70fbe0ae44028083085260a41518464818b014c049876f123a2dd4b9040a1935a1f2c4e140938016014c050801d001229743cb80c501f6368c12c87590ede24745a88b7510de024c86a898918f2)))) (q (q (ReplayFast.packedGroup 6 0x1f4918807b27760b341a28e71032604d426f84150842016403f406981fe038409c8dc680cb000400a8769123a2dd41a4898901020a9c029c0092ad6057200ac2f3002a195400980010bf21da448e891b16ea130407140399dce48d200ac001001231c407f867d02ba110421e811503da008a009c0150026020a00ac0150caa004c01c804b8036262201cc0b10781005600980150002195439085f9078201cc52540158012019402540138ed224745ba82a7000200e43b4891b0e4217e400486550dea026400984df003602bc4f7401380d2004c32a800100721da448e8b5106920024029836100aa005408483ed2ae101a632a80390ed2246c5a189890036041201cc2f30012000437a80391dce140c04c815926ee55c40a6804f03a9010600d8832805703fc08d4001800200ac77380d8805700ac001804080af002414c808713de05444f2402b805601060008ee7154500ae01581aa805f09d405a402b8caa0004017802b09b201043b4801b123a246c4f189e512a65ca40464041800227bc4b28a191446172c5b38ce50ee617141d683a500822474491891b24862ecc5c38ac9181a17848038b1d00ae295a015c00900aa00ac04584de805700ac0008a410ee224745d9891b181a248c5648b8716ea2d44017806913de259450c8a23141a2724ace933901aa5d441d292448057002404f8411005e000407a80a3034a00ac773805a811703ec0c9812e80d3000405940538ed2006c5d5805313dd00be017806880ef259403b89dc809703fc2208055022a012c09740698002290400480ff246a4eec33e82cd25620d14025d707023500be00080091dce028c07a80ff03e23ae402594b1005e48d433e9377081601d40ad810d029a5c1c01286770916576a025c0f5028a0cc40c1400181260004034804b010708f4551404b8002297432a80830037135400482990ed20204b7a8d61123a0ba41738b7510de1e2422f801b0f8e2264402944106fe012a041c093000201a400189b713d261bc4f14069801203fc07a80d70276025c080400185e606ac03480930caa0024390808b0002027c050899a80031da448e8923159221bc5ba8b511236002414c812309b21e34095933905ce13bc3c4845f01221a7c00d87c70002036c2ed8899100a30742428082811726dc4f789e301ba2792041c43708c901a617980090146024c4c480d7069203fc3b4891b168602040458105010600ac26f80692ae20092040c769123a2dd40408788820b002406b80f5011601540d281090ae20412051c32f0332052a040c4d500120a643b496f51ac224740db845f0101024e6388bf91dca024c00189948127002414c80930146287450994b30ed2246c04780dd85060372051c093028e028c14181238ed2248c48d8ac91686048a0a3c0931dca19543b8892312362b245a180a30256048c4cd80dd131d04ae0578a228247002414c89c9137a074c4df40a39dca002409180a3028e05340f8815281273b940048065143a284ca59812b012603744e1412b81fe110409540658012048c03241698ec603fc383937711f901f633e807d1e89022607f84090eb9002e044800a82cf14dc0054165895e002a0b1d4db0015057e601800a82bb14cc005415b8a7a002a0acc5350015054e12e800a829f2ff4005414d8342002a008c011001503a6074800a8147028c005414b8b0e002a0a4c23b0015051e3f8800a828b0f9c005413f87ea002a09dcb71001504c64d1800a80eb59cc005404780ea011a097ce9b001503c6078800a825704ec0054129a422002a093c07505dd048e8c8800a82434174005411f8832002a08ecda90015046e1c1800a823301d4a564115a576002a089d2bd0015044689e800a821b2434005410b9606002a027c04f00150426532800a820f01d4084410384da002a080c269001503fe11c800a81f70bf400540f785fe002a07ac2f5001503ce08e800a81d7045400540e58236002a070c10d0015035e143800a818f07c405d40c3801608e40a09211147902ee05d800a81832d0c4f28a1b09a62e545cd868f22b902ee04f841131bd00ee351803a8173002c351919d079a3d92059ca41154602c6004809f014102b610d89ba813f002c02a809e8143002c3b4891b1686002402a8239082235d474d93b717420c845d2879d026a1b3c210866f00b2147a04fc19b15ae4aec353845681032d445ba80b6802b002c00482f500aa299456b8e4f0642104492f8571034900260048015047901e625a800a802b01e4005801514ba020400c898909aa027c08d87691ac224741cd8b751cb21e2204fc98f002a00646bc8995013b000c179408180160204061817b2f820062040c015013a02cc040409d813e264400c8995131e171434880090032005452e827109b202741178f6a813f005400482710006374400c898f1dca002c1128b0d199e027416680f30eb61d6407281711d6a566204ec00b161a4d246674015802a08f40044093a03e0a0c0dd4087850a254a041c99b030e086c0c64015802a01e67738008802b005403c80bb010324a400c4079828e0d2400a8019133626443b4891d1246246c5ba8d6916865f9c4c190d90652265436c80c121b62a2c54492510e5901a60058423084e10940418134802b002411e80091dce0054081801918de0a9c3c4867d01c10196220820880b3) (ReplayFast.packedGroup 6 0x40c0278ede801b00640068001047a003e004810b1dcd00363b8891d16ea007400d800f001a004c0138a2a802700bc00f400d801e003400d801d0ee20004009891b168624745ba8b510bb21c8400b8161006a27bc91a90a70cfa100a01ac0370076279a00bc055136d003e006801b003a1dc4000801312462e1c2ec806b006a005c01c8161005e259451889dd0416302c0649327001e055406987df101e041a017c1610ee2246c5a1891d16ea00bc01b8a2480731dc448e8b752e4900de055803e803f00943b8891d16ea34dc00f402580aa27a200fc771123a2dd40048299144a279c064878d003e1e22006c00d0692006c02a8988801b004c000801b003a1dc448e8b75004a28ac00680279a6e28c2006ca2b001a009a012c001002601ac00480ff008a0d2400d801d0ee2246c5a18bab0532032c013808f24560092013c621018a51f44c6401b9336009c0098001003a1dc448d8b43006e1dc448d8b43123a2dd44c289930036262499c8ae5007100de01a81ff2fd900d600480ff0c42016483380c5052e0454011804f0201009e4cd8009069200743b889231ad224745ba8b510532009c01a89951312436caeb89931cae1b4c01b8126806b004c00080df00b6009e0098009000203fc022801d0ee224745ba806b01fa265469b802592ba01744ea401f8082046200ec99b0002004c32a85f90ee200240128027003e00d400e841f0c42053c37a80d120fa02e41c6861a806b1dc448e8b7516a2002414c80c9005e010c4db402f8ee2246c5a181610069007e000877100260094013891b1686002400f8985052e0584010802f132a00d69938060805f51f402b40278012009c01a8047052e008426f8925119a246c5a1891d16ea2d444ca804d15964c9c02f802f017a019a026c0ad136d011e07f80e501e2047c8ad4035801203fc00f8297004200d407b804f002100d62208022803f007c33e80f0804f18840a786a300e10096000801300121dc448e8b7516a20a641a48027006a2654064802500862622012c013006a1dc448d800906922eac065898d1686513407f802528f900d6004850302b9009e07f8045083e188435186f501a241f40ae86730c3639d452783a68027004c0138035004e004c97740279336004c3b8891b1686000400480ff03e21d7401385812fcd010e3c68789036e02da013c0ff082204a40cd8141026e009c0858115068900ee3c68789010a429a013c6ad08ad004e0298013004e266c3b8891d09d6246c5ba89850182264c3b8891b1686006c48e8b752672248c56485cd0dda00e2013c01300a61dc448e8b7516a2000400480ff03e202ec3c68027235900e63dd82192469009e166803d0021004e4c480090002016400980530e421dc448d8c0d1686010c01c80470b420d8c02681610076256c50d89d30036097c00780268077246c5a1892315923c2caf1803b00d1011e03792651bee1fe2021c0090002016400980530e421dc44918ac911122e1c51189651456272458a8047141a0d8c02140478ee2248c5648b152ab2249c3e980bf032a1924bfb40398012000402c801300a61c843b8891b168601942d08363009a01b44ad8a1b13a6006c00780270dd200e2013c771124a1fec4918b87004e1f843dd881b0fea3ce4b9a804704320d54739406d80121dc448d8b4312462b2448e88ef05323c2caf180691c62173465e8cc70dc61bb4096910f1ade20a4448868f07c20614652406992362d0c491888902ae2752032c771124e1f4c48d8b43175601bc0328a1b140656e404d801b032a02fc7028649151901963b8891b1686249400489270fa623344918ac9123a23bc5ba82991e16019450287f92022173465e93b91ade009c3e4868f105e226485d4021804203cc08940659e1602fc324802e809b002414c804d137d0166072863902be033c362804b809e047201dc91b1686248c5648f0b027a2952009c0530ee2247443780010012053c02586a3029e00244f7805900262784036803a80b338b426c8581014d015e00481331319014e4cd877106920004004810b00a6264448d8b4312462b24004829903f5014e02980090692031c02ac771123a2dd45a88009053213543c69235214e2e7c22f811880a70004004810b06921c843b8891b181a248c5648889170e014c02b805500b226341b1806500ee288a032c91b181a2d0c4918ac900120a64077899080b32eac065899a80ab07c404440538ee20004004810b1236303414c805313ca27bc02a89e1019a045c0a1405586922eac00480cb018d014e00080090216012e0f880c2808313545cf40398b0a361a00dc3271f81004e26f80fb01fe015442384de8003006417980010026005652e86550095000600980090002005400d8ee5061e00240098001002a006c772803901ea03fc06b8167155d006e3b18a5d01fe05a438388fd03923bb409f833b0009005604e80138ed2247476d80410026005432a80530036021c4f18d2113d1014e3b4891d16ea1e24020805300260a5c5208001001203fc33e807d246201ec9dd82cd068a39c456b81930822040409a80a50a39014e0008769123a2dd402940418ed224745ba82a700ca004c00a8769047a246c5a1865500b201044ca898500362c340b082e700c227ba02cc769123a2dd43c48009000201a420880650026005411e80ff0cfa)) (q (ReplayFast.packedGroup 4 0x1600f8009001a003c0018a5d000203fc00b80110036013c072801d0676001c00282bf28f9001e027807900ea001c088401d801e000c00e8009001a0004525801f002e006c2808a5d047a248c564969702c2039407f8011009e246c6068d6917560b0c162988300c61364bd38995081e15fc9938a8b14ae074401097bb00460f1c0b1867d05360a7c50d40219cd201e200fc00d001e000c00e8a4b175629744c28995024a15cc36e8a04803b00240008059003608f4087401b8012000400682970042297407f80110236013c075801b02ca0e54018401b94ba03fc16182c5033e00c40148006801f000c000800901fe003c00b8011009e0124098915b004603cc0c98021039e05bc015401780920452007c05100070004009800f0ee224745ba8b51001a29741a48003004a0324004829918e21a6405b898880270004004810b001a0ccc0a58003110204ec07a8a5d0026104c1ba8095000a001c03a812128f9004e000800902160034773813b00c629743b8891d10de2fc44c6400380120034199814b027603d400080ff0006004c04b8149020604846fe80e70f6a00b410e9015059616e401986c52cd9004e006800300120ccc0a5813b14ba00040098095015238943628005000e03a40f9819f00ea0482009c0f501fe0dd480a822301ce) (q (ReplayFast.packedGroup 2 0x145578a5d000e003c001823d0ede24745ba844d0f1a0b34008800b012e0444078400f800e00540064007801a000400480ff000a2abc3b1806b081603e40038ee70026043c00d400781fe2abc20580eb02d21ab4025915a800b006400280030012003452e800101fe292c48e8b511aea004401e91ad1311) (ReplayFast.packedGroup 0 0xed00320034000800901fe))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h110 h113 h122 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1170,Z4140,Z1170,Z1170⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3651,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,(R u7 Z1973 7),Z2755⟩,⟨⟨Z860,Z3826,Z860,Z860⟩,Z1514,Z2158,Z2839⟩,⟨⟨Z1019,Z4062,Z1019,Z1019⟩,(R u1 Z1649 1),(R u43 Z2394 43),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3510,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1202,Z4156,Z1202,Z1202⟩,Z1848,Z2674⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3707,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1433,Z2011,Z2777⟩,⟨⟨(R Z894 u66 66),Z3861,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1534,Z2276,Z2859⟩,⟨⟨(R Z1054 u69 69),Z4079,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,Z2435,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3563,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u121 Z1261 121),Z1884,Z2690⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z3756,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1471,Z2048,Z2797⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3883,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1583 u91 91),Z2320,Z2904⟩,⟨⟨(R u70 Z1093 70),Z4097,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,Z2479,Z3321⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3614,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1307,(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3784,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1492,(R u121 Z2098 121),Z2815⟩,⟨⟨Z983,Z4045,Z983,Z983⟩,Z1615,(R u110 Z2372 110),(R u121 Z3027 121)⟩,⟨⟨(R u7 Z1127 7),Z4115,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u43 Z1760 43),(R (R Z2563 u52 52) u58 58),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3483,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,Z1830,Z2625⟩,⟨⟨(R u6 Z635 6),Z3656,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1414,(R u7 Z1978 7),Z2759⟩,⟨⟨(R Z870 u2 2),Z3830,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1519,(R u43 (R u11 Z2183 11) 43),Z2844⟩,⟨⟨Z1031,(R (R Z4066 u27 27) u91 91),Z1031,Z1031⟩,(R u1 Z1659 1),Z2410,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1212 u72 72),Z4160,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1852,Z2678⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,Z2019,Z2783⟩,⟨⟨Z898,Z3866,Z898,Z898⟩,Z1549,(R (R Z2299 u46 46) u61 61),(R Z2882 u52 52)⟩,⟨⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,(R (R Z2459 u46 46) u64 64),Z3255⟩⟩,⟨⟨⟨Z453,Z3569,Z453,Z453⟩,Z1274,Z1892,Z2694⟩,⟨⟨Z781,Z3760,Z781,Z781⟩,(R Z1479 u125 125),(R Z2059 u72 72),Z2803⟩,⟨⟨Z952,Z4032,Z952,Z952⟩,Z1587,(R u110 Z2358 110),(R Z2909 u128 128)⟩,⟨⟨(R u70 Z1100 70),Z4101,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u66 66),(R u57 Z2496 57),Z3328⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3618,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R Z1318 u122 122),(R u70 Z1944 70),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3791,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1497,(R Z2112 u107 107),Z2820⟩,⟨⟨Z991,Z4049,Z991,Z991⟩,Z1621,(R u110 Z2378 110),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z1142 71),Z4119,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2580,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3495,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z1187 u8 8),Z4148,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1837,Z2630⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1423 u91 91),(R u71 Z1994 71),Z2764⟩,⟨⟨Z876,Z3837,Z876,Z876⟩,Z1525,Z2260,Z2849⟩,⟨⟨Z1037,(R (R Z4071 u27 27) u91 91),Z1037,Z1037⟩,(R u65 Z1675 65),Z2418,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3531,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1223 57),Z4164,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,Z2682⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),Z2028,Z2787⟩,⟨⟨Z911,Z3875,Z911,Z911⟩,Z1563,(R u110 Z2304 110),Z2886⟩,⟨⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1716 u2 2),(R u110 Z2463 110),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3593,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R Z1292 u58 58),(R Z1902 u69 69),Z2698⟩,⟨⟨Z792,Z3764,Z792,Z792⟩,Z1483,Z2064,Z2807⟩,⟨⟨(R Z973 u52 52),Z4036,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1595,(R u110 Z2362 110),(R u57 Z2927 57)⟩,⟨⟨Z1110,Z4106,Z1110,Z1110⟩,(R Z1745 u66 66),(R u57 Z2503 57),Z3337⟩⟩,⟨⟨⟨Z612,Z3632,Z612,Z612⟩,Z1375,(R u70 Z1950 70),Z2742⟩,⟨⟨(R Z840 u113 113),Z3805,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1505,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2829⟩,⟨⟨Z998,Z4054,Z998,Z998⟩,(R Z1635 u128 128),Z2382,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z1150 71),Z4132,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1796 u67 67) u107 107),(R (R Z2589 u113 113) u122 122),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3501,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1194,Z4152,Z1194,Z1194⟩,Z1841,(R Z2642 u113 113)⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u71 Z2002 71),Z2768⟩,⟨⟨Z884,Z3854,Z884,Z884⟩,Z1530,(R (R Z2271 u76 76) u107 107),Z2855⟩,⟨⟨Z1045,(R (R Z4075 u27 27) u91 91),Z1045,Z1045⟩,(R Z1687 u113 113),(R Z2430 u107 107),Z3231⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3550,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1249 121),(R Z1876 u5 5),Z2686⟩,⟨⟨(R u12 Z751 12),Z3735,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1460,Z2040,Z2792⟩,⟨⟨Z928,Z3879,Z928,Z928⟩,Z1575,(R u110 Z2311 110),Z2892⟩,⟨⟨Z1079,Z4093,Z1079,Z1079⟩,Z1722,Z2470,Z3317⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3608,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1297,(R u6 Z1915 6),Z2703⟩,⟨⟨(R u1 Z804 1),Z3778,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R u57 (R u43 Z2076 43) 57),Z2811⟩,⟨⟨Z978,Z4041,Z978,Z978⟩,(R Z1610 u64 64),(R u110 Z2367 110),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z1120 7),Z4110,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u43 Z1751 43),Z2541,Z3352⟩⟩,⟨⟨⟨Z619,Z3641,Z619,Z619⟩,(R u12 Z1389 12),(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z850,Z3817,Z850,Z850⟩,Z1510,(R u110 Z2150 110),Z2835⟩,⟨⟨Z1002,Z4058,Z1002,Z1002⟩,(R Z1639 u128 128),(R u43 Z2387 43),Z3088⟩,⟨⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,Z2594,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3445,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨Z1172,Z4141,Z1172,Z1172⟩,Z1826,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3652,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u12 Z1394 12),(R u7 Z1974 7),Z2756⟩,⟨⟨Z863,Z3827,Z863,Z863⟩,Z1516,(R u110 Z2161 110),Z2840⟩,⟨⟨Z1022,(R (R Z4063 u27 27) u91 91),Z1022,Z1022⟩,(R u1 Z1650 1),Z2396,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3512,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1204,Z4157,Z1204,Z1204⟩,Z1849,Z2675⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,Z2013,Z2780⟩,⟨⟨(R Z895 u66 66),Z3862,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1536,Z2287,Z2862⟩,⟨⟨(R Z1055 u69 69),Z4081,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,Z2444,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3564,(R u12 Z437 12),(R u12 Z437 12)⟩,(R Z1263 u91 91),Z1886,Z2691⟩,⟨⟨Z768,Z3757,Z768,Z768⟩,(R Z1476 u125 125),Z2049,Z2800⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3884,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1584,(R Z2328 u125 125),(R Z2906 u128 128)⟩,⟨⟨(R u70 Z1095 70),Z4098,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,(R Z2486 u128 128),Z3323⟩⟩,⟨⟨⟨Z580,Z3615,Z580,Z580⟩,Z1309,(R u70 Z1938 70),Z2723⟩,⟨⟨Z814,Z3786,Z814,Z814⟩,Z1493,(R u121 Z2100 121),Z2817⟩,⟨⟨Z985,Z4046,Z985,Z985⟩,Z1616,(R u110 Z2374 110),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u43 Z1763 43),(R (R Z2565 u52 52) u58 58),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3488,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,Z1833,Z2626⟩,⟨⟨(R u6 Z638 6),Z3658,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u71 Z1988 71),Z2760⟩,⟨⟨Z872,Z3831,Z872,Z872⟩,Z1520,(R u43 (R u11 Z2185 11) 43),Z2845⟩,⟨⟨Z1032,(R (R Z4068 u27 27) u91 91),Z1032,Z1032⟩,Z1661,Z2411,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1213 u72 72),Z4161,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1857,Z2679⟩,⟨⟨(R u71 Z720 71),Z3715,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),Z2022,Z2784⟩,⟨⟨Z899,Z3868,Z899,Z899⟩,(R (R Z1555 u15 15) u27 27),(R (R Z2301 u46 46) u61 61),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,(R (R Z2460 u44 44) u64 64),Z3256⟩⟩,⟨⟨⟨Z454,Z3570,Z454,Z454⟩,Z1275,Z1895,Z2695⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3761,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,(R Z1480 u125 125),(R Z2060 u72 72),Z2804⟩,⟨⟨Z953,(R (R Z4033 u27 27) u91 91),Z953,Z953⟩,Z1588,(R u110 Z2359 110),(R Z2910 u128 128)⟩,⟨⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u66 66),(R u57 Z2497 57),Z3331⟩⟩,⟨⟨⟨Z607,Z3619,Z607,Z607⟩,(R Z1319 u122 122),(R u110 (R u70 Z1946 70) 110),Z2729⟩,⟨⟨(R u65 Z830 65),Z3792,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2117,Z2821⟩,⟨⟨Z992,Z4050,Z992,Z992⟩,Z1624,(R u110 Z2379 110),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z1144 71),Z4120,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2583,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3496,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1190,Z4149,Z1190,Z1190⟩,Z1838,Z2637⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1424 u76 76) u91 91),(R u71 Z1997 71),Z2765⟩,⟨⟨Z878,Z3839,Z878,Z878⟩,Z1526,Z2261,Z2850⟩,⟨⟨Z1039,(R (R Z4072 u27 27) u91 91),Z1039,Z1039⟩,(R u65 Z1679 65),Z2422,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3545,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1225 57),Z4165,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2683⟩,⟨⟨(R u71 Z732 71),Z3721,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,(R Z2033 u8 8),Z2788⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3876,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1564,(R u110 Z2306 110),Z2888⟩,⟨⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1718 u2 2),(R u110 Z2465 110),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3596,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R Z1293 u58 58),Z1905,Z2699⟩,⟨⟨(R u1 Z795 1),Z3774,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,(R u57 (R u43 Z2067 43) 57),Z2808⟩,⟨⟨(R Z975 u52 52),Z4037,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1599,(R u110 Z2363 110),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,(R u57 Z2505 57),Z3339⟩⟩,⟨⟨⟨Z613,Z3633,Z613,Z613⟩,Z1386,(R u110 (R u70 Z1951 70) 110),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z845,Z3806,Z845,Z845⟩,Z1506,(R (R Z2141 u44 44) u58 58),Z2830⟩,⟨⟨Z999,Z4055,Z999,Z999⟩,(R Z1636 u128 128),(R u43 Z2383 43),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1797 u67 67) u107 107),(R (R Z2591 u113 113) u122 122),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3505,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1196,Z4153,Z1196,Z1196⟩,Z1843,(R Z2643 u113 113)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3689,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1429,(R u71 Z2003 71),Z2770⟩,⟨⟨Z886,Z3858,Z886,Z886⟩,Z1531,(R (R Z2272 u76 76) u107 107),Z2856⟩,⟨⟨Z1048,(R (R Z4076 u27 27) u91 91),Z1048,Z1048⟩,Z1693,(R Z2431 u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3555,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u121 Z1251 121),Z1879,Z2687⟩,⟨⟨(R u12 Z752 12),Z3737,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1465,Z2042,Z2793⟩,⟨⟨Z931,Z3880,Z931,Z931⟩,Z1576,Z2313,Z2897⟩,⟨⟨(R u70 Z1086 70),Z4094,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R u110 Z2472 110),Z3318⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3610,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1298,(R u6 Z1918 6),Z2704⟩,⟨⟨(R u1 Z806 1),Z3780,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,(R u57 (R u43 Z2078 43) 57),Z2812⟩,⟨⟨Z979,Z4042,Z979,Z979⟩,(R Z1612 u64 64),(R u110 Z2368 110),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2547,Z3372⟩⟩,⟨⟨⟨Z622,Z3642,Z622,Z622⟩,Z1390,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z854,Z3818,Z854,Z854⟩,Z1511,Z2152,Z2836⟩,⟨⟨Z1003,Z4059,Z1003,Z1003⟩,Z1640,(R u43 Z2388 43),Z3098⟩,⟨⟨Z1158,Z4137,Z1158,Z1158⟩,(R (R Z1820 u44 44) u52 52),Z2606,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1174,Z4142,Z1174,Z1174⟩,Z1827,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3653,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u12 Z1395 12),(R u7 Z1976 7),Z2757⟩,⟨⟨(R Z866 u2 2),Z3828,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1517,(R Z2167 u122 122),Z2841⟩,⟨⟨(R Z1025 u5 5),(R (R Z4064 u27 27) u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),(R u43 Z2399 43),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3515,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1207,Z4158,Z1207,Z1207⟩,Z1850,Z2676⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3710,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1439,Z2016,Z2781⟩,⟨⟨(R Z896 u66 66),Z3863,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1538,Z2289,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z1056 u69 69),Z4082,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1701,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z440,Z3566,Z440,Z440⟩,Z1269,Z1889,Z2692⟩,⟨⟨Z769,Z3758,Z769,Z769⟩,(R Z1477 u125 125),Z2051,Z2801⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3885,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1585 u91 91),(R u110 Z2356 110),(R Z2907 u128 128)⟩,⟨⟨(R u70 Z1097 70),Z4099,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,(R u57 Z2490 57),Z3325⟩⟩,⟨⟨⟨Z590,Z3616,Z590,Z590⟩,Z1312,(R u110 (R u70 Z1940 70) 110),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3787,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,(R u121 Z2107 121),Z2818⟩,⟨⟨Z988,Z4047,Z988,Z988⟩,Z1618,(R u110 Z2376 110),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1769 u3 3),(R (R Z2567 u52 52) u58 58),Z3380⟩⟩⟩,⟨⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨(R Z1184 u8 8),Z4146,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1834,Z2627⟩,⟨⟨(R u6 Z641 6),Z3660,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1419,(R u71 Z1991 71),Z2761⟩,⟨⟨Z873,Z3833,Z873,Z873⟩,Z1522,(R u43 (R u11 Z2188 11) 43),Z2846⟩,⟨⟨Z1034,(R (R Z4069 u27 27) u91 91),Z1034,Z1034⟩,(R u65 Z1670 65),Z2412,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1214 u72 72),Z4162,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1858,Z2680⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),Z2023,Z2785⟩,⟨⟨Z902,Z3873,Z902,Z902⟩,(R (R Z1560 u15 15) u27 27),(R Z2302 u61 61),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z1069 6),Z4086,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3257⟩⟩,⟨⟨⟨Z457,Z3589,Z457,Z457⟩,Z1277,(R Z1900 u69 69),Z2696⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3762,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1481,(R Z2061 u72 72),Z2805⟩,⟨⟨Z954,Z4034,Z954,Z954⟩,Z1590,(R u110 Z2360 110),(R Z2911 u128 128)⟩,⟨⟨(R u70 Z1103 70),Z4104,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u66 66),(R u57 Z2499 57),Z3333⟩⟩,⟨⟨⟨Z609,Z3620,Z609,Z609⟩,(R Z1320 u122 122),(R u70 Z1947 70),Z2730⟩,⟨⟨(R u65 Z832 65),Z3801,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1500,Z2126,Z2823⟩,⟨⟨Z994,Z4051,Z994,Z994⟩,Z1625,(R u110 Z2380 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z1146 71),Z4121,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2586,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3498,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1191,Z4150,Z1191,Z1191⟩,Z1839,Z2639⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1425 u76 76) u91 91),(R u71 Z1999 71),Z2766⟩,⟨⟨Z880,Z3840,Z880,Z880⟩,Z1528,Z2263,Z2853⟩,⟨⟨Z1041,(R (R Z4073 u27 27) u91 91),Z1041,Z1041⟩,(R u65 Z1681 65),Z2424,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3546,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2684⟩,⟨⟨(R Z735 u75 75),Z3722,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1456,(R Z2034 u8 8),Z2790⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3877,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1569,(R u110 Z2307 110),Z2889⟩,⟨⟨(R u6 Z1076 6),Z4090,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2466,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3602,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1294 u58 58),(R u6 Z1909 6),Z2700⟩,⟨⟨(R u1 Z798 1),Z3775,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R u57 Z2070 57),Z2809⟩,⟨⟨(R Z976 u52 52),Z4039,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1601,(R u110 Z2365 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u43 Z1748 43),(R u57 Z2506 57),Z3341⟩⟩,⟨⟨⟨Z616,Z3635,Z616,Z616⟩,(R u12 Z1387 12),Z1958,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z847,Z3810,Z847,Z847⟩,Z1508,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2833⟩,⟨⟨Z1000,Z4056,Z1000,Z1000⟩,(R Z1637 u128 128),Z2384,Z3086⟩,⟨⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1798 u67 67) u107 107),(R (R Z2592 u113 113) u122 122),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3508,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1198,Z4154,Z1198,Z1198⟩,Z1846,(R Z2644 u113 113)⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,(R u71 Z2004 71),Z2771⟩,⟨⟨Z889,Z3859,Z889,Z889⟩,Z1532,(R (R Z2273 u76 76) u107 107),Z2857⟩,⟨⟨(R Z1051 u69 69),Z4077,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,(R Z2433 u107 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3557,Z421,Z421⟩,(R u121 Z1252 121),Z1881,Z2688⟩,⟨⟨Z755,Z3739,Z755,Z755⟩,Z1466,Z2043,Z2794⟩,⟨⟨Z937,Z3881,Z937,Z937⟩,(R Z1581 u91 91),Z2315,Z2898⟩,⟨⟨(R u70 Z1089 70),Z4095,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R u110 Z2474 110),Z3319⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3611,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1303,(R u6 Z1921 6),Z2706⟩,⟨⟨(R u1 Z808 1),Z3782,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,(R u57 Z2081 57),Z2813⟩,⟨⟨Z980,Z4043,Z980,Z980⟩,(R Z1613 u64 64),(R u110 Z2369 110),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u43 Z1754 43),Z2560,Z3373⟩⟩,⟨⟨⟨Z625,Z3644,Z625,Z625⟩,(R u12 Z1391 12),(R u7 Z1968 7),Z2753⟩,⟨⟨Z856,Z3823,Z856,Z856⟩,Z1512,(R u110 Z2154 110),Z2837⟩,⟨⟨Z1004,Z4060,Z1004,Z1004⟩,(R u1 Z1644 1),Z2390,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z1163,Z4138,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),Z2613,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,Z1828,(R Z2620 u59 59)⟩,⟨⟨Z633,Z3654,Z633,Z633⟩,Z1412,(R u7 Z1977 7),Z2758⟩,⟨⟨(R Z868 u2 2),Z3829,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1518,(R u43 Z2181 43),Z2843⟩,⟨⟨(R Z1027 u5 5),(R (R Z4065 u27 27) u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),(R Z2406 u15 15),Z3158⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3517,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,⟨(R Z1210 u72 72),Z4159,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1851,Z2677⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3712,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1440,Z2017,Z2782⟩,⟨⟨(R Z897 u66 66),Z3864,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1543,(R (R Z2297 u46 46) u61 61),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z1057,Z4083,Z1057,Z1057⟩,Z1704,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3254⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3568,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1271,Z1890,Z2693⟩,⟨⟨Z775,Z3759,Z775,Z775⟩,(R Z1478 u125 125),Z2054,Z2802⟩,⟨⟨Z951,Z3886,Z951,Z951⟩,(R Z1586 u91 91),(R u110 Z2357 110),Z2908⟩,⟨⟨(R u70 Z1099 70),Z4100,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R u57 Z2493 57),Z3327⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3617,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R Z1317 u122 122),(R u70 Z1941 70),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3789,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R u121 Z2109 121),Z2819⟩,⟨⟨Z990,(R (R Z4048 u27 27) u91 91),Z990,Z990⟩,Z1619,(R u110 Z2377 110),Z3052⟩,⟨⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1773,Z2579,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3491,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1186 u8 8),Z4147,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1836,Z2629⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u76 76) u91 91),(R u71 Z1993 71),Z2762⟩,⟨⟨Z875,Z3835,Z875,Z875⟩,Z1523,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2847⟩,⟨⟨Z1035,(R (R Z4070 u27 27) u91 91),Z1035,Z1035⟩,(R u65 Z1673 65),Z2416,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3524,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1216,Z4163,Z1216,Z1216⟩,Z1860,Z2681⟩,⟨⟨(R u71 Z726 71),Z3718,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),Z2025,Z2786⟩,⟨⟨Z905,Z3874,Z905,Z905⟩,Z1562,(R u110 Z2303 110),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1715 u2 2),(R u110 Z2462 110),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨Z466,Z3591,Z466,Z466⟩,(R Z1291 u58 58),(R Z1901 u69 69),Z2697⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3763,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1482,(R Z2063 u72 72),Z2806⟩,⟨⟨Z956,Z4035,Z956,Z956⟩,Z1593,(R u110 Z2361 110),(R u57 Z2926 57)⟩,⟨⟨Z1105,Z4105,Z1105,Z1105⟩,(R Z1744 u66 66),(R u57 Z2502 57),Z3335⟩⟩,⟨⟨⟨Z610,Z3623,Z610,Z610⟩,(R Z1321 u122 122),(R u110 (R u70 Z1949 70) 110),Z2736⟩,⟨⟨(R u65 Z835 65),Z3803,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1502,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2824⟩,⟨⟨Z995,Z4052,Z995,Z995⟩,Z1634,(R u110 Z2381 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z1148 71),Z4122,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1794 u67 67) u107 107),(R (R Z2588 u113 113) u122 122),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3500,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1193,Z4151,Z1193,Z1193⟩,Z1840,(R Z2641 u113 113)⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1426 u76 76) u91 91),(R u71 Z2000 71),Z2767⟩,⟨⟨Z882,Z3841,Z882,Z882⟩,Z1529,Z2266,Z2854⟩,⟨⟨Z1043,(R (R Z4074 u27 27) u91 91),Z1043,Z1043⟩,(R u65 Z1684 65),(R Z2429 u107 107),Z3211⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3547,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4167,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R Z1875 u5 5),Z2685⟩,⟨⟨Z739,Z3733,Z739,Z739⟩,Z1457,(R Z2035 u8 8),Z2791⟩,⟨⟨Z925,Z3878,Z925,Z925⟩,Z1570,(R u110 Z2309 110),Z2891⟩,⟨⟨(R u6 Z1077 6),Z4091,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,Z2468,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3606,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1295 u58 58),(R u6 Z1912 6),Z2701⟩,⟨⟨(R u1 Z802 1),Z3776,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R u57 Z2072 57),Z2810⟩,⟨⟨(R Z977 u52 52),Z4040,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1609 u64 64),(R u110 Z2366 110),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2511,Z3351⟩⟩,⟨⟨⟨Z618,Z3639,Z618,Z618⟩,Z1388,(R u7 Z1962 7),(R Z2750 u125 125)⟩,⟨⟨Z849,Z3811,Z849,Z849⟩,Z1509,Z2145,Z2834⟩,⟨⟨Z1001,Z4057,Z1001,Z1001⟩,(R Z1638 u128 128),Z2385,Z3087⟩,⟨⟨(R u71 Z1155 71),Z4135,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R Z2593 u122 122),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,Z1847,(R Z2646 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2005,Z2776⟩,⟨⟨(R Z892 u66 66),Z3860,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1533,(R (R Z2274 u76 76) u107 107),Z2858⟩,⟨⟨(R Z1053 u69 69),Z4078,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,(R Z2434 u107 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3559,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u121 Z1260 121),Z1883,Z2689⟩,⟨⟨(R u12 Z758 12),Z3752,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1468,Z2045,Z2796⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3882,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1582 u91 91),Z2317,Z2901⟩,⟨⟨(R u70 Z1091 70),Z4096,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,(R u110 Z2476 110),Z3320⟩⟩,⟨⟨⟨(R u12 Z538 12),Z3613,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1306,(R u6 Z1924 6),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3783,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,(R u121 Z2096 121),Z2814⟩,⟨⟨Z981,Z4044,Z981,Z981⟩,Z1614,(R u110 Z2371 110),(R u121 Z3026 121)⟩,⟨⟨(R u7 Z1126 7),Z4114,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u43 Z1757 43),(R (R Z2562 u52 52) u58 58),Z3375⟩⟩,⟨⟨⟨(R Z627 u69 69),Z3645,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u12 Z1392 12),(R u7 Z1971 7),Z2754⟩,⟨⟨Z858,Z3824,Z858,Z858⟩,Z1513,(R u110 Z2156 110),Z2838⟩,⟨⟨Z1013,Z4061,Z1013,Z1013⟩,(R u1 Z1647 1),(R u43 Z2393 43),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z1168,Z4139,Z1168,Z1168⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2615 u52 52) u59 59),Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
