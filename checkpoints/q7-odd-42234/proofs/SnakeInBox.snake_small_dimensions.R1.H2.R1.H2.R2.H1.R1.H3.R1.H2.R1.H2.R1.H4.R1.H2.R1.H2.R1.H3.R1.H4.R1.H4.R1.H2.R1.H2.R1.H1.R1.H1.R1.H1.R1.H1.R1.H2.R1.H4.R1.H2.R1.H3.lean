import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17249018041) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 15704948788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592303) (lf 136904298930377)) (node (node (lf 1433735) (lf 3162395) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 131956428636256) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 9298154428528259072156)) (node (node (lf 963857191810515078) (lf 12885991488) (lf 963857191810515078) (lf 963857191810515078)) (lf 434227) (lf 113813212455107) (lf 59930162520133)) (node (node (lf 14832378013) (lf 12482723857) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 132506252353743) (lf 130307900350669))) (node (node (node (lf 73733) (lf 140754468700348) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 109964048269376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581121) (lf 423388398255423514)) (node (node (lf 1812111379) (lf 3260715) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 119307817394325) (lf 1917061) (lf 119307817394325) (lf 119307817394325)) (lf 252230719546621972) (lf 6241755211) (lf 495452590436827174)) (node (node (lf 12819095707) (lf 15435874321) (lf 12819095707) (lf 12819095707)) (lf 104466222637226) (lf 6107586627) (lf 9298240007367613317292))) (node (node (node (lf 40134926082057) (lf 1157563659344150720) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 126457259802696) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744817) (lf 68725718605909)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 127007486189767) (lf 53332488618016)) (node (node (lf 10404224882845128286226) (lf 12482723847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34088216215574) (lf 15906480325) (lf 8121098341)) (node (node (lf 106113677910169) (lf 117657945423896) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 990910679573102740) (lf 1076488969238724782))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 828759099802173604) (lf 125358687682646) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446953) (lf 110514274869385) (lf 141302345375905)) (node (node (lf 1286173) (lf 15435874311) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 999917878962077846) (lf 1153054011731837104)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 105565599039546) (lf 125905424130211) (lf 125905424130211)) (lf 4362592287) (lf 9150593986187843240136)) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 15705342052) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 53332690034767)) (node (node (lf 31338296188951) (lf 14228168788) (lf 31338296188951) (lf 31338296188951)) (lf 483379) (lf 129206375243971) (lf 6778560549)) (node (node (lf 8117414157133615939732) (lf 13422362641) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424494424216) (lf 132506252353737) (lf 139104396091621))) (node (node (node (lf 1122437) (lf 141304224751857) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 123158187999296) (lf 6912548903) (lf 6912548903)) (lf 292768064666533936) (lf 122610245001371)) (node (node (lf 3422773267) (lf 3260721) (lf 3422773267) (lf 3422773267)) (lf 12684992677) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 16644087928) (lf 101715631349897) (lf 101715631349897)) (lf 101716973625493) (lf 6241755205) (lf 15503777959)) (node (node (lf 14966841503) (lf 16107044881) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 51132995624981) (lf 7584210991))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670247) (lf 138551887888456) (lf 3288670247) (lf 3288670247)) (lf 141300197728441) (lf 53332555767885)) (node (node (lf 99516071190675) (lf 3260747) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 127008023044291) (lf 123710025212065)) (node (node (lf 120407194837147) (lf 13422362631) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 5436465227) (lf 8120999977)) (node (node (lf 123705863938201) (lf 126454038577176) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 990910679573102740) (lf 7583965233))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 828759099802157192) (lf 136353804124246) (lf 828759099802157192) (lf 828759099802157192)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 1187845) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 119311039013061) (lf 9445746397716005126304)) (node (node (lf 6241361947) (lf 16107044871) (lf 6241361947) (lf 6241361947)) (lf 66524816023577) (lf 16040845519) (lf 68727060930661)) (node (node (lf 6644129827) (lf 131952670539816) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 119311441764505) (lf 1153054011597390000)))) (node (node (node (node (lf 1204359) (lf 8389361724) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 119859250413626) (lf 99517413531813) (lf 99517413531813)) (lf 516143) (lf 9150593986187843141784)) (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 15705358438) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 6510338135)) (node (node (lf 252219172996677640) (lf 14630821978) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840787) (lf 129207314800843) (lf 15839568036)) (node (node (lf 4228128799) (lf 14362001425) (lf 4228128799) (lf 4228128799)) (lf 279256166205636650) (lf 8855446076609906933904) (lf 139104396091565))) (node (node (node (lf 73735) (lf 141304224686273) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 131954281152576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 292766964886405152) (lf 120960977551514)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 56630687883331) (lf 1004422578034032798)) (node (node (lf 7969822190145161576596) (lf 1105937) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 14027432139) (lf 6913040457)) (node (node (lf 53330676293663) (lf 16912449553) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 50583239802900) (lf 132507192058063))) (node (node (node (lf 368657) (lf 3260675) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 125358553464916) (lf 92919941079177) (lf 92919941079177)) (lf 106115288670369) (lf 68725987057693)) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 8486466157489772093574) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 14362001415) (lf 102815008776339) (lf 102815008776339)) (lf 8120705081) (lf 6375989323) (lf 7583899689)) (node (node (lf 8264866511433774596240) (lf 138548666662936) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187741) (lf 51682885648454) (lf 132507192107185))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 1342104577880981547) (lf 126458467762266) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 6644392003) (lf 139103322218701)) (node (node (lf 84023517438318590189256710) (lf 10201636888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 6241361941) (lf 16912449543) (lf 6241361941) (lf 6241361941)) (lf 106115288703129) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 136903762043081) (lf 6577340466)))) (node (node (node (node (lf 1597587) (lf 141304224522429) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 15704997946) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105565935583406) (lf 423388948615282762)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 16108044400) (lf 7315365933) (lf 7315365933)) (lf 125908377215173) (lf 6376087639)) (node (node (lf 119307817394327) (lf 15301910628) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286613) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 10805829783) (lf 15033171985) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 5704933395) (lf 9298240007368016167084))) (node (node (node (lf 1122439) (lf 141303956119745) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 117661166649416) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744829) (lf 53332555817037)) (node (node (lf 29138736029715) (lf 3342661) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 113812943986883) (lf 53332622934096)) (node (node (lf 1269787) (lf 11274616839) (lf 1269787) (lf 1269787)) (lf 34088618967078) (lf 14027432133) (lf 7584145449)) (node (node (lf 87045020344130017658339344) (lf 102264782405656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860077) (lf 121510599237829) (lf 1080995317913796814))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 136353669906516) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 123709890978005)) (node (node (lf 117110136348821) (lf 3342691) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622121) (lf 4899528773) (lf 141302345474265)) (node (node (lf 837756402579759250) (lf 15033171975) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 14027448519) (lf 130307900137643)) (node (node (lf 1335331) (lf 109962437656616) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 423386199232135190) (lf 141303419347121))) (node (node (node (lf 1302673) (lf 3162391) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 138553095848026) (lf 129204227498147) (lf 129204227498147)) (lf 111063963566275) (lf 9298167940976811344076)) (node (node (lf 118208171532435) (lf 12080685108) (lf 118208171532435) (lf 118208171532435)) (lf 7084346957107568115856) (lf 972891882211803272) (lf 13060754226330580041762)) (node (node (lf 12684861595) (lf 11274616849) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 114912858317001) (lf 139104396091627)) (node (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 123709622493337) (lf 16644882646))))) (node (node (node (node (node (lf 286727) (lf 16711884985) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 131953475846196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592287) (lf 123709622395033)) (node (node (lf 1695879) (lf 3195163) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 136354475212896) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 9298167940976408625308)) (node (node (lf 1253401) (lf 13422362629) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 12684861589) (lf 12483436602) (lf 12684861589) (lf 12684861589)) (lf 864792845361676440) (lf 123709085556937) (lf 130307900350637))) (node (node (node (lf 172037) (lf 139104060407996) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (lf 35738222010417) (lf 122610379350219)) (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 123710025195679)) (node (node (lf 101715094446217) (lf 16107044869) (lf 101715094446217) (lf 101715094446217)) (lf 270245118056103956) (lf 7315497035) (lf 16040911047)) (node (node (lf 14966579355) (lf 15436226662) (lf 14966579355) (lf 14966579355)) (lf 104466222637210) (lf 6107586579) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 1157563658807279808) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 15705112648) (lf 1384489) (lf 1384489)) (lf 141300197744801) (lf 51133398294557)) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 10404368998033204142098) (lf 12483354682) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 15906611405) (lf 7584129097)) (node (node (lf 123705863954585) (lf 119856968712216) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 120960776315028) (lf 1974385))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 792726454291169416) (lf 126458199326806) (lf 792726454291169416) (lf 792726454291169416)) (lf 1597507) (lf 139103053766869)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91882494582086001678942224) (lf 119311039013063) (lf 9445746397716005191888)) (node (node (lf 2214830107) (lf 15436144742) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 16040714443) (lf 129758144315562)) (node (node (lf 3422871587) (lf 125355600674856) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 123709622509781) (lf 1085498367919390896)))) (node (node (node (node (lf 1204357) (lf 68726792364093) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 109963645616186) (lf 99517413499043) (lf 99517413499043)) (lf 516155) (lf 8265118743802991411352)) (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 131956697071716) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 6510338139)) (node (node (lf 31338296188949) (lf 14362001413) (lf 31338296188949) (lf 31338296188949)) (lf 417827) (lf 129207314784459) (lf 486444291670442020)) (node (node (lf 1302559) (lf 13422960712) (lf 1302559) (lf 1302559)) (lf 1116998273120665752) (lf 8265082710607389065360) (lf 132507057823949))) (node (node (node (lf 1220741) (lf 141304224751841) (lf 1220741) (lf 1220741)) (node (lf 3154436131) (lf 125357211287616) (lf 3154436131) (lf 3154436131)) (lf 292768064666533920) (lf 122060556427466)) (node (node (lf 5570256915) (lf 3309873) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 119309428072601) (lf 16912449541) (lf 119309428072601) (lf 119309428072601)) (lf 103915996881045) (lf 7315497029) (lf 130857387475110)) (node (node (lf 8191210140627843104918) (lf 16107315312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 46734814781461) (lf 132507192090855))) (node (node (node (lf 7379382255801213173892) (lf 3195139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2066251531580122365960) (lf 117661971955796) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 7896134315035445444742) (lf 123710025179345)) (node (node (lf 102814874558611) (lf 13422878792) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 5436465223) (lf 6778593321)) (node (node (lf 123708011454621) (lf 15704719384) (lf 123708011454621) (lf 123708011454621)) (lf 95507501207548606221221916) (lf 1761367) (lf 508967238280806448))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 5838675991) (lf 1089553) (lf 5838675991) (lf 5838675991)) (lf 106114751783081) (lf 114912455598217) (lf 9445746397715736690848)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 3615787041520735256611) (lf 136350717116456) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100905971869) (lf 123709622509769) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 68726725247036) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 123157785346106) (lf 125905692598437) (lf 125905692598437)) (lf 516127) (lf 1794139)) (node (node (lf 663569) (lf 3309861) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 88520954929301) (lf 15033171973) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 129207314768067) (lf 15369535652)) (node (node (lf 2080595991) (lf 14362484822) (lf 2080595991) (lf 2080595991)) (lf 279256166205636634) (lf 5839167571) (lf 139104127590605))) (node (node (node (lf 188423) (lf 141304224555201) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 136352327729216) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 122060489179290)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 56630687948871) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366241058964) (lf 13758980293) (lf 6913040425)) (node (node (lf 53328528777241) (lf 16912621692) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 46734747664404) (lf 132507192058031))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 126458065109076) (lf 101716705222823) (lf 101716705222823)) (lf 141300197695665) (lf 68725718556749)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 8486466157489704943750) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 14362402902) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 6375989319) (lf 8120770601)) (node (node (lf 8265006124671624773776) (lf 98967321215016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472891) (lf 51682885648406) (lf 141303419363537))) (node (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 15705260122) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 87421443301523) (lf 11274616837) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 936859236700815496) (lf 6778806307)) (node (node (lf 6241624093) (lf 16912539772) (lf 6241624093) (lf 6241624093)) (lf 136902151184565) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 93469629776035) (lf 109963242962996) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 119311441666201) (lf 2040039)))) (node (node (node (node (lf 1597603) (lf 139104127525053) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 131953878499386) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105565935583390) (lf 423388948615282714)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 16644915320) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 6376054863)) (node (node (lf 101715094462601) (lf 15435874309) (lf 101715094462601) (lf 101715094462601)) (lf 31339638464533) (lf 1679437) (lf 6913024039)) (node (node (lf 12819112095) (lf 15033573472) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 6107619411) (lf 8855504637150434525356))) (node (node (node (lf 1237127) (lf 141303419248833) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 119860189937736) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (lf 4228243499) (lf 118210990497987) (lf 53332622934048)) (node (node (lf 50031738724379) (lf 11275395112) (lf 50031738724379) (lf 50031738724379)) (lf 34088618967062) (lf 14832771277) (lf 8121016393)) (node (node (lf 87046200935750735069642768) (lf 105563317338136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860061) (lf 119311307415701) (lf 1080995317913796782))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 138552693194836) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545760) (lf 123709890977997)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446959) (lf 5436416071) (lf 141302345474257)) (node (node (lf 981871590655615122) (lf 15033491552) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 14966989007) (lf 131407411765419)) (node (node (lf 2617548835) (lf 116559507521576) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 14967054551) (lf 132507057660081))) (node (node (node (lf 1433745) (lf 3211543) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 125359358771296) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 711652314142883974) (lf 12482723845) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855234388183685070992) (lf 1663051) (lf 1876069)) (node (node (lf 14832345243) (lf 11275477032) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 29140078370853) (lf 123157382692916) (lf 29140078370853) (lf 29140078370853)) (lf 4362592315) (lf 136903762026697) (lf 2039929))))) (node (node (node (node (node (lf 286739) (lf 141303956054201) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 136351522422836) (lf 95119098552483) (lf 95119098552483)) (lf 532543) (lf 136904298930329)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 138553498501216) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 18143619768341) (lf 13422862408) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 129206509478091) (lf 7315693637)) (node (node (lf 14832345237) (lf 12885426193) (lf 14832345237) (lf 14832345237)) (lf 1116998273120764072) (lf 132505178579145) (lf 139104127639757))) (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 117660629778496) (lf 2751782947) (lf 2751782947)) (lf 35738222010401) (lf 122610379350171)) (node (node (lf 5570207763) (lf 3211569) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 8412670172896167501956) (lf 123710025162959)) (node (node (lf 119307280490633) (lf 16107217008) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524872212) (lf 5436448837) (lf 16040911015)) (node (node (lf 12819095703) (lf 1916945) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 1744981) (lf 7584211047))) (node (node (node (lf 79791760605864921497911300) (lf 1157561459784024256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 131954818023496) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171377) (lf 68725718605901)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 87421711769747) (lf 12885426183) (lf 87421711769747) (lf 87421711769747)) (lf 4362543157) (lf 8707854109071898132676) (lf 7584129065)) (node (node (lf 123708011454623) (lf 123155503644696) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 118761551593620) (lf 7584194641))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 828755251310133384) (lf 15705227350) (lf 828755251310133384) (lf 828755251310133384)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 1946378261) (lf 1916935) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 14966972615) (lf 130857655943338)) (node (node (lf 6644097059) (lf 126455112319016) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 119311441764553) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335429) (lf 8389492828) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 9150593986187843240088)) (node (node (lf 139273) (lf 3277089) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 136354743648356) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 53332690034719)) (node (node (lf 252219172996694036) (lf 14362386518) (lf 252219172996694036) (lf 252219172996694036)) (lf 417811) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 2214846491) (lf 14227767313) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 8855378520966094717072) (lf 132507057823917))) (node (node (node (lf 1351813) (lf 141304224751809) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 126456722931776) (lf 6912532515) (lf 6912532515)) (lf 292768064666468384) (lf 122060556427418)) (node (node (lf 3025491222364862709779) (lf 3211577) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906349229) (lf 56630687899719) (lf 1008928926708908190)) (node (node (lf 6789122479188201341064) (lf 16912523388) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524836) (lf 7315628109) (lf 7584145509)) (node (node (lf 1318945) (lf 16643981329) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 50583239802948) (lf 132507192090831))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 119860995244116) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 99516339626131) (lf 3211601) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 8486430125394151096454) (lf 141302345490649)) (node (node (lf 120407060603027) (lf 14227767303) (lf 120407060603027) (lf 120407060603027)) (lf 4362543145) (lf 6376005711) (lf 8121098313)) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187765) (lf 52232641470535) (lf 141303419363565))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 123159932829786) (lf 32438747504683) (lf 32438747504683)) (lf 5570617411) (lf 139103322218709)) (node (node (lf 5838659603) (lf 1187973) (lf 5838659603) (lf 5838659603)) (lf 132503030849705) (lf 119311039013001) (lf 9445746396616225063072)) (node (node (lf 6241394717) (lf 16643981319) (lf 6241394717) (lf 6241394717)) (lf 94300641436780481642561560) (lf 1712209) (lf 68727060930637)) (node (node (lf 11208532131) (lf 138549740404776) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 136904298930391) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 68726725247036) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 125356808634426) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 52233044189211)) (node (node (lf 1187977) (lf 3162407) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 117111747322053) (lf 6510338127)) (node (node (lf 84122774184073) (lf 15033475168) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834773) (lf 981897982156300482) (lf 129757741613220)) (node (node (lf 4228112411) (lf 14630469649) (lf 4228112411) (lf 4228112411)) (lf 270248416591036442) (lf 6107603027) (lf 139104127590573))) (node (node (node (lf 319495) (lf 141303956250849) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 138551351017536) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421873) (lf 1810525)) (node (node (lf 84672462880915) (lf 3178821) (lf 84672462880915) (lf 84672462880915)) (lf 3288719399) (lf 98530627489893313900199942) (lf 53332689952801)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 14832738507) (lf 8121098343)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 414377900465750036) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 3293443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 15705210964) (lf 101716168335497) (lf 101716168335497)) (lf 141300197630113) (lf 68725718556701)) (node (node (lf 117108525703317) (lf 3162467) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 1646665) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 14630469639) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 4058707078566841499718) (lf 131407546245323)) (node (node (lf 8265006124671624741008) (lf 102265856147496) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399665325) (lf 47834259308566) (lf 141303419363505))) (node (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 131956025983066) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 118207768879251) (lf 11275378728) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 972888033719779464) (lf 6913024067)) (node (node (lf 10805813403) (lf 10200743953) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 62128917192777) (lf 13429734148748914294828)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 123709622493385) (lf 2040023)))) (node (node (node (node (lf 873787397950718084) (lf 140754468831452) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 136351925076026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105565935485086) (lf 423388948615217178)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 16913350780) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 6376054815)) (node (node (lf 119309428007063) (lf 15436128358) (lf 119309428007063) (lf 119309428007063)) (lf 270246767524986916) (lf 5436448843) (lf 6912794663)) (node (node (lf 14966595743) (lf 15301640209) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 5839151171) (lf 9298240007368015970476))) (node (node (node (lf 1368199) (lf 1157563659344281824) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 123158724870216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197744825) (lf 53332555816989)) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 127007083520195) (lf 436900847076114464)) (node (node (lf 50031738740763) (lf 12080021511) (lf 50031738740763) (lf 50031738740763)) (lf 30789681332246) (lf 15906513101) (lf 8121016361)) (node (node (lf 106113677910173) (lf 109961363914776) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 121510330671253) (lf 1080995317913600174))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 119861129461846) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 139103322218715)) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605737) (lf 360328107062231048) (lf 123709890896033)) (node (node (lf 981886983952629915) (lf 15301640199) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023605) (lf 16040730831) (lf 130857723322570)) (node (node (lf 2885984291) (lf 117659019165736) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 14564384919) (lf 141303419117745))) (node (node (node (lf 1695889) (lf 3227927) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 126458870415456) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 963853893275631750) (lf 12483338298) (lf 963853893275631750) (lf 963853893275631750)) (lf 8855301943827497320592) (lf 43435877294147) (lf 6778806341)) (node (node (lf 10805813397) (lf 12080021521) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 123709085573321) (lf 132507057873069)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 119311307448473) (lf 991288))))) (node (node (node (node (node (lf 548883) (lf 140754200232120) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 138550545711156) (lf 99517145063587) (lf 99517145063587)) (lf 4362592303) (lf 136903761928345)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 126459138850916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681079912863791333380) (lf 53332690034775)) (node (node (lf 31337759301653) (lf 14227767301) (lf 31337759301653) (lf 31337759301653)) (lf 3557187603) (lf 120410282221763) (lf 7315693605)) (node (node (lf 14832607389) (lf 12886089792) (lf 14832607389) (lf 14832607389)) (lf 1116998273120764056) (lf 132506252353741) (lf 139104127639725))) (node (node (node (lf 565253) (lf 7449862207) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 119859653066816) (lf 3154452519) (lf 3154452519)) (lf 35738221944865) (lf 121510733373595)) (node (node (lf 1812127763) (lf 3244337) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 1630279) (lf 123710025162911)) (node (node (lf 119309428007061) (lf 16643981317) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 7315529805) (lf 131407143297191)) (node (node (lf 14966579351) (lf 1917073) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 51132995625029) (lf 7584211023))) (node (node (node (lf 110512261243017) (lf 3162371) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782949) (lf 136352864600136) (lf 2751782949) (lf 2751782949)) (lf 106115557171361) (lf 68725718605853)) (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 102815008792731) (lf 12886007872) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 1695823) (lf 8121000009)) (node (node (lf 106113677893785) (lf 125354526933016) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 120960574849172) (lf 62129722499121))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099802173576) (lf 131955757547606) (lf 828759099802173576) (lf 828759099802173576)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 1677910035) (lf 1105925) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 119310502125705) (lf 9445746397716005191840)) (node (node (lf 4093878299) (lf 1917063) (lf 4093878299) (lf 4093878299)) (lf 66524816023593) (lf 16040714439) (lf 1941613)) (node (node (lf 3422904355) (lf 15704850472) (lf 3422904355) (lf 3422904355)) (lf 139101174472861) (lf 136903762043093) (lf 1153054011731607728)))) (node (node (node (node (lf 1597573) (lf 8389492796) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 117660227125306) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 9150562459341049888920)) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 138553766936676) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 252215324504653832) (lf 14630469637) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840803) (lf 129206509461699) (lf 15839568068)) (node (node (lf 2214846487) (lf 14228267092) (lf 2214846487) (lf 2214846487)) (lf 2287666513556575436826) (lf 8855446076609906966672) (lf 139104396091597))) (node (node (node (lf 1613957) (lf 141304224686305) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 15705047104) (lf 6912598055) (lf 6912598055)) (lf 292768064398032928) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 3309881) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 47834057990211) (lf 1008928926440472734)) (node (node (lf 7969714099905612644488) (lf 139271) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524820) (lf 3984911095072614334532) (lf 8121016421)) (node (node (lf 53328528793625) (lf 16644186232) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 414377900465750036) (lf 132507192090799))) (node (node (node (lf 237585) (lf 3227907) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 123159530176596) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728417) (lf 68725987057741)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 8486466154191170060422) (lf 123710025179297)) (node (node (lf 120409073885339) (lf 14228185172) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 5302214727) (lf 8121098281)) (node (node (lf 7084274890716363292816) (lf 136349643374616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 47834326425623) (lf 132507192107217))) (node (node (node (lf 253959) (lf 3178773) (lf 253959) (lf 253959)) (node (lf 1342097980676988962) (lf 125358956118106) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644359235) (lf 123709890928797)) (node (node (lf 5838725143) (lf 10200743941) (lf 5838725143) (lf 5838725143)) (lf 132504104607919) (lf 972891882211819716) (lf 6913040483)) (node (node (lf 4093878293) (lf 16644104312) (lf 4093878293) (lf 4093878293)) (lf 106115288703145) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 123709622509721) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 141304224653533) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 126456320278586) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 51133398278171)) (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 6510338079)) (node (node (lf 119307280507029) (lf 15301640197) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286629) (lf 1053955576194228418) (lf 129757741613220)) (node (node (lf 10805829787) (lf 14630920282) (lf 10805829787) (lf 10805829787)) (lf 279255615845777434) (lf 5704933443) (lf 9298240007368016167116))) (node (node (node (lf 581639) (lf 141303956250817) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 116561655005256) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 53332555817045)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 98531217785703672605851654) (lf 53332555735073)) (node (node (lf 7969822190145161560200) (lf 10201653272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825524759) (lf 15906480331) (lf 7584145481)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 50583239688212) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 131955623329876) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 105180088500219139439820828)) (node (node (lf 117110136316053) (lf 3309923) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 44535120453701) (lf 123709890961617)) (node (node (lf 120409073868947) (lf 14630838362) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 14027448523) (lf 131407546245291)) (node (node (lf 8265006124671490523280) (lf 105564391079976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399665309) (lf 51682885550102) (lf 141303419347153))) (node (node (node (lf 9961593105864873607174) (lf 3293461) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 118208171548823) (lf 12080021509) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 972891882211819656) (lf 6913024035)) (node (node (lf 10537361557) (lf 10201735192) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 29139809902627) (lf 117659824472116) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 136904298930389) (lf 1892567)))) (node (node (node (node (lf 1089541) (lf 140754468831420) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 138550948364346) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015844126878) (lf 414381199000682522)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 136355548954736) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 123710025195735)) (node (node (lf 101715631349909) (lf 1916933) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986900) (lf 5167996997) (lf 56631493189671)) (node (node (lf 10671579287) (lf 15302008932) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 5839151123) (lf 9298226494919463764140))) (node (node (node (lf 1630343) (lf 1157563659344281792) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 125357748158536) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691323553) (lf 51133398294605)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (lf 4058562945784431853606) (lf 118211393167559) (lf 53332622835744)) (node (node (lf 50031738707987) (lf 12080701492) (lf 50031738707987) (lf 50031738707987)) (lf 34088618868758) (lf 14832738501) (lf 6912811049)) (node (node (lf 123705863954589) (lf 116558433779736) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 120960776315076) (lf 1080995317645164718))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 123159664394326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62126769446957) (lf 114912455614661) (lf 123709622460577)) (node (node (lf 981886983818403986) (lf 15301927012) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 13893198023) (lf 130857723322538)) (node (node (lf 6644080675) (lf 119858042454056) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 14430036119) (lf 1153054011731837136))) (node (node (node (lf 1302663) (lf 3277079) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 15705309280) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 9298167940976811278492)) (node (node (lf 963857191877664902) (lf 12885426181) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855301943827497287824) (lf 1486230763086635074) (lf 6778806309)) (node (node (lf 12684894365) (lf 12080783412) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 132505178595529) (lf 139104127639781)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (lf 4362592315) (lf 136903762026649) (lf 17249018073))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31561d1898298a71dfc3874c518e5a267a627c7f70e6a268a625cc4b0fee268a626c37906e630bc4bb4c4b8e6a3112624c0bf0641311e2ba86b8988b1fd44d74c4386961ff2620c7790f8130a6361805b00ae1a0c34f86808d8701f403c86af0d8630a261ec59317c530c6397899e9853263c4c98c31135e30a431a8c3d187f2e1c4bb4c3d812e02540978c3b816e305a61cc3690ff930c64c780951852025c618813512ee264c2c9868515cd30de1d588109863264c4c78685068630c44bf8c2112ee0e041bf897b130e0c043f989a3186b08a4619c405067130c62c9837915ce25da617c987185b06dc35d4c29931e1a146144c2b8fe6268a614c0e5184f264c612c5930ba5308e3a089ae9843164c5734c1f86020c7a60ec4f71315306e2c985ac9833129c2794c178b2616c260ac65d1041304e28b86329823026404a874904d225ea607c5930c9616c2606c099012e01ec03c841f08bd302e184833a98130fe4205845d07a6260a603c3430ff9301619c82450851300e2ce884898030fec19d4bff905e20725fec5970b322b5a5fdc4a709e6182a425c8e51095217e42f807697f303ac2ea4bf781d60cf25fac30106752fce1bb826897e302f418f4bef817e2d4a5f6c3ad08552fae1ae8303075a0c7242ec85d00a92fa62f88607132625dc5f3c59317cb02fc2d84adb894e11ec279484990922b6a5f1c4ad0ba12f863a089aa97bf0f044084bdd817e0c7a461c8e311850fc623a853309450fbe1f8806107dd2d164188bdb16661e3c5a24bdb9042207c33b8b7097b31bbc54a87ab15352dce2c38b7296670f9c5994bd78a7a14e43874bd397a62f56338879310392f4e5a5881d103e19cc5994bd1960614525e7c54300ce19cc3cf4bcd8a7e12725e5ca7b0bda29825e4cbc9147a17b451c4bc98be2180452f4bc78a7e128a5dacbb5178e27643a28a3e978f1d443a189e2978b025c04d8993133617b43754bc394c21cb45314bb5976a2a2a5ddcbb70f261e545dd4bc1805a00bc482874b177f1c4c48c4bbd976e1e443c78bbb95c2019c5dcc3e710412ede40e881f07ca2b825daca450e9627a25d9cbb114821d2c4f24bb18e621ccc4ec4ae18cd22b825d7c5630aae1f9a5d6c37b039a04d25d5c6030dd52ea61f1832e974f1a943714b098f662c225b4c1810a862da25d2c2f708b12e8e1ae87fc97430b441334b9f8fd22e7616387de973708cc1324b6f8ece1c3a5a1c4990b912c5e154806691d3249c5a188e906862e1447787f5100e2c5c48548e996860d0c4938b8511de03944738025004623a43f987ff12360c041a3834511e623fc41688371256248c19183ab076e23ec39b8903008e04d42218455074209a413381ef05920902474c927170a23bc47b87f50ffe23a44854b478ece1f2a5a1c927168e2d0c47b48e986f223a25a3cb47170a23bc1bc8b1711d323a45b74b178bfe2dba474c8e9003e035c58b832f17330aa41984b978cea208a5cac21517271ddc3884b9187620e4a5c7c5bd06652e361b78b5e967f0dbc59f4b49804e008c5a44b8b879a0cb25c4c36f05ee115a5c2cb85124e2e1e1ab87fc970b03ac5a34b83876e0e4a5c0c3d910452dfe0ab83a896fb1e2c0334b7b87c620825bcc7770fc52dde24c870e96eb1e3c3f44b738f161fa25b8c78f16d12dbe5ac890696db152427f4b6b859e022a5b4c79100cd2d9e24c871296cb12542df488191c622025b1c1a90839220e472888296c3140423c4b5f85ee117a5aec3d907452d6e195871496b3009c0118b5296af08543884b558936019a5a9c5930b652d461d88810969f1aa42888632969b123c2df4b4b8f2a019a5a4c64b0b6d2d1e3fa890a968b19d440e4b21804e008c5904b43804a008c5a0c30106412cfe17b8460967b144c3194b3b8cb218b259cc37d166f0bdc1334b358f121fa2599c3e500cd2cc610a832c965f123400e4b2d90a6050a595c63b10212ca6424889b04dd2c9e012802306412c9624c84f896471dfc40f48bf91c222fa590c5950b6516be2d7890691430f8c2304853910e214c450826e963f0f8c40f4b1d91be228258dc303076e0c7258cc6f50b3a1fc258bc5c30b8a0cbc0c38b158a7e019a589c3df00cd2c0e29a8b0296230c0418f842b020a0cea587c7130e2215043c68066961b1c4c388854109392c1e2b38b0696170a0c3b24b098f62022a583c2d301152c1629b8630960714dc40e4b0181de03b45624aff938a02fc4fd4afd816e16c257dc5ad15f311ec3874af7816e0c8257ac3a315e706a43164af182ae18b2577c0eb06752bb624085ac95d708a419c4ae9938a2b9e07585d295cb150c3ae4ae3817616c256ac00903fe2b52570c66700cd2b7e1ee8ad295bb1d7c3b282ad0a6e019a435c2cf03e5217e435884d80aa213442f4adb908e002256cc5130ec52b5e0048ad580aa211c471885c95a71e1c3c2806695a30f341d14acf8ed22b361e0880e959712e4564c50d08f12b1e3978a7a958b08b41178ac3801201dc42588e510d52b064358076957f11d43ae4abd86a228c255dc0d10b892ae61038330956f035c2e24ab586a21ff2559c2150e252ac64ff873514052ab65568aa8955f294c39a8a56955b2aac1aa8351042a275a555c343065a2aa61a5835113e12a965528aa7951a2a543968a9e954b2a94543873515152a9639787411525) (q (ReplayFast.packedGroup 6 0x198c35d868713f1106620d8085083133464f08a8114260b841ff8428999f132c2ac85670fc533361668286999719dc33a8066999319c43398066998f1a3c35f854b0ba13316031806507d9330e198832d03060372660ca19076228ba586cb0d197f00bc3894cbd8a7a162a65dc2090e2132e65d98a8896d700f45b54cb7807a0b3c11d4cb5805600bc2e24cb1941a282c5088cad8b2a2bb2654c2a507d932762f385c2992b1bbc5484c6382f218c262bc731148521a6471886898a311d428b4c4f8056060c5b84c41805600bc2e34c3197d226bc4cf8c3113461d0462b89aa98632fa461889ae985f0c0c18e4be9988226ac3f989a318a22fa462088a106d230bc32e899b0fe6172c04d8095126601f431a8ca9189d313609a8137015e04025f4c8a1185e0da4331898f0c6a19744cd8c41189a25fc5f48c4f989e262a626c8a1185e0da4331898f0cba266c34886350b26025c04a85b10ba61aec62680b7020a03940968976988330bc4148c40985f32b44d58369192a19644cd88a10c6a32742ff897713661a446318837185d327665689ab0c6a0da445087f3192a19644cd8cb11346172c655898b095a026c04c8097012a1a4465787e9106e261c38785bd0bae1aec07281b7193932c62e5899f13461cc46584cad9142172c3f98c95195a32ce4d18737196332ac4c54c798136025425384ad18f132b664a87f3134617ec39b898a992b1fcc4d186c30136025c02b805b0d0632b43758601131632544d18731133e026c04c87e9195f1ddc4d34cad91421fcc4d185cb01360254499807d0db220d44d58ca513163144654c4f909ee12342694ca58fe6268c64ac73713552de604d80990f562de2634c5fb1649313e4d58691188d22864c98c45132622843fe8c4f0d86026c04b805700b631a41ab868312ee17bc3754c4f8ffa313c4d5805700b631a41a886831076261a643cc95134522864c98c4f13561ff404c809706860d441a5898712fe20c44504c57990e315a64ac72f0e76267c4c585e518dd308e10a825e983b0dec22b44db81660e8a1b4c6c30136025c02b805b06d2136c4cf8c1d0cf61a04375882f192a308c4d54c1d995230743fb8992993307f41904c1d994a26bc64c866d1336265c343859b09b6267c1b4809b012a17442538747183932ae04d8095126601f427b84f90916134a654cca5135e268c26d8c30994b326465284db194226ac620c7f30136026403d807d18ae31043f44c098132025c6044ca1933e1fcc6504ca5994a329e3fa8992994b3264336899b132e1a2c41489ab06d218d42cd8c4713162cd4651c09b012a13da650c72d13453266361809b06d2025c02b805b0cfe1bac26d8635193226bc4d984db133e18d464fc7410e5e26ac4d18c9b1019327609789769937026c04c8767190e1f8a64cc9b3133e325e41a89ab18ab1da440644db86d2136c02b805b0d0231543fa89af0fee268c637c73b192d3156361809b06d2025c02b805b09b619fc375868118aa261c41d8839135631bc4d74c97964a262a62ac993132e1a642cd84db136618d430d813908423152637cc6f164b026c04a8b24966b129c2e844db89b62cd44d34c9590561baa59ac07d00b61dfc3ae851508ea1c3a26dc07b00fa2cd426d89af18971fcc3df44db966a01ec03e84db0efe1ef226dcb3513560da44cb809b012a312c4d184db131e16543a6898b09ee129c26189930d32174226dc6350cda266c3458c4709b5324e0fa871098972cd46254c918a2a1d8a59ac3690d86026c04b805700b61e244d387ab13462f144d78c91166a19ea648c82f0dd52f163c4809b013220a43f44b358e76136e387849913150da6361805700b6136c35986d906d2264c5e285e30bd626bc340898b0e8e267c59a8c80991f11ec2d64b358136026459a4c8d8efe269a645c26b07210da61b489af09b618144bb89971913166c642c69915cd319604c809706e62282625c73513552c0619d8b0106710da64cb869906d130662568bf886d31ff426d89970c6a0da4336898f06ae25dc301898b0b3616b426c85d086d30d0c26d86d900ae016c31a89b30d0217e4632897706d2261a26dc99700ae016c4cd867b0cfe30642f489930bfa262c31a859b0d0e174426d86b89833266c31a8c19135e17ec2f3898b1326166c3438c8518962f8c4d14c4b9896321e3d589a6990b1a1c62389aa9907166c3438ae6983325dc2dc899b0c6a1a2c60c85e5131631fc4bf8097188e1aec4d581b7130e20c41f18b3f0ea625ea60cc99b0d161fec4c986110b36026c04a8c190ba132063a689aa98ff0d8c3fe4c7d8bfa31ee39d898a982700640ab8c1298f313c44c54c7783ea1c4a556c34308ae2ab263ac4930e1d31ce04b809506f217fc6334c718ece1c42635c3b710211b0e63586c300fa01e435786590d6131be3a6898a98c7026c04c8c6298d731ac6224c6d8f7e1d7262ac07b00f2261c20e881107560ec462a4c6b8d861ff4634c097012a0d0c1a5835712fe25dc2f48c6781ae04da632c099012e30dc2304c638fd231863b3880c98bf0c0418e4c5d81a20cca614c38501ae0e2a361cc290d8626ac4d387790136026404a8c570f561fa44d18829106226bc4c387fd0e5e1cf41a1835d133e316e4bd897f18b308541344c57813602643f388170fc5312e04d809910521f9a361cc4b0d85) (ReplayFast.packedGroup 6 0x2c645808349137e31340238b2e9aab1ba437181cd0c1d34be3bc881e9a330f4c5b4846099bf337c6934d01838e118267dc5690ab61f9a677c7e10aba1fa2671c04709ed337e3978a58955f27d45578b2f8e6e28da557c3010fea181c52589bf08270d245774253882628dc5978a5304a61fcc52c874d155d33763a3874314b220dc52b4b2f931e242439b873b0e62295c52c8a5105ee0df441b845907a20f3c033879917ae1fa2557cd0114ad104e20982531a022abc52c8a570e8229445578ce314b12abe3f9841289b7011c09b4413931e242452984db165e0f341e883cf13ea019c2098a59155e1cbc17b858519be2942209c37d0826295c17b85850fd21dec52a44138fea292c4c68907129a1cb452884971a2a104c4034b2f89b6294c4c78909165e2964557872f05ee294422e8cef08b20dec67d4b2f86fa116417b8d1889b7294c129898f1212136c52c8aaf0e5e1f345288cf7165e0eac1e683d1079e27d40338301092e3572597ca5309b629643978a5104a62abc3e6894f131e2424387871119ba125c109806689b7294c129837d106e20e452b8a4f0e5a29443fa84db19e6292c175844d13ea1a443df87bb0aba159c59784f704b20e843ab8710965f0c0430389bf069203ac2eb871d0679094e5978253146e34bc52987f314b21d1c5288ce399ee338a697c98f12121cdc39d873114ae296452882f70fc20df43cc83d108b1094e12983cd13ea355417b8d2f0fe6310c52c4d5584a60f4c52d83cf131e24241e8806707562cbc6948a571a5e1fcc52c874114a2125c3878d4f8ece203a697ca57079e263c48483d100ce0f344fa8b2f131a241c4a68a53155e1cb452c8a5106fa1fd424b8d15100e292c209c713137e18040fa8413149d094e597894f131e242469782f705d60bc452b8d1907460e843f98a590e8229441298287046a082439587130982125c045814700cd34664c78aaf14b20df468a88070c023462697cb2f1ac9338e3fe8a58965f338c17b8a571a5e2cbc51b874d1aad2cbe6a78a5919c60bdc52b874114a234bc484894f089a0bc4175898f07460e846aa88331ac20a1c5978209092e1c4a6aac94f131e242441e8d5f14a9353e3f98d2f99c6113417b8a5705e2294c55787370e5a296451b8a51105a20e452d8a4f14aa253c4c789091ab2019c66e87671ac533d63ac863099bb1c3c388848d0412337400e4ce399ea29646718a370e8e349e52887fd19ef0d0c1a58d2699c733d44c7890919ee0f44224844f079e019c6718a5914ae1d046978a5099ef33d452c8d671ade20ec4a7898f121235541d083a308ae33dc6a78175046e08d43f18d491a8135be67a8a59180e35ba597c0670f3a052c3878b2f0e2135be67a8a5914ae1d045288cf3188627d26b6c2130e21359e67a8a59180e294c3978a5108ae2abc4a7898f121229543bb83a10eba1f8c140827b0aae161404581bd00cd357638b81f5063933d641b8a5719ea28dc39b8d669a5f356452a4cf5906e295c26d8a510e5a359a26dc82d14b6263c48484db07560f441e7880f00ce1d9c66d44db86fa1fd44a784db0ffe33d2129cb7d05060bc41758d2f07463574395878104a6019c6b5c17508b535a61d5880e9acf1fcc5294d6588b20df46038a5899ef099c0238cf69a9f0bdc2bf84571a9e08dc39584e504cd358e406863b149a053c1d14d619aba1e0403383a30742052c1418759003a34bc24684789abf1dfc6aec3a10e220a0c126872b1a5f130425e8d2e9ab7125c38b4d598f021d74299870e9aaf1fcc52c4d5586f60dbc4fa8d5398fe26fa6a8c17b0745353e0458197074535360d183a29a97161c3744b69903e2da44104d498ef61df40334d4795a6207a6a2c27b074121a643480769a8714143ae4d4185420a1a69fc6511a7b0f2440840bd817a0f2418f4d3b82e20c7a697cd2f011534e63158a4c9a6f07bc1d04d2f9a5e0e8a69ac5670abe1d72432c05511a62192699c6990b361742698c1850dc934be0a8801c9a5b18ec5264d2b8dbe1fa2694c7e10a7a1f9a693ccf313e934960ce845e9a470c040758349067934860e5845c9a3f1bbc528484b9096002267dccfb08b922de47088b69a3b0eac1d04d1b8fde2b9a68cccfb08b5345e1e9881e9a2b181c4034d13816205dc0704d1183de087a67fc047025933d667989f5060220e44c78cf5137e33dc1a48cfe99eb33cc4a78909008e04cc686826902fa113c10480e1003233d2687c1f10741104e1a480eb0d220c04190833d0676175c58c80b9082612cc5624cf599ea0072686c0470c0e04d2685c63b1019342631a86ba9a0f03ac4df4d0584460982681c04709f1136e22b84db03320402680c7ab14a933fe4c7890907560f4c1e883cf063a296c03381f5092e203c3b3871699fb160c3724cfb99da0e8a67cc283074133de1d18ced08ad33d605883a299e708545c54cf1869627d2677c5890396337a676c19702ea0742675c1c502aa06aa597c209165d33a6287847899cf166c5264ce5907616243f34ce3931e242422f845710620eac1e883cf14b6203c03387670b0a1f8a670c77b0eb9337e3cc87e899bb052c1d14cdb892e1c3a5bec3a9074205e456e47998f1a2df23cbc79700ca1e6245dc8e311753366184840b0725335e03180610f353356331882119a718b431582ad02f22c0c033441b8c6a))) (q (q (ReplayFast.packedGroup 6 0x2ec1d9884910ba36fe3248dbd890616b26ddc7331529231e27f884f118d36de6d68db114b2249c54189eb12da2a3453b8a1d14d2281431b85950606258c3f88db7182d36e64ea8749142936de37886f30c361aec0508165017e212409e8889037136d64418ac0913b227427f4db39b660d9c1ae89d29b67275c1b089f09b631ff46d7c3550696274a4b1c3ad12c536b66d58a6d0d32297a6d5c68b0d2229726d4c3090671369e541863b14ed36962ad856509ed368e1418b7c9b4315cc2b7885e9b3f174c07589ca9b3b13a43f14d9b81b20f841974d9981d6175a6cbc35706aa26d26cac5bd08ea18c26c9c2cd05a207ca6c8c2831a921d7a6c7cd490eb9363604485610eca255c1424d8b8aca158423c4d89834e03fa6c3c1b70d7936162b284d29b0729fc31d8a729b03068c0ac4d7f80fa01e43574d6f9ade2a6265fc02d197d35f650b830908160e426bdc5690f7e35e604286ae9aef00b401583309aeb069c0804d738e8a1d3c546404d812a01326b8c34d069e26d26b7c7691511359e49489af00cd35964f58a1d140a2f4c5464d6181d6270a4a1c9431ac220326b1c5c5030a16fa4b9c6c30cc225ca6b0c80f076e27ec31d89f89abf0bec1538d5d85361d7a693c475091e31324b7c01712dd3466635880d0ed227f2688c5cf067931363ae89570f41254e0f7895297a707f458d49738c4619944ab806692df03444b5c331065e0aa410d49678a26142c311849f0b7d250e4a1880c92c70c0c1ac81fd0639257e1fd834d0851256e289847892af1d74150876492a70a7410c494f86120fec1a68aea928f2afc24d85150eb9250e509863b142124fe4198bd2803b249400e493b921a251a49bc909128524ce480893e925b24b449d4931922a24da475c9291265239e490893091cb241447348e391f22392470c8f111c5237e48e88e091b3246446f48d791ea236246ac8fd11ad234e48888d4919323b446948b391d6232201cc0290071007e00f88b2929700b4688408b85823132026c029009901260148048809700a40254043811a010a022c08d0089010e0188042808b00c40224015802a022a009c01301150046008808a803b25ac00e494792a600724a1c94f003924fe4a3801c927725cc00e493792b60072499c96f003924c64b3801c91cf252c00e48e5927e0072471c937003923864b1801c91bf257c00e48d99276007246bc943003923564ab801c91a724cc00e48c992620072040c081003901fe03f801c807f00fc00e403d807a007201cc039003922ce473801c8107020c00e403b8076007202ac8b300a90026459800890ab234c42a487791a621da03bc8df00ed215e46f885690a3237c42848c591be2322454c8df1151213e470884e91232384448487d91c221f2439c8e110e5216e470885a913b2394462489b91ca2272438c8e510e11be647186f8912b238c44d487991c62252436c8e310f11be646a86f890cf236437c486391ae1be203bc86d00ed0156433805490c3218402a485790c60152004c8570011215642a800890a32144004484f909e0022588c34916212b1601a8ac496d3025c5b44ccf807e333a5dec8311779211e0128846995717ec6554d1787023452686c3811a1903c601980f085c7024417141b9811e06e20ddc08f0375031601180c4840300941004203804a080a118c035046112d601b84b4896f00dc25b4487804e121a242c0270909010e01080428aef024c2bb404580420112061c0230185344614e8d109a2720b468b4cf786e62e2a626c099189933ce1b78cf298cb20b46324cbd813632f25e6c02f17992f1e0178bc68b23026c2c844d3807e134a265c03f0995133e01f84ce89a300fc26844cd807e1332250c02f0941013601c804c8b17026c2c5458f8136163a2c6c09b0b19036e01580da81bf00ac06f40dd80560372070c02b01c10bee04c82fa85f3026417c42ff81320bfa0e7c097039d075604b81d4809300e402441d7812e075a025c0390095074604b81d0960f00fc58340fb807603ea07fc03b01fd03f601d80fc847f00f411f423b807a08ea080c03b02011276017849c81c700ac07142fd81320bf2110c02d0441074e04b81d2847b00f411e4241807a0902251c02f0945127e017849e894b00bc252421f805a087a10dc02d04350876016821c843300b410c4ced812e33b266fc02b1a2531462998c5087e300bc1f84cdd840e084414348478dde1bd437b80090406211c471888e989b0a6c17e4b618f021c42584c1b706b610aa557c1870d0601941fb4253955e29646038d2705ee263c484825314b610e64188d1884a7349c17b8253129e263c20a84170116337c5298b0908721f843f38baf19f61d9c2c08c4d149d10e666f8a5304a62abc52c894f131e105420b808b121210e43fe834b06ae33dc4fa89bf14a22e2c19780c919ba081c10880d3003a28dc03384bd09122d826abc0470269337e5578cdf14b1349e52b8aaf14b21d046934d398a2218aa557c253129e263c20a8417011624241be87f3155e0bdc41b8baf19de201c3b38cfb1a32296c6268a4f0c0a1804025826704d207b41204c4d901a18d431d8d38955f295c626825307f21fcc529837d0e5a29446798aaf100d313612983f90fe6294c3fa8a4b06fa253c4c78415082e022c2a3898d120e25343ff84430e5a294467989f50602) (ReplayFast.packedGroup 6 0x3016714841b0606394c65a83610e922a3c4cf8919151237d451583ff180932d665a87f5151938962148c2f048a36a265ac9630e8a1d2c7288e250fea32d2729ce290836278c3fa89eb0e5e1fdc4f24e518fea2a8a65ac5e5196a26bc5198b45153d393e4d0896110bd39363a98a3e9c8b1c447228a289c9716843f84e49875a0c7a722c1f517d538a66e8841b1c8a281c4f687f71c51391672288f912fe24445004e478c7215c62b886b89c8b39141ff8ba3075a27ac71f83590f12324c6174e459b62383a721c7130e1e0aac10c4e4197ae162a71fc9eb1c0a2a7a71ec2e1085138967128a209c770ecc70ac1fb063922d645d88b49ba31fd420d49118efe2444665881c97a32a642ba8a4292231e5440f82a9053e1c543af87630926158c5e8441b9b5a106c37d89111ba2296c53c8a85140e25c44958a6b0c6e0c0c6f6c5931bda1fc26e8ce151ba229a44ee8e0913ed374671b8a011b5a385471b8a7314fe0c0c37d859b0fe2174401b8e3b0ffa0d844ed88f31ba138ee01b8a59124e374631b8dd09c731dfc3ae881d103e2c0c71a4e159c2a38dc5324e159c6e280471b8a731c2a29fa63bc47b18ed385671b8e151c46279a71bc77f103a207c387853f1c6b061c33d4e159b5a3852719c85110fd38562cd87fb0df617442e988e90fe600dc1818a530c6e3852718cbe3147938be05f8e2d8c6e16c270acdd10fe1244620d8e151222281c715ce2713d938a67118a969c4f3804711c40b068e37de1148da89b972f8c52449119222274c6e589f107fe1fcc4ff822906120d3419c4911871a24444f08df714520eb41ac8c2f19a2385e0fa8e1c9bef266c48a8df69c0b0b841ac842898a70dfc4034911860636b448889dd18a6385c5124c539326243470249118606169462989df1222289c6fcc3ff06b2058e1d6831f07262c242158163014206340a180c5132f21cc4424911932e24446fc4dfd88160cea629c3030b4a166c62988f3127237f44eb83ff075a1fc42e8839107262c2423781e9027604fc424886f018a38861a2831e9bfb23d44bd8dfc98a7166c18185a518a60ffc1ac83ad0fe230bc18f85d10ba60e4c584802503ee027c01b846f0276375a629ce271c461fcc3c4870f0932124c71084cf0e7e314a713c59b0ba2129c3a88c539c4e2884517849918a5389e71285fb18d2126440384f506fe0122712ca43120a262c6fa4e23953228c44d589251be9388648e89a3145a37d45484e1d8f121c4270ace151c3a28146e58e0c9c3b387470fcdb113d5387670f8e1d1961387e7048a829c3b382418185a51c1e0ffc1ac83ad16120c7c1c98391185e10a409d813f03ba07ec16c8e1b818a2ca44374e1981aa17226f5c49308f132c67048a7688370e34658841b151e278c4fe83031bd628ac70bc3ff06b230161d68c05185d37ae48c899f1bea2a2220dc38d1962106c6f58e15940e384e5518e0b9c1227b26f5ce0b1bd538462cd87f09c1f381c5194e0b9c1625ec47a89eb13ce37d4706cdb30ff9382e4b18e0b1c1228ca705ce071c130d843fe4e07925226bc6fa8a9a883736b420d890d14d627744c989f712c62894702cdf514c9106e20d891113be265c4fc8a7912c6289c6fccdf514e5375e062885110e9106e20d8df89b9725fc47c8dd68837166c6e589d3140e106c6e14dd79bea280220dc97d127a25fc47b88f90b361bc43798a011bea27c46eb86350836332c30c86b90c3606d4144851d1c0704fc56b4dd7903a1de43a28a029b97166c1818dd71b9537f66fa89e69baf0c0c2cd87fb1bfa1fc437986f10dde166c2e885d30c361864474813f1bad37f62cd85a51bf637f42e94e018fe62a5a6ffc3ab068e30ba6fec7fb11d207f4181859b0c7a18e41a38ae701da30bc19080c5076621cc4304dfb8126023c35f4df9950a24544cd89e113f6258c5148df794fe37d66ea86770cea37ce5698b33103d377e30d8ddf0c3137c618087f0918b221c46284fe9bdf265c00a80110026234a6f6c5d11ba3374435c4deb93a637a63a48a049bcf2a546f2c74913c9378e2438de1801222e26e8c46f0a9616c42d680bb09ae14946e84dc386121fc26dbc3030fe132c66db8dad1b86284c50688fb128228544f78a11141e18dc2ca8cb10b5a305c30d861909aa11fc06080bb1bbf17442e98dd903261fc40a083051bbb213c4424ddb831e029c0b181409b8736b46e189f513f627f447b893d13f227dc31b85950b5a186c30c8481090611fc09f85d10a9e37643f8830f118d376637786f31b91370e1818dad1b8629444ed8a4b14b6258c5118a4d0b36241c484898f0fe21bbc37886f314aa375431a861b0c3204fc2e88dd78e9637226eac81d10420f9c5694dc3860636b46e1891712ba29ec5308a6f1b8f18dc2cd87f10b5a305c30c84690176147c2e88dc70a9e374624388b51176212437b84b69b8f174426b86b89b87371c6e14dcb8fe21bbc3f989e49b8f16546d68dc71b9637426e9cb0308f2150429f881c9ba30c0c3f886ef0fe629f2460c6f30de21bbc01b85ad182e120405d88c09b9f06e46e6c8571119372e31b859506061fc459085ad182e186437786f10de6120405d85d11b9300dc2a788c1896e00244604dc78b2a0c0c3f886ef1b8b1fcc5314dc394da277c52e83470b2607f44ca8955121e370618187f1064230bc37886f30182)) (q (ReplayFast.packedGroup 6 0x184c69f8e951d4334fc18183b718d6193c71d8ea1164e30bc1c9839103ee37ec4328ea89d430c0c3488b271d421fd44c84ea19a7e3a8274ac61306060edc635864f1c763a547534ea99cf6228c7524ea7964e30bc1c9839110ba07dc73d88951d4b01c41374ea38ffa25b2750c69706060edc635864f1cf60e4a2b8c64f0ae13a7e0ee828d04dd3a7605b83229d370bd43f44e998bce17fc4e04b85804600845c2810e9d2f126438b4e958ffa26b2749c4990b7d3a460fb8ad69d1f167c05385d29d1b124c2df4e7b860638ec18f88570142221c0a14e558372331a594c30307660edc2058e7f1226266472a8e7b00e21fd452f8593165139ee4f086131cf52ca63f88c6b101e0e44329865503d20a3c5944e7b922626641a38303076e395c71d8c6b0726194c73d8e879102217273fc64b18d5214e73d81f710a539ee1818e57063e02ec0a1447d8d36174220dc86908fa2b021d9c41b0766281c4e98e7f140a39ec7438e8b93fa1ccc744c7f313fd3a1e47c897f1d0a0eac5dd89f1069a10a41248da89d0b208440f879515c13a0e34887f513ed39fe50389d30e9239fa740c09f067539fe4bf88f913fa2eec7064e7b87fe39ec4f8447d90ba11f44254e7d8de61bc44254e7b92fe23e46c08a0091071a4461243b388360ecc54289e1110628a41d6835912c630bc53d81f50e221dfc53f4883933624546c08a7e87670ecc4414e798d223082738c1f10509318e4278193110a050a441c9ed068e27b43fe8e2715450ece63183b308351dae3bf87108b570eb458443b391060ecc2d589eb0ed636ca2d5c3b311060d841ac8a33135e24a47388bb715a62a6a1d9c88307661dac3fe8e790b5539de3fb8a948b5739dc4d6896d135e24a449383031b8216ac1904e7983fa1ff473bc929135e2eec54645ab8fd616ac3858767176d0ece44186131b6a0eca571c59915c511f62cb847d0b5939d623d87149b6b22a43fe8a32915338ec72b830307fe0eb4297842907260e44617831f05b236d21d9c3b313ad220e45483471105399e3fa8a649cc704e43164e5f8e2e246266ac7f514cd30262c985d1006e37b2441c8a91cbe1a444418c2f07560eb4410881f17d2398c73a8c2f0756207c1d6882117d2399c7314883915207f472f86910d2a1a5c3428303110639cc66a8be910420eac6044e718cd22ee266acbbb1ce1220e72b81fb03ee0c0c3098cd5081a0ffc4808987130a25145608cd31cc6207c1d58883063d335672b81fd0c2639dc66a8901130e398c6694cd5875a10ac214808f05c233544ae878912d139de72b83030c26207c1d5831f072602ec05f8143110a21f4736c0f10675397e4548303164e397c037840f0a5e39b461783ab1042207c31a8be91cc6399c6f68e759ce22eec739c7f5121939c63fa8a609cdb103c1234b299652217272fc40b1152397c1d58247185d397e30988a91cbe0c0c410881f17d219a47318247064202fc7338e6d1cdf00b40178bbe923b388c48e4e6d96e22eec5da89c71cd70dfc68a4e678e8a1ccc7338bbd1cd31fcc48e4e678fe62a4a732cdfb1b9e1aea123c2471b51398e3348e6192022b4c5174e5f9cae0c0c1ff83ad085230bc18f839307220b6416e81f701762cb272ec6910fea277272cc2790ebd22a63b589d7068a0ece1d683ff127223cc4bc8613185e14bc1d984fc8ed723d44bd8e588a5f0eb40d8842a87670ecc47a897b060607fc14689e307222eec1ff89d689fb395c18183ff075a33542148393072230bc18f8075014207740a18885110e224442788a910ae080c23f82e30c9213f43b585730a5d396e2c987f09cb336044f34e5786060ed4715c0c1063d36d605d81dd1659335618183ff075a0e4c1c8831f085202840a182b31b69318e20d8cd518c6384a707c19d08b9226e00a80110079220e441889b04de0e5405081429be71e0c38a4c639be6318c715836106b2383a715cc630cc620841d58c410c26058c3fe8a33185e26bc5dd81fd1519318e3318821103a31041c6897b13d6334c3fe8db307ce2ccc58185410c62318c2e34cd5883633547154df98fea29aa0b1c30307fe058a66accd51be737cc4ed4cd39042334c40e4df39212263c18186131be629445dd8df9144537ce484898f12c6288c52a8d819baa199c3348df299ab0c0c1c68c050fea3602602c663104220741568c4119aa30143bf879300ce05e40c186310b8e37462b08c509b03198c410881d055a0eac1c680571afe0fb4604c62d181204e41c94c058cc6208440e82ad18823354602818300ce2c0c3188c6381623602602c2ad0cc631042e185c70bf6150424f806708ea318a20dc41b180a1fd46d88a04918f18dc2ca87f10b5a1bc4379861b0c321ae4241813f0a92231a602cc051ba239565418e0913c1394631f8dbc9c7311ec2d94dc183fa37026f4c6370b2a2f92602cc05083637a47288e389ca71934324884c9c770c0c71d4e519c1237a271cce391ca12ff60fb81fb17f938e6181838d0fea2964493896d14ee165431b868b0fe22f9430d8619027604fc09e84fb16da2a3454d8e390efe207c40e8763030e0a7c166867b050a14fc0f7871496db11c44b186f31096002444588cb03721af428e8b6c9c6f165c2cc88489c5338dc52a4e1f8b2a18dc5764de98fea387a602ce29083630144e989fd0fea37a265ac5a3109d) (ReplayFast.packedGroup 6 0x258c54583910c3209ac54c84fb0efe1d8a16cc6130b4e0b6474a8a231cee0d1c70c8e571c7625144c288ff060613547118a2d0fee22f4512485388de12da16cc30314ae28c41ff83ad06b214bc2148c2f07260e4471d82d910a5169e181835f1c162ca45f58a230b4e39de3488d678fea28922d3c0bf06be2c9c4a289850642359c0fe8a2b063e0eac2d38be50c6a34ec5174e0b97d628c26e0c1b91c4e16940dc8105105a20a46e08e0b1cee3a561ff8e05875a381273bc82d1cab388c729c7f31459391637787f09c170c0c51883ff075a0d642158429063e30bc1c983911c7606d416c80a11c15370608281b9105220b40818beb130e01245f58a311b8238663a88a209b8317ec5f58dc09c2f06bc42f4dc194621d14515849909f21c3c27a853d1b6b15642c74bfd8bf63a4a446c88d0c5506e60dc8db113d60d1c5fe4cb18eee1c3a5feca8313d62ff47588a7697fb34fc2058e94837304140dc8a8513c22a0c3a4874f14f62a043c488311c8906e66d889eb068e06e2454c71510ef254c3b1441b92a61c420dcc8771b6229644b68927154627ac1818e57037232c453b85950c6e37a43f886190c3613ec09f813d16da2a6c546877f0ec6254c64787148373041443b8db113d62a8c52c81b9135a25b449386950d2e395c71d830308160ce411282271582394c571841a837327ac0dc8e168b4f2ff42d385730d7106e64f58a590c2636d44188a9f1cae0c0c70c8a5913d6184c4548e571c7626b449383031b82291c62385751ca61afc44581b9081e384e0c7833a9b831c6430988a91cae38ec4d6896d124e0c0c26a87f714d222f62c98dc10b2617446f687f11ca611bc44588bd1c2612da70cc9ad12da249c05f832103ea07f45468d6708f63b5c38a4d678b6e16cc3248bfc90ef21dc6b38aa29c2f388c54a4e0b83ee386a6b3c9eb020a359c4188a33075a0d644b18c2f1c2e2a326b3ce0b139e27ac0828d67153d18f631e8ed29c2701cc72a4dcd8d761ae40c781b90ae637326b3c7511ae6291c24c87130bfa1c3c15588170f2638646b34e0b820a2fac5198831153e27ac3a88d73148e126476b870e97d70ffc2d548779c16384c63f8e770b4a041470489df1daa21da455c73513c921de18189e91062275c6d983ff075a2fac1c9839108520c7c148813b027e0acc17180c510ee22aa76ac8f512f61d343a089d913c617f424c87130e1e0aac40b87931c32019a73bce091369384e70986130b4a0c0c08286631daa27ac73b89cf1dba28cc4188a9f068e3b6c2fe85c31d2602dc64c8a8c9dbb0d640b14ed98aea311c0b686be9cef041476a89eb1db2388c73b4edb8ea2291a76cc1051daa27ac1af830314d2102c5774ed78efe2a6a76ac6631c1231fc4da8ba313ae20c44f4874d0e82276476389e29da704ec30d4ecd8c3614843104ec986060c8c0628007027e13fc310488d834618c203bc1b900ee223275ec4fb0eb93a0e0bb80b101b50ed618183b499631a2c65889de9a771dfc41143b5876a34ea5f8c77f0e292ca618183b517e10ece135875e820b0ecc59489d313f63b244fc863b1d0604144fa89d3071a281475e89429d932ca41d9810513ea25f447b89fb13a6184c7648e830c9e1944184840b1da2217444088951d9a0d4c19d8da91d5a0894113826f072d3b36184840b1da226dc2ff8ecc9da30ee4407828f07213b364db840b0ca2193c4be88f710ba2204403830906860dfc19d89f11d5a2e42741c811101a2d441dc83bb1d063b343fa89f71d9f102c184835315dd3b364be88f70fea27dc3f98309081627fc114834101de1aec35c81b90a4e37326fec3091bf93b2e1ff8ec09d932ca41d9810513ea274c5028ecb0c6a3b244db836b86d61ff2764ca0513a61d243a98ec89d9728144e9880d1d7b1d9c75e4ec993fa27cc763c5fd1d253af63a4875313fa2ddc4f9410593a604141a98ec7140a04144fd864b12fa23dc4e9834d102220341dc83bb1d793b1e6d781049d8b14c42c54ec187623afe0db842a820b27ec4e987fd140a102c325897d127a23dc408880d07720eec75f8ec10d761ae4293885d06120cec6d48105044a38dc2d84ec392fe004400a801311c53b063fe8a051d0627ea75fc64b10220eec1dc8b51101a25f447b8ebd8fea27dc34885931836174c35d852b10ae22340c781b89d6b1cf44ff4b2996520ecc75e83471d6934b63258d2c9d6b2ca41d98eb51d7b278475889de9d6b2ca41d98eb5076e30bc5e981f514f63aee1c68c7112853ae63fa8dac9d6f19046354eb596520ecc2058eb10ffa29dc7588ea09d67060409b4eb18c7631aa497c4ff1196015449780089d5b064c05381429b2b0aec1374b299652184c1d98d9513c2102c1a38ea79332244c752c303076e31ac407852d1c76234632b81690725195e32b885711a13656594861306060ecc1db840b1d4e276c4bc88f31d4a31ac69f880f07260e4431a864f027209ac147886110e6224475689eb1b2a3aae1a489b49b2b17fc2e185bf0fe61fd46ca80b7019618b431888d71d560c8a756c3631d593abe00988d69d5b0a3c75780c5064607747564eaf800a02841918ead8e0e080a752c8f312f20c0c1db8d3f185e0c7c635839307220a340ee80a10c9e219442b88a3110e3a940a14ea7868e3a9a755c56103ea1abc0f98085047d3aa600988ea9d4f)))) (q (q (ReplayFast.packedGroup 6 0x12544634f038026005401d4f01839a04da5d3c581174d3bfe24d870e9dfb1e2440e4efb8d322982704c5870dd937062ca861a8c2b20bc410441b820a106c43689e9081618544798979076e0c0c635880f1dae0e441c986410ca619543b3876910ae21946e089e28c2b23cc4bc86b31df627ac30a89db127223cc4bc83b7060631ac4078ed707220e4c31a81690eda1da432b885710ca218430b813f10ea224c3f881e90406213c58d832308de02dc7048c9d020e175c4ee4efb91e625e435983b7060631ac4078ed707220e4c3b6876902d2215c432865710ea224c30b87f103d2080c18e832306c638226b2c4ab0ba12ca63a089e283bf077c101486d88362ca44364615876e0c0c635880f1dae18541c9876d02d2195a594c3b7060635942058b2918d6203c76b839107261db40b48efd068e3bea77ec06900d601b471187f31c9d3bee18183b7163607dc0b48b2910ca228c13782b91b5135961db8303124626a42058c6b101e3b441c9834702d214b443288db17a61dd230ac3b70c2913f643284fc90db106c1db886d101e1d9c1a3838d16361d3c0fa87111ac93be62e1863518d5382609f813b018921b654f824786c22c6c205824688370414704841b10da27b2736c1cd0dcd21b61818ef913ae0eb443686050bee26d44ed888986b62f72436cef913ae0eb41ff830307261acc1a2831f08563bec05b81650142063471f89db017e06ec444886d1cd93bee4f48ef913ae0eb41ff830307260e4449c86b3063e30bc2158429016e059405081dd051a063416d8e3f13b6164c05f87f10376211c4448879046230ca77cc82b11ea25ec77789e69def164c4ed4ef5855a0fb2778c6590b85247634c8e668837382448e841a997f11dc2af84ca883732fc20d4e558ce62082713c6e70dda156c2c64cbf9d2a395220dc41b1461247670481051c4e247465f8bb49c1b0dfc4e54cbf9c1a1fcc65f4e0d90723b9c3bf8be91039247641c86010fe61b0c48e8eef197f388c5484bb9907218043618cbf127e19cc5dc4e099c1227ac7068e0913da04144f3883311ea25ec777cdd50ce63bc25a5c793169524867738a7312422eea773cee70efe00b401787148d871b0c7774ef3805600bc484866d0b911b0e04b809b0d861bb271fc66d0b8538267048e3e9de337546a383e519913bbe04b809b0dd53bb63968a529dd719b44104ebb806e00cc2ea4e8995161ccc5494e099d76382474481050e9e26bc4948d731dce2a6a774c055119d3b9e59183e7127d3b963a98a449d77041475d8e3f9c12102c3a78e3e9da7258c5374e099c122a7a75dc8331d113a2e2fa86591d2538fe51983ad1c7d3a26551874f15410416082813d1da63aec744883713e20ec44fd89d316a2203c31a864b0ece27d474589f31dc626dc2ff85bf0b86032c06a897f11f21d2c4fe87110926126c471820d00cd3b8e1b28eca9d1720dc4f88b510c9627d431a8bfd1d153b8676b8edd10ba193c76fc76d10193b763288edb87762042744c13d14063a2475d4e178aea311c2b886bf0ca2385a76bc3b91dab1dbc4074ed3827a04145038ebb1052280c744c9d30e723a22764c3651d7f06dc2174ebb827a28146d7813d0ffa2812753c5bf1d4b11d4750c533093d3a763168e830b8d39ee1ff8ebe9cef08343884e7584de0e4272ec6350b85216e42d88609caf06dc0624e3b83ea39d2712c5950b59386e09c83949c3312a45b64e0b8932231e2f285be837317a42e141638cc6170a09ec105037204f4489899913c2058c54288c7106e28a41ff8e0b149e0d641db83031cae31ac1c9842b0c82194c0c68e7a8c2b18546354e0b8b4a0d641ff89991226258c53d8b1b1d4a07d43098eba918f04f408281b902c62a144f08a810816231c52783b71332244c1818c6b101e0e4c1c88ed10c82194c32a87670ed2215c4328a7b1b83221c451871103ea0c8c05d85a902861fc40388cd183d209ba463c347118e169475386131d71185618186150725231e2d283b71332244c1818c6b101e3b441c983910ece1db43b481690cae2184432805514f6185c43988a311961fc40f4826f00ea1c440fa8b1b06be3b220b1c9e1071a20b44148a29075a0d64668413d827a231c0b18e7f13b5058e463813d037204142058eb11b8227a441b89d70b4a058a6e0ceb113be23cc4bc83b7060631ac69f880f07260e4476886350c9e1d9c3b4813904d6218442b886513ce224444388a30ebe18b431885631b82050c00280a104060c8a6e0c18b00e21abc1378c9d03ba3a72463c13d0372102c75888c69b4312642e24b6d8b3a1742594c023004a0c8a463c3471d4122f60498da08b4f21940fe84fd91b61dd209ec1b9020a04f44f685a713b6397441689d7075a0ffc49c88f306060e4413584fd13be165431b861909f6279c3b1877f118e278a27ec9d7127223cc4bc8613068a0c0c1d683ff072230bc297828d09f9169e2d2813d020a06e44f6882d13ae2fac2d389df06060eb41ff8393027e04ec1c88345186630bc18f82b903c20a3470d45a78b4a184c0b1c34502c504f60dc81051b8204f4713441b86b20ffc1d68e2485b3164c2e8413d905a20a416c85a71d2a0c0c5118a2711fe251434585950c6e1fc45f2863d0c32186c27d813f027a2db45178a2b0efe106c3b145a78606295c53a8a310d16165431b83ff075a) (q (ReplayFast.packedGroup 6 0x7247ac59b0d32174a478c59b0d0e174a3e3c64b18350af62c985d4856b18ac014c5690eb9003615e800c801f078c0ed831c801b0ad4214400b801e003400580291eca23aa2a6c30d0b321fc202ec6c10a9a15da016c09f15ad00ae3e384308053017401488f9005600b4471c80306610176005800d001e00a447c805d06122354471892d005600b44788333188230da478c00b001a003c01488f900ba0c2446a88e3125a00ac0168333075623c400e8e5f101d23c601488f9005600b4198800b001a003c7b2892906ee23f446b48e3805600b4124c3d906650476075833e80bb242402e802911f20d0c6bb405f8c82204202ec339005223e44718901005600b419983ab049100be2ca86410b6100a64718901080a3d441808915005e23c44718901023a017c202834500ba00ac014833b01ca04b40d68ba503a504764718901068a003c006800b1ee200bc08e88f080bf238c480840506020d1402f82230671017e482819b005e23c4014802b034a04b404288e300be23d45d182f891eb24140cd802f11e200a401581a5025e23d4096490591c624547a7802f11e2017401580290016074c080841d025e04b416282cf11eb2f0447a89049783238c01788f1062600a401686071da923d601788f1178223d45d1c38117452f0626a8bc09ea3245401788f10602238c480834500ba00ac014833b01ca3d440974e15877a3852148c3bd063a0a442144f51835a074c0cd8ba5832e2e92124c24908512e964718901068a003c006800b08562fb41d58ba49e9f238c4808345001e003400587f51ee13c062f485c49de7039419d4ed584c60e125dfc89104052456005800f001a245449d87f50fee2efc4754e9185a61072734c3c1080a0c041a2831d067209147344e6f8c822f7a48ac8e312021014007800d001600bc4788ba30b96181448a838111ae0c041a287f315d6237a734c3c10851100e1808345080603bc19d41fb83f63a42715c3bf1c55092616b8223005200b41248f5c9747003c006800b11d6238c5d1890097db0d141fd8bec974b0e8c46a4915805600a40058133026e24360cc8100805f003c006800b005e31fc475490991c61014480402f91c6240420288e31202002c006800f121224b41e0802f16122452484c00f001a002c7b1802f122a003c006800b121224dc5d28c8311a5242607588e3120204360db8345017e0432017c30111c624041a2802f1de602fc18f802f1de602fc47189011ec239a2017c30111c624041a2800f001a002c49683c1005e17dc484402f80160034007892d0fea2434017802b1cde18d45f385c5126d39be471890107820c041a2802f00561724484cbdd121139a6007800d00160eac1e0892d10562082471c8e31cdd249641b880691c7238c4948e690e5a249439988f506fa3d42471c8e3005600b462188f9079a0cca739c3c71da931066208914974b00bc0158f52923304e41d148ed90622e92471cf0111da003c006800b11d6238c49648fd805e00a47a78bc091c70034005800f1ece310c47148ed91da23f41848e730b362462476c00b001a003c780892d105a23b44698c05121223f41848e730b262466017800f001a002c01687f30e26237c72289189ee7102c7b6c30915dd3d8e3fa893a9de7003c006800b126e17dc7794f0191fa3db47808f6311f13d967b287fc9edf194c4064f01801e00340058f011ede3dc63fe88ea9edf3c042058309001e00340058f6f0bda18144868aef11c13dbe41c840b100e003c006800b06fe238478083090fea2bbc4864f01805600a41a18349069623c449486051e013db647e800f001a002c48a8f6311c631046354f638056003c006800b005a3d8c1988c0711d53dae21d86e6916303bc2e943cb90ae22c41e54bbf91be00bc016872f177d3c4605f8f109ec700ac0168f629ed30f4c1d04f67805600b41f183329ecb0d0c1a58d7711f13d8e1b983308a5f0f341d043fd87fa14ba7b0c00f001a002c31a865d11a63d7e2ca85b082d710bc0b584289ebb098c47a4d09835a34226b2c69b1ac93d6e11b8f5985d60b527abc687188d397e017802d1cbd3d56140875e9883003c006800b0c6a192c62089369ea7198c2e34701901a1fc438085ac9ea300a40168f4a9e9f162427c4f4d8352068c1d24f4b85ee09a27a4c6f10de621227a3c74511ad257e170895e9e8b237c39b801c9e8704dc099819903a53cfe3bc875c9b6b13d46da84f88257120c23f8ad6823b04740958f3e9cbf1d9c3b48e5e9e8315843184f3f805600a4007800d001604bc096860707022f0446b4f3d8bc6170a79dc7830f02019a79cc0ed109d3cde1bc8f3581ae0cba799c06300c21e7a798c4b109662b0a797c3e907d6019a58ac81f103a0fa41f58b14962f207c40e8711030e2c5a796c3db07ba332c033854110393cae6028663104220741ed83dd0a82019a794c58909ed3c9e23984d29e4b1624376468f8d1e3662791c17b074d3c8615083a69e3f0e8c1d4829f07ed3c761d1829f07513c6e1d183a7059635024b3cef10cb23a0c31689670c613c660ce81ce9e2f266c009801112612b560fc8ad49e2b0f1c3b9880e9e271bcc18287f09e230edc18f4f0f86e22e2a786c19f01f53c2e19d82bd06793c262ce84a90ba93c1e05c8307063d2d562e185c5030e2d52589cd9b16253c1602384f4918f) (ReplayFast.packedGroup 6 0x261c41c89af1076320248cc01702b11b0e450898f0d8617dc4d785f9187d0da6450898f0cb20da2450c9191872026c04b807b00f201f42c98595132622846f785ef0d3e1b9248ccc391232181430189af1316401604c809500f601e403e87fd0e8e1d4c1a1899f12f6400e1348215191b0d2c76149199232261c61c8c8d1366025c04a807b00f201f43618839107626bc4d58fd111423f3c6f786410b6202dc09b837b0e9e25ea800c3c51fff1954408491992323f5e55a89ae984f1fd47eb4919812e30e43028095191a26cc2d28be901361b943428fff06f204d40728919184d3ffe03d807900fa3b0c7fd83811ffb39a44bd4ffb812e025402b8137026a02bc0704919812e2fa404d8c390c0a1b943428c8d1366108403d807900fa1a7c20e8def0c82017c5a88dc1075624644c14ff986a20cfa5b6c2db16d93fde30c880d09f61d9c3ae4caf995e267a7ecc701090d30e64bb8c39170e26ba61ccfd918721b0c2c9809b012e2fa430086e913161a145f18c2a9fe73fc47614c399fb225dc64689b30b4a01ec03c805700fa30e43208def187e26bc41c8835130e26ac20e8ff112fe3fcc1d583b113060e8c0ab80dd1feb20041974ff3880a0d3c40787670ed2267c5ab8e3d12f53fc61a783011fd1325e107833298b73f544cf4c3992ee026404a8c39107220ec4d789ab0e82267c3fe836b18fe0d0c62d4c39991a26cc4bb89871fe2267c61c8c97135d3fc67ec8593191a3f544d94fd9991a26cc04d809700f601e403e8993114230fc4d785ed0dca1a7c6f786411fb2267c7f7c5951fdb19047eacfd50b592dbe23d8b6e9fb332344d98c971fb13fae1d8880e9fcf0f0c2144c8d991a20ac7f389ae9fd310145774fe58a2618aa646cc8d1fd226bc4cf8fe50e82269c3bc89aa991b32347f24fe98d8618044c58fe5191a267c4d387790e8626aa7f2cfe510393f9e4198ab5130d3f3e04d80971f9e1b927f2c65d06d13f3e34f8fce805700ac35f41af835e1aea7f1c83116f50a4e14984289fc3198c1b44fdf82ae0e9a7eec12701c53ba6120825e8aef3ba42bb48cd919a15da7e5c6850d0e3f2a7edc1570c613f662f686c29faf025c04a80791f993f5623d8b6f10193f4e4d58b7996f2269a7e8c5cb1f9f1ff404b809500f20d0c1ab89771f9b04d409b80af020131e603d807900fa263c2c985d118f211ec1f885ad0c6e3f2e3158dee9f93035c2e14fc789ee3c9c27c4fc58f0212443ae856708f13f0e17b87e09f830f9c5694fbf87b20e82688c7ef1a213a8655f8ea09f7b06145e68fbb803203727dcc2830ec53ec6198832d03063ec27dbc32d1f6b0f541eb80669f670cc419687110e26060c2a08fb1855a019a435c755055621ac5be4faf85020e84169875e9f5b0e9c31487629f572034408876d077621727d4c3a30752061c14f80669f4f0ddc1bc80489f4b1c0c3ba4fa385a6107c04387bc9f43179c2df4f9f8a86061c0334cb58b4232d27cecf990ce633245b88f9b87b6207a7ccc821103a0f745b84f9795a60fac4104f958b8e1c341994f938b1217d43714f91906e3e4422d81bd00cd3e4641b82f508b13e3e41882f70fd13e362c4883b0dd93e2e2a6830b109d3e2606880d902b53d067a0862c9f0f25dc0098015002223827c2c3011c893e0e180834506713e062b9864918813dfe0da864d0d753df60c180da9ef7298c6fb8a0e96db0b7c42f4b1588ca2db2005c00b16293cae0058f2a9e5b002c7964b1380162c4a797c00b1e5d3c0e0058f029697002c5a54f3b80163cea6a3c00b1a8d37d60058df4962f002c58b4b5580162d52669c00b19a53a160058e849b03002c6c04bb780162eda44dc00b113537560058dd49223002c4884d91801636426d1c00b1b45020600580809b1f002c6c74973801625ca03fc00b00fd00ee005803a8107002c041403d801600f201fc00b007d2da60058b688873002c21c4ccb8016332a3ccc00b0f3133260058cc896fb002c5be4d4980163522661c00b19852f6e0058bda979f002c5e74b7180162dc25a2c00b16892eee0058bba927f002c49f4b3380162cca5dec00b17792b860058ae0961f002c58740678016019a56ec00b15b92b4e0058ad295bf002c56f4f7991be236439888e49eeb150424f4f718bfa04ba7b1c5330a293d8615282fc9ea31d3c3a088d7042a23626bbc00b1ec220b47b183e301023dd47a88f711eee239c005882311d6007404187630a6a35dc28a4f77853a0a127b8c3e31ee20cb27bacf711ec220b44758f63003a0f8c5c5832f1eea3d444114f75801602dc03f88c90c6a06146bb88d302b60e9c14e8ccb1ebe24da6bbc00b11922b8410b8d769ee33d8441688eb1ec600741b7874f11ad3d9e1f1818110413d960be845c9ec720c47b0c3e31ea2207a7aec18103a13d4e0bd815a98470dbc6114f519daa239a7a7cd7700393b5676a88eb0efe23643bc874100393d1e0c28eef865e0ccc1bb821a9dab002c01e88c915a60fac3bc801d0f0e1dfc04080391daa0bf4777832d04ce086a777c01d11b20ddc7a34ed587d635dc4758373105a208472fc185065d35de3a088d89747002c5d14c418d221ae256ac48308fe2b525e0c1cf0dd12e962ea85530ba52e8e4198eee925307e41828320922b180449249098f6e3d52482c7cf0dd1240625688fd8b361a1c2e848f98e5a))) (q (q (ReplayFast.packedGroup 6 0x262e2f18e3e930f0a3c668497b859239c2450c55f18f1226e0f78f76813702cc786409580ae004c008801511bd01f602b801300220054499407b80ae2daa03cc0131135016e52d888314d5016600d821880af015c7eb809480af01644cf805703ea408a02bc09500b2267c02b89b300fa01ec03c809b1d86016c4c58c69131e0c041a288a100b2267c02d898b18d2026c3038ffb070225ec6158059133e2f1439c89aa80af025403e807b00f2026c7618059133e015c1e089838ece25de388809783ea2de204ac07d00f601e404d8ec3012a025c1a48976812f02541a1805b1316266c4d78607184d025603e807b00f2026c7618059133e016c4c5899b135e31a44c78987012e0dfc4bb8301012a26cc02b87670e2207d46244095933626bc4c3809517d220b404c8983013632aa04cc3d31041025e4cd89af130e026404b8993136620b460683d308c1264e3fa89a3132502564cd89af130e0df43f98099012a01ec603499b80fa01ec03c809b18863b0a464c4990b8d026e46489af0136328c04d834300b2267c04c809518b123263fa89931192266c4c348c9919225ec1a6809a933731944d189b286d3102c6d4409b8ffa26bc3fa87fd135e1fcc02c899f00b6262c634898f17d20da44cd809b012a264c61884f70c0e39e44bb49a380ae1d9c02d898b00b2267c3878c5b0932263a4bfc017041e330a4a3c64b0d87164c7ea405b80b632bc02c899f200a26bc38881f5128e26cc02b86c3130e268c405897f16f30d1462f49a3a00a26bc3618987128e26cc5ef897f92fe23244bd873f204a268a4d3c40504523e0a4a3c059133e016c5e28b79135d016e02d8fd30d860da44a38fe1103a3294422494780b626ac4d986c306d2266c4c38575190226bc6538369133601ec03c807d0d7e06dc4bb8c7320263ff4761405b934e01ec03e90191fa6016c26a849d157e1efc1b487f30fee26bc4c986091fa11b0e7e9901d0136026436188370fd11b0e4d39019203a312c02d84d5093a01f403d90250f7e2fa402c899f06d201f43fa875f128e35fc36150258fe64072625cfd32032407403d807d204a20dc6255025a03a406403d807d204a312e4d38c4b157d409604d80990fd1408e7e98710a0431a2c31d86b8a03f0d2c18f501d935e32044d78059133e2de639d8b791345406e4a983a0a03301644cf870f1fa7269c02c899f0ece1dfc7e9500f802e036a657c059195d3f4e02b89b298b70da44cd85930c96016462d4ca386aa25ea63dc0e51105015e02b898f06d2349c4cd4c6f817e0d2418f4bf38762257a592c3491891015e02b89af1fa6404c4bb807b164a026404a8bf3180f099c651824097e701f403d807911923b0c1be89870782101458848c980b2267c04c809517e5015e02b807d00f601e4603900e80af015c7e98059133e31bc10488c9019631ea637cb2513463f4c04c809518f609a402c899f024e31ba63dcb25134601644cf90030b8e126463d501781ae31f61ba8330980f01644cf8b25134631bc02c899f1fa6085463e85bb180e0cc263ec059133e2acc7e9405780b2267c2498fd3156601644cf84932006171c2df8019164a268c02b8c7d01b5400e31a880c964b3f4c02c899f013202545928983200626bc80a897f17e708545f95015876e203a801cfd300b2267c04c809500f601e403e87fd0686400a808c21516830dbc1964b2586d22c947e98059133e026404b809500f601e403e90110fee264c3f989af1fa218440808c0704d204b40fa8215016e3b0c1a58b40a0231fdc1b4807900fa1abc808880ca02717fc1c08c26a0230da44cd807b00f201f431a863b15e237ba592cfd300b2267c03d807900fa31a45928499135e17f4559900f92ee31fc761500b8d2236627e9c059133e25ec80589a3201e26bc3a78fd2a01f25ec80589a300b2267c634898b0ea23f4a653c36913361a44653500d880a3e0a805c059133e1cf439f89af18d2262a804c1ed04753f2e41b8c52996707bc10d4c9f8bfa170a64dc2830ebd321e00b80e098170fec6054c4586ea17f406b84da8d1f12cc34742b7885610c415b82e29863264c2c984a706d2266c03d807900fa264c26985d108ee3f2a608c4a309f12f86180833c8d87321c316405980fa01ec03c8be11d861b0c4d78c7f12ee2f8436189af188a261c37d80590e9225ec1bd8cb318212f8636189af17c2327c4c78c3113661b0c4d78c45130e026c04c80950e921cbc3a3897b1346262c1b782671936203c3fb83ab13260cbc7e887290b7613ca64fcc3113661b0c4d783691336192c64f4fe38d222b9a618c6c3135e31144c386fb18623f8c5f050078602104a7e7c01901b5349e325880c9967328c10f4cab86d20412651c099012a09a40f68266994309a413381ed043d321e03c8057190e005c1418158990f01ec02c88c902ae0a1263cc477099931163618fd698731de440e48a1989225da361cbe90df60da44cd807900fa1fd43f989930d5e268c3488731131632ac4c7859315ce31e43038976898706dc35f43699142263c3618c3913160da44d7883518d232844d543699142263c61c898b0bea0da404b809b0dca01f403c8fcf0d6231142618c86988b22844c78c39131617d46514c399142263c61c89af0bee1b0c41a89ab188a1fcc6594c45988a30e655a8c38987f124c6934c398d86) (ReplayFast.packedGroup 6 0x16ac4e444c9899200fa86ac8bf10c1434e2c686eca1a30b143f250cf8fce1f7c15382f8a19b224443050cb8a264162864c011007d431e0bf81cea18b005400880131275398e5a883930c6a398a861c54300cd43060c280dca17f012427b42fd84ce099415182fca17b019c24d85bea1770a8c17d50b98ab2132a85bc5f920ba170a85ac4bf0bc1410e3519042a1671ebc858c2ed0fc521e60ed82b9051a21e2857c2c305f535462a1882d1aa211740c08067215b0a841d04d518a860a9c6a88066a157034c197461f8c82187a854c3e107be019a853c0d500cd0916316862b029e142c033400d87820034214831d0522091443cc23110f2080a016c4050dea00b2852c7f10dea2c02851c95712f535161ed8d44a1430d5c1a889ba9e331bb478c86e2a13f207c40e86751e5d00b61e0834506020ce419d8bdf159a0a4418f800f02e214b4016509d87c60cb440f8b7b0556150c3cd509b905a37d2764c2e11d914266103832ca12f208440e878f1e5d425613f8012a1270d2c4fb5091874e06840ad508f87a20f3c033508d9046422e1ee83db00cd4226410881d07ba2d2a614c32d18520cca7cec82f1f392d9e1048b6685270a641494225869a0c2c1128c32a10f056c03381a107b609dc1d050858196327a841cde513c61cf45434de58e5e37927e0ca830c6e29da02bc0571f8121ae02b886a9f23015c7c84f9f80ae3e7a7d3c0571f4d3ea602b8fa89f63015c7d84fb780ae3eda7cec0571f393e6602b8f989f67015c7d94ba380ae2e8a005c05700153cae02b8f2a9e5b015c7964f2f80ae3cba5a5c0571695248602b89209e77015c79d4d4780ae351a6fac0571be93b9e02b8ee6962f015c58b4b5580ae2d52669c05719a53a1602b8e849cc3015c7304c0580ae30125dbc057176d375602b8dd49223015c4884d9180ae36426d1c0571b45363e02b8d8e8027015c009401180ae004200ac057002910e602b84389997015c665479980ae1e62664c05719912df602b8b7c9a93015c6a44c4f80ae313a5edc05717b52f3e02b8bce96e3015c5b84b4580ae2d125ddc057177524fe02b893e9667015c5994bbd80ae2ef2570c05715c12c3e02b8b0e8093015c024404b80ae012a583c057160d019e02b806695bb015c56e4ad380ae2b4a56fc05715bd420614c83ca9ea70e9c1d081a11ea541fe2cb8599158941f602b807900220054009803f0e5541ee3bc8760a0f3015c332866100cd41de0bf8f349627035c58950758552087a839c0571e5e207c15583329d53015c00a8ea8a0e3015c665879ca0df015c10a8b570e2615047d8506d880a28c2835c22914f93ed602b8fb49627015c79a8331162641a61549067830e0fca832c0d306e20cba831c05715a61d7a482c7cd12093abe02b80151d5d38560bd8e1481f702bc07d4d4d83523532830c019002e128c032821ea0bf170c2e385f5093d417602b866b0cde019a82dc6610c6141663b1875d059a0a1246ac72d142921ee02b80130022005446a487190e221ea82bc2cb0509415602b86670cd23cbc6a34f9780ae3e5c40e4d8180ae20b46c0505380ae1e2466d8b16a09b0df48248a030fe627fc3fa89f7209a27cc4038839105a27ec503872d13fa413c828c94713e9413e02b84991d261c3c3898d630a860aac033504da0921cdc501504b8d222f8a824c37d1249411e2af84770a29411600d850f050d410e02b850b00ce197c0a4862ca08308246c9503f8dce1ba42f5858c9c2b067c70a503d8dce1f5c372503b8c82203281cc14f074d40de39789fea06b011c7e650338e5a27f2818c2f719c93f460d48fd0a05f20ec7e1487990f2223a16fc3c305be10a2816c1cd0dd540ae0d486e881f303e403f4577834a02d2241c64b0d2230f42c98c1b182e174440688111882120c0b784b30ee615da814cfc7204f015c12e8048a04b0e0426d4ec58aae3b12811c40b06120d0280ec0f300fd40663a289d2a0271f84802c29b05f13ff602b86d3039635243f24ffb815205027f4c23504c93f862b2807a9faf0aa41d04fd380ae144c285814f02ae019c43580809fa31a847614fc59fd627ba7c5c0570b12180449286e306fe0df402484f909ee11cc5e34f77861227ba798c5350a2d3c3634386b898030d146004f03943628543968a169dff28540fe89d49d9718cc315817b02b139c603086829c9f286c3b48a149c2b02cc0ac4ddf869e3b2a6ecc7310e5a29126e6ca0313fe372639b89f29b1b015c0088f029aff1ccc696c72d13d133466968a4f0c8229b2272c0f501c204da270c4e109ca1512657ccab0c6618ac0bd853b0d0532ae2ab85310b1d329e1f886330c5605ec29f8682994b06b468641d583a607540be80470265328e0c183f69903164c7c24c798c0213ba639c05700260054008892c98d3134c632c4f509ee14e42514c5f8b56274262dca410e862a4a62cc2c504cd312e5308c318e662772615c04704d1309e0238266981b0b4403cc05700f1301e696880c97d31d144f248c18b262302436c24310d904f6189813c8f770d3c7f447b980ae05dc033467d8f7202243dd46798cf2018c33e4bc58b36377a5b5cdfb1b992b563f68f8a9367009456a49af806e3cc220dc313083514062808fc480ef023c03b49ab9236393a4d1c3591c29267e3c58efe933711ac6e4499388e237624c7c5691b19)) (q (ReplayFast.packedGroup 6 0x20b45db529794162764520894f14414a56542929394262d445145291943e29ac52d928f8612396a946c5ff1f914a2e20d8a00a5130dcc19652878d421a8c00a52858e5a2a228c0d18114fd4a0e1e6837307420b0422c52819512290c3a589e6a4ff0bbc22e4bf797ee26fa93ec64b16a149ce9398a42a4f73ed41d05221879e09cc9105279880a28ca93bca25144649d661089baa4e729545488c3d14c949c61a8835513ad49be44682b523fa0052936ca6524d730844e552698c620e743b1526787b6208a932c27703e5498e521904b14fd355641d8d54a4c31014516525f85060ea292ec3cd2265496e1998127065949660aa86a30c5d45468a88012a4af3ee404192558eba47f43df5253942a27543998a169af302246bc5251a3ae170a927c081010601fc47c524d9eee3c0c925c41b13fe274c4db822906a6102c19c5249a3ae43ec62880872285491e8fe82b518d9491689c8a54a4872a1c4f28a2d12c627fa920c73313b548fe8ff8a52a40f481c53551ffa3fe2a5a91ec333065a0de406e523b929e276a91cc811234627bc5ef8a08a46f468c90789eea46b17e47e452338d3e18aa918d01513fd48be1a58a00a45b286c20d8a02a457287c509864b141948a650b922787fe28b2912c0d50b85488e06a90b6856b144415a522185ce0aba014c5110051487e15283f4a43b35ec315521b8a221a843155219944628d451487c71449485e1c88195028548565318ae71391367e6cf8a649b2b0e546ca8392a42705240335211941e481c635520f87822822906cb2711ed35ae0bc8d6aa417294c5258be3146d3d960c18f64a41337ec4cc520794be192c5254201a19a0802902c22f240703b44d740af815e00ea900c3fb144500ae0db802aa3ff192c53e4eed9dda29428fec75d059a1d8a8fdc20504bd23e60088095002623e28fcd015140947de11981f2a3eb407c50151f394d6296c5038bef13a147c610281f2a3df02143df51ed82a601fa8f5c769202947a6547872f152d479e108832ca3cb1cb45184eed9dda295a8f1c6a30d42004a8f0c4051411477e0e28f8ca3bb0edc1ca51dba12a1d7a8ecc2790ec5475e31591d30c6147565358dcb152d3dde1808f76a3a7068c8a1496f8816287a486c13712de243409951c7a38e28528e8cea5093e14fc31551cf943e0ffc51a51cd8cc62f1a8e5c01102b1472632c8bc6a38f0fec51551a586e60cba2b5c6a10ad50e7e23a8763229a2afc1cf8633035246928e2c34b13f9470e13d8762a32f10740d491968137026c2f051c194d6281c80389d0a37f453413d875f0ec614443df51bd81061efa8ddc763073e18ca8dcc1a51b1946de57083db1d0946d608289d513de285c50789b90452348a8d9c6230eba15a43df51b1820a21ea5ddc82d177546be32f8066a35b06140c38332a32b021c8ca51ab941e03ac4dc51a9887610f437551a7941a106c4fa51a58ad200528d1c3b7076227c28d0ca9715461cf44f6519f942a46765a88a2aa33742a419750d185a643428ccc01522bb004c8ae5197810e06846288632a32b022420f4cc1998220428c9cfb5066546464f48a311cd2280a69ccd390021463e1ab89c6a31b2bc48c5d1650c55462600885611fb5461e007800ca30b2a443d28a98a30720448c0c64b14a93dae21e8f6aa2ff14cc23a849ca2fb1cd4550517b943a106c5025179860228027bdcf7b13b945de8548332a2eb28745028303072545ce50f841b140d45c6507841b13ed45be06680b4970b2e14477516d9416285c39f89d4a2d744d45078ae7137145a618183ad0725459e500841b14314596628847501053bfe77f89eea2c7285451589e314f63b8c4e344cb88e6132a8b0c375065d457e55483451465457600888e6a28702c48a140b38166026c8a18136a2b735bc407515980c601941f9515794560f044fe5155835206843165153859e454613e81f2a29f35bc54e514d85a60b2c3af514b90761f928a4c1a9034218ba8a3c1051e0545163968a1aa28705dc0ac5141820a287a5c1c303170544fe099813502fa038286bca7d142e28b486b89fea27b295c2c98a66a0d741ac4f0513b820a286289cc59314c944de5998822a26b283c2c98a0ca237446c528513386e23cd2898c377213144be1bb832ca25b2a3c54b873313d944ae53586911509447688e8a60a25329f43488a62a24f299c3488a80a24b2a4c2568a44992b3254544512394d21a44541512185e20aba88fc823103a0f4c422511d8d2229ea88dc64b14f54466196833306ea037288bc64b1451445629c849ca227053c0c183a6a22308a45fb510f958a0ce247cc8f911b14436033850b1b1d442e3af877b1a9244267da9038a20f06940cf83a8a20b0b3c20e5103833e02cc0805101952e190453850ff80c601941fa502d907640b272ac21506de0cd249fc8331caa24fa704c83b1c1143f61f48791103d43ee7a08c510c6143e63318e85103a1dfc5a58179030643de7a0863118a2171a750cd8f1a923a8287acc1b0b5a165452e50f3891213cc2988478a1e3019c85490aaa1df081c7f450ed8a7e42a25d5c589175543ae2fa904ea1d3082458650e78bd2438406b85c30a7e332c79790e584220cd2871c5e91f91438606b8f009c0704ec70150df87e213ca86ec5e5209d436e41083e71695036e2e28d6301b54366175825ea1af) (ReplayFast.packedGroup 6 0xeee2109421122e2a2c5288a7b223644745308593101a20443b783bb15ce2daaa10d37b26fa1cb449189a909062a02921d243142d507e52f89dd144a3b8c4e0490d81ae0de42ff890ca83b1d2c4ee496393b627d44b18a22a83707b401e5419a2364672a0bca2125c62d42a0aca0f141a282ca098a12a01712b48054ef79dee2772a09c691187950462058a0ca81f290c39f89e6a81b292439f89eca81728dc39f89daa72f1e4c9cb54098b0e42a2a03c347140938563158e150c65501610982ae837703040dd540381da0ceaa00ce5b14d14ffe10b871496b72d6c41153fd952628c44a789e8a7f72a44517894f13cd4fe65328aef13954fde53f81b713954fd61a88a2e965b34ec31682b3855205e4033418d885210ac159818d16594fce4fe86ef13fd4fc62b3856308f2020a9f5cf3b0eaa197c9f553efa35e18b29f6d1af208618aa9f5c1490c5d4fa637a8486a5f73f9473892faa7cf48444fb52fb8a263f9497d90caa7cb14444ab53e38a2231321f9cadd053e0fca8cfc19b034a04d2727d19f101a20447278769076228c28cdc36f23354f865498a8727bf48fc62a53dda27a370a572c50b15c94f6e1788456a7b3150c31553d794b629ac5f38a06a7ab253c54a51cb832e05d48e553d3941a4a9c6d44bf794a64a9c5fb4f9b95c21e447cd53d19a924b0a1d9c3b11fd60e443b383b2a79f004c00a88d8a7934f2451f53cda3022a729e5c59f15894f265438a51187a29829e3ca17141e282c89a8be2a78b278c515894f142933068c08cc0a787072c37453c186f6117a9dfd1a3101d49be289926ea6a71ae49a952d380c24b4a9dec0d322c14eee07a803aa773035464f4b6b96d630920ddc0bb1365063e0c781baa76f198c410881d07b23cbc2a08537276b475c2e353b395a619a49d8cadf10414ebe2c98db6a75b170c2df93ab9d0643ea9d4c6490b6d4e9e422881ca74b32ac2c7855d0eb94e8e13d8fdea743199c845881ea73f2b8440b82f108b14e7616481f104814e6e2fe85bea733101c45e53978cce20729cac0d51de14e4e569882285cb1e1c04582e520c61d8c2b187be99eb053c67a9108a723180c1ba80d30392136a9c7c82322c2034c569538d816e41ca82ad0551f2d4e2e1088066a7131cb45405387a1c24dd48769132a1b308cc86c425f9296097a9c2c35713994e0e14181f2a70305f40bf832ea6ff196c2c186e2a6fb1cb452b537b8e5a299a9bcc0a501894dde418882508c2071c5b853758bfa3f229b9c77b26854dc610d81ef2679383e0d48e0ea6df0b2c1d14ffd85de1ebc7fe50f784e60e825edc66317b630e440e8b71189e05e487b515da50e457278bc0151e2d4db6847841508b94dae1b7821104bd4da67ed8936a6cf284c18189faa6cb12b46cc5363a11e4c8a9b0c2f706de20ec8548458a6bf193c3b8880ca66b1df499a535d87aa479a1dcc7730772203a9adcfeb145d4d66406901524554d5e78a885ca3b74b0c8ed8012a197006c86551db8f5e476a9aac83b167d4d4e5098c6b13f54d461a589faa69f081413c82aea69b0dec0e6846098fb032463e534b942e4d265a88a2ca68f20ec0e28b3ea68b46bc12253438a163ee29a0c50b030a019a99fc9370c9624c22bbd2cf0aee004299ed1090a161d8a99dc51325863d5495953399cbe019a99bc14f0c65442688480669fff161c7ff533587aa0bcc13d8211055d4cce7978820a6633ee467c850b211d4cbe83c8244a65b4b4c033532b811e02442175329820a2852757c0111d5d4c9e7978822a64b3ed4991c3a30742053c98e53218ee60f0c407531f8d2a1a5c560884d0ca20f14408531d84f6019a7ffc77b0a16196c2a24fe795c2091216ec2dd1fcd17361e48ffe8aa70a74659446d8aa6173423684b4a63720ec98cc1cd17554c5e4178824a62b065c989c175039d4c462c485eb0dc54c3e32c8f92a61b12ec01f530b8b0e019a984c50b226d4c1e06885c6a60b4c1410b8ae11a754c16154877f041e3cbc2859058a6072b84411530186ae26da97fc6a30c592ffe3c4865d17fd4bf632a865310b94bee319817b1e752ade2fe8ab6a5f3034c19a4933869627ca470c93321e22382969c0d925a54bde1db830307214bd632c9234a5e7146c03352f1880a28d2977c3cf21594bb654e92eb94022b3451752e9a0f218b2973c229067d4b9628b8fdaa5c728dc3258a3ca313462457852e1860227cc39f89d2a5bf004c14352dd949212b453551b7a36e207296dcb81042e2b8296ccfb507454b5e28984790eba159c92a52d59f720a0c0f985110ebe0b443df52d3a0f2171a968c62d0c56053c2838066a59f055c5788f1d074618cc83c91af030e14d43414acb9596020a966c3cf1a1e4992965c6e3089e1b92964c37121e13aa60088ea89eab1ebc7aa51af8cb646ba963c5ef20594b167eb8218a58714443d6875ca583105493f52bf878e204295ec5bf0b8e035c30852bb855241e2286c50d002939c60328e70a5730e8c1d382cb050d4ade15483f6a56b305c532496b86e625aa959c01502aa18ca958ca330782281292dcf2f24b54abe50e8b5114654ab65278575146d4aae7da923ca5534a9454e52a78452276a952ca0117be28ba951c5810ad549ee8c9829d24f54a8601f803b0bc14a7e17a908f055d4a7614f8762a537423c1d2529994862a4461e8a54976f))))) (q (q (q (ReplayFast.packedGroup 6 0x17b63fa8a4b141a0d0c90083090bda294450683790702258a2f6caef137d0ace1fa8835100e1804159948b142d0ace2f682b297970bdc133826903da41d410f8461055634aa2f6c3f5106a201c302860100961b7c2f689e5150e1d2c52045ed87ea20d440386050c021acc5e585ed14a12f2e1fa8835100e1814300804b17621b7e17b826704d207b412082d1059e1f9c36f845e85670fd441a88070c0a1804359947b05662a1c2f6cbcb138e50bc51f42b387ea20d440386010bda1814a3d82b3145a27245318bdd87f60d3c7b642b3906a201c30285ed0c022f74159862d0c6a2d445128a2115db164c5764bdd8dde20d440386050bda18047bb8bdd251e27da5eecbdd22c70d141a489ba97bb468c5ee9162a8f7521452948d19da22342833ca8f28f62a5a72fc6331ce214d48338e5f0d0552063a189bca7c31cdc51f5389a066280a922d2450fe14a4653d938914f90fd694883f527c22a5aa3fca8f28f71cb45505477a75e29aa948c7f525220fd41dd88d4a8eb4df45285159945625ae39989d687eb25ac8ac8a13150a0fd451483b1269750fc316515987ea45648ceca97247e4d2a8acc7f523390ace9a4832f0662456415954738552019a8ced29107ea25ac8ce922b28df18b409c8b90a33b0fd43e1947b233a23ec4c0947f141d2e463258a2324020c245c843f592d64a541fa834306fa0dfca2a946f150a29ec50989fb17a62782a37c7f528de51cc325947487eb25ac94a87f507ea29ec5278a1314fa27ec52f86ef275d0fd64b587f5252a0fd450b8a9714a62a1c91f89ff14c60c0ca38c5930e010fd641b880712d64a54316862b1eee04e41fa920728ee181c676948128e2296aa40c64b292627d2a3bd48f25210fd641b8807290251dc30382f719da2ebc230845f02f206841fa807b05520982a40d291290252346359414a91b52344fb5481a90227d2a49d22b0606192c1db946f05ee117c1fc8392a91f192ca378a5505ee142c288858b0fd21d543f3548194b631ac5065295906e0dcc3fa88070c5a18aca4792952152142c29b85312901523e3059349065e42a428585370b0a520628187df0fd20b1c3e05349816205dc06e5295865e04848a181a108b525ae4b588370c6a4d24a409294a69318d49a454818fea5202a44c73114912bf63f78afd065d52165288731146d52063e1896b106e18d4a42947b29025224a3d54858f8625ac41b948f0c6a51eca40948506f20e04082548592d620dc7388635194e524c0829485008e13e427a857f0fba134c134801b043d524e7389067065e0cb40c286830a8614d429d8e150c66450c0438085032e226c09a87630f821f8c12c82f8a91f18d4a3d948f290152465038b5113e1523e31a948ea91b504c4f9547ba906283262fca35239e317a8b1c731137925ae31a87c312d651ec3fa9162a91750f450a5163a69252349a4948b252a04141bc9162a91f520c9a494850c0e5222a3dc8070fea4d24a3d948b291b23ec4c08a0f141a287c50a84831425522e94a93492906521468b9489a33a29ac8959487984227428ced19d16a251f45125485a692505c948ca8f0dde4a42a0bd4170e624672a41ca5b16a2288aa3dd47b2691520647d89812902283a9a4ca1726922a5aa3dd29528f6181c8b188fb1302283c5069481943e51fe2418a14a2c73b8c8b18a8f14d6507e377928ea2c7507c5a8916328fb23fc4c284829dc7296c4ed89bf1dc6288aa3dd415281a2ec48ce496b8c6a25ac1b9837d06fe1fd4a3a496b92d60bdc8e5ccb328f61a0a659c543239525ae3fa8cb30c6a25aca2a9477281d25ae65990f10d06150c29a853b0c661f7c3f482c70f82021c8a18159002e25aa659ccb305ee0df4a3c947b830e060423054799a921a0c8e5c53b0fd132ce3fa8cb30c6a472ca3b837f28e951cea398a6aa8ef201c3039475a8de041489a89ef17ca26e2a39cf7728e32a3c3778e5aa8df041450651cb996601348e5837f2369472e73888070c1651bc34193d1221a14d43d786331c2a472c66f812ca8df071c0c3818508b61184096919505de46e2659ce7106e61fd44038ca71966181c02490f11a921a0c9e890cb0b0a134c27950f187c2397a659c7f506e639c431a860b21e2018c3bd853520b21d8c00b8cb3247a0eaca378811152d51be5d9946d947e51ae39f89e2a8d344ac8ea54679022296a2d5ca0f14be28942d589c0a8cb27fc4fe873113e550eea1d8a92a7fb4ff450d5019a03227f2a31c66715c23cbc155881ea8c305e43164e859d0a4e5c797545f982a19745998b030c5551761d68b10a8b711848ca819b00f5516608289d50e665152a2bca2b142a27f453d8beb138d51560828a16a8a718d461c8a18a7b320ac32e8c15103a3cbc29b93d8a8a3511c41683732139513e50a944d8e662752a25ca7b28931ccc4f05447905243f45709096a88b0fe480353dfa7be2a5aa21cf77249627baa20c1f9031950fe09c8cd8a87b1cc4505543ba84e2a2aa1cc72d083627f2a1bc2cf04813ba64a5827501163ba28f7c08723dd4f5e9eb89d0a86b150c3d054338cb250c62fb85bea85f12b42c98bf8a85b27844a78a28a8335064506542ba1524e0422d542981fe02d2a13c73114895096285865b0c55508e39693dca79f00449e754218e6228e2a0cc9db129e288a46ac8d514350eee1dd94212831) (q (ReplayFast.packedGroup 6 0x27dc4e083b718dd42fe629877729324b0c38786010b123c9ca5c90be975f2ebc50c4d398816104a5d7cf771402314c20589af8826272a02dcf7716020acc37d8baf143e2a5c49589711362296c5428a6b140e164c895914128ee25bc5f1837d0dee37b454e8a490c6a401c02d85d113a2039407780ed135e181c0238d0d056244fc0e08d38975f0acc5d78a0d1426251c5074baf975e481c63589f6975f0acc5d78a532697251c53e4baf85662ebc309934b0b26251c4898999150227eca3dc40b076e51eaa5dc64b1fa94d2e4fa83b728ce18d49a550258c0e40925d7cb0105662ebc3bb870f293245b4a5c810513722834915913517ca27baa5cc83720920bdc27487e8a96f27d4a5ad4112967401c4df516d8c0e3f2a5d7ca1905662c0441b916d06fe3f2c3038baf05ee04125d7d1cb0c5618b48bf8baf0e1e39043cc87e71ad60b4c3e0516d820a20dc17b837d239618ac3168baf19da3144230870f02f21e62580c2b322da287c54b8a6b146a2c04a56cbdd129e27444f6940386f241ba580d16d14d62c0451a8a1f140e0eb41818a5b0b262a5c4b883fb068a500c43687f1185e0a444234b01960245b41598e5f153a5266a4c8876a3471814a1c516d85662c048d1916d295a285c50d94b1a92a316aa56c2b31602468c8b694ad145a28c4a4a873913ad52be5f989e4a95b0c242058e638762398aa55cfeb0ece2d5c9fd516d9cbe5284a4a916d294f52549fd54258c0a0de44034c77817e2fbc63b8324a34750947bb91a311f6260450b8941226a2824a5389eea347184c8d194ab145a28c451188ff130a28944f88593081651ee40886550ca639cca3d9014a957468c7bb83ff1cc552a6477893512ea529e01687f0a6271ba4989862ea84b2c04a1282b290ef1ddc387871122fe21daa12ce5f106a5094a52cf771496283c51289f723460fec4448345138218147bd94398702201aa12cf77284a528c66f9103294a50e45048a23137627c48d18c6ea94b20d430288070702013409781c903861e640ac870f003245fc5e6862aa94718b431991af22fe1e3438754258eee5264a12870f0e2212744a98ad8a937458c1a789b6a873473c4f78ff11371473e5ee89ca9cbf20d43008589100e1bac3718bc9039246bc631cb0f0f320a8c3f44b018566397c50f8a9714b62a145358a350b26318c89591cf209629242e884b109662b9c4a78b0113a227b44218d169603164c4d8897112560c24573894f160227444f68343042a345c02382690fb22d5a8b4d415152d318e72f8a5b14d6164c54b8a35150a25c44958a1f05661bec3098a07060644ac8e78ded0fe2193402d86f50dee45a40538c62a83f0eb4a0f54158e6e292272fd19d1cbe5054a4d82b3287250b4a4ac37720dd50e672f94a3292a50e2a51ce5f2946284c5078691278d528e1598e5f29365284a1c948d14fd52863bb870f0e2245fc10b820f20b1527e5ab89dca93b0324197549b9cbe51bc7bb9439249a244c4ac899914be28a44fd8a3d0b260ffc1a28d65214952663bb870f0e2245fc109820920b1525e8bf870ea92b49f451887371441524e1078b0ca91745fc8c0d1fd11361d8a72fc2b32302522c72f922b291f44d47ea4e5f85664604a45948f06f2397c09c948d14520ec466c4e5f9cbe18b2a47c2b32302522c900948d14be2f74514548d8c962d44361c64b0d862892a45ca0d1446522c1bc923ba0de48eaa45c96314194606a3781052302210c68b9366a8df48ac91c5181856604149b386070702011c68b91810eee4bec961871109a6084c27b87d30fba1d7c4bd8c26a303460491c5439949e520c31a946ea6cf3b04900924d26ce50768d18a29111227ea926c64b247148064e2927d13753b065278a2313ea2fac4df4c5b8e7227525d5ca2917ba27124b1d201144626fc1a78a4f14463b044df42b38fea0acc52d8a6b0b262a5c54786ef1b86287a1fac8350c02201c5d58bc885671fd415983f512c6316c5438a15249a28fc39b8a8aa49b2a2c41c8601100e0dcc1be943898b750741fa82b312c6493462d4c5390721814629524d90724932a0ec2b31bb20fd44b1883905664936300880706e60df41bf924c92c7258ca0e8a610b262a1c50a8a2b07620acc545899d122e184c8e38feb16a21db43b7865528f7215c4328887114651b61848cd90fe20e447568987045e408aa0ec2b3283a3c0a695c6db1a5550be315862d07e2440c30080471a1a1b8427c541d856650745498a2d28471da47f554218762507e1818888a83b1bbc1599422a0530fc427784770abe134a788c5931ed9258e1598eec8bdb129c2b684ee85670fd441a82b3068617b44b18f8b06e60df41bf8f77176628544fe8f11138d258e3fa83f50566258c50a9135205218141c08bab13aa1d2c5055029941e285c4dc8c19141618045e4496385660d0c4b18a2d14c60fec1848aef13920de41c0924292c70fd4159834312c628ac53083fb061250748148381175651b2814c34320522982a0ec60520532bbc4e3496387ea0acc4b19029283e0e045d5941d1471507e5e49420a053507c2f64f6d9eee1fc25d5c8350b122eac37181291a5713e427b847323912f2641a85890dd61b8c0c091af039e021c042902917631fa43f3877d0f81258e1fa82b30bda1acca0f8731179117b641a8a5314a217b47c5837d1761) (ReplayFast.packedGroup 6 0x249c4b68a9514b22a0c5348a051466448c2c98303075a0ffc3f888830dea1bdc8ba8f7f1d5a3a3c6ee4c018eee4b0a187caa90ff909560508d9480b7016c18787f504a926be51e8a2113e62fac4de430f90561974669425580b626bc12a830f1a0e30048de825500b626bc1878d0718021cdc6ec8a3e9803300454951bd9482459e3a18a869dd32f0c6ec8a51223a36fe61e8a3e9a0f1dfc5d5c70f29161c42187c9af04aa016c77490551afa0c3c1bc8d0715c2206440b832f065a032414e820b15b21d7c04091bc861f016c4d78ee91afa13546c08255061e12c49f7484b94a6298c8948593242912c695a8bab17850c3e5408a1b124625a45498a57227a299c51889cd224e2a2c37781b70fe236fc2e8830f06221afc66384b110962332774c05b135e095477485ab05ca48b408289d50e7251522d5c77f0e1e11ec2d58a0d141e26e45f789ee8b571dfc387871103ea11ec6c08ec1081616aca668bef13760eb45bc4ee980b626bc12a8ee905ca51649944ee980b626bc6c08ee928ad13b618184ed275e2892774cf7727de102c76085ab0b261fc437790d69afb1dfc982871085cb0b943bf870f0e22125c1098ae116590b961c08607008e345c6c08d070cce19a45708819102e0b949a793a51dd213e41f88762935f1fd44d74c01950244f4533904b148926be548805b135e20b49f08c011afa28641bc906f27f540a61bc923b144535f602d8255135e20ac9f08a9922ce4e34683c6070c5632ac8144c01943209544d7805b105a341c20586fb180228b44ff83ad10da3e0c5bc88791af9300653289af00b620b441593e104aa102c7bb8a9917da341c8b385930c5a04e488183930756208c5a5817527f634349314bed9eee288c4fa92450e6e30045f68a3701ca32929f0c7f514324f8402d89af105620b412a840b28b6517c5128a5f138216ac9cf8ec907562774a30c215225d517e02d89af105620b495a89cb17ba03ac4418a28a8b744f453389cd224e2b9a9f0c7f500b626bc64a882d14324ad49ecd28f14c94e7e5128a5f13820d3c73d52b59496288c5ee89bea39b14dc3cd516780b626bc31a881922ce47343fa837914aa0cbc05b92b4a71b1cb49f051cda2ce26bc02d881715c247349a5c2170e21496e2af84f6a39b26bc02d82550fea18d4415882d1432473452a8a6517572eac2c9869115ce4d2a8e6ca81146227348938c2c89db0ffc276516780b62b844d7881704aa47346b69166a48b288c4fa834527a547363fa8d07992a3ddc92249af80b626bc32e93d9182a2074156945f28c20fb24d7c05b19a6016c3338669135e2d2c58b49af80b6199c12a89af1a0e0de4a31925b100d341e7bb8c9522ce345c3fa8a550fe2164c5318dd914c126be02d8ae10cce18d44d787f51a0d3bce515894f13c5341e52a8a650b264e342d849af84aa016c4d7916715c22edc15382ab0cce2ccc1be939f28b609824d7cc950fea3ddc9f78ec1081613b672d85aa84ab016c41489af1a0e046e3bc8829103e30e4570829f15b21974a6a87f5054a33bc26987e10f5e0aa48e682551a2e181c11f880709ea046c091876303e6189c05a803884ab20a461c8779103e2b8414f8ad9239a511c7bb865d29aa1fd41528cef09a60aa433480e327de102c3b18627020a1fa456c84ed0686200c27a825503e600e477980b489db201c2768268935f016c41489af0cba305440e946116e1535e4148d06935f016ca238829135e535ca6a8d070fea534e64a8f7729a6283472d8a0ea9af20a466954d58cce19a45708b71103e0a94a6854d39a2e04124d7c7f5135d53463f48cef0b1526be02d94471eee4fbc2059447135d53265de8ec1192a19a45708b7105e6207c3f08cef07560aa43e082d104c20d0ca6494cf93ee53364fd94cb9cf226daa64c7f1063e164c05f89c0a7df284c507913529914d2e4e492fb8e5a271a2d5c5ab13ed26be50089af14c9341e9cb8789162d2c066838a4a80b71fd402d48e191c21cfc39b89e891c3291439c89d885673ecc10a826904ca0bac120405b85662c0402d837311c220e462988070c024bec854865b0c5645fc29b870ea5f70cb4197821726924fba94ad40b14a52386159805b16020dcc94a88e1152e2a848378b6b8e7227b2470c2b300b64a544708a63240e299c56bc80d0ece2d5c39c89dc91c30acc580805b252a53044708947142523861598b0100b64a54a60934b05662c0402d8373252a5304a6194c70206164c7d984211dae2dac489895913320c243f88a7f0dea1bdca6592fb11c224c432a8653013a2b5aa65c737147953061b994c09807167c6014fb3841e3eca5b5ced70c961a445a48edd16d5531e2c994c7142653267f189b8a98f164ca6391292429531e18485930fe2251c4e2840b01d61754a62c71f0681530e4a38a80a983294c52b906f297f1ce44ed48e1902220341d58767065e0cb438780c9042e083c24b88e0a52b0acc580805b06e64a5487887990d0652f629f870e882748fc635405b96020acc02d8c530826450650f8d3994d6281c4e88baf86923dca209cc531eee45045d788390826285c50d873714161804403837d18b5104e62994b70b26104c4ff89b7288641343008c1913e5104e62994b71eee184c69c85930816104c4e4897511de51ea69ccd3913992ebe6298f77217e2ebc8a0ca4b141e))) (q (q (ReplayFast.packedGroup 6 0x493674a83031b6e164c512841b204a484644489c0a4030e0c4034e959446295c74a89db165e409495a51f3905619744108313103a0ab41f6817f0ef229547748f2594ca30f45214ee98c023c925cfc30302360c4c5cf8bed1dd2396c535510f98a638c2774c3b706262e7c5f6830318a6396c1818c6f138138c63008589209237860248fc69a4b41246184bed9496314ca5b4bcb86fa2f2c8244b9f86061acc30981e9275e26444858951144a29ac5a883ff075a194c32a87f10b32165c2d48ed107220c8c43081dd109d234641a8589173d104e5158889138d0b5e17687e083d30c0c511898d120e296c1d68b5107fe3fac29688d08237268c342861305ae1fac3f6811b12c229f4529891b14c6285c20993e7145a0eb49148f7f110617441c9839108de3a3c75681e91bb9104e08d8a1708262a5a08dc7ed0d0a1bbc08d93e717da250450788fb141a284c9158dec97db48443f586ef0626041469286f70dea1fb43428bed29164f246e589471c61372e3f58dca97db2fb46f094c7150937861898e7f125625c44e88be31bda19248f98883090e03a46f04d258d0a292ca2c920a98bf20dc1be82f719f61abc0d48d2497db2a3c88d8c6a82371fac342811b17da283a08dcd790dde046c6bd8c5f263229845328a6b0efe1dac760c89b0ebd317e189811b020a1fac76086ef18be443ca458ee91a0e498a774cee91515443e18994570b5628bca0f89ca98bf0c4c08287eb1d821a1462f948b1c621fac926904b1491317e3f68313221e4804926941c82371bbc3f58c5f29ae046c64a4c5f86263b040828c5f29164d9ca4c8a9d1cfe29fa9b3ca8f2236505a62fc31326ce317a760ca0d1496293c0828ec12916412c51b53e79776360464a524d8626493265ec7e7197a1f8216bc2d72407298c52985931b6e285a8d3cd1714810b5e4d1831305ae480c8d38a6727ce29ac5dd8bc2a34f480c8d394b52992534e2c98a1f24563f5446a54c99b022862a5ad3af234f480c1898a570e6e28dc8d39459a91652d2901c6852406283c5068c21137245b49e352038626480c1bf8837020a0bdc67d86af03525162901c313177a480c9d79211a42229aa901d4b71495375e00880151bad0b5e4d1868505ae283c89a8bed9412260447d84ed860210141a2840306720cec2e8822f045a480a16bc9a305ae2fb4189810509da522c9d78a390e6e299aa45c607008e369435781a7033a3432276c31309d951de3968a2aa8a7004400a801311c94e7e3bf8b16a21f28d4a0f89d097db0c4c5118a5707fe2fb47604dd7802624da695c34516f20c7c0fc8dd685af268c887831305ae287c41494d7142a4e7c4dc8d2b28794e7e5068a0f1052514c5f34d2ba9ae046ca6942d79346522c88783131af204149cf94771052535c68b840b023634ac517881d10420eb45b881790c6215843e08cbd0fce0b5c1a28428a73f0c0c1898c5f29ae0414414811b299220841d587f10b264e7a62fcc5f15095386a448a8ea9bf1ccc4f3548ba21e296ca6b811b14a951be29e858ea21f2024189946f0606443c72d93199012481c5a88a24a21f0c0c3098a23131a292c527890716a23fac1ff86350a5a19443f8859f17063b4409c885d0c6222042b0814303161aba4d1c05b152a443c4d1948b26322a7c50e86130dde2a344908aa314d229642c989ad124e51eaa6ec737148d4c663778a8d15361ddc41d8a1d0c26248455183b7060629a452c8313165a273c98c94989c770bc41098c2a965b02fc5f78e3b0645268e887805b152a0c4c4d1865d29161bbc5468a9b0ed634ec6628b2ca9b7180c0e186e69347016ca458aa3134628caa6cc49700cd432e32f8f3a9347016c54a8a9b0dee1bd43778a1d14b225b44d6892713462a7c80086f70dea1bbc865876f1fd5508632994d49347016c5468a1d14d229642c9896d135a249c4d190cb018219542d850cb875a0c0ca6a865316a1268e3bb805b143a443c52c9421139e300418183130512268c86589eb09a65264671c6030b12338aa6ac85d10c2212444880bb063e0c8c1ac8202a21f016c52c8a1d152a0c4ca4586ef151a2a6c887949b10121dfc3b593ef020a1c3c24b821315c244daa4dca831cfe2a8aa45c05b28db2964a2a8a1c96eb16145ba545f818219342d854598382117aa2ad3af14d1443e189910ea7df2a8c6838a8ca21f184c02d8cd3143943f6205946ca1f30f044444fab9dae3eaa0afc01702bd206e40d8d12a0cb0f8483250e78f0e470a843c37521cd187e2ca861e922343e44884bd5905e43f46649096927f20cc49f8bd51665354619d80ef01da443a5e5c83b179533d667a80668aef055c2bb402d806a00b2259c0612689057e843815e88fb12cc23e4d2b8cba535236cc6d91a5502ce0cf80b291f3005447c481b903635427e9c7591fa53e2e41b8f8aa0e70194839486b850621aa436c31310d93ff636a8ffca7d71a8c9f55283882a4a0a94fc065253d49ee032927aa49316f492450e9803643a2786c6371e194e562fc9394a77319949dc536b85e24daa8eec30323b941c62a1907098f3162463c4f6788863d9a490c83312414f86210949aa71b198c2df515f8626457a822c08920893ef62de8fbc9dcf20cc7734f6388ea3d8a7cfc2ad1f3d30ae1bd8c2aa653023c0488430a48b1a4c91dc1b10d7546f68be8a9699a7) (ReplayFast.packedGroup 6 0x27ec9f989a3a976281a258c4b1172124866e18a16896312c42d589211346283ca698a0c934716ac490805b0d0a268c5358a5b150a2a842c9904b14922b9c4e8948b16d5268e49085ab1346299c903937b15ae29824d1c92113464a3ca6049a3a51e51d2490c5ab00b6248489a8a1f2456268c74acfd51419268e50a8c5f2899248602d89a30d5e15a42ad8921106e16ac74a8a5f14d61f7c3b38d269dc720dc1b987df0f1650ac3cc4e95a51e24824d1c921106e16ac1b9805b0352067422d83ab251e29ac90388109243016c49086af00b6268c5288c0114a9268e62f9240924320dc1b981a9033a117ca0882f70612276c953834116021b0e8b6873f146d16ae5dd8d8128a112c64fb8f1113e9111e02d868503d2184c49087eb088e258453e8a53123626845318a17145a27fc2588a93110617447c08f7f08de03b42d58a871d2a2794112895f109e0ebc43045ab8de63d24427885d110a0ebc7568cd88963511c8ce444792421fac0f486ef088e27bc5068a15143235f450f922b1fa9111e49086ef0fd6016c0f486c30b56111c2588d7d1d2a4fea258ca61151629ec8258a3f09623bca223c05b1af61bbc34284471e4a3b8c4d18a29128e28d24d1c8430fda102c4d18a7f07662a124d1c40b0fda1fac93e892b136225c46e5847d184242944e883431a2916ae02d89f5134604149f98a011a0e522c2d54bc38c962042361cbc3288e111c3618f25a63229aa361c6ef1dc63c9451486c314693c963778ee30fda1fac7928b572052253c4f050298816523449589b112e227b423e834d21493c963b387771fd62a72771ca8f145649f453d4bc393ea268ca6b93f2924324845c8ca5314c64a3c50b492183d224844f78a0f226a016c3428b9114362b9c9e389b92916316a5c8ca0f141a284c4c088fb0f86511c50f922b0906523c50a492183d224845c88ee313ee2894533894f13ba3a545e14ee3a51e248274ac37700b635e410a8fb3048209847b0832c8963522c2584db795ce271a57ec7f1186e2bf2669ca2517ff253c4ee4b9180b62e44a238f1113ed2e463428bff19a6522c5c88d19946a253c4f64cd3972229ac542941314912ffe5c8948714d52e469479318934727ec503864b2921258e7f59117101924860f489f5088e511c9be8a5120524ad2223ca5b088e51d48148962888f293c02d844714a22954a50877718021c3c3888b570d5e125c246820f042e3b8c0d3819d00fe019c1bc8607018e04c2223ca2314b60ec45258907149e26343099321101e520c76e852d10ca2174451888114460ec41ff894d120e293c5c8830921fa3ab41c88c0303c2408a0f4c6131346046c52c8a69124e26b454a8a1d0b2607a435186a11d52111ca2a86ef151a2a6c4908aa3165a51ec54f4bed81ca174a596c83b05de1ddc3d787e0888f046c4d181e9143a0c0c52c8a690b262a5451983ad1b6e1bbc37a86f7151a2a6c22388090cba2ffc3bf93ef24de20746c286cd0da2106c27b8047165a273a223ca3307fe0eb4181896d135a249c5518feb16a214b432a8ed129a907a608d8a1d152a29644d184470dde2a3454d81e91af2526c3bf8bbd005249548d99308888f046ca3641e982362874189861319a5046e4d1868502361a8c35084470fda07a45078a17141a21ec37786f50dee2fb441c8c3d141618043638c53100e27544dc834322212fb650a8a1918ee287c506898111f625041898a09173e2fb450d4c778cba20ac3bf881c97db0f04566900117be39cc29694d4973f3a5468c41e98d421a140f48bed14c6294c3428b9e97db4f9c18986ef17da3c9463b90d323e60edc629926d101e1d9ca4b9254a1a71bbc3f5924d14c131de1898c5318ee52649364f2590721804887841b0d8f0df440341e98fda1a84342831303d219744158c15103a0eac1568cc507da05fc91486c714a628b420d88891392181468b90d28d8f20ac3f687eb0dde1b1c901858d0dda1814908935b0efe3c929adc6ef0fd649365f18a3ea453535c61c8c94a40720ac77492030efe106c68b926ca407106c68b84128d8f29543bf8a5083d31fb435086a30d66184c0f486c71236268404a8a2d152e0ac49148b511fd6194c32a8ed125ee40d643288a3130d1b1e30986850d6607a43f586a106261bbc3638d1918ee40d48f9ca6b238f30f4524503586264efc3b3870f22fe49545328f2597c6290a68ccc7729323c9263bcdbf14c11b1e37786130d0a1acc0f4831307de1fb43f586a10d4618048f9841b18ee1b5436386d11a32471c51a83ad111227441c09034a38f0c4c1db93bf0ece1c3c38884971e4e12340fa8213041213dc1918067007202dc0a681889a331bdc37a86ef0fda0c4c54791c7145626744ae8917151634641db85cd1da2508263bc6010626201c68b8343240631dca528a6a98ef521c1db8c77295226ea901ca8f076e104a8f9c601062620d440391f304ae1d9c3bb935b1539095e3008835100e162446887e90e22004c1518257043147ce1a186ef0fda2a3c515899d122e00b60168c329d2b1ddc4684447888e480a5cfcc5318422722223c447226a37c2223c9a302361a843428b9f0cba20ac40e88211d2a3604599853d14aa3c9430086ed088e201a74ac82b0cba207441082ad07560c4c66283ed02fe060c8f98e95249a16343768605275e484618192111449)) (q (ReplayFast.packedGroup 6 0x5332276c2e50b2623dc27686f51be1268e1c080470c0e343478284f703aa125c043858e8ab3011c78284f90ab2260e5eb858e91ef0b942c98301068a1a44619871d0ba113b64cc89130b2611f46a8443185ca164c086843113f6280ca6b89a288630b9408684ed0b262d6421844ed8b263b8c4898999005910c627684308f93053c1d4402d86020d140168df089db535c4d4912709d910c64d8912b09d910263eb870e877b07b412042e5821a23dc5118983149e294c39c89db0e6e28dc34887c313ea253448383bd05ca26fa1dec35b036e1afc3e48431085e0ef41df8409273143f64ed8359254e0c0461942e585ca29524c1ca2313ea296c1e08983159925de9cb908a91ef27d45118a5729ae296c1e08a550eee25da086c8f71cea43f40868a2b223a29842c9899d122e13b4543410d91ee0434888d1e5145906ce32681b30d75043647b810d221f4dec5314b6f8a164d0c7ed893a821b43f447b8b6f221e44445f4874314fa290454882e5021a2722888c72d221d0436075810ca21f23dc87e9127221e2a4a172d48b05c9443e4d489230b2613b287ec8f71dd935461808405068a354281aca991f371cb45484f25a74220725b7c8f716de39d69c489fe96df23dc5b790669903144c9594b6fa5223bb43258b6f17be28aa5b7cb6f27be2a4a5b7c72d1e4a4dea47bc7fb03d223dc4148f9b1f3123de3e188f71cea40d46408a5314a21bbc51183c1149e25344838b6f060210146f88b110ca216742cf8d2a91ef25f447b89ff13ee27d44fd89fd0906281a73ace75151d42fe1a284031f060cec90285d09ceb2a5c3778e74a06b481c814cbdf144932066408a2b22362f7a640cc81145a3ff691f8bde9e4b51f4771c64b17bd06ee0dd831c9d2b144499b93d09ceb29ac52d88b38602396a00fcc73002202546eb801500263c5c86288d9003e22cc2414aaf810a055431686330a6a2abc7388683074e06142bb8dbf0a2e006c1434dbf8a260a0c03f4b6f94462f7c52d46cf80b61a8c350837310722ffc40394a10d9e1b2c5b782ef08be0b4c3f34b6f8f82107c771471f80b61a8c35085ab06e620e4342871f11f22dbc5298a63150e2a5c54985930ed22b9c40789c90756073423082c508b52dbe1b98b6f18b74dec5304b6fa8ea164c5b790d31b852dbe41c89218c02201a38fc05b0d461a841b988390e3e02544a78a908e3f016c350871f00b61a841b988390d4624848628a65129f0bbc3d78ffd08c234a4854492180b61a845ff8685251e1bbc6df471f97fe52121ddc3b31072016c34289ff13ee27d41dd871f187a27cc30086c718a6510a38fc3b3217e28021ddd3f307750ece02d83b3142e27bc89a871f12421a145078a1b15ce26e41bc906f18b5248602d871f0d422ffca508a188e3f016c3508a17142a23545ff943c87672dbc490871f076628b454b8feb0ece39d45498711042a52ba38fc82b1d090ece4a78e7500b61fb435086a308163a541d989911216289453590c516a23fac1d890011da20ac4329903507210ece3508f25076652b451a43b388161a143f68ed107661bdc37a88ff128a2614518871f01da21244278fab0ca61954430471f8fd61c7a1d9c7ed0fd61a145a88feb07620ecc31a876707261efc93792550e2204e42858217041e019c04080cd016a039438fc5d90e3e408a792ca2f29562a724a7ce95251e28945358feb129e1d9ca4f4e95a56a500ca0c4e7580b61a845ff94a1294d2ffe41a86010b12201c5c8cfa71f8d24865b78b9114a6298c516859312422a5c32e882b1f2e2e7e64a8dc29243294c543805b14c6164c35186a1012a268448d896116a23fac31a86530caa1d9c3b4877310ba2a4c54891db24de020404e8f4912412e465b78b91173e19744158f97192a4f625cfc05b0d421a8c5cf8a2514d629848628feb26f61d9c41a8a650f5e0b5c5ff4b9f9722184c2c98b9f0fda1bbc5158a8f133a245c1d88b511fd60ffc32986551da22174440889521f9372e8f28a2a973f4a3c5c8ca511722511c9be4b9180b61a8c3508dd71446296c52a94751fd620d43d7876705ae2344a054b6f80b61a84351868511ee25f44ff89f513e23b0c15883ff07761fb437786f727e6280463b8b9f140e280c1d88b511fd61dbc329865510ba225473a43bb93ee4a3c4fa41e983d20eec52c8a69152a28145418b6f0dde2a3454d8d7d128e2a8a5b7c3bb143a29a49478a5895af0dbc83744b1842a3ecc223c26904ca0b0c12043bb83d2111c25887eb0fda4f9c1dd8a7d14a6298c8ff8a970e021f1c6938b6f150d0eee22381e915ae0dcc25893e70fd6016c34286ef1af20eec5358a8f153a2e446bd8dcb1f6635644c790a90d5e06a40ce84571abe2b9ca4589d097230dcc5c843bb83d2111c2588ad71d2a1bbc1dd8a0f141a284c4a38a148777016c6bd93e71af20eec792920714ca20343b3875f1f23226c3884f25a982016c6bd8373128e29fca638d591e2342a4196821725913a560f4844709621bbc9f387eb1e2248ac74a8a149e2307a422384b115ae3c4437793e70fda1fac02d86851e4a317c7c892071fa93e467c8916d2942498a7c8d4bb12b2244c4cc89c513c211f4205835321493c965308a7b209628fc8b68db69e231bbc1b9805b14aa29445c8c77718021c3c35794a1092e06a48548f9095af12c49f387eb13ea) (ReplayFast.packedGroup 6 0x244c4ac899913c23c5c18083470a8e429200fc947003d21f623293628ab3053c79d422b8ff607a4007887d003e251c0078bbb0ff607a42ac868508ca423c9918417082a3c5c288822a8ab3003c1be8593177630f45738a3d138a181c023948b0ab2111c657870d09ee34d4793487d8506082496a8b611e76423c81c422b8c5618cc0a78682803f003c5dd8aa10b261ce44f6800f17761fec0f4801f1e760f440a783a70eb218c431a818503024f5c8129468803f1c441098465211e019c9918faf029e105c6398511005218ca007c01f14ca007c5128a63001e1fec0f4822b240e29ac59a8a6126f6331c6188a6314c2292c52f89511322242c1c68377266a21f46934ad58fe22b542d6487d8dde1dc43b9854d102240041d5886110ba3bbc1968895016e07d443e85b50fe22b5623f8ad490fb21f420287ef0b2e213c1168341186607ac1a7827100e203c259ac01f0ff607a4007822b292a27745b78c0119621ddc6638ffd15e61c448628155073e24ec6ad8b3506523f8a1cfc491073e4c925b7ca630e72299a115d447021a2dbc0869447194d007e00f8a550456003c81a94470f86007c5488a9d14fe41ac1bc910b123e2694241510ba23a30844e3506b8b26325454e864b15f941569428a90a06b007c1158ec9a06a2a22572d44b14f9007e3fd81e9001e2b9400f8cc785063ff488587ad002605541d393731f69007e0078ae5288e08ac3fd81e91ffa41ac00f815720aa331c0438b351fc6033489388011d924e8c1d182f928f24552893cffd20aa021c0ab8b351fc602dc7db850b1fb618d460b8a53222f4904528506b8ff607a40078ae51ffa511c1bb9335003e055c82a8087166a356c7f1912f1f6e02dc1d5877b0a1649a431a8c1728cd41560ab841d002246241d18f9f2585356e0ab8087166a3f8c1958fdf1a9a356a7f1c157016a36242bb4b35819203cc05a401f8ff607a40078ae51ffa511c11587c3003e144c7f18b35010e22342c992b30c6a296c61b8d4c9ffb1ebc140910a966b144c0078ae50ff607a47f18087111a4acc3428d4d1f6a14fc59a895a9fc7005420e93d100c64c9200fc081010601fc00f4ee386ee0bf2764c1571f6a0c9c28580b51b1218ca663c55304360aa47ef48bd87b222f49d18d450102331a572c22b0ff607a40078ae50506329c76481f31dc608fc16782d116f93b8e7768377066202dc9488c0f20cd3b263fd81e9001e08ac5728ca70506081c1059371221250d429b8b0b1af60912653c283002e0f647df9131074e053c569923d237e4dc2572c7fb03d2003c5b78ec91dc60cb4199837926920e9c1d1827b05021074653808700fe45543df80cd15ca019a771cfb507aa142c653924f02ae3a14319802924a93b263fd81e91d92086c2a982ab055246fc1d04ec98ff607a41bb8211194e493c0ab8e85267a356c01486af24aa35342858fb49d0b1e84a1a8b049ab7055c12292cf0c660e642859338994f144c65387a1286a15047f2888d1b161aba653c513248e4b5c8fe91b3194d2dbe1ec905516de33d6400832c998f01fc20e4b6f96de086c15591bf1a892dbe10888bd95c22e043c28cf488631e2c66d440380c601843ce422b8ff607a4007822b086222f457984030036083c5878063235a0f5c0a79109074609f420e80870a2e4522201caf30806268a579c061042e2c3a4d1cfb500ce053c95c44038f161c3c4d1878b0805268e29984910a7e4da2201c5930e1e14cc248853f1fb6100c49648df8f16356a45ec4310ff607a4007822b14aa22f4a4a88df145210146b889a291bf164c45e86911b3d22f642183791a2a29fc348929888631fec0f4800f045610c46008cb10eee3d54388820f042e22f49928fb500ce0e7c20e8d4d00fe03342bb48bd892e142c248853f1fb624dc49888e52826237a218c00f0ff607a4a4a822b08ca4c941fc84af117a0d0c4d184311446295c4ed8ec9137d268e835811d138922f67da93251f6e0cbc10b93492212019c1408185019a10746df8630895f0de421344658f02142c8fe9255248e46cc280863302ae495a218c5930d222b9c4a389d0884f3ed47db832f042e034c0334403a67e3f52172c781221108ae74283d9021a08ac40b866915c24b6c91e81571fbe2d7413991970e2d08ae1ec8b8116961e4c3ca814f22122d7478d827d15e61072086c77f25b61c42007c00f13ee2894086920717be29aa086c00f021a1fec0f494d714ca1dfc11591b710322b8413d91c3237e189c1d2422b8efe34ec9378b6f2115003e08682e5086227fc53e8a2d0ff607a4007822b1dc62a5a115c7a329ae46143bf875d0ebe142c13d89a2801f29f40078ffd152d003ea6b8a930d223dfc4d089611236164c2028301068a100c7c1833b0ba23e0414880ed10c2003c11582db109e10bc2328c1a801f268448d88610ba225844d588bd095e331c35c884f085e109c0074b47962a0c161828de2885f18d4214842f07561adc5a38822955f2b9c4e849a3a1164c0a47bcf1d050d13b620082db085d10c6172810d0ff607a421884ed13ae1ce451894d7243211ec6588a2e89db28a4a098a290b26288427686070702522c34888830ba203942538a2f1346343460094d7155e0752276ca290b263f8c4dd443185ca164c08684310f8613b44fd869111062f8c2e880e513e6129c39c89d31346)))) (q (q (ReplayFast.packedGroup 6 0x20e423288e51fca12742ac85110b1a1ba40e591cb00cd15667f28af124ae156431748e588ca197c8d78f3b04f646fc8e18627253521ae0078c1523ca2394764886b0cb646bc13d8f451d2210748df91db1fa631327a2d3231f523e7c313876290d72bc4315921b048a4864009886b1f5e0aa496a48e5a3ca003c60a88e51e8a00640ab92cf15e218cc20e865b0112145a7a2c00f182a479447292050c563d14920801b292549068bf8a9d25524bb43b3880b0e2a28bc0fa8b7914013d160078c1523ca23949028f4511cd481600786350cb6197c8d792a9231b085c9554f45a31a4812472c00f11ca10748a6878326892396232800f259e4c8c992923f11ca497c0a78f3b256e1c42472cf4511c948fe2898fe5235e3e7c8e15229a4c241b42029476a433493c2898fe50cb61294626895b27e21342908cdcb1459481e49d8710a40b472c9685203875247ce3ac870ea3cb003c60a81550c5a18cc31a865b235e3ea48bf91cb1bb2476c8a7880ca3b746fc13d8f9f074d472e38982ab0e1d46ee0aa92fea36f055431651b3a81a2a5a792cc8102aa4b3c92f807e990302140438c80982b20ac32e8c151e4a02641ee908b0a7a2c0c37486e324b218140e74dd9952e3764547519d80c601843d0518985a21d927eec157002202d487c81831fb9217e48f8965134a217a8c1c91712ba267442f51358a861e7262bca8918ae2a42894c0471856099c4a581ed20ea0e82893c24104cd206e416881aa23b08a44eb5117a85a284a68ccd19143d443e91e910b829e43e69b783a6a0d72a5c5038a35134e27b2833c7e90fbe0b1c17c4fe39fc628b281cc73f13e540d69e688109ffb0bb41334fe394421cc45154f31843e111a75dc30121f135fe27b84f50a72163a6adc0e51a6b0cec6fe91e099bb0ddc2584caf80f20bf2007c7f5001d23864708a9313ca1d445204c5f86020ce2618c6331e6218b25dbcbb715112fd654494df15212eee1a2834d13a52ede6bf8a9096df0d145fa40e38306038a59ac2c704cd24ee15683f69263150425246c38e6623621cfd3b31e49007e92385590c61003e00f8a65003e003c3618a63073e29843fd81e918be30c2361c01f073e16ae8878a60873f007c00787fb03d22eec2d58cf7079a0dcc10782170d8620dc941839f2572268c0ab878b12761244387439f842e083c6008cb10eee43141cf8d5b00fd1b0e00f800f0ff607a42d58cf30d8516ae00f800f14961fec0f485ab14ca30046588777166a3d543888877218a254c218841702aa4a6a2d5ca65177616ac53546c396de27722d5c46514be4d8c20b8415218a14446938767005246ea00fcbb7001e0dcc3fd81e9079a0cbc05b85ab177a007c69a8a52803f2edc00783730ff607a41e6832f19ee16ac00f893104a6276c2a983a70d864d22498ccdd14fe007c53d87fb03d2003c5db85ab126232bc5d94cdd976e003c1b987fb03d20f3419780b70b5620dc9418cf7003e2ef47f18cdd074e4d248b68eba99bb33742a94fe386e60f3419780b7177a32bc75dcc0f29c132be1b983cd065e33dc8b69349074e317c2a94bb79d762a4475d800f0b562ef400f8a5514fe2edc65787c30d2230f47f1916d24d53aee00f800f0b562ef47fe8eba98bf2ef441b82f706fa317c8e58e95048a18b403280610efa0f3c0aa8f550fd2118403c858b184e074275dca5313fe2a1c54b923f0b263aea7fec01f001e1fec0f48ffd04a6445a7fec5ab003e003c3fd81e91ffa29eca248931977a20dc17b837d18be472c5788fe51262091414182050efa4a7a7fec5ab003e003c5de8bb7195e1a4461e86ef0b261f0c7f1916d1be253327f1c9891206120a657c64b122e25744fe83010d2237b25dbca8f2256521c8b694888b572edc00783730ff607a41e6832f016e007c2d58caf1dda34d691f8c16995f007c0078bb71dda4a441b987fb03d20f3419780b7181e003c5db85ab003e51fa40dc81b01312ede00f8d35176e453c9488eed1a4e32ba5dbcd3514fe34d452a800f0ff607a44168099176e2b841538d351fc60dfc34885931b3d3f8e41680990c6a0f4c23081ad0d221aea69ac01f001e36049488eed195e192c2c98d3513fe2a1c75dc3010e0134d669a8a8b1352248c2414d358d22192c396891712ba08ac4fe4cafa0ce007e00787fb03d22eec00f8cf7079a0dcc1078217195e20dc9418d352572268c0ab878b17ae1c3c3ef849101061f0269ac217041e3004658877708f60e7c69a8ebb0f8e24dc6ad8dd69d7724c46ad8f169a6b24b46ad8c72995f003c00f83730ff607a41e6832f19ee085c5dd8caf14aa003c5dd87fb03d2007c67b821706e60f341978caf153a02dc6078a7e995f02dc1e684652646019c3dc8417082a06146538c731e2e303c6eb4ca78a2218c200fc00f003e2eec3fd81e9194e295453f89471539329e5dd8c0119621ddc23d8f550e222cd443b8953086212348478fdf195e34d43e38dd7194e24da69acf17194e24c2657cc73125a329e20b9330966b20dc17b94b91c821fa200fc01f14aa003c5dd801f14fe164c37d869116b23aec54e864b2306280460b83151bd9007e3fd81e9001e007c5298253297e295a00fc00f17761bec00f891b12c229f44ff923f225208ae1808dec803f003c3fd81e908ca423c99187fb03d2003c20a841707f208ac2c9801f13f6) (q (ReplayFast.packedGroup 6 0x46bc06e927a982734a43f08fb5264a1e7c79982ab2479239e16b83bb02da003c7ce883518264804473841d010e05543168633235e1b5c8678bb10f821d6c15283a691cf4b3c7bc88e7173a330c2c08cef19ba2f027f1d4e1152d3eb675793cf1abf1d2ca294c1385ae01340b6800f1f3a0eec41a8605225a357c20e808702aa070c0d2862d025e18d432d865f235e03846098c372745357e6af8f79a1a60be26afd2cf11ce2e74661858119de1b8c66ed1af1f3e42b2661ceaf279e1ccc04a4b9d810e3c943e048e7a19e34a43f085811b9a05540a780150026352447342d782da003c41a91a300962e7434286a10d463eb417682d706ee201c13386cb05a21f9a16bc16d001e3e7441a91a3173a1a1435086a31f5a012c1dd8cc307f23a4416b876719ba288c52d8acd13e933768e08d5f19ba3f8c2c98c21139252a44db4cc39f3a20d46614f1f8556087a661c2ed19860b5c6948f791e3e0ea41408f329f5b4314a298dd7187a02525cec00f02da20d48d1804b1f3a2e7404282ed1f5a0ddc1338269220a08cc10892cf010246bc9684fad82da2e741768085001e20d48d1804b07763e747d68e91220a0b5c6948263055643de8d782450f3d3eb60b68b9d001e20d48d1804b1f3a0bb466182d71a5237347bcc14f00ce24ec87b4dcd9f5218b2661c08501120b3460683a90742098c0a792b6973b003c0b6883523463e741dd8b9d06ee201c6e6841d259e330c1088207235e4b447bc4dcd810e055431691af0dae0bcc5d84b9d801e05b441a91a31f3a2e7420e86c90b022f0432f91af05e633bc1508c5f92760e825cec16d001e021c5ce87c102aa3e7441a91bb0cbe46bc17987e1054224ec1d34b9d801e05b45ce83f902aa021c41a91a300960eec31693ed05e609ec5d883a70dae0aa440382630686088c62f94649abf28944fb8ebb138133761809464973b055441a91a31f3a06fe96780fd035606fc78f43bb801e05b441a83bb0d421a8c66e8dcd23e6357c5ce8e91058a0b2c5b987e10f1a44225cecfad029e4d243cc927b00ce161c5ce8b729f5b0e8c1d48fb505822dca6afc6a3106a48043658d5f1d223b2616287e69b9b337400783bb0d461a840b68835284a21dc8cc8d5f1d220b143f38b730fc21b143cc814f0c6245fc28b801b1c85357e7ce8d5f029e2c3c95b901a9abf3c7c1d4865f04fa18c48bf8e4299bb003c1dd86a30d4205b441a91a30096337436482ed16e6357c0a78dcd02da003c7ce83bb0d461a8441a91a300963374364843b1d923a447d682d69d9305b40078f9d077620d48d1804b19ba1a8c35086c908760bb45b98d5f029e3b247d6c767101e2a72764c83505ae0b341d4443b8eee3d521ddc16d001e20d41dd843b0112160420e8ec91f5a2f0432f91af0f3233bc869c29b054a0e82764c581106a468c5e0865f235e1e641798cee97831ba498a862c8877003c0b683bb08763b247d690d323e62f0432d865f235e304c8c64bc1906a2bc45e0910f041e085c902427395e209f41399205a5a202025e0cfb507ae161c5e051f3a8a6471e04a915d8e7e3aba869cfad1f3a20d436492012946053c3cc8b0f0e1e4adc4a9917f074218ac36b90d09f5b01347ce88350c0a5094a51814f2206337c3cc8b0f025e1c3c95b895322fe0e843158e91083a0b1436e87e69d93003c41a91a30096337436482ed16e6357c32f814f0c59357e176879900ce0b5c1098c0d04c51b2603e90c51fe63e1a21dc83519621ddc8bf933b179a12742c386e30c0a4c4a1ddc00f02aa528a0b6c00f0ff605b408d83b305260eec38f8f028777003c3fd811b07660a4c1b9883900b61a8c350868518a6012c4bf8cdd24e60eec21d86c9058a453423081cb1e751b2622d845903960b1c1608f3b0ebd10ee20f87bf1abe11621ddd0a907be142c3c0905885270eec4f7416d801e10ec35086a302da20e414986c90cb646bc17388f9012a239476442e785ce4db2149c00f087605b434282931dda16ac2c98c5315ce4792149c2932431376635186a122b90a4e0b6843b08ca423c00f917f0c5247cc1d3416d801e10ec35186a1052618d4312865d02da23e46ec88111b9b0eac87c416d801e0a4c32e91af0876197c32d86230c4a1a8c35086fb1a3a05b49028fb521f2004268ec27b1e761d8a149c43b0d0a0a4c68e92990b553476149800f08761a8c3508685240623e477682811bb216ac6e6859315ce47941bc8d1d1f6a44247db82ab1f593476032850b267a1d943b38e911a3a471a6e6ceed0b56164c6e683010fe2434c5168a87159e2a4a901c82b073d0a4e21d8685240649ca0b6ca9d25524bac2968a0110160c0451784051cd23e0c1a28b7903b610ac9958b270526080c0b690cca407003c4bb843b0d461a1400f917f0c52480c20e914d21f21d9c1d591c7901e29ac52d91c7152d25de41589771041498e0258268a49b45fc920d1cb0e1e14dc033443b887648665488ec9953221ae39b8a42887721ac0078c151d9210ec6ec86350cb646bc847921918c246fa90cd1af274633e490c443b801e3b24435883915e23f94927924107f2105c20a88f90a2218bc585839b0aba1ba40e6843b2692479419785ab200e5192920caf11fca493c0078eed26c64cc467c853d07560f34965860523ca3734637c30118dd47964e48f45a5f62732764c00f10d6) (ReplayFast.packedGroup 6 0xe743c193ec873b46fc8d791ba85ff18040238381233e107404481be85af453c02dd12d101e455c88883c12032280a00fc05b003e05b62d591e52452401c73a405b80b60214044801f0082003c0b68eed037e08762d58593225a464410e87690e5a203c51683c113fd08765158a87122e267401689fc837f180402391a307023f1c3708fcc82db007c007804110560e7c68b8bf480b7003c020816d00b6007c300821d0cfa06fc47c86a10afa4b3c11e924f05ae0e8c1d0931504ee46bc37242d78756431c3728635102209f651a8405238108f62be84b90a1a15aa0dfc05b037d0876007804102da016c00f80fb11f21a8428892cf043a493c67c925f18263ee210ec00f0d423f9491f865b264505b600f8041001e05b4776827d047e44b42d58593043a32548c887f10602406210ec2ff01f623e435092cf043a33e4141823d03e50876350924f043a3f9491f8635235e09ec63082ae84fb003c02391a307021b6417e942f23c609020b6c82b182a0e7c6ec405b8c0220ac32e882107ba422c2c18f18803f003c02086010966016c00f8049240205b40448fc70db61b44578827c82db007c02d800f096601040b6823f073a1b2435092cf05ad05b602d800f096605b200fc05b001e12cc02083bb010a03fc00f84cf02ae02d407190f8899f021404484cf010208cc1049150899f1acc309848d0e1e472c3b391af25a21e74342851b153a203c4068173099e241c4c68a230786195a267c43f159a27dc61089b6887f49d4512401f850210fc00f8b7f0101007e289848d25ae432c00f443fa082368a1ddc041001e016c259816d073a1b2435092cf0776133c1048403087e1c4c687849724ca019a267ccbb077510fe201893a87772b2c2468082873b12cc0dfc6a302aa06fa0b6c0fb0d921a841dd40fb8d463c9202dc00f0966010402d80fb02da022421f827d0032055c87c8f1d07520fdc03191af0a2e0e7213ec4cf04fa0e841d4823d029e481a21fc08905023ffc168843f16fe133a21fc43f19f1133e721848d010110fe11e915082db12cc07d823f02da1a84967843f05ad12ce32e8976887f31dc232816d26461a84288921b247e3e7c9679256877714442ac865f1a3a46ba16bc3bb0dae10fc24684970e1a0b5c041443fa0361c4a1ddc3bb0e261c3c20192b68777123424b8083047a1c4416bd2650f3908f64a987c9256d05b676180951d5e269c03e40fd86022baa07dc15523763c748d7405b801e180402391a3070220ac02d80851f9a1b549678101227d016e17e82410412343c7b082688083003c3fd816d106a010408d805b07660a4c35086a306e61b3c38f887b129e2862020c00f02da08f40208cf7079a0dcc19780fb18a6012c9a483a705ae154a07dc3cd19ee314c1078217269246bc95c863122fe32c2020c23d02da003c41a80fb07f2105c20a80410776314c7d6843f0f5a03f221fca0114ca401c4e54041801e20d4629804b05ae010435080fd0ac612cc677878d0f3246bc0e58904808301046eb40fd8b021a843f382f5087e46bc37440419f0e4314a298ec31d5e03ac05f83490082043a07dc16d001e08f407e80fb077609ce5d98272873b0e7431840fb85de003c41a80fb16e60b3484783a081fb05b40078f9d01fa08f426783bb0dbe2e747d687ad250109ce1398a3e899f003c41a8c5300960b5c43b87c10d42158c2598b7319de423c690879889670bd48d7862a81fb05b411e800f01f60eec7ce883518a61b7c96784b301fa33ac7d685810fce1f7c17a91af0f3e4b4428184ce89671b7c7928fad0b0212cc3ef46df8d421a8c7d643bb906a2f2c8d1804a81f7003c41a8c5300960b5c07d8587211e0eec36bd01b0e210eee2c3908f0f1a1e643ed91af0396053c7b2818881f71f9c3ef82f50f161e648d7908f0396053c0c486e90dda116c97f80df01f61a847ee42d7906a0df436f9048847b05b4007883511ce08f416b87af059a0b4c1d08fb50b0e196c6ba8bc085af003c0b6883507760b5c11e88e70dae0b141658cc29aeb1a149394cc39a521f847da91091fbe018466e46d7801e32e47da85870dad32e61d183a1029e055c2a9923c8daf003c41a87e70fbe0b0436b8cb884e751ac543423d91ce0b5c0b683bb047a1ebc139423d91ce0b5c0b683bb047a330c16282cb1ae9404e5298a2321fa27d26bac00f1f3a44b402688350fce1f8436986cb0ece48046ba8d691fbd330e11e88e705ae01340b6800f106a330c36985870d8a1b2c04492011ffe35d400c92e49aeb35d40978cdf01c2060c87c4fff85022df2661c8e702da003c7ce83bb106a1f9c3ef82c10dae317e7998c5e8daf1f246a4423d91ce0b5c026816d001e0eec41a823d058a1f84259827394aa32545d98cc2847b003c7ff8587010a3e7441a92cf020208f432f86dd0dae03840979200847b09cc316814f00ce0ba43f082d51276343c11e4fff906a1f9c17491af1781304e0a7893a91cf0b5c1dd800f1826239a66ec2ab2555330e53088b313f92f065e086050dc5133e26792a2896712cc6a44c138d421a8c66148e785ae0eec0b6800f1f3a20d44738c13083a021c0aa8cdd0f82320466384a122aa01fc7ff91af1f6a4e8a66ed0cf0b0e3ed41d39013054243da609c00f02da20d4473942505ae0eec7ce92cf1ef2304c5ce91f30b0233bc3d68bc11e66))) (q (q (ReplayFast.packedGroup 6 0x362405a50198bfa413a809caa114060edc50d4d5f9abe285a294c5290a4a1ae27eec4bd08f13f46501874113f917062fe85c09f5b11242278fcc9f171cc450a4f6b94821d1c5434f6587764cba6f9c2171be53d8660187f09e73198c3c392669e5b1fbc1c94ef59d4a127c3b0853905821f8a736c5f91cd93b26179821104d1397e02582629c631cc45444dd78e5e375a6eccb4b00ce208c1548710866b035c19a4dd78e7628fa6e6c2f304d20aac3f14da386ea41ba6bacab51459357e4ff83b7152d353e22d921f08bd348639a8a9099af335c77a4ceb9e5a2082618c29b0fc5054e0a98c3099bb290c661c747151132e685087fc98ef4fd43fe4c5f8e9a28fa60ec743151930563a391c498272a843a08a8e97eb0bc422b824f055d2f2e0688b8e85270a4c00a4bc9838230725e0c7470e9227625d9c4bd09dd2e760da842a971f464c1ea829d074d1f2655087c914612dfe6af8eae966b253c7e64b059e4e35fa565c359136925de05b8e5c929f074c0be81810b8524eea6f8a8891f31cb454748f793ca239e3a28a8691cb285c43ec737141521ee6578c0d166921de06585c48f9327345408ddf14351ef650f8a35150a27445f58a068ea33e7c1558b8e8e3f1ccc4da46e19d4a1d9236fc37726b91b66795938c8daf198c9db88211e563df42e346d58bf635fa369cb0d1c860864032849c8d9f282c50d875113a91b263db8764847b08f44fe462594ca4f3460b456ba702074a2acc53b0b1d14365818fda894b14fc25244cf8aa60e9a259c8f7075111963f98040882704a402443f5890228e45f389bc847b294411e8412877709ec3be875e87671c9c3f1439f8112021c20e439b84ee0e9a17fd0f90aed0b5e16987bc8527131c564425d94aa29fc6938a9c84af20b404c423d860227f2112c4bd091a256a0b9c731012905b61c08c26823720d48d140fba222455a020c7f5003f003c3fd8041003e046c1d9829301c720e40b6401f801e0104300801f01f624948b6858906e638c43508f8b2352038a07dc00f003e20e402080fb02db0dcc49040fb801e007c41c80410c0203ec20b841502da23e4350857d2352201a0b6c415082e0fe441c86010d8e24841a1816d0d423f4475780fd012905b620a841723523dac2be88e5233103ee007801f1072010407d816d0d421a8c47c8173037f20e430086c718a637820b9c5830da6423c173910b00cd05b600f800f10720104300881b01f605b43cb867d259e4dfc8478dcd074205540a7894b00ce4b34910924f047a23e20b6c00f0082007c41c86010d8e314c02493630cb6160c90d8fc681f7003c00f8839008218043638c53009221f407186a10d463f1c2c186d3211e11741d082c105364b7a071c60110721b1c9bf908f1b9a0e840a7895300ce4bbc388401f801e0104300801f106a162440380fb01c62ffca1286a1179103ee0b686a303361baa071c0e3001e0104300801f106a201c7ce858901f60fd435086a31f8e05cc68b825d0d921f9c3f482cd18bd03ee41a8e5f0d421a8c12b878d0f3246bc0a78ee902fe0e8a071c00f0082007c41a858901f6038c1fa86a302db3a44764841c81c7397c35180e281f7003c0208601003e20d44038f9d0b1203ec07183f50d423f1c0b68173a40204a4774865b0c4a3ea20b6cd1704ba1b243d787e681c730043bb8256803f007c07181bf02da2fd400f81bf02da010400784b305ae100c0b98fb50f3a46341508fde82e7003c020801f01c606fc0b682d70ece12cc54e86010a36196c2c184970a6e46ec277841d094e022426981730c5505b60079203044a05b417f8fb50f4201849d18cdc85ff196c28592591d2210741658764844b11940b68783235e4424140875924b210720dfc0e3003e003c0df8cb907560f647da912d22b6196c8968d4f0a163f6c9a1926f249d06fe071801f001e010430084b3037e2a7416b82ff0b06125c27c822500910bfe7da90ad0f390b5e388870f041e085c24b89a2844b003c30084af00c6146c32d8583092e490438784ef0c561d9c2538d8502e71a142318a99101e20340b9821d123625844d08a6314a628b44f28593078608942ec8f3910c1087639c89e6837f119499240e3803e003c020860106ee201ca4a882b1dda038c17f81bf153a32542d591e50b262bf4573915b0c6a1a141d5862d26920cba0dfc16d037e0b4c16282cf059609843b282110a161e820dfc41d0d4605548db91db27d905b68a691bf083a46bc351824481c7007c0078041292a3bb4071816d0c020ddc403882b292a1e5c8a7915b101a0eac31a912f074644c41088157249e268c24485830a0e15120b6c00f0c0252541bb880710563bb4071932501f6196c285921b24aa18c40df8767269235a419740e38c020ddc403882b153a18041bb8807105629ac2c9932501f6019432d824524361a140df8aae803f0104007801f01c605b417f821d05ae20ac32e8821103a422c1cd8b04843b003c020801f02da0bfc0719203043a3bb21cecdf1140505b60b680e3803e003c25980e304fa0e748098a91140244e448f89a5005a28ba1cec3bb073909f654b8b6b1541038e00784b30082007c17f827d073e4a9431a91bb083a03fc16584cf02ae3f7c07180b4873f003c00f84b300820bfc13e839f077745343b38f3b029e35a487c439f801e007c1cec41d0d46) (ReplayFast.packedGroup 6 0x34c0e38cfe8e4b0dec02382b3010a045c30386258e4a15e61bd80472532099a22ac1170c0e0dec023845501920044159811905d6099c6068aa50b0a1f8c2a084f288ab011c1bd8c23022e181c6bb811f86f6011c764806706f6011c17b8585184e13cc244803c822f03cc1bd804702662eb46348d570192070408f8455184615e408b8625022e11540798d570382011c1bd813301ae368c812801518c918967e384f51afe14e47648066822f03cc6ab804706f604cc0648bad18d2035c08b811f08aa07046118579007e12f423b801505d602dc7e3844704ce0acc1088c0d0592019c29e85850ec2189477645798bc212ec9504455823e03cc85a845518d2011c26084f70af24bea22ac08901e6355c0e0837b008e23b468b8fad08aa44c489348ed81e6011c1bd8133019223b46bbc2b3154923b61bd804705ee15fc1338c2b09ee07b425c803c823f011c6d280f31aae0704023837b026603245d686af18464c34023837b01e6355c0e08bad0d5e31a408f88ec9847081c86c801291db011c1bd80f30266035c3fb82b318c9047e357801b0fee111c879938a822f011c1bd80f30266032406b8c69022e35dc1f18d57038242b425c801505d6047c61382cf11d9047e079804706f604cc06480d718d2045c6bb8d57038212e400a82eb097a047c03d8c2302da2a9208fc0f31aae011c1bd81330192035c63481171aee070425c801505d612ec25e83e3023e20b43fc50ad808e0dec07981330192035c63481171aee42b497dc067223308441788c2aa15b122427a4c6986f6034c622c1c709b52e6e9b5806695bb112c56e85b0889716542c98a5c822f081c1f1911881e703cc08b837b008e2e6c04380f703820acc622844b003631a2225c11706f62e6c0e084db01a602dc62280f701e6011c15980871f8e067c0d280af0896111c27a8211065611dc0338b890b0614ec29e83a32302208c64a8eed0b56164c60b8dc324552e6e01d80f3022e0dec02380d70192034c08985df015e112c27a84bb0201177e00d82071f662e6c0098101097e3192225c0af091242a403382f10bbd03ce08b837b008e40940798d8d0982112c06487f7020103ce1bd804721de045c07981a5038201fc26d84bd01a613dc27a853921524f6c0335025846e0bac1334e15898215e42794d9d951e2a843a08aa298272a5c547872f1545045e08b803a95bb334431b8a788e4b0bdc55245dfa24e1776044808505d6099c03d845688970dec02384db09ee13d40e38539023342a487280668077011c1bd811904ce4c0c1bd832f008e0464133844b09b6180c0968c45089a345c17582f70662081c1e683ab23362ea483785dd1b1a03cc97d803a8bbb13041d7872b0f6a15a470a8a9b18263344408411986f60cc4103832f079a466c5d48047049a046481284db0c06177411b87250e5243cc98092fd083e01e422f8579107a13cc2a08d9c82330dec198824d040e0cbc8cd8047039a07042278d17023204cc2f987f906f6466c198824d065e113c1f0906f1a2e0f7c1e6897b0e4a2b7469490ac8233011c08c85df046e1ca403c857909ed177e120808905a234a46bf85df09a64c2600c81008bbb0dec0239025025a136c2ee87f8a6070dec197906f05ee113468b8aa4a6030dec023803b283633fc2258266a5fb03cc0e08cfea5f712f487952eb8aba15a43754f2ba5a603640318f2b1e5e201419752e586e6366a96fc5fb209d41de06c83790bfe41dc09b44e9a5b61c3c04482c709d21f7a96dc70f19de1fa4274c4e91c814b561f1882d103d4b46415881f103a4b3e3388f2ea59b0cbc7db80d90556019a71ec3c11c794b2e8fc8a1ca5873cec38a8217041e416429a80669c27060c5a54115822a17820c8c1911c253afe75f8a58a5670d3c4e74d5d8efa35743f052ad82863652955c74d14414aa63a68a0aa54f084c5874f6f8eda3dba952c1c1278148f68d6923c932f265c06152a38f1a1f8a94fc47b0b6d489e91390d6a22f445c53e4c5f983a317a0ddc1bb0b593b2e28893e50eca3b2c00b82849f57050c0ee83949daf3b5c97e8faa847707c411d5299877a30aa942c34b13fd4a0e1a58a02a4e7218442e884f24e603b4785527d82860e52563cac714f949d610a837506590af601b8033057a2542939c869109203b45d2526d8e9a1d3c4ec526b983a2a62934c0b7049144e65948a9f22722a2a594cd73165227aa933cc1d153e317e54587471489307662f8c1d148d3afe523848115190b8e1718ebe98bf1d0462f4af98eee2be292cc3090e01495e1a88a2aa443488452950df8e6a2a62458cb0f0426019a349c69311610ebe65590de871f0ebc214828b071d493e9958b6d109a0ebc214523f8e5e2982914c735142d48863978a50a43f49c43fe4f6b9bae3daa726ce4d13c5484e57389b4a40f0b844f65205a55a295a66bc82119ae2072901ca7d149e28f461e8a5ea3e7293c60b8a5ea3c70bd43f051db8fb20b043af51bf863e274a08fc45d023e11628dbcf5d08b946a60238f70a3231cbc63f89c6a31b17f4782515b808e098a6ddd083151a36ec4f551398e9227a2888d21325d1443e1c4845682b3019c79c81589d97021c2888ecaa2170e1c13050fd89a613ba87bd15f15522812869c34b2601432e1a58fd09aaf0dec6ab50c7a7363a72856ca9b20832a643a08a88a037)) (q (ReplayFast.packedGroup 6 0x4c00a8011007e00e404b94531e523c5c361807d0bf61fd427b90c50ada1a440b984c31f0d05ce3f99312812f1b0c00a8013002200e404b87f50da63e1c2ff88d911ae046c0b946d38fe602543fa90c50da6457246cc73f0fe60252369c0970d8601f48b78f17106a17dc40383771fe505ce1c08b34812f00540098011012e23643f98172812f135404b8cb12331025e0098015002224dc3f980411bde1b0c04b8ec3292a1b4c639864116ff165464746d390521e24387849d0a7201948334097802600540088097125a20a43c4881d23322f346584097802a1b0c03e83c1012e2c32361c6c30da6514a361c079002a004c008803916721b0c76187f5218a0dcc41b88070fe600fc794916d0bf63c5c7c38041089636ac57346d380f20054009801100722ce43f991c68d870c4c00980150d864a845bf86d3279d4a8636184651bde004c00a8011126e00fc01c8f2922da3c5c3568f870c6e2f9c86285f125411b0e7578013002a00443f980950e7e514c96f86c29e53180479453318cda30e298ccec31ea30d1418088ec991b1ff46468ab500f932361a180150026004401c807906aa235c59b8265003a3d44646530d98a620e474191d586e6201a895c06104f6418a697c8311a5d421639587f8a0d7422c69d4d09950a41ac3fa912b1a124752835c7f520d538060728d769a1338045358a35261a17fc348871920d62924256873f0bae27b40728381210a170c6848130a10b1fbc05b80d501ae281c1a2832103ea1cc45878a8ea0d74c342ff86b3210a41ac68b8843262717fc0238d1707022cd404380851f8e1f7461383bd877a09a2842c0d70b8a42143f98a9706f2035c2458495125a3cdc1988fb5040e3462842c37901ae421443b8f37066214fc0c39472a61b1acc8c4d18914d533f60c386808bbf19ac67e40f58be6011c1ba80f701ea177c01f50eda1da1712981d0bb08ad4c0602484f8a5fb03647ca52fb86124bec4ee8c3514c54bee1848ae7242630d44e4529d9f8e021c6d292998dc61bac0c081ce97ff1fd43f986010b1220d45ff892101120dcc7d390cf1fb3159c27b46c79072180436348fd9f3e061c38a853f08ea4a7403348dd9f3e1c523bac36f26b9187e2ca805f101a16b414c816f0a56217442b805510ea22e446e861f0eea030c18a88fd0fe11dd600380a31fb1187e2ca85ad0a5612043ba4551800e028430f8dc10aa213fa91fc5411665489e29f867ea41f17dc7785189a31227428f0ca29138a2f745095189a31228d28d5ca5f14d618ec52e5189a256346a8b7c6911a37346c3dd512794aa446631b8a72a1e706dc86cc68b0d75133e0bd84ce9d230e9c1d081a11d21339e1fc83a12191112e673844b1495432620591e0a16b36a48d5833e9ac3358452e50ad880a289a673c44b19cd427e4e08a5f185a289283eca350c82288a830ca23036e26fa7e0c08905f1204e1d888129f5b05148b74f4fa02a483c4074ca39e3a328c1d14dcb8d4215f43714c699e06489c9c491e51eee489c6348dca9b9b27ec5148d77880a2dba668d1e700cd31a61ad8e4890ef17fc43b4c6590421e1c6644c2394a229bc31b8a7a97eb334453c8a850c6e296a5d6c82b160f207c40e83db199123f67a4877491db0f0418f48eb9e6a3f24392cf9f213d1a0e79b80d710323cbc24a85c8886b283c4f78d23137110264bd9188875f069c357421f9c76536201ec04706f6409410f85fd0be6180c01e421f89ee467c25e90c8807b00ec01e804706f6409408f8079082e06940e0812d016e06840d482230812345c1fc80f30e520ebc3198f770766432c19c411f84ce0994178821e807b38ec023837b204a00f483e84170d0500f671d804709c61024079837b204a0b5c39284f308f6125c033803d04ce10d43418b23082e094c6398f170f8e431201ec079023e00f2392c37b008e1c9c5838267082e0bc4341c04709c60dec812841f038206940d481a1025a02dc03f80c700ce115424b84f3094e125c38792411e76150c3178a7f15ba292c47e8a4c881303cc023837b204a00ec220844304ce30ac03c919f034a181c30185fd025a20f4204821f08aa047ca0d84e3897a1234279445580ce2d2c66d440980c2084c07090610e5213ca1d9ca591f82112c2d840f3808e0dec812803b05ee2cdc615823500f2070407983b300c20aac14e82a904262fd4230919f034a105c418883b0bfa17cc09680b701c24184204872709c63732204c68309e615b48aa8dad0812296c56e8a84881333449a943b3808e00ec17b837b166e30ac11a80f30382019c10f811f283612f424684f308124a9423081a5030604b208fc37b018e4bf2079c06300ca161410f84970f320ecc279403b86f6011c07988ed0e4a4094877911900ce00ec17b8b371856115403c81c1025a032408f84bd283511562c28e150f6215043f1403b88aa032401d445591da4464033872506f6011c87781170c0e2eb455988eb097a11525d6c49709121152475c72506f6011c87781170c0e2acc22a8117008e1c942fe860315660ebc7ee4725822e17cc30387f888ab3d3c47542b3856602dc01d42b3822e17cc2fe86030c0e0dec0238455094e0acc3928a69158f48fc53147258e4a29645518c0f15051c969108ac70c4b1a4416c445591da1c9422a8089022e181c1bd804705661892476c0f306f6) (ReplayFast.packedGroup 6 0x208c402c5410b7d1f7679b848b097216fc66587dd23ce012427a47dd89163e9c27a47619e6e0374197833302c6170c2e28fa7199619dc245820b00222c14261c08702ba50a206ec3d911ae20ac416882901ba005c00c84c30e321f7462d876101a21fd41978eef1f4e201403285c51796127c0a88b05011210723b0c7dd11ae130c38c88bd105220b441586d30fea234c3b047dd89861c6445e80dd0032005c46b8829105a20ac36983d928c21f7402487f518ca43e41d18c5d1a761dfc3ff841d0e1e021c5828bcc98cb235c1ec80dd01623fd262ec3d9074e4ae40308c5c89871fd42614c5d80ca0a8433d8b808987130c6e2476194ba297c6d68a4b0c6e427a261c8d7105a130c3ee87611ca51f7606e88d707b2034462e832f042e201466585c28ec31b4c46b882b01ba22f46d6809d10520e343ee44c391ae20ac45e80dd105220b436983d909861d8462d48bd81ba006400b88d7105a119449b8af11fb64c1c45e8dd098b7037400b83d916ba02c493d8eee8ec336b404e838d0ec21f762258ae908961f744e18e7914991d8600c801701a23174777806505560a745c78e9102a2107404485150ec222fe4e5809714e51f762e885d316023dfc31b8f0d248a186c30c86bb0a96050423581b7110a273445f8f57096d037646b882910561b4c3ee80dd08ca1fcc3fa884b18b6234e4258dad08962ba4469892d949a2c0447a48d39cf23d1206ec8d301ba2e043ca877f07b21f7446b86d326924ae4400897e91a70f647fa88d68fbb03745c088d707b21f745a5879301b24b3412488050b931c342e447dd925a03745c088d710520f646328c7311a61f74033879b01b20a0c77747dd8da6150429e938d0fba4c02469c8d7170220a4469879b0a824e343ee8bb491a7234c5694c8d81b22b4a639c8d7105220b404586d307b220142fd832d259a012c0f785530f0a0a1c164826698cb235c06e8b81105a20ac1ec8fbf074e0684400832f259a3e2429b85410c563e846bc841c975b16fc2e185410f7124b606e8b8111ae0f6403288012599037646b86d307b2205c49b8f5301ba332c14e8cf481bb48f40f7829d01ba06147fa40dd81ba019ca5e8eee91af0f64410892d11ae24de3318464925b0f6440f88210a86025400b88d91a8e019c78d80b120e523660308f4691af0f6440f88210a8602547a982a11996019c91e818503de3bba369c3d906f23cd4196832f08ca034c06488a9053a019c369881f0a862082369c3d906f20cbc0698f3508ca0324454832d03de0a7441688d7010a0a1c5698b810c6a20ac3fa80b723e60f641bc832f01a63cd423280c911520cb40f7829d105a235c042828715a6019c5c0853f0e1e18d441587f5089636b405b86d291af056c87c841d07450046041808100fe0042454c3d911511b4e3698a4d182e2972369c3d906f20cbc06980b7065a20a4415861b02720e9c87c855303de0a74143938f00ce14fc29d86b90da6181c68146d38b624812261c82d10560f6451484c306f23cd41978465144602dc51386371ebd130e41684c30da6289a469c0d90b8522a68488fbe8fbb0f641bb913123ce0cbc96680d101b21e1478d815b010a06841438fbe89870f64416882b145220a451884c30cc62e043ee8f2b1cc11f763318b81105a058c06c8e608da720b44158a291376320c6b344c388ca288c51386370d1616542618a210d7215b42d685b108f602dc1978fa7100a13e2261c637188d02561ec881f10422c8c5a5879502f646b410792b880fb28e457389bc80f31da4685403f8a5216b201cc77f1151005600a8b06803b00446468ea8802b2b7c63240118026004400a8079003a00e475787f30da500e601f8ec3098601e400a8013002200e41bb8cae807f1fd486284c300fa00fc78b80150026004401c8d8d0fba20ac639809506023d443dd80b71f0e0e043028132812b130c04a807c8fbb130c03e87dd012b3abc1ac8301098601f42028eaf0fe62bac04a47dd807e3c5c3ee91a31f0d1f76261807d080a1fd480390c48dab1dfc5d68d068da71ce404a44c3898600fc78b88390fea431462988071f0e0d0c1be83731d5e3b0c07587f3012a1b0e1148be082b3166c0ac44c38fe61fd48628013002a004401f8f170bee24dc2c9860128a602540208def02b31a645f140978b362b9a01fc7f50d660044009801500f2025ca2990c50d2200fc01c8d7f0c0e05643fa90c500f2004c00a8011007e00e42c986d5126d05665738f86812f004c008801500f200743f98737012901e63fa8013002a004401f8039012e514c7948f170d8601f486286af098617ec27a841d092a01e4469894f0da605648c546d3802a004c00880391b1a16f47b8916f1f0d0566008862d0b8605dc05b914302b24c9498c8c7280f3005400980110986025ca298039007e17ec27a84991e523c5c27b856d218a01e4641902118823e1c4968635121a20a47cc91b0898743140098015002200fc01c809728a63ca478b89370986181c73c8f868987004c00a8011126e00fc01c809728a63ca478b84f70fe615b40208f0d1bdd01e604b945300260054008803f007201e426188d7218a1b4c7c386071a2e05b43ee84f691af025ca298013002a004401f80391e5236343fb85f100821ab42f046d38026005400884c3126e00fc01c809728a63ca473c8f168987)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18647c0851c8a930e3423286350be210fc33c8829089611fc6d683010a92243c4ca8a2714ea29741a28f7f080a306c2e88b15188e3e0435c82910a96354486a84b68a93040c1808465089636b42f886350a92242c4a88a25068a35dc3f88dc10c3230cc053819301e211c40f28e328a930c041c684650c6a17c421f8679089611fc6d6881716b2306c571945f08f615244a286190a3e1c3c47a8a2b01de12048624549871a119431a85f1089611fc6d6945f15c6306c18087f11b821864234851f0a3b491435c81410a92231223fcdad12b2244c5368a2914be35dc18083451866384407780ed03ca38ac6e08619028211c46ee443f88ca3ae43fa844b22ba10fc52f8ae91a2e1fcc51e8c3d14f910fe8ae85f11d721fd428e863508ca19e406e843f089611fc4fb8b2197ca270223fc4650cf20374a6584650cf203749f08635071a0c046108b27138624d41808e251efe35dc6f6847f01da12045e2451da2ba119431a867901ba17c475c87f508960e3468b87f30a3a28945108c3d1459147628e8a3b14ba30f4538451d9b8218649048f7f0d721aec28e8b21218227fa590c40506020d146bb8b2105223a1c6ed515d88ca3ae43fa844b22b6345c3f9920aa2b7292c57389bea217311c53350c58fe237042348141110a22dc4278f13090d2ba65748a5ea17b27e45f289c2a0e7345c3fa89bf1496112c5734eb988ca3ae22f8c4650cf2037431a825306fa0f4c689882d0a861fcc33d818108c20bdc83985f11d7229d439b8a3b0fea345c52e90919842270a2f8c4650c6a19e406e8253105a1fcc689854307a60df433d818108c20bdc83985950be227ec18087f10dde29fc5918a7a8be3119475c82532122119431a867901ba20b4689854307a60df433d818108c20bdc2ca8de915ce280c82689f70be2311c4f9509184a6165423286350cf2037441687f31a26150c1e9837d0cf6060423082f720e642444db830113961fc459186ef138d424612984650c6a19e406e882d0fe6344c2a183d306fa19ec0c0846105ee41cc68b87f51b5a037484890bd218327cc61e89f6a17b16546f85091905a1bbc9e48b231cce2404521507394fa29c44ff8a930d1637a462391a7139140ae33280409feb0e8c977817b00cd3fce2fb8f530b863a347f3c0cf00fd3f6e84783a29b7f01045298be70c6a095c8804b2586022c92578cfe515e201fa07dc3c101f5300666f8ca295bb112c9018add241515de14183a6887730043bb843b07761d743af801d221a36fc5788fe7030a15da7d0c83b2785392e37a8e4a90f70bf4042887a9f1312f424584ee9f0f4abc5514abb893e2aec03f4f53a0ba42f27a3c7110e1e085c24d80669dab03646cec66f0b852d06155821a87671fcc1d984e71e7600ec933493186de3d1c0648f531f0e3d1c040803b0766139c79d893108ee2d0415594350e461fcc3b28d9d111a475c14082929b3b3b546ce4f879e8e0324040803b0766139c79d893106de0cb415582070f4201fc29b84789ea70cb4103807e9e97105c1d04f4786de0cba78dc7b50f6e007276acc5f153e2a3473c8c548597415c1658e55882e0072273c06300c20f840698e550f410ece1d98ed509ce3c6c5694ed587c60dbc17b883116e22cfc0c0937689cf0ecc01d87f307c6139c72a926a89cf0ecc01d87f301a62d2c93543b387c60dbc1d984e707c60dbc19783b3010243045bd44e797520cb406682ab00ce150c5bd43b3902e20cc41887f307c602041b787f7065e2b5c19680b726920aac10383b30c6218b429b91cd1af215846c480670a2600747d68ed48767139c1d94cd189921ff43a0938489cf516c3a084c9a31e1ff2040c36f0106150429b853d0a864c1c04083e3065a3cd4103807f1fba11e402584c70992409400e84e70fe64af2273c833038a40ac22d4081810615042a19307156614dc1b78081079a334411a82070662405c0f98f2b0f2e1d5c3f985bf23ae1fdc7a3826509ce1caa795c2f704c1334604083cd0106150455985430a6e0dbc03f8fdd08f23cac26480d70656012c3f98f4b23ae3d1a040c36f065e0cb4068820719a201fe03f808099a31fcc041854115660dbc79a85371fba150c2df832f01a20cb410384790992012c81284c7003a33444468f4798be3d12668c7f3268e1842041c36f1b3642a466840818106020400e4f45939e29dc6448a689e570dbc197919b1f3e15042e34f1b80c63cbc9de4f178f561dec3f185310eb93bbe3bd85870fbd3b4e06c85c69d8702141428eafa11e105c22e4ea9839a180c6ab43bd8bfe012c1de82669cf329643208a769cc31ecc3d8801c9ca71ba437385890c1d37be34c8a789bc3285c5168bdd139137164088aa29b6f456c8854dab85360bea6c6c01b00ca150482c4d038612283a67ac0d7195f17e471f4c8fa0f24dd207ac4bb01e931ce83c93b498cb00cc01a8be096bf0dec5af4673960e2d2c33983dd104131761b98c5b9072201a5e5c77f176f20743878b178a7e2c5a5c8ca45139a345c4f448d792ea25e44d68d171311234e41086731a8d1f765138ed313bd1d863f886ef2789163e6db8a608023004438c876101b2234c0328f370b1e1f748f38de08fbb1c643b080d911a601942c78b9080231c643b080d911a603443ee80112262082c19688d71002207a46bc7190f0e2eda469cccb00ce) (q (ReplayFast.packedGroup 6 0x1b5a339c82b0ce50b3e167823e86cb1014214435f86be26ec56589b686bf0d941af835b13ad0d964f8836513a5313e20d89b89823051c1d44bdba7c2458c4f84bb7939229c453e8e2f13fd2b8608289d493431a644ef46718ce22cca425c9df0b2a276a414c59b1476277c39f8a708b1f166c53944eb8c6e389203ec087010a1f02005c58f001620a403e8821189e425c7cc8779176e1fcc27585c30bf609ca275cf7709d5163e0058779105201f47cc90971eee2edc3c88821189e163c275c7f3192a1fd400f84ea8b1f1fcc2e185fb0b8e200c2ff804b1eea006c798456b816a01fa275c44b0fe1129653289cb184229520e9ca7102431cc451d407d80162dc40c2879119962b845db8779179e3e7c3c787f30fea36b4225812103a62364855832f037601f400d8049100630420e9c00b0f22332c5708bb70ef21292090c00b0f22332c57087f508962edc3bc8bcf1b5a1fcc64a8b711f3e04840e9807d250210fc7b644c39b7e272203ed0ab0b1e212c398807c83a7002c3c88ccb15c21fd42258bb70ef22f3c6d687f316e206147cf88290afe074c25288d921560cbc00d80491006134c27a44a58fea112c3f98383992a45e43f842c38fe60c044ff41d39a2e367a0ddc377065d04863fa844b0c6a11ec2d68a5480172edc414881d103e061c3f987f50242002c29f80671666422c14f82a9054a3ddc3f487e119de06ec5ed85b90cda16f47b182c3100e53443b1834309d61f0413180850706074c6ad8f70837714fc252801f0b1219ea090c7f31052207440f8187192201945818cb30ce2199c33a853b0fbe0b1c0dd92d501ba419c1bb8807098615ac0eb808702421f048c0833089870374414881d0cea1fd4333844b0ce236b43f98635176e130c48d8a5314c62a1c50b8a7105b2174c0768cad0c32264c6e144c381ba20a440e86670cea112c5db84c31a06391453044c386ee037440e86750cce112c3388dad1606207c0c386350ba62f8c2e880e5094e374c26180b7182e41cc51b44c3858e0cc48c0820704b21f0403f812d098506ee41487f508960eac31a8bb7237e344c17b8f770fea1fcc71189ff14a6298c54389a112c227941a381bb182d388e90289fd13c6388c50a52059eee39128dfc18720ce10fc1f64c918fea1fcc414881d103e061c1d58bb700ce3cbc599908b053e0aa415287e90fc233bc8df866d0cba162422582c319221d8277dca630d3229c272fcefb14dd1d867bb87612485324608d8e5e85870b0c12087c1003632428dfc8291eee43243fa87f3176e5344902867b0bf6201c2e28343016e46fc0b9831f136e27c43dd89f6a37f3ddc9218aeb237d48163f9882917b6003a5dbc78910522eda58bcb17103932164db89f9190a27da161c2d105861f8289fd2db227e1c428fcc3d904920e9c0588177115147a60e6883b08c13fd63f1844d0fbd21662a18f9f1fe90fee0e686030dd9092e3369316844f0dd497c4043869a0fec1708f0d248a15bc2b9924f10b22b040218227049547361f191c7906620928dac1ad085942f641683e31baa42f46a351b19f2e234c7cf92d0a34f1a444fb51a39056468a01cc039273d1a1e3438c3c9d67034c75951998d16311a8c5d0e708aa0fac855515d83521aba8adcd7125f5452641592d1222a0fac5a54e35903a38d440f513f89d20a8c17c4095812a1dfc7cb8b230016061c9615115903e20843ca8cc8a217033403f50e78f2a4d2a86acbd720cd431626f9114a18315a435750ab86f242aa17dc45b08c20b1417d50bd86e643c201cc785103a2c0c29f80389d731c3c388918112a63a1e7b185630ebd37e63d687af0039379e821888c9a131bbc3798230982727346448a66886727e481d89f487af2b3451341a18eee1dec6a487790f5e1d5c3d687ab0f9a1f443aa801d03420f5c6098433152e2a3c0cd84610e6627b48f4837d1545304e3d587791a921ddc3aa87af0f5a00743bd83d703421d5c609843303361f443e6841708c234246f387671bf240544fe4df98ece1cbc6fc837d23f137e63998767202a274a6f3ca150e5e28741be944c9a131d9c406819b0352068431a81892292241406c8bf49827066c0d087d10f9a2a1c219841708c2304c59f83731bcd304e50b8767246110ce1d3841887af066c0d487d10f9a1d9c7cf9149120a0eac6098df907ae34248478433100e3a1c3fa85ff0bf60ef48da4d099a123a1e5fa881087af0f5c1f084189bf329e45478a970dde37e43f883090602287c1eb8a069bf3166c6fc4c138756203c6094d09901e3422719c75f0ac61d8a6eec75f0eca14dc28a4ddb83520072652c53f0b892c8606a81870b8528fe2ff837901ae04ca2f8d2470a66376475241d58c0e011c89f8d0d0032075404384d31afd15267cb92cf11a514765228a3f0e5a290221fc7f5087d11fe5498c47148110fe2328679087e20a42f880dd0c6a36b42258549194a456c6d6838d217a11fc590838d17ce273428e89ba994b533c4fa454988ca112c33c843f1b5a20a406e86350a92280c4fd89f70ba6311c35d80e5194a27ca5e2d10b147123161d383a1034210722acc5591f8d15261c08465089619e421f8dad102e20a42f880dd0c6a15245118a4f149a295c52a8d7701ca186462384fb146e3ee487387f3008e181c6868f31026605f422a451d9efe306c5718b151b82) (ReplayFast.packedGroup 6 0x27d440783c11446094c3a789da8eaf1d9c3ac8d69074d14061728f3b029e1e0c28045db80521dfc17fc2ff1545140683c86311e821d641d483a7222606a45aa85db0d5d0bfe6218a0685cb3cec0a782e50aee061c31642e59e76053c59e87830efe2bc4280807f1f3e061417f40299e76053c3c182e50eb218cc3c182e50eae3cec0a787811f6a43e46a6801d169e00a4653856519e643c48d6900906e64212172c2e5267900a60148781073e4c92280caf10a2218cc0bd815700ce140403f4b91a1f215dc8cb4abb891a2eca454c1851996198c068829d115128fe1f18b7b103e0614a318b4b05562b4c2a18bcf20e219ea341c54308b611640c082a700cd07ee19085b3162a07ea1efc3df022e1a0c54f4877891a01fa341c6830ff91b4e16290ba8d07045c54f8355069627a401d8a0287bf045c54f8a4507be1d4c4f443df822e1acc2e5860907be045c54f87fd24ce0d2c501808116ad0f7e5228117153e1cec54941178fe60f7c0208a7514ae045c5228a9319aa17c634c8c3c87bf17fc3f98a9307be280c1ce8a310da629d443b906d0be2210c7c1880704520e044f445f18bfe1b4c53a86d70d06045c3f9850d0cc62b4c2f848779de202dc7a88aa110561b62369c3df14060e74518834506021fcc54989a9124621dc54087f514ce166c36989e9234600b45504877822e29143f98a93120233521cec7f31526045c52287f514ce314c540839d120229d21cec6830bfe0e74249849b07be1b5c03388771e762a6243bc7111cee0aa4109829d00fe3f7c91646d781aa19942e146838bfe16fc6b1839d2396430c38743df8bfe035c2e2811703320f7c06b83790bfe405c79a86d7042201fc2478b2100cd0f7e2ff8017003221dc63e8fc9042a14fc55d419981ae0de4026907703321fd4486849b1e6a51cc1984199947e0de42ff8c67033221dc8708100823f3a9408f439d8fe62a4c5458117284d09362cd8f84823f30fc7ba875c822f0e7408b8a750fe601049dc837f25be2a2c1ef8a0315261bbc2d284d5020626a44b4892306021fc439989e917221b1c3fa882d1502299c5508d3f0b3a167c78a8683023e4d7c430411f808e280c0818969124621cc42780c503b20c8c08f8447286e404c12691288d0707d40fc8c2b109e0bc4979886087bf0dfc64780d707be0cba08bc39d06fe181c403839d105a20e45508a81022e2a2c96f87f514ae251c53341178fe62a4c377811706021fd47088a66896342f484e4117873a1fd45338a03022e462c96f8c531542530c52b4117873a0dfc30387f31526280c08b8a8b0dde371c46a83cd20ca184c2588553293a1a0a6e3c3091b8638442ca8a67270e295a341c3cd074e3d2c0ad44b19e1e0cc450d80d71b86165452b439da0e6011c68b838114621fcc7b88a75073a1bec25892df0fea280c52b8a670602371a1cecf7114ea41cc02386830fe62a4c54586ef073a44f450187f514ce3844184880d102223543b38d6f07563ebc8988ee384823b8a89ec39d0d062f7c5184f71a0e6345c34188091462181c3f980411ee2210a1ced0731a2e1a0c4048a310c0e1fcc421839d14ea01047b8d2f51de23dc4501439d8d0618d43f98a9315161bbc303864114ae1fd4533859b1f920e72839c9e90fe62a4c1148a3120e61a0c836913d1f06280c25792df092e295c020870f14ea458e3b3903aa27b27a43f98e88a14b02144624f5d869a0c047ae50738fe64ff2369ca9320da2baa341ccd515421fcc3418a0320e6172c89e8a31152626a44b4892308fa41b4180834521491a0e2e586070fe62a4c8c586d322c62a2c50d86ef0d064f728b1c7f30da6345c9fe4adfa12e0f6c56f8ccb1039425e41086771a8d41ce518834506021fcc54992df15161bbc3038e1114ea058c7cc80b71f370eac18f4dc792d2248c34c8e6f154220ac6e38a809f3317fc286866302c603549c94f71816e3d427aec1fd1e870f0418e4f318fea3fc45334e2fa0f216fc2e190fb092a1ee2711c0d71e852fee4d184650bee20d4403846507020ddc5fd4cbd86fa412441b82f70bf60ef40448cbc9b3f0ddc2ff80d71f92458495d8330934711944d1838106ee2fec28687f313460ddc73a838106fa453c3fa9189159a48424d1c4650fe6268c2868d9f1ab6453c71185fb100e210c80185bf0b86125487d848b0f7202c4741807f05e2011c102c20504d1388e28e8dd315161cc45494dd38e6e459a6cfc7f308ca367c40385fb2431367e6cf850d08ca268c42191310ffe0cbc04180d10cc22d3403f49a39b3e11942fb920f28661964403924921f602c46e991e72262268c247807e9ba714343f98839229e39d454e80fb81f6203a6dfcea518a2155c023925a9b3f0eac2868d5b229e203a6adc50d1539340e730872a82a710144f840db82a618cc8b280da97f7483ca1986592755054e00c808702a52f4680a8a009597118422c819b1eb92ae63598bfb0c491b5e1bb8ab88a1b11942868c050dae1ffc9c648bd83060aa419583ec8daf198c286924902c632742ff86d71432473c53246d78a1a30144168a2e8a1b198c12b8a2f0cc614342ff85bf02c6035436b8a8900162a643f98f9a8a1b14344158a7f117a002c56593f70bce17ec5328bd119231a4435f4acb8cc64eb2435c86b15211b5e24d8b4b2119143649b84650db220842ff908b0a1a))) (q (q (ReplayFast.packedGroup 6 0x423c67c83a31c86052c43b4aa1a5be03324bfc8390cde17dc0e58e2689cf1ddc27388e092c70c041a38aea89cf1ddc3bf802925be24c4007876709cd24c65508117140627345188ebb14ad0b5614082d491c72f8c51d48ab93f24054508483f96d62a5a3e5d2150ba62f8c07589bc8f9319bc7f947578e72285a369cd7113760d4c4eb45db94c6334c50743b393be1ce453840cd8eee2382014c029292a1e04257800f1e761dfc3bb87670fea03341d985c9844a139e273873913da276c81d89de89cf2a5c5298423a20220321d9c0d90cde17dc2e49192819b03343c08029095e1dfc7da87f52312003c79d87670766108c1d143b3805203343c084af0efe3ed41d987f52312003c79d8767073e139c1408759083a06947d6807f0bb6464c06c82fe8bb71dfc8c4800f0ece1c3423c84d125be0bfa273c0cd0f0200a4257877f1f6a1fd48c4800f1e761d9c1d3842382f64bf417f43b38506083c67c91531189033601494950f0212bc7da877f001e1e0c79d877725ca0dcc67b938112fe0cbc38683b3016e03343dc883900fe0e9c1d1875905961fd423c8dad09722b72204ca6b152e29e40ac8a48819f440452940298efe3cec3b39495005218d47cf8185065e0dcc406827e8053003c3c18f3b0f021dfc3bb876700523ec43868ed3270252543fa844b019e42a496483b3107236b417f8aaf14d50ece23086d308b50bfe5fa880c819f1fd4864827f05fe1a1477d8dad076615b41ef80cf0f4a203c3e587390846275a1efc7f5022e08921d9c6e90ffe1b9217fc7f5101e0eac855916b1fd649da014d4950fea1dfc0078f3b0eee1d9c1a1837906e6200c86480291daa0894067827f9a322a5a067c0cf142e3fac5164225982629d2067d3d320761ce44ef40298efe1ddc864876723121f247bd91171bc21cdc693929725be4f4a007cf3b0026033c0148225001e40ac96980d90e1a238c2e142258fe600a20a6d22b1fd6258c51140298ece1ddc79d80130efe033c13f8029029a1ff41a184e70e9e41bc455414d952a2a7c5418d2714b24b4c24c94dc805309fc067801300523cec3c08767029a28745418d2714b24b4c06c870d22ee0bfa0a6c0cf0efe1ddc79d87fd06860d5c1aa835109ce033c3a68fb3019e1ddc00980290f063cec3b3880f101a0eac31a83b31a4e053403f8225081228da0a6c14d019a4e040c443b39452271449889e084ff033c3bf8777154645f454b87fd06ae0d541a889d113da0ecc51a40cf955a004c06789fb18862a0a067c77f107e1e0c01490790eee3cec3b380cf01aa1b5c64f85e90bb61ff4849893315521d341ef40cf80521ddc00980cf22f6041413f922c819f1e0c41f90790eae004c01480cf041208d43fb871303e612643ac861124a1033e3c18029107e102483c875700263cec03f80cf0b8e170c24c87f70c212ab63f98756907f20fc3ab877f155a2cec3f98aa296771d9c3bf802900264d62556c7f3140920fe3bf80130ece310c50389fb1a4e27d23abc77f0eee00a43b38757107e46f491490150e6a27fa3abc77f0eee00a43b38757107f2a8450d901514051d5e3ab877f002600a40208a59154628745418e7f14091d5e3bf80290f061d9c83c85db0eae2a5c6af880e8eaf2ff4a0a887d17fa40546e440b5a35e379a009c01301691b260728d5689cf0d544f4835106ae28c427389cc80271e0c8d78f3b24661a7c009862d0a2616360a6807e82eb3ecc885832e816b037c05a87f88027037c05a8783235e00a479d87810efe1ddc919869f2436410c3ac862d00261ee40bc8175207e20fc2c68757155a083c3644aad83e645dc16790af221d1d5e10491f68b1b40fc41f92c90bde1b942c686c906f6136a364d17b047348b411c827f8e9e275211cc41b1d6a274a05ac77701be00a405a827f0a221d6436482388a03313c4db4239802608e40f9820f04121402364c27f0f06410a13fc0b50f0646bc014827f0d921d5c3508eca8eaf223400946c9816a1ed49f5801284ff09fc364436586ca004a05ac783235e00a479d80b5272a102403f814d019e2cec79e901a8813144c2498c72816b037c3c191af00523cec05a807f1fca144c94386850d3e18c420487b702f205d439580290f06144c3649057094e1d5c52c82d914d11d5e1608aad0ff9176e9658aa2816b1e0c8d7921b1e76053406f86310eaa1dfc3bb80290f021d9c05a42ff9fd628ca05ac14d235e18b4351801d0d3e1a1417f80cd016a03fc0e492c91b4606241d5921f101e2a8a17fc2ff0e5608dc280cdb122f50bfe25382ff0a020b64506901513e914064fb9015141d037e3c191af01be005c7f9846481bf3cec28080df0fe6010406c920e8a031e0c3c087b9241e11921b2d0950d91037e3c191af1e7618b434f87f300824e549078f3b02fa1e0c8d7921b00521e043bf87770ece037c5fe85f70b1a1bb441c82e5140e3f144f842e5a1923d3c8e040298f063cec0a7802905ca119483c8501272a483c7f980cf1efa15da172c2e50bb61a8c3508f3b029e1e0c8d7801d0c62144c140875516fa01ec3c090f9211e0eac889869f00521dfc3bb86850eae2a845038a3522be2cf405a807f22a208249038364967b29ac07280ff184a296c2fc8ef08bb71d9c2ed8501167a2a0c6938a58967b14042ed877700522cf43b387fd1a4e4d4259ec76714ae) (ReplayFast.packedGroup 6 0x33546d88041123a29ca6d8cd6f14222a6c68c8db114fe2a242fb904929bd36c65088a9b0d22399a6c0c4bb091646326b8c83b05ee357e2c487e89a7b191c69e4d1999aa2a4267cd05d1cd9335650887f3153528465088c76993f327c4f34cc3882e05541d14a119012310c66187fd1402290c50883570076272a352c6a50d4e0072653ce6100f61caa64fc749151131ee47a8a72989f11945fd8cbc98271aac354801c95ab1f8467787c0943f04140d74a1b840e3caa50bc53b0b15285673087e29423279c50883551535284e3018f8c9423284c508914f22da1fcc1394a1393ce0d345174a1193ce0d4c4e54a0f907642a422d84590396283617a8066941715fc3ef46c58d8a16fc26f84ca937306bc6dc8a1c930320bc99848fb85ee3f0c3f1883b1d8923560e6883b16bd152641585488eaf1f5c27c44358e223d1c10b820f0f9107a60f68218835f1fcc0d78435141a010450881e90c8218dc50f8a1310562f2c50c41e991aa06bc50b94b103d226e421a8a0d13de2f9c60941e9835e07a43ab48e5819a3ae23abc8d50f86329c3ab89d491ab10d40208a11141a23ec4c089411436002c50f864111aa040c5a748d58fea10d40208a11189e45aa43ec637233107a60f48c53142510d60d78a17086a275439f92df14151c962ff8fca886b304c21a83771eee0e044dc837d0f76282221ac1af142e4b7c50584350fea283c3928837106a2824509916f209626e42cd8c9f14211c960d792df11ca286a21ac1af25be285c40387f5292a17dc2ff8a0f142626e4025916f086a2824111887d1672286a367d0970e4a3e5a0d7c7f5141e3c0c0d786cf142617dc41a92532092046c4038a0913720ddc7f889ee8d9f06bc78187f50d9e282c92985fb0d66283c8248aaf141245bc4dc46cf9f16285a0d9c82b0cda17dc2df8821247e20720d7ca17008228443678a15141a26e40d785950dde23ec4c0894118f6235400581b3143e2824320880d20024c843b88ad510c131ee50b8595240906ce1b98915287906be5098a170dde23ec4a0868b0c6e165456a854d110a37040d981af02811b3e3fa8a0f142e2854506804114221cc450586070d9e16543778df113de0de466a8a1f18f6513a66aca1511f6260446a84831426317e41a88068d9f2854a1e8a1522da45120f4ca170d661fec367916d1f961fd450585ff141e07a46d68c3d14191b3e50d86cf141a0104508863706fe1a2c6238a0b1a2a20b462f8a1e8d9f335496f86ce99ab285c2ff8c9f2092284446a87f525be3352653cc7b194d33565058901141d329e50f8cd51426327c50883810d16329c2ff8c5f141931ee66a8a13193e284450b800b19f21fd4507890114164b7c8c58c7a99f3002c7814cd5993e284450b8cd52346287a66ac8090236287c50488fb130223543fa9495141e27bc2cd802c993f285c0208c7d0bfe327c66989ef143e28247a880b71cba48e2669c5ff0dae0e042868f990cc64e340b19251117a0fb4152876b04d2011c7524ca79086201a64fc5ff2092286c46a92df10f931f66cf804098f7283435987f50702283c63d81d498cf060c5694c618cc644dc9d3442582de109418c908098bf23ec2ca86370b6220440b785ad101a14ac4c0829910ba230c440861908ce15462ca861b0c3215440a0807309fd313e34c8c138fea283a5e7c2f70b1240c43f487790f121e445b88bcf1f42072c2b48e0f08ba0b4c00e4bb796e61e245998711104a2ece1098cc896fb2c3c1f0822696d709c40f541af8d2e06ba5a7c61f005d2d0e18380bb0641226644c8230967b3cec7a34b3b8bf2170c74680ca955f45b4989414d90120532258c00b0961120e396848291832d6446047cb8b961f2a556c6910bad05ce08d817295431ebc77a497f8ff6317a163c3591c79056e16391da82af1eac6c740d19b02143203fc0d100fd052e0a5807e828b051403f415182a201fa063c0c700fd032e065807e8193032403f40e182ae01fa058c0b100fd027604e807e8033006407041018032056a00bc017020125be4df89c300be27424b1c9df0c82276a495d07d144d139e31b923a87af03543378b428457003c79d877f0eee1d9c01480cd07ae1fd411584e7140e2a5c53c8a5b14d61a6461e8a490d8e28d49788d77238203940e48d0c89cf139c6298433159a289c83e880c89cf139c363843312562b344dd8a27144a41f45f3492b959a288a273c4e7115724b452544e7844a40ec27344098e6e28e2115cbf50df620346d68bf5125625c45038a5b150a08ac53543d78fea4b7c79d877f0eee0f5c08b85ff01aa170c8b4863518c10f5e96f8029001e1e0c79d87810efe1ddc3b3896312fe19bc2fb87c90b862eb40c1857708123d3c45583d70b3627da4b1d2df001e258c5368a7d147a056452f49638eee1dfc00792df08121d9c685850194ea139e538873714750f5e1eb89f7159a28921ebc7cb0d320f5c4fc42ff822e2732066c0cd25be1d9c00780290efe139c28080cd12c60bfc41c8c530fea24841a192df08660c04550896f2076292a550c9df15d629c24b7d03b17ed258e5038a9712c627b243bcbb714a514063bb88e115420fe42738029001e1dfc3bb876710ee140462982ff22e5140655083f909ce00a4007877f0eee1fd443b941112de3ddc925850122e227bc5088aa98c822f9a43bcf3b0f02)) (q (ReplayFast.packedGroup 6 0x4b7c163427d9c62278a02dc05b13ae1ce4516405b878239a44b188108053048c0148601284a1d9c3f9827d00b61fd42098bb116aa32540d98e3d089637c2209c6d9008109f609180cd19ae38f4339841b035d00a63b381290b06180409180290fe648043fa933302024b7c02085c882031d9c3cb87a100c20aac15082ad066609f41d08e91118a0e9c8a98957010a02c47e9810084fb06bc13f8feb242100a67cf8049025215f42c1860102461fcc90087f5005213d4269847704fa472c0669115226909f600d8f9f0c6a1d9c46c8b4100ce0ccc1508fbb0cda1e5c4ab8e91035e09fc409921080531fcc7cf8583082609f433e802911a6128c3a8943488273e7c00d848d091623645a08fbb066509f63f9827d1ace45245e3427d8afa160c13e92df019a0104201868084fb1e5ca1a91c90a2a255a094c601025201244689299010e1f02094c7f30246045ca128561025209f4209822b1cea0b1e9088e31080a0b1c4f1441399ae1e5a094c601100e04a437186ed08261f42094c601100e50943fa85611f3e332432e866d222a0a842258761118a022404287c10d6204a437545618c02201c09185610dd6104c27b87f30f821fd42af8567253a2ffc08b45618c02201c46880491f4e04a437687f3024615845838bb1835e106c71e45618246045c3008bb10ac24bac5ffc75d04392ec613e86352472204410e83ab1f5e353400e48d18c021f466d287c18c021fcc3fa8fc6824720d42c487d1024601942a0906682471f440918bff0c0220d440385890f823ba43718129038607246d28f29003a11cc468879909451f063e881230c0220d45ff94250b12002c3f987f5008233f434080610392419c3758ceb0eee2ec486792eb0f8133ae030906709463ccc675801b131e022467d839f1ef133ae22586b11a9a1d8263cc0650a86419a3e8cc79106a1624300880717fe13e409486eb0aca1bb409194250fe61fd40208d8508961ac400d80850352068c72190cf0f821d84675877b1f51048e5ff8601106a201c2c487d10b8a048c27c47d1906a1fd43f98bff0c02201c2c4848b092a3b4c79481230252483c85b86eb0fa22ec604480850d611f4686792eb0a2a2ec43e087d105361d8a769cf270112159c8674bff906a18045ff920099d7162441a88d11ef21fa20a9c9ff02a62bac4e94cd799d6169466b87f3008229ca675d2df14a9335e66b8a9d0fea251c5324cd7822e29fc54e8c530c8228bc40883c114021fcca4a821c836719b441581b3286233ac66b4d678cda20aca188eeb25a2150479744cb8112132a2c7c58f14c934463f991849a0b0bfc53a8a811906299a5feca270c7628d25c8cf5d14592d56415801495eb0edc6374ac58f561d7a55bd10b0ad525ae4b590f90c5a18c42b0801c92d7055457a482794623cc417f469d8662085c5aa832e84ab031400282548377359c0208a2d037650cc5148691104e3c0c55b9079137603ac6cc8ae70d3a0ddc10886df065a28241528d0520451a764eb86d3045234420ddca2d00821a7431a85bd0cb2198c5148a350d22209c24c8a2b10220eac0dd896a904f01045168a2126ca26ec63e81988d3b28b402088ff130a4a344dd8b9101d61a14348869b0d3a28a45fe8a21095a3c245fc87eb0fde167c5628341104e1c825fecbfd242220d49874b919ee226ec0759365144212542fd848b00ce170c03f8b91041628247698f7320460cb43698223054a09827b8c0d90cca170c90785ff0bf628a44dd900b14412e467bd8fb51ee2053c5c883a29ef715042998fb9145d3dc67da80671e6e44c413b89bb13ae1b4c6738f4f81d64b9a781c5c70b7e035c2fd89bb1b323bd62568a209da70d0c1bc8f7313752d6e5ad8ecb99960fa47654b5b96b62d2c06c83eb1f292d6e77a8ed316b53bd62e38ed389364c9a765cccb042e0ccc66582170cee2d2c2de87149d7718ec95f4e5d9cba32e45024e5d8fe626dc72e804113f21fd464489f69d7327fc75aceb513a539764e989ff1cba3ad639989fc9cbb27fc96f90389c7b27fc4e98739140538c63968be8843b08745484e2793c61ce45434bbb93e227fc4e98bbb1869388e19e833b080a44749304de78c8e21826e4c3ab076e0e840d74d6f85a646e268cc1c50039335639f89dc812b19045a84039812a00e24d2c34706a626da48fc4650865179e41a85f7100d0c5618a8a111536247c68c8dc913962a242f38a431ade1fd40b994de923f346466a8a11153637244e58a89134a179c52186071ade325448f8a55008229cc2ca8df114020de43fa880714ca20d42418a7e9b93372450887f51535372618a8a2f14222a6c6b78de7106a37226f3ca11153635bc2f38a4302060c545178cd50ece1fd46dc8dc994ca45bc53f4db98b1218043f48807204e4a7249dc641169d24761ba8e228bcf38c468c43159a3224ec5218a1115360c546dc85e714ca17fc02589cb123a28046b7873f1a46279c6e3c223167136e649d8a11153635bc66a904904e524ee5088a9b062a35bc68c85fb209224ea48ec31514222a6c6b78373123a290c6d8c5fb124924766b78a1115360c5448e87251395247668c8a1115361fd453284ad123a366218aca1115360c541b98a5519aa010453985950c82325457e43159402284454d8cd5008229cc52a8c950b2a190440887f1062a00ba48eca111536) (ReplayFast.packedGroup 6 0xffc5c18169159a14b41818ed101220d1459384fc86b32f7c1ff8b8302d22b3429692f706063b4404883b706b2008c050886510c2217444988a310e6220421688b5159e204c617835b018a02542d4814300e2261c3f8481383ba204c10148b594ae222417f481387fe0c4c1c682431c0a48b2216cacd17be14b41ff8b8302d20c0c7688091076e4bdc1ac802310c221cc432889310ba028405b86350b4a3274062835b16360774436820303be1da44b48f6114cd0d6618f832306b20d6c01281dd05fe21945678812812322d44c28091011e0edc1ff842c916b22d44c68b07135a2d645a387f50e4a26447b98974970b41241be82f70bfe17ec9314b5996b202dc4d488b5131a2c1c4d683b7202a20443b387690c6a267457f834912ea17fc2e14b59916a263458389ad00da01ac0348053009e01441db8303063e0c8c0fa8b4713521fcc4d5872d133a31c480a4b4796b204f482485ff168d2d666298b47869225d258ec6170fe12c1e029804f00d601b40288069160e460c80a834b0e0e2c6a58ac0b719260c8a583d0150ece0d2c57fcc93163522d663585a50c82265445a846513592ae61a38bd2916b0edc18188b50b52407a45ac8b506060edc32090150ece1fc455c80bb064607d4381899d1c721c5a55cc3030fe240540358069009e2ae4442889f0286261c8ee4ab986061fc402883b71122077c1a58c2e83bf1c0c0ef48b58c8240540358069009e0edc181836108160c7c97b8b83017616a40a187f1110e2c744c3451f906637d222fc2ef107607348f4845f1f3e434225bc06500c21a02234c4690c320b6428f89930a9e121c45a84b68ab3011c2bc80890ab129ce6cf804b1d91293e83c8665254d28fe484801c92bf03841d346898ade1a2435c48d98a263f7496b48d1a77615aa41fc41523fa142c9b144b189621c42346c88d0d5e18aa273c68d09cd206e4c986189027224c10147d1a76220723a8c65923751b4e00d805a89a70aa40c180668963082410980670b1a4ba2252c7f3094904a6512812924ed12be72f89c718422982252c029094a3a244f444a5805223dc014872d0e72278a217ce5f0e5a3bea13fc0e304fd108e3968769084509fe1b9802904fe1fd43f980410b56112c6d684a523ca0bfc3038807085e02dc8d2844f17da04c2252cdad15ce16aa217cbf5089616c48f98a5b149a01e4528427f86e620b4258402988ca00a40fd8cd70fea272c53280eb18f5087617f8a5714ea2aa453341fb88ca03a410e83731f661fcc06687110e1e085c24b848d2152134c0334043819a010a074c0e908ca07ec10ec0430fe608aa0fdc0290fe609fc0fd821c81d31194074435f939a28c45ee8a6681d31fd4074421d843a29d213fc21d14ad07ee7f78a9c81d307ec0748a730d322992074c1fb01d212920fdc7f303f508962c1849709f107ee06687110e1e085c1078225092e019c246839f03f63ed40a583a283f703a401481fa844b01047b1925483f706bc02086d304fe432411281fb27f908964eb8df7145907ee1d8895f12c62d42074c02919ae03a43f980cd00821c443878497091a12bc02d9181113602247b140e98fe600a466b80cd0082010e388870f12a6125c246805a80531fd40218465102600a411286fb09aa112c6d6842f06be1d4489389991226256453689e1149e271452f89fb15fe23d431f864301d207ec5a38bee885f119401480431026344411281170fa229fc88c8a2313b627d4202834705c210ba3e8c0290086119440987d114fd204e3b5877f12a61c3c74387628fa3181c23280291b5a295453285ed983611ec35c85ed05b10c1660d8b591f022c5457183051bd91d466d6844b00921d4452789c514be2f9c4fd4751a13e1aec35c85d10ada129c279847b0b5a4182112c22500521194021882d1a26206c1e9825717961fd43ca8b4b07f218d40c0844b1b5a0bec1bf8ae90d7215b43a889f52966292a3a8c04921ea11ec27c8ab914c9089602181af020a00a64158bb90051010e06e80431afa1432021d0e708aa0fac021832d235a20044104043a1ce11541f5816103ea08948a480dd0db2462c26a87f5008508961b9882d147e0cba021cd11035e1b4c8648225089636b45748b85256a49dc15e80430c6e10bc17089de808736b46fd86bb213e06dc909804313851b663b5877f23021c3c7b18497091a022444d805a8cfb035c79a85c5092a3ed22edc3790082323c06b8b991e69172610680668ac3035c34e44d3a21646921d9cfaf0f7d0ca606585c2807320ac01c4327838a3aba02dc75f0ec6158c28a4029824600a43f9805b160e4b440d78f7708362eea094c699144d016e30087f3005204a42be8583100e048c02d804125be50cc907848b016e484489683271ea238f2193ced5064e0ca403f8067058e39649249265059e343a163cd930f7d016e09186010fea1fcc403834300b60bfc83689e915263d3c533405b8fe60ecc3f9883f024618043fa87f3005204a42be8583100e0d0c02d8e3d06f23e9c163844b09a616ac2ed870f1f6a08747b18faf18d9134e1bc81230fea1a6493b83790fea456c0d78fb509a61c44387820f042e0ca4246806702964b6487c91b90ad5134e8f28c211dd90b1e091860125be3b542d591e500ce1a642cd80eb1c460c242ec81af094e13d47b191c320a9016e09187f300b6)))) (q (q (ReplayFast.packedGroup 6 0x91c1a58703876a11961818091014a00941db8811202a14b41ac87f1052e219445186b3063e16a432b840d0c2e000c6ca440d814a405414b83b7102214b40128091085a379a15dc581107602940fa90150ece1f7c3d6871106290a3e09681310c0601320efc1cd23d2160467787e719f63e7c48240a586060edc1918023020e024480a88110a5a05c405286fb09fa0c0c38140a586060edc191881102e2008c61781df0b5202943ee83b7102240542968091060621bc43a888110ae0a3c7688395081e185c0a141df86060edc191881102e240542968023185e07dc04887f103be0d8c05c896d151a3d249ab41df86060edc1918c2f03ee0c4c0ef91c51519077e1db881102e24054296802301220c0c78a8f1310ae21944438875114609546ca86411111041e0fb8091076e0c0c80a88111ce614b420685a508ca184c32381df185e0c8c01180b710ae219443a88a304aa0d8c0838da7111e23d453441df88ca0edc0fb87c31ce6204480a852d0122191c012886511460aec30b889306060c4c1c687f103be090c3a7917a88cb10342d283b7102240542968e7301220c4c232896f004a24641218361020a0ed43598656923311944b790150ed20edc4088e73134911960fb90150ece1da41db8811081a16942968e7301220c0c4938a8d0e2207d4617832302e2215c432887511461192206c09103ee26bc49387c314b23b5c44a88810b9a24641db8811202a0c0c4368987081a0c8a4d7c9190f8640543b48e73076e20444b7886d134b261c0b491dd057607745df889e930f009480a8769076e20442968e7301220c0c42b886506b2221c44988a30fe2080c15d80ab03ba485a444c5cd076e204480a83030b5202ec3f88143032a22224b7c3b7102240542968e7301220c0c617832306c6008c0b8885710ca221c43a88a304aa10362d480bb0fe22224206840f130e49f2444d2f7170622244c34919876e07dc3e18811202a14b473980910606184c02f86471cf2241c4a6885710ca218443a88a310da10b4617832306c60952216c3b71022191c80a852d01220c0c216891892473a7c97b42bb876e0c0c1c991dd05763a7a48cc3590fe1223e31a8f3d1cf11b2e3778a608d8b1b2c362449f92da249c561442d8c2e32d40ee91dc86b30a5c86681de8653126ca6841f7876e0c0c216849f0bee07dc18f80b71df107de24f81f7107210b42fb8343100d07de0fb842d093e17dc1ac83b7062628c480a88110ed21d9c31a8a2b1d1a2bfc20d871117b6082419441f7885a127c2fb8359076e0c0c41a81f7111e28ac403834316360c7c0fa80b71245223e24f842d0fe60d640fb8a2d076e0c0c37787f1111e2ae44eb488f8bee0c4c08d87f517b6289418f859b016e3bc451341f7893e10b43f985f7076e0c0c8248c5310262c6c18f81f5016e3bc44478bd3124629bc48c895d19b2102c0fb92f6924717dc6ce8b0e9233392c5438b93152107de2fb904918a6204c18f80a103ee2c9c427889f1d3e0ae419c488f876e0c0c409831f16362c9c04889b5127227944ef8cd9081602e472592f7051a077470188490c8a223c40a87710405204e18989a51d55127e4098359093e28a421687250fea27145d78a5e893f204c216835901220edc40483031a7e405440887670a5a18d424f86fb123207d401282970e2e2e4c4328893027a090c5c2820317fa077470d90fa9233204c24f83b706060c8c01186fb102240542968d3f0f86024448c449f876e204480a852d1a7e204c3e180910606127c48b891989fa1c0e2058ed0893f40541db88110a5a34fc5958813085a0d640488f15093e243c513886510ae228c43a870303ea07f45c289de8e0716941db8303185e1194191449fa02a0c541db88110c6a1d9c409842d06060e349378703064602dc2e38c9d0b8617ec24f8ea51542474403180650d1a416c446856912320a143704703a02a0edc4088f150a5a34fc5958091060600940fc870310ca215c45188871b2a102c6e192f7015622aa45ac3491bf9204e04883b7202a2044296881323d63c5454082ff12462cac328886510ae228c4438cd908160d2497b8b1b1e0e22ae74f888980e2050a409c3b7102240542968767085a169404883030fe6204c53e891314f62a0496f8e73147a1fd43888a5f03ea0c8c0b881590cad204e3f983b7102218d480a8767085a0c0c1c68b2b10264b7c09e87f50a022c542e3849b0926222425887111af635e47604889885a0edc408863516564b7c2808303202a1d9c58a85c719b204e487d4813876e20443288b2b01222a1c48b8a8b1ce63b844408895076e33642058ead25ee408c116822f04dd11961a48254885b119421647dd86920312216c359085a293451387dd18a62bd44e147dd90122fd4635442d86b20edc75b8a23101220445fa87f518a622aa1acc303159a0ffc5ef876725ee2e0c1358359085a1bec18a87dd158a204c52980410dde2c74526481387fe2b3421686fb062a22241818e6317be18d43b392f704d60d6456283ff08420edc18183130ebe37e435188b51026170a45ac38d0bf617fc4d7873121ad22261818bdf159a1d9c1ff92f704d60d6421686fb062a18d41db875f0ec61eb47b185c7102702dc71047dd88420edc18185a51cfe222402f87dd158a01023eec3b710121f74536811b12dd10b61ac87c317be) (q (ReplayFast.packedGroup 6 0xed611389ad0bfe038ca1c897886b725dc4084159811e26c41e083452651023e0478227135a002c4d4806900d60144036804f00a60fbc4d581118e5a1cdc4ce92df1311023e11389ad022226141f78041132a1b644c8808f01260564648899882b31b644c8806900d60144036804f00a60fbc4d58227135a038c4bc86c702b22622088c227135a01a4035805100da013c029811112fa0d6c1da899886b71b644c8835b044e26b41f78041190626521adc227135a0fbc0208995131a023c1ad89990c6e4362088c227135a0fbc0208995131a1b644c88093022202fc3a44111844e26b41f78041132a1b644c68991012604443a4c35b1e1a26621adc227135a0fbc0208995131a1b644c8806900d60144036804f00a626ac071882b0be2235a088c08d011e0d6c0884703a3061cb44d446d9844e1fd44d643ef844e0fba32bc66b1c11185e76585c709363cbc199453185ee14c22d3c04706f607347548fcd034e069467c82f1254915266b88bcf0f1e2cca298c37b184d02661e9809910b2207a296c14b00cd11962fc90b708c703547a942278ffa089c1a88984844f119411389a901c625e41ab846312e9089e1138465869625f2113c22706ae25d2113c0e312f200ec4c4852d21521d1c232899d042a089a296c0e312f200ec4c4806308cb038c4bc8747133a1e645ab446380761d344c4440f81ae405c10890b684430bc48fd40e381c626b4034806b00a201b4027805304421cf44d543b58a92217a071c06900d60144036804f00a608844d580e30e7226a2071c3b5130a01a4035805100da013c02982211356038c4be840f00d201ac028806d009e014c11089ab22da1fd44ba8347132203ac36140e380d201ac028806d009e014c11089ab076a2614071840f8e7e2622071c08f0126038c3fa8999192226421dac34d07690886036806b00d2014c02780510442217a206c48b0b7d0dae4c283c112f90d9e1f1928884430fbc1b382210e9e1d243a989a9133a26243bb843126964b241b5897486cf26143f989ad06ce1ff21dac405265508862078221076a2e4c4ce43b58fe60ed2110c24300da01ac0348053009e01444a9840d230608841558745158a26a2216c777158910361218953085a103465889a8885b1c34562840f935210363a783ef8fe626b2086c76b021a439c3bf870f23021b64299917f19964c9a086c10d26090ed63a489ac872b1eac3bc875f0eba1f843ef8d5d058214c417c8393966634ba18dc29f19910aee41588d2852f47b497f405d80ba1aea146c1c50dba37e48a5425586e247a2123c00f1d0a081613d83a683bb0dbc5c54195801e2dda0b8c06720ba2d920b4c14f12d5050e44b8d08827b1c3c388849b0412084c3e48066820f08241098ff2817b0e0436b80470196081403340ab8702035c79a8fc91b3e02462e28b21244d01c6824800b1b3e1b5c06583ef1a92019c179934e80df2b7c60240038f321e349114001800601bc1db800110220c4c6d9813d048e1c0a001c3b703ee000440882430006457c1da4003800240541db88110a5a029414b802501220c0c42b8359110e1fc4038840f07fe25142068003000a3eaa038c3b71022029497b8b8303ba01c2037c1f7000240541db88110a5a029414b8025020e02441818a3307fe4bdc5c181dd02d2219446d806f0fe201c630b800280df0a5c7d24001820e000405e80a5004a02441db901510220a5c296806f08164bdc0ee85a7202a0edc408852d014a0a5c012809110c207dc4b6830306b210b400187f080df07dc0838a9f076e20241818313071a05843288169076a2a0c1c98343107607341fc8d4e80030edc408800106960ed2000d015076e204429680a5052e0094048830310ae219444388a302e204f412183590fe200042068003000a07741c88395081e050a001c0a5202a0a5c1db88110a5a024401288651146215c44383031b2a02ac0a18071032a248a000c00100de000c4ac8b2b255905c60528025202a0edc408852d052e024442b888710ba05c405e830306261acc41d81cd048e0d6423287f11b5e2d7c1fc92f71706077405586170cae050c0378e3682e30edc052810706060c4c4b4886d081a095454081710b9a119418d91f482e3041c1899015076e204429680a5052e009404883030cae05c48fa4255820e0c4c80a83b7102214b40528297017a040c0128091060639fc69f885710ca21d4451825523e902f608381f7017a2a7c101cc7f139902f610183b7017a20441468d530c9631fc4e2428da02a080c1db88110a5a029414b802501220c0c2d2834b063e0ed442b886510ea228c63f8254840707dc05e83b71022273c6d38a830c2634fc0528025202a0edc408852d052e024442b888719b23ab445a40bd814a07dc3ee80bd03ea07f45468b93153502f60fb87dd139e0d243ee81f7139e0edc181831f017e3c1c05e896d05761acc05280250122336420592f703ba0a34444881508c6218432b8891109e185c10186f10fe1118e1db8303012207dc05282bb0fba273c05e8f07063e02fc52c8cd908164bdc0ee828d1112205431a80b70a3619142318885113e22aa231c96d004a2244427820308c61bec82f488993d60bdc4b6883b03ea1d9c7e18d710096098c606818b11121dc43888a8c9113009442b886106b2221c42787f10b42050a3eec3b71022) (ReplayFast.packedGroup 6 0x1fcc03e829720ba3d4c2e1911302fa0b3214bc7f305520a8c74883a1082a2b5205ac7f50fe6016c3af885b1bf20a5c73b80b48e931fcc3a48df88fbb1e647a347cf80fe49243a7c8c522a60e8236ec11b22da048a25bcf77219206bc25b81f713a512de57589ff1cd228b2166d2eb0d621b9a02cc83524021d243fa82cd25d61ac402c42cd8dba060463c8c6300cd016641a92010e92201c00592eb0dd600743e782cd0e1e1c443a784b700b22f323a7c1f50c6a212c82e82a91d223ddc0d7815313da1cfc54b415386862c6c0a947498c0a314c41a87f50016021c03e81c30e921d3c37586e70f9e216c3ee8b930e1e254c7b1876290b7196400f47dd801620d43738635102a1f74425c9f314922f7c510481593fa28ac5ef8a8e8fbb1cc44ff89e517222a5a3a7c7f90c0a013462981c30d4606a40d381a3025e328c0d7929711ca490c3988ef28e9320d4a12414d829a2032393cbc11c991b6682e8f3c8d3b068c86046538612287226eca1d152a2a34233c6ef1b8500d60e685f3006a3e32229c1c101ee04c2209d3bb02610e5e044919526050d8e064832e857b0b046d5417587220e5c0b38eac80671ff41aa8032814b118415382fa808306a435840358b1240b422f86a4806700ec01a804102ea0af44f68371065a082c01d906500ce2ea405b89e300661d044f4878f177a029215ec175008200cc1b1803b13c6276c08182bd08261d0440689e914221fdc6638ef724b22752209c9db0ff618d432589e1039a180c7c68b2913d10d8e01d8de513c50af6027801313b623cc4ef8741127505d601a8371065e032405b803b008200d40198371065a154c5a080a515b2279a052c84b13be276c052802f0b6227844f68635239902964ed89df109638b2020c03b006a0dc4196832f041e085c06492c9086227a439a89e517ae138c0928aba806b00d4854803b07c2336c79d89e6806b00ec854803513cd00de0e68a12806b278c3a0908313d21eac2c2877b1fe900ce2fe80d7226642a424a85c48027104c4b68033128a004c329803506aa0d5c49c803b126900d632984130e4e25b2018ce0f0dd5004e209896d1292004c4b080310066251415e8035127a02043a98938806b104c621896c80632524209896d0e9a25a44a480310e9e2572018c9490026258401880370e221c3c23d80a51cc2010401a856d09b900d615e870f09261c444cf8033128a00d43ef87e308ce0bdc229806702ea0862052c94906c60af438784930e22267c01a8033128a0af402087dd1272084c03381bd028900d615e871103ea267c01a897100662514854908f127a02944a04041841201020a2cfe7028a06221b1c2bd0e1e16f42dc86530066251415e841312da0d0c34e893d06c20d8c49c87491269194e2098ea288cf084c020c7dd127100d60198945057a00d4020846716ee194c4b48831133e2ccca68882505ea332a329c035057a119c5bb86d91291119e2338034808300cc4a28041057900d64ae8033128a0af4209896d168a1d044b44033882625b401a80330ca51f76209875312d91f2617b8bb68e9f104c3a3896c857b253400989610fee0af23a4c41312da0d2c49e821516f91c9e1a5893c8e072bcc96446d988261d344b644678efe2592209c0130fe625821dac36f166208541f08b0e80270ed4209893d002625b439a873b0e7a1cbc4b489491272257410a836f1662237c85443b58026119c1da4653880a3fe2233c94506a225b2209c01312da0d2c1dacea30027004c3fa89508027004c4aa859b006600dc34c85d8872b20d41158cb10fbe16047b1875c844f013c31d8d0b1022186430d82990a46059c27e40418a3e2592009c227008225b41ca89690e7625243fe873d0e5e24e44ae8965002635c45ab894506ba24f21cac0410e6a25b2020c7190082089c2fb8659072a0ed44b443ef808217dc4158412876b1cb439b895d1d2625221cac0410cb2179c1a18395246a319449e43958082179c1a1920f016e00c4019810f12690dae41a80410cb2483c2fb85891dd2372c0be81bf1e31089e4ac8691006600dc2eb415988ce2272088c58d0ad5038e141827b02a2051c284806681571de40058831163e28140ac80ab0222038c40f41599062002c5e58a8c8223002c523800b0e622a52071cb3310621de4005858520a62a340718f8f13d502ae3d580aa81c707f400583d31bfe2872055c8310ef23f0c1ca409394ea002c53b408f97ea36b416c909e811b070480e8d5680db06bc0fb914080d737bc5354069919613fa029c44d04ce09a411a907480a31c9c43d40458ca636f2010c04f0042216c022404f80a2013c029806900d601b411389ad07de26ac04789950082038c2fb808d13123a2c0558702811b023c4ca8227135a0fbc02080e3286611ec36c899100d201ac028806d009e014c4d5808d012612b426e40e38db226444cc8691241102ae11389ad01c625e482485e7130a0ddc0ac408f811e1b646448990811f023c4d8806900d60144036804f00a60fbc4d58227135a038c4bc89750156263402089950c8204444cc811b13521cb44ce8811292a314c1b541118db2264411389ad07de25d40558041132a26340498f0c8157089c4d685ff01c625e404783b5022226a48248835130a02ac0acc15912f90446034806b00a201b4027805307de26ac11381111359))) (q (q (ReplayFast.packedGroup 6 0x41e48e18767041b203489641f780de1fd43f9801f001e17ec100806d25be217c82685ab03ee41e4178855923ca03ac45a81af211e511499141f781a21fcc3fa801f001e4b7c036885f0bf601bc82685bf0b8609148eb81af0a22102c58281f7008e4702037c7f50fe6007c00785fb0402020c03742018cc22d92037c7f30fea007c00792df0bf60dcc49285ab0bb64794036806f035e1fcc7b9835300e3279469689e280df1fd43f9801f0bf60dcc49280d125be0f3467b8245234a154c83c85bd074e0aac10588d901c101b63fa87f3003e003c2fd806d00e201bc00787f300e21fd400f92df1ab6036c31a81d081b71fd43f9801f0bf638bc03285bf0b8643ec245924901623ed413b820b0e9d01c63fa87f3003e003c96f8d5b00da17ec7178071155e45b408289b901b6074431a82010b7d074618a880c81b71fd43f9801f0bf602242bf839f047e3de478e80db09de122c07082771fae499206dc57f0972159c07087e305564992038c00f00da1fd43f9801f0bf638bc030806500e20bd441b9049009204140d7908f19860744173801d0afe3f643f340718fea1fcc00f800f25be356c18a85fb101a203c31a83ab246e224c2e1406f86e62492036cd5b0fe61fd4286801f001e4b7c9488797229e268c2fd8e2f00ca32540368e75228e03ec406880f0602423c31a85bf0b8625ac23d848b016e3a0c058837f04ee201c6e48441055e07d4190870b068e278a036c7f30fea143400f92df0b56453c2fd8e2f00ca176c8f2916f24220dcc854880d065e0cb431a820b0b7e122c03f400f8fea1fcc00f806d001e143403780710ece1e3415682a105560a9c54e80db065a0ccc1b991cb09261f3a06dca0101b60e9c088c1f7035d036e500880d0c6a2b3451780db1d0633b42e187ff1006118206dc7f310d6045a038c06d0e1e01c4037806d0e22084c02682a9041a0a74151821700ca003c3fa87f3003e124c2dc85bd02220e9c2b581af2516534440082b51b12036c07f42b58fea40743928b3482231fd43f9801f00da124c03787110426083410b80e1143d01c6037806d0e22083415182170426003c3fa87f3003e1c3c87d8493016203842e181af1eee1ffc2ff92db249501be007806d0fea1fcc00f907900de01c4388870f21f6126c24980670f7216340a781490b8608240d78f770ffe200c2ff924b09d244fc20f8d6a80e301b4007806f0fea1fcc00f90790a1a1d9c03890fb09362eb403387ff100617fc0a78111040331443464111835e1fd48ca8d6b17a24622038c76700da003c03787f50fe6007c83c850d0b8e16fc3ff88030bfe1c4c74e8e831af218c47a0801d0a6e145c0d4819d09a6006c259845b113a06ba037c7f50fe6007c83c806f00e218c487d8537265901c63fa87f3003e41e45d688031f6601c496985c7248202c43468d8b0c5501c624d870d1f6101be3fa87f3003e1c44107870f21f6124c2c68f46801f01b43fa87f3003e003c388806f20f249bc15a868d0a16019c03880d9041e04442c683af25d101c63fa87f3003e01b4007806f20f20ad4346850b24de1c4425880670432287c997814f22ba497a037c06d001e1c441098217053a08341548ad912be287a036c7f50fe6007c44782010c521eb4268806d00ca1df42c5806f0d1a470c3b191d9035e46049ce829f053601c40268105121a0ccc7de895b00fd01c63f4880104c101be44782010c5237e403787f30eb601c40aa83a9074e06a41d5862d0c6a20447f14071840218a43ad8ea50a26223c3d6806d00ca162c3be87af00de1fd43f9801f035e193c2df85c50c6a212c082885f00e248e43de484b8fea1fcc00f807f041607cc11f837714e5193e3ff88030fd20bcc15182a5065a0412036c88f040218a46fc806f0fea1fcc00f9079111a142c752875b1096019c88892d301aa444c342806d13ee27cc45589fe8c53080444787f50fe6007c1de864f20f2235c346862b0eba31cc314898e91af0804447864f221a1fd43f9801f20f20ef40d7806f1d8a3a944258d6325a603543ff81050fbe217c3b3889da77e1ef2327c77d12ae1d7c7628c30877b1fd43f9801f1eca0eec4b9910d029e18c44b58183109508067338a7f00de2a7402780130fe6325444787f5003e0c541398243077a235c44e8c7d07024efc406880f035e18d4328864f0756455c2df847b1b7e1c2c34681f5004a0a54044885d118a4e7413082f3050e07641008c031be1236e510916f137922ae9b288aa91af17fc44ec89d137a2724455c731138d2276348916f1b323bd451643bda092313c1be82f70e4a0ef40258ba091273a0c4b5488f911e268c5da488f8fe64a443fa85ab0a3a007c449888f0bfe47940758aad1ba64492122c7f50fe6007c44e80650a16416c12292470d1a35ec2b285411616171c56480b0913b1fd43f99363082a105c00e93e30a224872449c6910fe618d4448cc4715264d9417f488f80de1fd43f9801f0b7e047c752921c80df1fd43f9801f00161434331806f0ffe4e3475292470c621e1c5d64011802217ec1f48f2f19962d92008c5fb002122261ee893702d121ee79c806683431d8c3b28d49034230446fc485f997a41241be82f70f5e17ec1de484b8b8e170c2fd8ea48c53006c7ba44b18962084c10483af0c52019c7f3856a859b1c3c24d8493016a1c4441a85f70fea) (ReplayFast.packedGroup 6 0x3ea06fc0710fe61fd4007837d085e48442d580df251a346c8f240df8972037c03881b30fe61fd41be92110b5618d482e85bd033247945ee81af09a21b7c89641998cd617dc2078379033219f458944d1801e393c406927b062a0e7c7b191c28973037c03881b30fe61fd4007837d242216ac2fb94310b8a18d482e820d01ae47945ee81af0dbe0f54896880d062a09ec24fcfaf1189083673a830117be03ee54b8a8f14f21bbc70840df80e206cc3f987f506fa16ac2fb8767233a127c15582ad01be18d407d912f0419037e2fb837d0366467424f82ad05561d9c3f987f50b5601c42df80fb225e037a07dd211080a39d480380fb05fe23e454b449fa0ba201403341b386fa17dc71f882b1ace19b440e882118ce06ca1bec5f706fa38fc415866d222a384c40e437d80e21fcc25c9495027a1d9c11592ec80e3127c1be807109731fcc96f88e080e3127c1be87f300e2127c1b987f31cea0d0c3fa85ab06fe479407586c311ce2a4a259ca6314e212c664489c8893f17dc62d442f8b561a642178a74890703ac1a9833e809f013c24f4359809e0d6221ac04f09f90c160278dce8027004c18244258026013c49d441b809e10921f9c013009e2d3a1f7c04f0026187a095c013009e04aa1e5c013009e49ca1dec04f217d0dae0098d2a86b7004c6f1434f809e354219ec04f28f500b6027802c85cf004c0278b6c85cb013c1e542cf809e004c98f42b58026013c70142a180263d2213bc04f0905091e027907e848b004c65a423f8026013c4d942018026013c70b41f7802638da0f9c0131cf901de00980768377004c42a4009802600220d0c01310a1058e009884e823f004c42441018026013c56040db809e004c43440d1809e215a05ac04f10c9015602780548163013c430406f809e2132036c04f10b9007e0098846801f1fd43f9801f001e216c90794330bee01b487d924902aa01bc5d682ad05560a841d080b51d1a4c34058910503e502d6a198bfb059e4994070848b04e501be3fa87f3003e003ca19885b00da43ec2fb920f261a02d45fd806f017b048c13940b582ee3a347a98e77016101be03687f50fe6003c42d8bfb151207dc5488e750e5a1cc406d8a4480db1fd43f9801f001e483c05b943310b601b403780d1020239d418080bd248e02d475281af0d8e48441a28e48817b01bc007806d0fe61fd442d921b003e17dca1983ef0a821e8415680bd0f7e1d54169932324a102f6007806d0fe60fbc03787f5003e50cc2a087a1054e0ab43b380d1020239d490785f710b6047c61f86c7017a3a0c4b582e482031fd43f9801f0bee50cc76a8377020215049c58fb082030ddc3fa87f3003e17dc76a806d10b6486c90783ef24de491c62e807f0a16081c8988fb7058e0fca068c06f001e01b43f987f510b6486c00f85f72866483c1f780d11daa037c937924700fe142c033820b058e396206fc7f30a82019c15682ab065a0dcc08040d180de003c03687f30fea216c90d801f2866483c1f78e75083606bc3a8801d0502444c05a854100ce0ab412393231fa60b4c62640b58fe61fd442d921b003e1d4400e828100da483c1f7926f248e45347d7883f0ebe142c65184d3058e02c2037c00f00da1fcc3fa885b2436007ca19920f01be126c09e8711086a254c269875f0f7e3ebc5d8406d8fea1fcc00f85f72866216c03680df1d1a126c5c9813d086a254c05a406d8fea1fcc00f85f700da046c2f3836b06ee259a036c7f50fe6007c2fb943300da1b5c36e87491d4101b63fa87f3003e50cc42d921b1e4e17dc0248f2912ce3a9476a888d1bf2363a007c7f30fea003c00f92df00da01bc6258a6280df1fcc3fa800f00de03440dd801f25be176c0368163138e1c7c4e441638fe61fd400f800f25be01b48b78ae480db1fd43f9801f001e17ec036820101a2058c0378377100e210c0d0902b20f24f446a486df23ce08441f9829f06621f4c56c85bd21f906863fa87f3003e003c2fd80d106ee201c037806d0402058c42185db25be16fc2e1848b01b201fc0338d4904f2331c72c91f1035e43243d1822306120ce41a081bb069e27044e389c90dde1c842e78dc282c7198c9938c8d02c5034603787f50fe6007c00785fb040201b496f80d10342002c0b18245016e334c63441a181a201bc3fa87f3003e003c96f81a12522210c90885ab1a2e45bc8f241a1809e1fcc3fa801f001e4b7c03780d103420c040368aaf23122f6c11f8a2b145223fc5168a2513761bbc07588b5163206bc1de8df903161fc419e868f279508fe1e085fb06b63d420d0c9f713f639d44f88aaf22de26da068c06f0fea1fcc00f800f25be034431a8663102a068473a81f79c62209a0d0c7f50fe6007c068907900da198c08281af04f640ac31a806f1a920eec0d08f5515b237e47488627047e441c1d592b724ca15ac06588112311034603787f50fe6007c00785fb040201b496f85c3016e03440fb8245035e1fcc9218ef30e662b82122c7f50fe6007c444887a83ef39d48968f51242103463fa87f3003e003c2fd85c300de01b496f800b020a06bc1de8df902aa4554651406f8fea1fcc00f800f0bf6080403692df01a201bc0fb8105035e423c13b85c3048a25ac3928e8284ef01b43fa87f3003e003c2fd820100de034496f81f7020a06bc8478cc32646105400e85110c6a)) (q (ReplayFast.packedGroup 6 0x10400b87f5001a112c53c802d13f2041c53a84a50e5a52545374039802e003400787f50fe600e41fc84052192289405e92f1125601644f88be713761b749088811101a00a466b83ab1b921d9c02383811f5e4e7417e40bd880a2d5451740398082005c3fa800f001a112c05e8a250d320334415807113e20c043f886ef24ee28bc5158d17007103363fa80bd144a23fc0208017001e003422587f3146a24ac02c89f106022f9c4dd86dd12624844408880d0fe200a41e483c70ece1db437b86f50e1e1c44036811f091a082404e4059802e00343f9810700b2484205ec041002e003400787f50fe602f40668107094a5254a3f83df0c821cb4727880d10221d9c8a783ab095e44c47d780471dc5041e300883502460ddc40340cd817a003c3fa87f3019a041c07d8a6a820f033400b87f50fe6190440688110ece0f0473a88350dba36e2066c0bd0082005c00687f50fe6041c41a86dd1b7208ac06641078fea1fcc014810706023ddc4fb8a07123e1a6402f8767140230841d58711136e3ebc1048381008e090417e4107926200a43fa800f08961fcc3f88e4b0dee0334115870f0e22125c24682130412027402d8067273a022c0b0816d17b6470416f920d1ede03f608f806c819b2a747378a00817b005c3fa800d001620ac03880bd005219cc4908bcb1a2e3ddc1a193f8817b01c44158041002e1fd4007800d08961fcc05e801505763ddc3b083ab0fe2345c377823c817b112c1c1407190561fd4007806b801a112c3f9914901ba46c45cf81ae8083005c00687f3145a01044e486dd022e01ac4158d1701d223da035c7f3001e29c452980411392045c54b84231cde2a1c4ff8059a92a00a2020c7f5001e1fcc5388c8914c5005e3fa800f0fe6005c25980170fea0034020805904521cfc51c8a21137a101424140598fea003c02c4041802e1fd4007800d008201c4496800f00d6003c644812114dd01c60208017001e00340388a271376288c34c8c2080e352540208017001a003c3fa840500e2470405e80cd136e39bc4e140cd81d63fc447a89f8817b26fc7f889f480e3525402080170fea003c006844b0daa29542028c85200e01ae4e185f11379010600b87f5001a292c4e08a2514721cc4530949513ee02fc10686d514c9005e00b811b022e01ac0068b2f002e046c3fa800f001a1fcc0388a2114761474a4a91a313e639bc0204071802e01ac08d8737022d01ae00b811b022e0e043fa800f001a112c3f98a6314e229045298a2d24c2359447a80e501de01ac5439495234627fc7378a9680d7294c538891b0c0a120460d85b31522033c31f8643016e0aec1738131075646d200bc6050fe6005c1bc8c5f11c1005e3f9801711c101664ee89df13b217c44ed40178fe6005c1394041952e29ac53c8a490be2296a00bc00b009a00340078017161a2c3c5c987110ece010402c8a9c808307240058605001a003c3fa806b025e0614600903d073e0102035c01b0fea4c240428d41220d01660888432802f002c00687f312a601643b3822b0f16005c2698cdf074e2a7491b880e80b320d4006870f00b20a8c83382190b0e006c24e401792a607d43028835100e002c02687f50fe608ac3cc878d039208640978017220e06bc7bb81531539016641a8b7312a618144038343001600343f9870f0fc212743a4801b04320a5c25b91b2801b003c3f985f700e220d403592df017a0034066811b0006119438787111cee124c15180cb0fc201642e140cd801a02f4038806b0bce0d0c96f88350bee003c3fa804b240204f43cc866f0b86041c0c1817d0dda40f42c087db0d62098c6a68223219242d2006c00d017a01ac96f80710bee003c3fa87f318a6412406689f7136e27cc4148c18819b1fd405e800d00e2314c2fb9049019a06cc2f3834301f906ce4ee89d3200e26d2066c06b25be003403885f72092102c0d7940f017a01c4035800f0fe60e540668b9312a60b32006c0bd00e201ac2f383430df6003c00587f50fe62a5c5318a71058627fc0068c5309610036516926118663d0c0ed800c817b01ac03885f71daa1f72035c07100d606cc2fb8c5d017906ce1bb85e6817b1fcc05e807080d701c43f984b9001e1fd43f984b300d6417403885f70fe606cc82482f5009209cc19fc5891e5233942b387c0836717dc038806b0c6a0df43f981b30dde4fcc5158ff1138d06ce035863500e2003c3fa81b3067e037c4f841b3801606cc4fc8c89136d06ce18081b31c2235820d9c40517be06ca1bec00b0fea298453589f720521fd4692406b80e2003c2fb87f50fe6170c05b806b06fa298c5308d2514490df63f9807106fa12e608d86dd04e50df63f987f5001e01c42fb85c3016e01ac74184b913e22f6c1be89ba897317dc2e18e830fe601c405b904909723ae21bec0eb06f912e6409830106fa03ac4da8c99138d0df6180831f067637f41d583f9074606ba19fc0710bee003c3f98a6f14e2289c0ccd0490e66277a035c00b041a066403586991ea227e2106ca6b1ea227da0ccc405084206646bb89f913fe166c2ec84ad13e61c7436e8bdb067d06ce5b78a06833303ac00580fb1ea227e44ff93f3136e384408d86dd25c103ee54b8a8f14f2093450340df8b3637c2038c5f7001e1fd43f9807106fa06cc2d5921101be39d41068301068a18d42e180b711da) (ReplayFast.packedGroup 6 0x17b2005c011061206bc06e83010fea003c0068dad058627dc3f7800b14062f8c4f992df2065004600587f5001e00346d687f30ff6005c008844b0fe2010406685d311d20264075812910ee26dc20286f7077902663fd8dad089603342e988e901ca1fc408b80992416480c2e880cf0c6e3d5c34489f311823022067c8e314e1026608b809901d2389c3778be8819b36b452f8a5d14c6292c5128a6713ee37a431b840516de1ce44e08bc501ca277404cc38103a9010600587f5001e00346d687f301ba010404c8a5f14ba292c01c863723162f1204cc00b001a003c1ef87f5089636b43f98099123629f45388a53110618dc27580ed1eae11a204cc00b01ba0104006800f07be1fd422587f30dee1bd43778071292a462c88b904b252d01c653d8c2314a2245c537868711063e0460d80ed06b501060d787f5001e112c0068dad0fe604a404c92b522b61bbca4a84ae8023005c3fa800d0fe6010406e8071013200448f08a5e813337845314011801603740d787f500e20d7c008873711b628e2038c5ff06f24a3479b881911d50046005800d0fea4b7c00840418016005c3fa800f001a36b43f980410fe201ac5318a2513ee1c6c806406b8fea003c0068dad0fe601043f8806b080a49843778be300e101ae3fa800f001a36b43f980410fe21694682806b122629f44fd8a291b9a02f480383450e7203b44378291003e2de419083bf018901ae3f887fb013201ac4748d7711fd01ae3f8800d0fea003c6d687f300d602f45388a2d201a2dbc0f280ed023e11bc69940bd8dee1bd408f80ed014b53142ec40998fea003c0068dad0fe64fcc4ff92df01272f8c4f9406b80d60d14049406ba00e169419c833b03ca03bc076806b0127289c51689010dde01c651092df145501ae437829100b201b4062831f06420eb40358a710c723b3430c814108e20684443406b95d6007a020c04100d6166c2cf859d14da243c5388a27215a29d48068b6f068a0d3c3d2822d0b9e0a4402c856f023e01b462085210aa901ae4858a5f14ba298c5128a671c96168c202900d16de0d141168291023e068443f805900da15cc31c86bd1b0e06c40784059877e2e7200bc7f5001e005c225909b0b1d01064fb859b13f1005e00b882d07f2102c04c81ae802f1fd4007800d1b5a1fcc3f88059002e308452f8a5d007237a402089f680b31fcc02c8c952136347c5294059905a003c0068e2900d619d46658b330f2a207a00bc00b05fe20b43fa800f001a36b400b806b0c6a016452f89c1188e0dfc68a8a3880d7436c40e405980821bec2d2800b05fe20b43fa800f001a36b43f980591c6a344c40f806300ca2c0c05e84552302480c500889100250166005882d0fe62d2c3c9822b0f2a06140c0817b1c1a3e7c3f9822b0b4a1fd4007800d1b5a1a0c23082fb05d610fc20f9195034a14642e885ad094e11ec23c8713041215aa020c82d06e62c7c5bd90f11695005e416800b0fea003c0068dad0fe632546ea86350072005c1b98b1f21e22b4a00bc5a527e6005c0208a7d10ee345c23f40418dde30f40098a7a80731b2c531401784fa0d1c5938aeb067629f45388a8701da224440d8624801b003c3fa800d002e00e40058ba3127e0104363827f14aa016462989ca80b3040c50084af164a07f44ee89a1184101063f98017007224fc5d1800b10721fd4007800d0896010431a8cc907ca207c15582a728760d9ca328a5500d612bc02c83f5017e16d2035c83906fe07349a680a480b3520425740418fe6005c01c893f1746325441c87f5001e0034225825716f63db201cc7f5001e00e402c807104860104049806b281a40e439f8a3914762aa44de40bd8a7e2372049c01718a601040388243002e003400787f50fe601240498029085e16ac61091e48127180441c8589122a3ca419f81bf0aca1144375404180e2090c01c801710721fd400687f3149627d40208301068e39ac5fb40718072005c006807114b627d44ed8253022101c602c80170fea003c006844b00e229744ef86c7147612b46298bf9138501c601c80171072003400787f500e21b1c4e989dd13da258c5f38e6b136901c602c80390fea01c44fb85f113e501c600b87f500e229ac62989c1017e00ba038c01700e229243208be718a626f2038c699187a016601c800f002e00343fa87f314c6294c06789ff17ce314c4e44039802e1fd4007800d08961fcc01c806b00e21f2c0068017007201643fa87f30126298a038c00d002e00e402c800f0fea1fcc77d80710127335451c40718d32268439f8a3a80d7314c00b405980b2003400b80390fea003c3f9949500d6298c52080cf15da2a1a035d49500b2003400b8039001e1fd43f9806b209216ac28e842f187901aea4a800d002e00e400787f508961fcc302804b00d616ac21787ca80d70dcc41c82f7167209a40f6943704824d841688d2880b3003400b8039001e1fd422587f314a60104a4a825314a2119c0d740418fe6003494a403986e61b1c48a84a4802f1fd4007800d0896005c0208039120e288c02c8a5b005a27d408384a5292a51d202cc00d0072288c3fa8041002e002c415807114ae27d439c8d7713b6345c58040398082005c00787f50ff600e45138a5d00b220ac049806b13f20c0439c89df1a2e1eec4e1406b801e016441587f500d501660078a27121e))))) (q (q (q (ReplayFast.packedGroup 6 0x10740c5806902822214443887301a2030c01385ae80d30034007800b17ea1fd422580290fe60c3407687f1110602945294041805200340058017001e1fd46d691890082112c5fa8ae7138626fc4e288ef181e023c03483ee8083010400680170fea002c8c48029001e36b43f989c3137627244e288ef0b3618ec82588db25be186c30c91e5138e13ec37793211a1638445a88811117e1d9c3b8830d078a1d740368df91102062c0a040418052003400b800f191229b48b78a26805300340058017001e1fd46d691ab213e1fd40058a6b001e005c512800d23562f7c4fb810300523a6401ccf3701ae024494640298fea002c535800f002e289400691ab1b5a2f7c4fb837914ba1fcc2258a4b16a22034408861b0c3206bc3b383ab027213ec1d190f9074e0cbc196839f083a02dc14e81ef034a066c56e85b52572343423d92551962154a00bc00f00161fd40068dad0fe6005c52f8a5d235629ac014810300720bfc2d580410896301c30c8c470ece299427d8a3903f61d7492a8607008e15747ec40418fea005c3f98a630052040c01c82ff0b564b7c20440398052040c3fa800b002e29ac006800f235629743e1803912160fcc52540398e4a00a63fa8017005227dc01c87f50016003452f800f23561fcc6d68a670b56311ca4a8099147100e63fa8017005227dc1b9800b14d6003400791ab0fe6010404b85fb0896292c7ea803915f9025e02087f5002e00a44fb800d0fe6298c51c860b25ca1f743988a60808320dc3fa8017005247544fb4029802e1fd44e0800b001a297c00791ab0fe6298c52e8313005237a452592df0bf60df42d540298fea003c00b800d14be002c8d587f314c636b451c8c4714ce00a48248cd480531fd40078017001a297c0058dad0fe6298c8d58a3914ca311c533860b10be335200bc00f00161fd40068dad0fe601040148a97002e025c05e89d0812f17fc3038a5b25ba0b6200bc00d001600a45428041002e0c4c00787f51b5a1fcc04b8a4901f64b7c066cbf50bda296a05ec00d0016320c5424097950a240454b40298082005c210800f0fea00346d68029012e02f42fd85ff137a27144778070817b003c06680410b36005c18087f5001a36b43fd80cf017a23a407687f11c961bdc40688110c32058c1e483c70a4602c205ec0170fea003c0068dad019a01042cd80cf00521fcc05e8347020e29fc4f0885f01d24a42083c59b06023ac40d787f1014b166c00787f5001a36b4408861b075604e41d183f9014902f600b87f5001e00346d680cd060201042cd80cf0626041c75881af0fe234fc68588111d76483430d86190a460eac036813907460fe405e4107802e033418080410b3600a4722800d0fea003c6d6859b14f603a696f8a3d095a1762067c097019a00a4020800f001a1fcc31a8d830c76170c2df89c501aa033c53d822b1d1a126c02d80cb01bb09e403340cf8df64a448249448812f010400787f5001a36b404b40cd8082166c00787f5001a36b4573800d0fe629f4020863b123600a400b8421001e1fd46d689c900e2290496f916d150e31541ce40718c76166c3498d3f1d76391c7324029802e0104180800f00161fd40068dad0fe62fd40148071123629f45298a41195a3022038cdad0b36482c9018043860238445a486ef181100a6006800f002e01042cd830106261fd46d687f3005245b45748eb1035e130c70886ef00e230845288a5504a6010a038c00d001e002c5fa89bf1396271c57c8c1a80530034007800b17ea005c3fa821d18aa0034005800f17ea005c18087f51b5a1fcc014891b14fa30245294029802e003c3fa821d001a002c26a8bf50082166c1808dad101a20443b3876f0eda0eac1db83c90fe2392c0d786f70c361864038813900521c3c1d183a721f2094c388848d082e07bc009809d003a244c2a3892e8083005c007800b0fea00346d687f314da29c40208bf5149a30844e180cd09aa45b453a872d002503365388c3d1475010600787f314e2005c0208a3b0a021c944e1804b0e7e348c6e389de8083003c3f98a710bf64b7c537872d033229d200bc00f0fe6005c4fc83730082033497287dd14de36c40e940cd801e005c3f9800d0fea36b422580cf001a003c00b8a4d0fea27e40208dad22da4242020c00f0fe629c453a85010e5a03345374017802e0034005804106e6166c00787f51b5a1fcc06e8a97150a2f8c6418a4913a20acc30384a51f92497406b8ca516250376007800b001a01043fa8dad0b361fec47a8ae71a6623a417f80dd00d23cdc06b85ff21da4a32034cbf5101a204430d86190ede1db40b3846b0a9e015403440dd8fea003c0068dad15ce1fcc8f287cb019b525404cd2df005101061b987f50ff61f0c020916d124a17ec04c88f511d203ac2128b0081330034005804122da2a1464189d08127154c3af4041801e1fd40068dad0fe6010453e8a3d26ca480c39289c48083003c00587f50fe6010454b863b12361f0c25981030e4a0fcc52940418f86166c007800b0fea00346d68be31906292448189bd0e4a109451b40178b36003c3fa800d1b5a1fcc4fd89ff0022024c8b68c83136d0046006800b140e1fcc4ff89fb1cea280c39b89f325be4142005c011061206bc06e83010fea27dc00689fb001e27e46d68c83136e0b0c3f78be313e6181c00589f50c6e) (q (ReplayFast.packedGroup 6 0x1e24875904f0bf604443cc819509322acc5b385fd21ba1c4c8e58767149e431c4648d791fce05f414384bd052600a450c8d3904fa339c0e982f708ba093c3e6872a84fb3ddc80a8a0513ee26dc8698aee83d32ddc3c48799133e04445b384991566413c2fe85fb23961c4c3b3821d11923f9c25e8fdd03d2329c28c81a9218d07a68ca904503d1087631a880d044107be86987fc832b060c7cf88c88223413c2fe90eb09321c4c5bb8111133e1e643bb8195041e07bc89d81e983d2171c7cf8f2283d33a0c26983a6832b2ddc0888799133e413c2fe85fb21ba126472192d3043a3d12088d0dd209e17ec5bb8111169612648e58ccb0b8e0364007877f0f2617f4024827321d61c4c0fa81951cba21148448f7715ed065606c838912a605f42698e8319960e9c1cb800f0a2e1a343fe8f448223413c2fe804904e617ec87590dd0932472c3898b770222083c0f48b3d0f0220f406c85c71f3e06040bd832f0ad609f40ca82bd07163b0c07f427d996e42bc22e838a84e743ac24c8b7709c63f742ab946e83d31264389820f23962ddc83884030b8e49047ee807e8223413c2fe80490932472c3898b7703d2390c4a9801b032a41c42018110832b43ac24c8b77032a09cc39584c11bb909ce3da946f0e4613ca132c7fd140a2c6c50e420984123fa2131c7ab0fc5095e2df85c3092a3f9c03342498196045a120c6170b761c5211ec2f71e2e020a11dc2f708b22cfc7e1819b1cc108ae2e185bf01aa126c6ec422195462e1c4e8421d8ffa32e40418d9684330dd426d8cff0be603944788a68841b08bc200833883f716042c3883b26c242a459f819b039601ec5cd41f186023c2a0f6c4990bea16240f384f9042601220f3c5f520ba3a4a0f1ccc715e107768458d3b17661daa0edc37b1a01075e17b934c83a7115c3ec845a837706d435d41699ea202dc2e1416580324eea050c0a102ca05020aec17d03ad05460a883a28253190c2d881650c3501de03b86be81fb0b2411d40c18f1652f205dc0bb018203f208ac1bb1131044e1b8833481d30f8c28f8df521362d140748113223e332c13d8d4523f210f44548ba8822737d43bf8ad30f0a366c06c8083087a09242a98fbe81d3198c0b49392814b434c192408da1362d14052926680b737d428f909b0bd202640468129199619d4331881900b6044c9168105255245ea02dc27b238644ac02d850f0fee0eca046cdf50bd2026428f909b011a447c1e98ccb0cea198c0d9827b01d2032c9dd83a1088610f409840e98bd2122c25d81db1e024e94074811509e104a66fa80990a3e426c88f808c82270dec6fa8113104616fc2e1844d1666123c29980cb0ec646040f8826082270dec0e9851f1bea19dc665867503662064178815d0b7a032c0ed8129003a1ab48a691fd27b6411c08985e0825303dc5e481a90bc21fdc09441db898a33a20aec2f106f63c04229815d11a211d43b191810fee07569ce8260833f03540cf41d38cc61b5c92893930a162cca046d09b014a44e4933837b007617f404640a58a3e426c3bf876b0e1e126c2498b3318c2016c69d829d19950236023851f1bea426c552902500a6029427c8f8909ee1254260801d011a070411a8221214e136a052c0a509be13046da946f172d02966558d7f0aba0294851872a837f19dc5b8415f8cea332c331908b02be0e6a0d9c6751996198c13c86d2833f0dec622419d84824e743d7875e8333011c1ba8eb3123905ce260857f09ed04d60cb819f026905b613282a304cd059e6d283af0d5e067409a4153a29616042c38327003904a623b8128827b254c9624129898a4952091c9eb0e7e291a090c18507d60cba08dc1e303ce0afa08bc1c3203a04ba088d00f0b8d041e59991c681f72ccc89040f983523f82074cf4d0d59033e06b8ccb103203361ba90e4817b01fc2e140a58f6a1d9204cc817244a2b4a04bc0d706ea08541984091a0ce53447e0858a811f018495182a3161d02169dd812e80e303649ff806680d703540c44069840e0772021cfb521f1010639784c8807348bc54d40298036021483c8287111a171c7a685072116060c84783f6802f0384318401181f215aa007cdaf280e27aa006c20f1e1d002e3f987f5001e00346d6800b005201040088a97150a29e42cd904b1492181c066800b00221fcc54b800d150a00a40078a790b36412c524803925be03ea008c029002e003400787f30022244c5368a7d1452166c0218039005a27ea021c7f5001e00346d6800b002e0044514802914da166c3f98a7d122601045fa86792406203401692931022186c30c86070ece27ec1d5813909f60de485583a321f20e9c197832d083a0a740f780c9233e019c24484e108f100460208029001a002c00b800f0fea36b43f98011144e28b45fe80691446010c01789f1016e0de461b832e80d3003c00b80110fe628b451388ff0082040c014800d0fea36b401c89f1060201c40358a2125be05cc8ac4011808200a400b87f50fe601a401c808f0c762f7c00889ff120227cc96f81731d69023e01c80410bfe003c4fc8bdf12ee3d4201cc0410bfe002c006800f007101a60148041001a002c0078bf516a220344088bdf07560f0c1e2806913f229341bc8c3b065d01a6006800b002e003c5fa8811075606bc3fa844b0082040c6d6861b0c3204e429183a321f2) (ReplayFast.packedGroup 6 0x156633180a48a0f141c05245578cce02922aac6ab0149154635180a48a9f1a84052454b8d3e02922a4c65f014914de32e80a48a5b196c05245298cb20292288c5110149148e35480a48a07140c05245138a260292285c50b014914863e181e28a3f19042a8423b86de08ea224c5fd0b4d014e22480528a3b202481a41298b2a04a228cc34d1869077e41d81de8587156c36241718bea05c207dcecb058502ee03280fa8047008c05d441b9e964292095c0230835009e013812a86b301945c7419f8bfa067a012c02506b1143e3d88a0a87af17f41eb450d90661522282c5331b1914062fa85de82330dbc08c44fd957a0e6a278c675118d13be3c1934a89d33f441bb44e3a7ea0c22270c9330705137e8e282b089bb33c41bc44d795620dda269c473218913466d783de8993123478244c58c560292261c62f014912e631980a4896f0e6c16784b38e6e0e0a02ccf77095e06bc1e08377077a0eb46bb8c33081a0e4402c8429014e0a2c0f0818c89631f8c3ef82ef07290c9e9dd8326808301043fe83571391086e033910b22ee466c10d4219875a0e42005c00b0431088600582208073002c01c44af801643da007c00b001d12960059138893b002c89141238016048a244c00b0ca5013e005804e8907002c26e448180163e1a23fc00b1ca511de0058db688eb002c6e2446f8016499a235c00b1d7d11a60058c1c88cf002c594445980164fba228c00b27a9112e00594008887002c93c443f80164ac221dc00b257910ce0058d54885f002c8af442380162a9a206c00b22e9102600591a0880b002c6144403801645ea200c00b223d0fe60058d7287eb002c70343f380162f621f7c00b0c110e2e005838a87bf002c4f543c180162a0a1dfc00b124d0ef60058a328767002c422439d801618321c3c00b070d0e1600583848737002c54f4397801620f21cac00b10810e260058aa28707002c5234381801618421bfc00b14d10df6005860e86f3002c52c43778016281218fc00b139d0c3600587f8859f002c54a42b180162a320f1c00b1549030e0058a8315462964325842101861a1434580a503c637e47c381550c6618b4408850b0eb639c488492b083c7002c5418aa30186002c541868b014a1a141bb8aa314b2192c4938bdf16a2204450281af0786078c663843b1ce22a349af82cf05620c3400e8f2502aa320418f40c38016296432581bb124e1f0c5ef880d102230b435c83c30a4e10d438280c286ef002c5418aa314b2192c3e18a69224606ec5e1800b0c96249c1e186250f8e14a435c84d70a960afa1b9c00b1b750dae503863b13f50d9e39789c686bf1dc4685435b8e5e28b21a7c4fb0c390d1e3a38a20868b40dc4fe433f808e180c7e3433b801642849598a32866b002c6e18a1c8657375c005832b148d09360058a69140a0934546432b8e622a32071c75f01c61d72193c0c70ad50c7e0d481a50c664d042b5430d98263a52184c00b15350aee870853f0576405c8438fb520d10a66397873b13fa0a644f942ff80162b9c53442fd9596209217dc30106d50b9643880f085bf15a42ae86e485af150c40242cd9a86019a0d7c1af1439095e66582568593360406593bb235215ac0cb894e855f0bcc15742c38b8e185c24d870d264d0afe03788cc857b1d7476287de8147028c74042998bfa3682061c5ad0b6e1fac2cc80c310ea034414a82990e150aee06b916085671d7476287e2852f0f34199832f06de086a149c3e31a5d057e33b815e83671dfc0d9820f264e126c5f8427f84f6332213ec5e31ea5095e2068256817b103405e42738fc21b443f1426587823e0c1809186820f20ec6a5810684b70bdc5b942598b121f7a071c28104f6038c00e8505208a14b20bdc4151ca902960bd80a4849f0bdc1b78458843b1dc403741ef969a02f20f4c32b0b85074e0e685f90cae42a4899417b801629dc0bd835513bd05ee005817b14ee07a4537835106ae074c51389c3147608540058a770e9a2df453a41e982f6002c53b87471476074e0058a7706a20d5c513803b1385066601d81958bfa06649ba417b801629dc1a589f882ef0bdc8f4416f82de0b92088c6f702c5029600587fd14ed00a61bd80c70259005e0528b770222005c79d877f209e17f42fd8767005102965bb80170eee12647ee875502f500a65b38fe7043a232200bc11116ce1264559904f0bfa17ec38981f523962ddc3b3802920e2232405b8e8302ee06547f38455002e0e8c1d5880f154602945034017a09e17ec24c81111566472c5bb802920e223245b381951fce11540bb9241002e43ac86e85fd0ece0fe48e0880d03de369a0cac177209e17f424c811115662ddc8e5802920e223247418b671fba3f3c0bd8195199a158c16b83a482ef05dc088849915662d9c5bb91cb005241c4464904f0bfa3a0c87590dd0ece3e8c0bd8fe700ce490422a905b1432250c69c417b8222126438984bd04e609443954177a09e17f424c811115662ddc8e5802920e2232474185fb21ba1c4c0fa817700ce490422a905b02f505de0888b770932472c014907111922d9c82785fb21d61c4c20181951fce05f44108273108a096c12c84568053044424c8ab3209e17f42fd90dd0e2607d45bb87890f3206540f4802902ee0e8c0bdca1903a634e20bbc17b02ee23220e9cf4521a60992014c1e916ee))) (q (q (ReplayFast.packedGroup 6 0x5945038b33095e20c400782f700ae18b431c8b750a7213843a3870f09bd059626e834b02ca2f0c4fd416589ba0d2c31684af0ba620ec0e68107140e017c40886350c1a05ec87f834b095e18f4270883b00ae003c39d87471f8627fc26f8e610e1e22c40a4855122fe130a02bc62d001e12bc1a1816509be015c17b82ab076e14863a384e0876f14841e084af001e18b402b81db07121d9c1db8d2709b90ede257800f0c5a015c0ed852107820e241bb8767007235240e3880f07560edc0d78d0b0ac61322290c62d00ae14843168343095e003c02b837705ee076c8f4838907a21a32255c4ab0bad14866a4830883b70bdc5b8883103b50aae0238ca1055609a2027c0ef01da013a242c80d071102b639882ce80af0594237800f0c160594257834300ae180c0568ba30afa108a056c1cd0a7a1e5a02bc4af001e059426f860b015a0e6c1a185210fee121400781650a421fdc1bf83770602137c25783430fe20c2437e8ad300ae071c0cf84dd183616cc31a80b719fe440c0c4448586fe011c2c9859b06f215640cf85fd0b7e2b4c0b38dbf098902b61e0804709aa0ddc18083bf0ece0e2421187f706fe02b469387f11e2a203c9af8d3f0b3a015418b88b9090a1c2a056c37f07820c041df83430fd61bc437986fd1a161f1c78a880d101e4d7c69f8379016218d418c85fd02c6059c2b780ed027202b2305c165219515f63fb8047039a180c7548fcd233e069c2be8f9f27b650d22bec6e70dca014c2c193db0f4114f6419867b0f3614f432144c9829e15dc0c480c70a2602921a4c04709b6355c10480af097a1322175c6312505059601c816509ba0bac869800f095e1ddc79d9283033e18c20b2c2eb0696003c869857d0ece12bc1a185a500721ddc79d877f2506071c503874d09c205941a443978c1600721a4c047101a40ec31a864b13f6180c7548fcd2206069c2b741658be6011c3418687026e00740b281830bb90bae339837706920c7c25782eb038e1a02175c65305d60e5c1c483770afa1d9c25783430002203c0d783ab0c210bae329838906ee0d2418f857d0ece003c2578343039a19e400e82eb0002203c0d783ab082a115a33cc65307121d9c6b48681095e0ddc2be865307121a3c3b3814786ee0d2418f84af039a000440681af0c6a051c305806b0cf11a3e0bd868d800206ba343c0f70d0717cc6ab467b85e20ab49a6457d8cf60ddc2be876700723cec3bf83891a1620342888635000218cc0d7407786fe1a4c03b467b8ce64a0c31886810696434c2be8767095e003c0cf84dd00721dfc6938a068afb0d0c257800f0cf60d2c4fd90d3039a19cc94180391e7618c4023857d0c06136c6d28d308cf719ec340cf3b007119ee1e084af0ce61d9c0318061127e19ea33fc737059d076e1f381da8cf71e741c480610cf519f628884c48cf70ddc1a4831f0cce119433cd03b09b9162e1bf880f07560c641db8c0f035e20341bc814f0c6a01aa258c01d1cc2134c258899f0b1519ce3bb80388cd3019c0a7856e8ccf185c332c5110a9e1312331cf5301aa1b62330c50b0989041e41d8b3307ce0f4c5b886710b0e46548688ddb020d197e2578ba3007119761f3845482cb321c0b2465b8bfa1b2232cc5110eb9194e3bf803885a314c417b82d10af21ec4079465185ee02242bf8a150af1193e0e08e608c8720cc66486ec8c7b434c00784af0ba64c6c67180f90a6118e641882f71f1e1e3c5b88b3303b518ce0a780a4843f4a0c10f86318e9a138210fc4dd25061cd43a084df250a003c8698047095e0d0c104821f005218c210fc34b0b9603948d38c248053011c2468029043d18c602382090d6632ac71d8fdd00522f5c033462f808e082471d847b0d66309416c80e5094e13cc655862f1c2a019c7ee80288c5f1acc4c144d18e721cd41ef436186260d84268462da1a60ddc1a4831e8c5718ac00b8a908c57437c184462982f60e8a313c5370989188e31a8f5f0a6d187e070856e858b0b1416982728c3b1b6c3f046178a5a15240334613838a398212dc83b04b518460bd845a8c1f05542a8856e8c1b16042a786e88c1705541d146098a6e2e0214dc29b05d22312303d2c10039181641d82f7038a2dcc7574601a152161c96345ff878230b41de432996ee0bdc194870e8bf71c443878953162e14fc40c8f230ae500a60e380288bef0f041df837f093a3022269c7b3046e0bb439587e309a61c3a2f8c2f32545110600b899f18ea423c38885f1082e105473090091a0642e466784410fbd17c63888d3718ea04f41d1814b1e8d17b61c183c1077e0dfc70c8e470569179e2ae85e68bd3038405245e78aae019a2efc5550a460072292c81f103a155c5994219881608641de43d7898a474c05241ed86ee12bc60f41b18bfa2d9209dc63d02763cb20acd26d1dca27a2080c52503621adc35a810102b218620f3c1e707ae1e645bb41e783da079c3c68e968bb719042ca8ff68ba7434c46a800e869b0d441a683de8b9f0dec2308183026116be0e485490dc906ee32881ba81c7326c07145ab881e06622d3c0611a39163e309867e8b1b184c34045738c2619ea28ac6130a29029631880a48adf18b405240e181c202922b4c58d0149159e31180a48acb198405245638cca02922aec6690149156e31380a482930524052414f829e02920aac1550149) (ReplayFast.packedGroup 6 0x15cc72281c7030a0b3c67f87f706c90b6625781a3166601ac007862d00ae01cc04e83c1068638ec03381c705b215740c284db19fe17cc1b2c0e511e20dfa16ccd3b0611097e9ce825e84db17cc02384e50d05068e032806300e6115425781a304da0194007862d00ae01cc023834319421134411426d895e01ac007862d00ae01cc04e8377060219d42ab853b0a7e13742ca826d059e391438782b084db01ac1e0868b09ba18b400780470fee13cc1bf84a705b1068e03584af001e18b402b8073013a0f0402381a30cea14ec29f84dd04da1fdc279837f094e1892136c1a30cea13742ab85950a7e018c01c826d00d6015c387848284db12bc1e98d46834712bc6ea8038813b20cc26b867107f6160c599407380d601cc04e865f078102ee175850b20b2029426281a306c90276039806b00ae18b425786b3013a0de405d826d10462ccc184805b0a161d74052869d098909b603586b300e6015c04e8379017610040d7862d095e00e403bc39b0d16102c1c1857506ee0c041df81030842016c411837f07563b642cd86931aca1afc723839100ee09b418240bb80e601ac04e837907360e0c2ba862d095e18d4184805b18820dfa04ec06b07360274039838310fa0f9401c84af001e01ac1c1837710fa15742ab80670c6a1694180805705d612840d7840b017609ac6b6846b0b6e0c641c840bb80ae003c25780bb042611a2250c27b238605ec2ad929a87cb02740398057001e12bc1f2803888c750fc05243e58b4a1acc20082eb0b22208c59983e50a16151482c850521d21282224c51102f50d2e1c187370735027603584b680e70274035838900ae18b400780730c6a11bc20984dd0c82003c316805700d60e241bb84af068600041a581ae882717e42e18d6d08c50f3e2e9949709890d2e0d6803880e701ac1bb862d095e02741c1839b00ae003c1a1873708de1d0c01c838918d606bc18083bf035a11d440683c707921db40688055110e01ca191c235270501ce46582cf06461fdc1bf859b0c32186c3f8847109fe219c0398005800a0502191c69905571fdc1bf429985e20f3c13d9404835b0734098817b035a0f3c9ed41ad839a185c0b2850b211e13240334165a3fa00742a884c4826314442d38666813b015c035837707120f04007862d013a04c20a2c90919361d7428885130a1605ec00e908f02a104c61cd837f07061cdc065c7f7059d031e63a8cbb0196104a04ec39b070615d418083bf0206172c3488ed908de311c81086bf0ae2192c0d6837918ea39cc6b68cbb0e221c3c04e80b103ea126c4398067018a162c405832280d705142708501053205141a5813113de031c224806b0756003c02b862d095e0d0c17b816502f62f24730801d096208dc7ad894b1e55059602b800f095e0bdc22487b10fc615ec2b6814511f60d2c14c82ab13ee27ec09889ef018e281c0b28c41204222c431a863285d71ed432c42ab8fee112214cc343095e003c316806b075605dc0a282ea843f0a643ae41458696003c22480570c5a12bc1a180f3028a27ec1a484e8828b12bc007862d00ae1124079834b028a0aac26e4145869618b400784490fee27dc8d384af00ae03cc94180c7140e0d0c325874109be18bc60d4131801e0d2c0638a07089218b409884dd028a148427080470fee27dc29e89fb0c96087c3128adb183514f60a2853c8693073430183488a430514280c74d25050516007844900ae18b425780f309c2305422484af0c5a0d2c00780c7140e04c426e806b07560d0c17b91e900ae03cc4fd864b028a39041318038828b47a44fd838d0f6246543f184570ada06b436040f381e6021c3284131801e0e34063844900d60eac02b862d095e0d0c280813109be182c290413185ee47a44cf801718ea1c3c4588cbb038e035422b9195096206940a285b902611406941834b08921d3427082ab802e13a2063c4af001e18b402b806b07560d2c1a180c70556280a063c7c3018d135e419934d104a0bc466444498696135c1a589ff00d60eac02b862d001e12bc1a182f70e761cbc27084df008e0b4471d85790bba1f8c0e3858500cd0dae3ae83bb0533142c03342099f9a069c0d2850100ce112402993da82cb0d2c02b862d001e12bc26f84e90e8e1cbc17b87e309c227fc2bf80f280d705941a580570c5a003c257806b0412137c27487470c7a1382104c5f918ea32ec10480cb140e16742e1406b82ca003c1a580570c5a12bc2be8a07102218d41b5861118ea32ec06588c90b8e06e414c84e1093627fc3a68d6d1406019c38881c70ad215bc052806b1af23744847889b158918461a5862d001e12bc26f84e90e8e1cbc27089ff0c17011c2fe817301e5174e63a8cbb0c3d15f60b284af168a174c33b857c8ba7015c2578b4510460f9c2be459d8c6a20421dbc2d11f850826419866d103905961a5816525060edc50380c78e9a1384316800f008e0d2c02b84af0686135c274857d0fee38ec104865d038e27dc387848d0052031c072910311ea15740c4457da5060d2c316800f095e1d3427484e11c7611521dbc34b076e27ec0b2853d8c5a12bc0e6800f06964a0c1a1874d09c2180c26b834909d10ede5e184dc82cb1374007834b00ae18b4257834305ee05948f489fb05562f0c50342ab85ee47a44fd883126ee118431a81ad21b214920b2c34b095e)) (q (ReplayFast.packedGroup 6 0x33d4184818d0cda033c2fa80bd01f60fa41f5817081f74e4c06c8333065e081c1c540cf863e0c24367818d0cda033c07d81b301b24e4c56983d91e5e22f40da837f01d623d428583d6836b178c2df81ef1d4a1d743fb82c723de073c16f41b38cda262c1bf80eb11ea38fc2e386cd1d4a13120c6c0cf06120ecc36740cf86121b3c1de80cd13021de41e084430366035c0c686350ab2332c33b8819019e1a2c1ef81b5035e11443d59063053a10120dac27b06b23a4409c834f20f5063606b83c117024c9c41181b9091206bc16883ab06fe12746fe80ed067233641c8842b085207840da828b0bda06320d9c30913020f043bc83bd019a0c7c0db81b30c6a43642ac41b39702208c0d783ab1cf503ee76583091a761dfc07d81b307b23cbc45e824103dd0b661c085c285a312542e0428d8a0e01fa066c33b16b6035c11390870b56033466585c71d4a0b441bf82d9051a23d488180a485b3039414640cd87d20332168c33b044e16ac5ad827186a209c2146c34306760b441138cf50b56035c5ad828d06a206bc16c80cd1996208441183b30ef20c2216cc3ab1e5e336433a81390b8e123c19882070ad50b461ec8f34851b0ef4138c3471455089e1a69271077901ae00783e300d6208a104c69b0955031605180c480ef1e6c031c0671996170c0c18822807b19d401e830900ca018c9c98ad307a602ea01ec1eb168a19d4031830907ea4e4c569844f07a6100c0d7803d1bfa196c03b41eb87c644ca0e0c48b1fb906b6521874d1531059e3fb81e281ef14b430b90a905ea1df4146846081e70fcc3af40b3a13201fa039c50b0ec501ae1a180811e6a0f7c1a9831e80af038c5684053879a0bac01cc90902f60e5a00cc14f03463644070400f80d6003c257805305ee015c316801901e614c42bc8233033a0c2200cc07300d60064059849d06fe014c1c181ad0f4600e43d582cf095a03dc2eb407380d6014c02b862d001e12bc03981ad016601ac1c187eb003212741bf805317c6059a0d6c053095e015c00780b305ee1f8c762875d0071041e47d875c816701ac25780530686003c3168177039a027446a810707120ddc059908f0d19059e16787ab007103de19b8720816720ec29690ff0c1a05ea04ec06b095e014c04e8389015600e204ec019095e014c3e1806b06ee18b40818421016606bc04e83c10c760dfc34c859b077e1a4c6858d3f1d76089c3b88e64813b014c03580570c5a003c257834302ee23541cc809d02f502ce035800106ed0066059800f095e014c03580570c5a0d0c01c87f7059e03dc00c84df018f1cc41c140198bde235441d81cd0fee0bdc7e180c7165a077c6fc8d6f0d4a114c2f085cf0032133207bc06b068612bc007862d00ae014c059803905ee0ddc07b81668347144c3ae416785ee059c3f140f781560f041c48df90f5a00040e080f7035e05ec22b83ab035a06ac0d18154835b0f041c48555034718ec23a416781560e2417b83771d8a059c031857b0d1a0bdc0bd8d8f1bf21f4c95241679d8a53443e9875c828f20c421b9195083e209450b90d08167003c257805300d6015c316807381e60b44298939d0ebe0c2202dc5fd033e1fdc02381cd04123aa2029c03900d600f41c4862d001e01cc0238057095e0d0c029868500b618d40a38b7709ba192c32083c1035a07343018ea9016615ba0a3c05b0c6a014c342806b0c5a003c03984af08461fdc1bf849d0d323aa4881856e80b701ac01e83890736016c62a84de80b7014c01e807300d6015c316800f095e0d0c5bb84dd00b61fdc1a4849c80b71bec1c4839b09aa0ddc1df82cf0f4a0c0473985cd1ede204403680b1063222ec45b813508da1fac0fb822d0e41014e035803d07120e6c03984d506ee0c041df80570c5a003c257834300a6172c3fb85f308460b3c37d904f0f4a13740008e730b9a3dbc03680b11102225445d88c3116e016c1e0864b08ea0c6418b81350fd6165c0fb822d03d61c841388075096904d63f893e90b69016e0d781ad0b2a1904725851f0b61014e035803d07120e6c316800f00e6011c257834306fe016c0e686031d523f340d281a7026a18d4a6d86e50b06059c26f84230ed2014c9ed814700cd059e039862d0c0601ac01e838907360ddc1df8057001e12bc1a18349209e0b3c26e85930c820cf40d681ae826b01cc316805b0c06003c0238343095e07347e6806b007a0e241cd837700ae04d43b482b10692413c8f784dd18d606bc2ed81ac826b01ac01e848480b701ac01e8389073618b40078073008e015c25783430782016c2fe901909be108c3b4902502ce203431a863b05d615bc09a801c80b701ac1e0837f007a0e241bb84dd0b26192c2d88319102100f602b84af03462ccc411862d001e01cc257803d19960bc402d829d1855016e257800f0c5a01cc01e819f05b2137c0d1806b06860d940e0805b0dde0c248318f1b059d016e03584af0c5a00f42ac83770602016c708837e86cb332c2fe8b33008e4f6c6ab81a51f9a016e02d8308813b38cc184403d89ba0b6426f84af034601ac007862d00ae01cc04e837706020d0c1b282d9007a1fdc0358422807b12bc00781a30aba019c17882d9166618b402b8073013a011c035834306fe164c01c934f007a120c12f83e59c66128201ec047204a0bac9d2801d007a2f221b2c3c10b2a) (ReplayFast.packedGroup 6 0x1de43d5875f010b20bc61c831b11a5018e1548e330ec623f428a4051905e14dc61c401f802a1ff45ea800e802b007c1cd801501160b3c0288377001e0c0439c83df06121dfc3b580df03ea0eac18e4051802a01443bf809d02190146184801f80a2007c3fb812f047204bc0288063002a007c08a87f70efe17ac65d80df0ed62f2c3878cc5103222f42468dd902fe02140af873513fe063e63f89c882bf080c5014085808e0212097c01500a2043408a405180a2045654c808b1a41037e4118bb30e21022e3fb801f802a007c007833b1b46089a00fc0150df61ff41de837f0886022c0d784890612037c6198e11181603b40868377075a21b41488c2f0722007c43c40df802a1dfc1de80630a6e037c0668f2f06ee100c803831f0ed637643018047117a05fc700812e819b160c24b81b081170c24028c0150efe0274031870f0ed6125c84581dd12a6127a00ac167019a018c0308015024e0de41bf8593022a0d0c15883bd00c21224007833b069a1fc40af8603008e1bbc56982cf01161d7c3b183f109ea38cc028408b8116099c134821112f50456093839b002a0dfc03083790b260ac435983bd035e0ffc1df848906721fc469a87bb03ca1bbc37880ed03e6222c0c787450229063e16d84ed02d6063a027c4890fe234d4379804e82bf0cec9c8834c809f1bc40274127824e04ee55a8a2a824b0794118401583c604ec1bf801506ee01841bc82b1077a03340af842f11661fb437e84430359027e2c983bd077e110c5b78f830e8a37c4076809e802b04ec15880cd06fe049434c801507b20e6c1de809d102e1d141ef938f1a360c7a0d8c50b0a8904ee18780cd07b2005404e8817094a4e3c65c41278e82049a092c3d90a6e18249c98787029e04ec87c8d4d0a9e0072066d0410611018e0d88063096d02761ec8b8104fe127a031c7f7019a11bc0d883bd00c2110c1bc838306fe341c2c9877f024a1a6469981290952018c26c8c1b0c7e0ddc47a83bf013a0c046f88f8301de0a440f283ca835b1bc437985950b6604fc148802282bf14dc0d6815f0aa2153c895813d003a0f740a790f8836306c49558a3080c7018c5c0415f8f6e1ed40af81b38aa200720d8c127019a11bc3bf874d0ffa05641ae8b5713e506b629b815f225604ea0afc7b70f6a00740aa84c30a161d54846413f8b2a394209ecad3043d04ee29b86270a16144c84580670c3e053c2bb412789fa1ff2092c77f026214dc06f81650a16422a06fc537104503360d6830880c73324311821724d101860668241077a018403181b1035e0ddc1d6876b03ea003c617406180c2018c0d8891107661dfc12080cd06ee0ef406f82cf060214641ef876b0e1e084c24d8ccb20d5037e031878918ea38744cf8017019a422c4118ccb02be35b4151829d0fee04f420d8ccf073e329a04fc6f1022902662af851480c7018c03080cd0b4a09041e081250b960264007809e8133026409285e5019a09041bb83bd00c6037a092c0cd04820ddc1de8063035e0eb41ff830300c20f0415883bf0132169424e837f16120c7c20681251c2204ec09f86f105f504962fe80cd06ee0ef406fc1af075a15642e180b703d9031628981c080c70264066806104820ac406f84f10bca422c0d88adf018a0ecc3fb8779059e018c411815f05121bbc3e183c10bca0ddc1de83bf001e110c180900d1be20834399822d07be091416488a705c60c7a06fc06104820f0415880cd06ee0ef404c837f03622b7c06283b30b361de48b78df1063e0fcc2fe912b1936095a062c55915be0ecc3bc88230306422a04fc68b077a06bc1ff8377075a07b45f58d770276027c06283fd05c9026604c80df05620e0c3fb80ac81bf06cc04cc09901be11bc06681b10ef209041de837706fe0ac40d78303075a0ffc7088c8b01e502660d8855901be11bc03080cd0ef2208c1d5809907da32a414f82a90456171c2df80b7070204940938269020a3bfc4f784af0649037e237824d0362332c13d81bf0ab20334120837706fe0ac407980de849b11bc06681b10ef2208c1d5908b07ba060c18782d1016e171c7528157049a0b3a168c0cd03d9092e284875c8307142c0528019803205546fc4179829e06342e385bf01aa0e0204cc18302f201de2e38ea5014901860d88241019a0ddc1de807700c217e43368caf013202dc0d783ad03d906c6120830881332b7c0d88099211901de03b8061019a26042fc866d1402170c7ce80cd1eee003c05b80d516e23e6c125422b9d4a1d8a0e7c54b1d4e131203bc0610bf219b4115846e80c319b40e785f500c220bc2c48f190dda05fc30a4061839e17d4066866d19720ef4221831f06ee0b441bf898b1d0601dc030945d035d01de70584f100ee517450c42d186ee0b1e18087bb063d01de84580771e42208a030ce8300c2060c1ed900f04ad01869c9857700c2095a145c3bd063e0ddc7f8837e839f19b4066824108860b1c2f181cf0b7e0b44746849b061234ec3bf828b00c50b462df80cd06ee0c7c1de838705a2208c1d58b1085a30ac40258f7500363c7c3fb82cf0e66111c1ef42c7819a0ddc18f900706fd0a2e14f87631c661452120c0cd03c3003c3fe41cf8cda262c2a58e830add06de18f81b599120dfa0d9c7f71ed506360528dd10add033e34586b8819b033c06687fc81f707bc03340cf831a)))) (q (q (q (ReplayFast.packedGroup 6 0x1441bf800b063e03ac03e8559015e01ac6fe81ae80fb014447a837e80b30484030846f09aa014424e83c10e320ac41bf83bf00160de42c9888318421744076831f00760ddc007830100fa028c0d7840b1b861bcc37881f302c6225c1b4888500b20ae40ba407d80c20efc31b881b0fe10146005808b10620bdc07380510f122f2c7c7810f024a0edc3fb807c824b002c418878929a214ec77e410f801620c43e440e7801620c41f18b69167d0146005808b168a002c045883100a2076c1db80e680a3022c3fb805101ce043c03e879100160bdc4188b75166604942f3882082530c0405f8c6f064224a414a870903ee4ea4036407d80160bdc4188b7516663f0c56a882500fa0b4c8db41258116039c08784d5024a29543fb80510b2a090c0078345025229ec6f489c682531cbc53e80211391049604580e70612043e00582f710622dd41c940e781ce1fdc62b40e78fee022c0058f6b015501463fb808b001614340288c56804302fc5f286490c9a16cc59281ff047e0084073810e820305ec22e408b8202022c0b3410b82160da2080c1010243002c5d1806106110406030830901e704043bf806101e6048420180a10bf61002090c08d02031294079c06102420de41e083770736002c3fb82cf03c61dfc09281010966002c0798e3b0bcd04061bc8101063d049643e83830e1e32ec6f4848d063e4eec0144121811a059a05cc1f300de02e40ff8320821b0284086411b86e2071c0698136822b124c2b440f380160dec292882307ce113c136406181e60784005803300c20562050c77f001602842f385570221040605f8c6f164a0eac0804111894214442d341019a7607d431a929f17e103ce03080f19b2e1ff2030c0f1001601840f0408d8efe002c5bb808c81bf037c0f040f183c2334400580df806625fa067c5df014d02be2ac80a0814f19f42b781550039026e262856f1142026a051c0a1001615742ab8ad300ce09ec1f240a180160f4c41193930c6614443ac817b1ed1022e005806187c6404202cc86d024a0da2028cba30015013e49f800a803f08b45b540159c9604443f8400b809e0054030801f0df6002c0078051077e0ef41e0837906ee1a2c31b859506022f946bb8df1181230cc0f286191b8211c40538193034221fc078405183c2002e028801f009e002c00a806106262e54113808b077a0f041bc844307be1a2c31b85950c3217fc27d8f3f0f5637e4228818b00b1022e0058051003e2e5490f401f809e002c0288779002a0184050801f01460f041bc82b10d1618dc2ca808b1b85028e3fe80630b2a0d445148a2b09d61bf46e140a183c20f041bc82b106ee1a2c31b85951be2022e1f980859d7a186200fc04f002a0184189801f07820de422181af0d1618dc2ca83d90c3617fc09c8b5d21f210740c585b100b202dc1a1832e80b3165409485b100b2028c4cb401f8116002c0288779003e2e041ec804f002a01843fe8343044e0cec555832f0242081c2b980c90a6a092c0ab819d0faa309c7b5404f80a20214027810d01420ddc00783bd035e0eb43b581f5185d02860288085009e0434187409f885a134c44d408b956a2822042c09f056201841bc83bd001601443bc8443010a0ddc0078301009e06bc1d6821904d603cc5bc8e2b052233642a69440809f002c0288779015e014400587790032013c045914d16c5022e84583a504f60284411404f8ef200648458205009d021604f800b00a21de4042808b035e033c1a1822701be155c28588230756118a06fc7791e5e4c9c2ae806705e608440ea82ae819f027c0058051011606bc1588085059e1bbc244844300c20de400a83c1077a0efc0678dc30b2e16641b48dfd041a3dfc1168163110a227c0ba8ead071e09ba067c09f0016014404581af0562021416786ef091201841bc801507820efc34a86970fe2091c1b440af8aae060a027c04f0ade02862ae8066813f0c3c042809d956a0d6c515408b8ef200641ec8b81074e15742ab931c810b002c0288779002a1eac1758f3f03461d7c2858f2f264e15742b3855b027a0dac13c829d04ea1064199801d019202bc0ae81aa807f192401f40598b2a0162031cab5144501662d880a11b81002e028801507662f2c00581e2809f155c330400b802a01441d98bcb010a0ac438c800b00c20de41cd801507820ef402c8637009d01660428063002a01441d9808b077a06bc1ff80588017014400a83b30f46027400540638e32002c04282b100c20e6c00a83bd00a20ecc7cb80630c6a013e3fb83790b2a0f0434586191b82387c1df837f025204fc27380cf1a661aec2d686891d1e0b9c4c9810113361fc4203811a80170214158839b0f4a1ea40058085059e0ddc030837907361fdc1bf85931e26027a005c051010a0e6c00a87a5059e1ea43d387a3056201841bc83c107663e5c03186350b2a1a2c70f86190bfe0e0c27d831f0eba1d945698785030a0604005855323261fdc1bf8227009d02763bf881d1646061c3af875d053e2c0c033408b8fa215742ab908b1a8d0216028801507662f2c09340639f2e15742ab8f2f1a8d014663b8308803f0f6440f4015802a20bc00f80850ef2014440e80630a6d01465ea8377060201841bc82b101160b3c37780510b2a1fc2042c01f0611018e5ea8779105e3e74591881d010a33140318cc88117) (ReplayFast.packedGroup 6 0xdfa071c3bb059901be0d7806f0611032e3fe8124811302243d68152814714a430786651e3600740bd8ffe80df1eac41d82f71f861f9c0518d48803f1ff4158801f077a0ddc0ad806f159e0e6a037c01f02ba1ff40ad843f077a0f041bb82b1001201bc000880f17be06bc18487670c761fdc065406f8f86056c21f83bd07820ddc1df85a5059e1ccc78a935f1a7e203c03780d10e0e229443a831d064a0adc1838e568197038c042c7ab0579007e3fe83770012007c04284a508de01d40d783090846056c158839b0ed20f0406580f9018a203c40683ab0c6a029c6a686af1e36144458585e881f3056c158839b0ed218ec005406f9e2a4d7c69f806e810b1ff400f837f093a0f041bb815b0012021415882cf061201d40d786ef06fe0f040ad83bf0b4a03e43b987710e0e34fc068887506021fc4190859b26f251140904085824a06bc042818f81f20c22042c15b0ece0c2401187ab0c76166c042412580ea0dda07cc80d1a1618d4092401f8ffa007c3fb8422819708dc3db841505023d6200fc7fd00120ac406583c106120ddc0ad801f030e342c07c418786ee0616346815a80eb00040ad401f8e62056c00081af01f2056c1df80010ee21dcc3778d3f030a01d4180801f0fe106161df87c302b60afc810400b801612120c0c00b0b1d05fe005858c8187002c0614175801608820b6c00b0901059e005847482c7002c12e4161801610220afc00b23fd0576005839482b7002c1c44157801628d20a8c00b13a1051e00583f6827f002c3cf413d80162a3a097c00b13d903e6090801902f6148c07c41298ee60872092c0190242112405240ab907602aa090c10d00323f6a00fc3010dde02c405a8245114607e400f410f8e5e35d2086c5650ef6060a080c019074643e40bd85df01f3144425c40ab8bc614a42a58e6d1f26026a050c5f52062477c6fc4021907637e43ef87e10b020082018c5f50b120284055905d055a0a9c3f38e61038a00c2079c2eb147d038e06287ab0a1e0dac0718c9b0ac615bc7f383af0ad503b63b3831501d31eac073c75f1aba1f8416082f881cb1eac3af858904b21f8c0ad900480471d9c011831480b700241bd805a815f1d9c18a87ab205d02b60a8801c815720ec05085891d364172051c58100c3072c03040a18bea00dc8ef80491cc205cc672802185de0072004c00903c2108c007800903c20de41bb82b10736002c1c483bf0b9a3c547b7806d0fee0dfc2c983010fe20a8437f8b42802b165400a4009801e002c0f0800900420ef40618308804307840108383056202b400481e106f2008423587f700160e241e087c706fd01463a583de8043078400483790016014416784d507120ddc158873307be0bdc010831f008e14c41bd85791856097c119943703ea41d458d83a1035d008600583890b9a0ac41e083bf02520082028c05106ed01ae24e8c2106fd014615887f700160c041c483c10c9651c41bf404f801601aa011c7ab0289002601182b10012013c0568382809f003c027802300120ac4167873307be0de4028800b06f20ddc1c480a1087e203c383831c814320ec6b88767207620342a586352621014616786ef0895013e011830106ed008e00480231ed500660a78d490031008e0048023009e2a1c0289190811b152c2f5858926221b942b7883b2629013e0048f6b0046013c028c7fd095e0d8498d8ce30a6203e446a404f80460024397818e80470d14004c7f7001607841bc837f0b260ddc1588389009e0024007830100a20f7c04683bd11da37c47a18f130de207fc0228022811b002c1bb838905ee0dec46a81df0d1d01461c1874b0561002602881e106ee0ac4027808d00120f7a046c58901190026005837f06f20e241df80091eba0ef2004c00b06021eac41d8037263600f477786350d0a2b8c2c681611cb61bcc37880090342232c44385930002011428f8c16811b180c3d5804719c613e425e83f119c2128a027c7f7009d022e26285130c3d01f63a389bc80d71d1c524404f801e0784158837706f20c7c1bf8ff1077a0c243d5804f07be40c42358bee80c30f44080404f860207f4624403d90761eac2c48ce51dde357417780670c2e072c7d0860d036500a60aa860f1e3a185a005c00b009e00f2005c00b007a2e8c1848029193d01660bd801d038a116a01ec00b007a01645a2806100fa01ac18f407d83d6002a035c03d00b2002c03e8b4500c203a40d78b5b0052078c20583df09120d4c57782aa80b300f402c807d021a01ac1bc803d00b2002c03e859507c634ec31a877f15f5016603580290016016403ec30900d7002c01e8061052600a44f383550ff900f601e806b011a014201ec06b0df607841bc837706020f041df800b00a202ac079837f093a00f431b8c0880d70784014800b00a2016605584a480a30784184403d80c200a40508402805300a40288bd500790146014803d00160bdc41883e306de2cfc1278f670872066c5b88051028d00f60f0803c80a3002c17b883116ea0edc59982fc807b002c01480ab061100a6030830900c201641bc803d0df601441bf839b00162024773877f078212743878cbb11063084072831f00520e0c22c887d0145016601e8061011a0c2201ec1e300c20c24237806102420f04005805900d60dec023803d0bfa067c5698067274a05b439484f680d7)) (q (ReplayFast.packedGroup 6 0x12741808d3f1ce61afc2b88191060a03ac10481f10401008631a8ec680270784001839b059e007c37d83c106ee056c010837f093a1cdc1c18001035e004c1bc862b16ee1d9c79d8d0b07a2053c2b186330ade14443ac8f4d0d5d004e325801280430784010837900520c7c0f0800307360b3c39b815b06ee0f043258003017e0c0440883c70b9a0e6c167801f0df60efc7b780b1116e04d42db8597090d00a60f083c102b600841bc864b00060e6c76f81e102b60efc1bb800307360f04167802106f20c0408184210b9a192c7398d2700da1f1401483050d7a1a5406d822f08220ce2014c69703221af2010c1e1059e000c1cd801f21ba12ca008c60f0cca0072001c00f0022000c04780288023000c01a802900221ff40ad8377063e0de4554837e8023021c010801100de04440a28048810f000c0148087011f1ff40ad8377077a39bc1bc408780de004401080ad00931ff41844003806a01bc01080110092023c1c28087002e0134001408f809201bc4cf8035002222c43378121010f32e414540038006267c73085f91f9a07243cc8b0f00ce39dc151808f0c3a2cea024c06f002200a401080350092021c41d899f0bf2000c0eb8b211161000e2fc8017009a000c2328c751cee0922024c01100de008401a80290092021e3fe81b68093398441d84650006478a01ac7f7004300a4008806f0ffa0ddc1678021077a00d41df83bd02b60ddc1bf859b005900d616783bf02b600d404d8378806b056c2f189a702d201241ef4021861a00443fe82cf020a00a4037803507060c24010860501550186520875313c90126335866f116100d60a3883b010e054c0308049006a058484784451965018604385eb03ce162441d84f7044a12fc0bf801d05de01820b0c83b2636073496086a482a7021c2f581e71076096c17b903102fe072c9758060828f071441d85890d4e17ac375409b8b2a00b2043c5eb0b1220ec7c686e303961a943cc82ef1abd00a6008806f01361ff41bb81050fee00a4043837f058e0ef206ac2371ff9021e01480d5028e15440aa80870c1e12e42a4924c810f070c0aa8551010e16243018abb0b5e1b943cc852d0c2e05f413185170971051e06a8e6102a6063400e81470a92185c3cc82e90fc21b6c3f141479cc200740b080290fee05e40a3814f0c6632fc3958ca701fa0ea20a3c79904e60b1417482c1028e0e820c6c5810a9e05e4047861682fb0a9414d41798ade13140a7924c82c339843fb8161003a08dc2698d030f3232fc2a4863282c316042a781610be2185a0b0c3cf0ade053c3cc41539cc2035401485890c062aec0a98431011e051430b80670b5e18cc2a7851682a7180c2c48ce3008e130427c801d046e134c176870d08ed00a60a984170051054e41d8e6102a6072c0b04153907639840a981618f321f7c3f085871419054e41d854907a2183430341119076096c84781d681ab267c29485f90006170c3888b3b01aa1722056c42d0eee2cb47c8409b81361ff40ad83bf06ee0b3c1bc80ad077a04441bf8593005904463fe80ad020a00440378111061102b63fe8105002201bc05683088297162419f41118eee00642a5856f0c6a14b42a4861704f6127c1d5881111620582056c777026205ec0568df90c1e14b40888616820b1ff40c3409b8022026c03740f98e7a1cec4ec409b861a14a40f385e31e7a152c04d80f9020a39dc331409b8a52178c2a5809a8243000c20941058f3205f481e40f98a52178c2a58b3b013502ae39f83de813f02ac18640218eee0082008c7fd00220de404f83c106ee0efc0c6815a80231ff41e0809f02b618ec1bb806f0022052c0908104813f1ff41e0837702b603e41bc864b013e052e5ef83bc813f1ff407c806f0022027c082c1450611027e037809f061103e63fe837702b601bc08283bd00ea06bc1808f4303ea2e4c38980f9161d041603787fd0022054c0828145029606ba0a9c06f0243005c17b81210611052e00b87f708821e642b18178828b10b44a98b92813f1eac3bb8145013e2e4a090c7ab024100460378011029604143fe837703260de418483c102b6192c0d783bf0df61734693881107560f1c0a9414b80221ff40a58193877a0616061830882970de41bb806f030a0c2417b83c102b6192c1df86fb060206340a585f6831b1f0c6f4842482971ddc0a583ab211e0c740c181f50a7e1c5a0a5c019029615dc29185df033a05ec3d782d4830b056c1bb806f035e2c6c0fa8b930611054e3e184350a4e14ac35c85ad0d0a16540a540ad8032497c3af875d06d6068c140851107a202b20a5c0190972144431440118ffa01bc1bb801101430b3c18483df0eee2ddc39f83828023028403a81af061a057486e83090eee32c463a849b00210286186818521ba028418441258ac6019a008c777057a22c465d8df902963f9c00841218eee0aca07cc14f0ac60632065c5630aca019a050c2f70eee32c40508cbb18ea126c0ce908f1162052c19383a3009610f413340a18eee0ca2037c0a10ffa007c1bb800900de056c1de800101f206ba037c01f0ffa0ac40048121019601ba090c83b07be00c43a5838281431ff41bb82b102b60c0405083bd1e861c1c56640a18ffa0b3c00f800905621cc41c1873307be0c246b8876702b6400c05040f98612056c7a880b70f560eec3fb90b7058e) (ReplayFast.packedGroup 6 0x441d82f70076074c46a81772152161c6948cb31cc206a4219400f8056041c3fe8343013a051c00e804f027a04c41c080db001e192c0e8880d0ece03ba06dc001020e036c18a8d0b02ca15940f74165810600020b1c3ab0a3904f6015801d027a0594083804f062a058a0b2c00105ee03bc78b8d4921524ef209ec02b020e007402780db02c9013e027813c82cb0c540b0c0011ad244ca066c0010a7614e421d401d800200ac08381470ffa0d0c0198145026200b41ce80cd0f560072066c7fd02620514007864b03a1007600082f71e2e42a400e80cd097a1cac128832c819b0bdc78b809d020e000485480cd0659007600082f71e2e42a40838b3701aa3b240b9897b003a019c0de8b3f02c212f43af84a30ead058627b87d71589055e55b8000805b000404e8107010208f418a80830002161424a8d0b0aca00b20a9cd9700661c9a097c355025d05463d8857b0fc5051e3fb802a813b000411a8a1a805700043fe802b24e2051c04e414986a2055a0a3cb9509c5025e00087fd067649c404b819504e105161ab8150828737e46a487e481f700040e982ef05ea04fc30b80fb281210ca09fc54f036501ee00090a926c24d548ca82d31a31003e1ab89be8017000417b883b0bc63b54007800b04c2465403d81c50cae020a090c0010bde073446a8177024206a420f90a90b0e117c7044121800218040bb402b80021ff40908d97006600aa09ac35513c104b67888000824300043fe83b5024204b2098c357138904b61ab83671391048600083b500663daa018c83b006102460ae90d5012104669648000822f00041b885f90ac1045600092fd1e750446032811080e300046f98071024a171a088c0010e2231d47a384ef041e01fc2b187f725920b62083cad700010186000899f215202fc03380d900c2158c19785c306e21fdc1c04105817e1eac2168b93196225ec44d87f709961caa07dc00110760dc412a81cd05de0bd4306845b003a06942a8812d0866034c98540f9a2361d1c97140298c8e19140368029001103be3d58106803700043d580db01ba1dec6a4877d215203642b1906505b219942e3883b20be072c370801b050a0b2c93f40dd800201943af81a30aa645dc06c80dd00fd036e00087ab0102041a066c211043502ee000856f098a4d240a4850b023101960328565017502fe5798000817300042c486031b460dd40238ec909f2150409f40b1800216243018375008e338c8778173097a02c4064811681633984858801c815720ec0e2855108fd028e00090310c264d52018c001006202046b8409b80023ecc6858b2b0ece0eac63a8362811f41bc000408780660002037cb570001018601c805b800214a40e583e101b206242e38c97022900e63ee8000805b151414685c6805703e403040298622047a010c0010bea02f200fc6551db50056001805f02de00ba009c0010a9620ec0e683710bde03dc373400f80020844103905d01f5002e00082f706de178c9b0824f171a161c33582d703d207145d3914b181a0982003c565118d000e1898001801e000c37d81e1000e0ef41bb815b00021c64221826480070784001839b000e0ef41bb815b159e0ac2004c6450c8e01b415a80088003000c003800b03c2056c1df8377077a10fc1678423095e110c180802d1ea2403400088111e8616a41118309035e2c4431a81f506f20c7c9c18b3a8017000c00381e102b60efc1bb83bd087e0b3c21184af088600b47a88811016e16a4588863506f20c7c0dc800307360f040ad8007087e0ef41bb849d0e6e20441c18021063e00ac5664007801e001a004c8951b29001e00181e107360ddc1df815b002a002437d800b003e0e34014837f0d32001c1bc830906021734002400780160784014801f00120054009830903c2056c1bb837f1a7a000c1cd8e73002e0e0c34c859b071a1c6418082ff0fe20c7c003880d0c321d9c27d85a71f72417459d40078b361bec1df815b0c6a191459d806d03b2220437c8007095211c42ec862101de0502002c6410b2a1c6481d876d0ede02d406887f10bb6221c6e086191e3611c40c5800510c500d681d837880531fdc00a400b83c20c2400480150026007c03a908f001604c401c400b80ea423c3c18f3b0c2e01ba004c00903c20efc0ad80030736119c009801506ee11bc158805b063e0c043b483f90fee0dfc00580eb0b36191c32287f103e22f8405c8142801307840ad800307360024009801506ee0ac48f581af01460c2200ac00303c20e6c1bb83bf02b60b3c01a8379002a0dfc2c980290d321904184903b02ce1d9c3b6876f0792186403684fb1186495418085471c9613fa014c1e100060b3c014834a80eb14b43c0850b02620592014c1e1061207841bb8003073601d40d782cf0846004c01484d0809314b402440298052185c024908f00ce01be0a790f9002101263c080cc802b0784001839b059e134400f81e1006a000c1cd82cf0846004c1bb830906f200a4012824306020052012c54b0c2e1984334401582b619042ca85cd077e059c81d83c70eda1fc405880251686005201ac01303c2000c211839b059e43ac25940298f060a6200fc1e1030d004e0f083c102b600a41bc864b003e1bec1bb8013060217da009c7f7002500a60f083c100060e6c00f8013002e0e0c2ba8377077e056c21087f706fe))) (q (q (ReplayFast.packedGroup 6 0xee40364007801a0ac41678007007f1ccc1ef4033801a1ccc1584007801e00bc0068489035e0f0421082b1059e090c003837f1632120c2cf935f07723b7403680b5023e22bc1168369204603ac0014007801a0b3c15880c7000e0592017c00d077d003e0ad800d801e00340ba400f801e0034078400f801a003c017811b197100be017800d19a100be007802f0236038a017c0e3005e1ff41ab807c805f003c020803304a60354051810d0c821654006800f071a1ff4098868b0d7600fc017805f02562032086c00f01aa0104051803300462034006800f04a6192c09887fc80fb003403e89c6806700cc07140fda1f20e8c5b1856e806700cc02040e3801a32e2012c173004a0c32020c00d1972010407187fc8073036401c40c9834a055a020c00d008101c606485bd00e1038e007800d0236365a06fc0b900de1e0479d8135029e052487c80a4819f06643bb804302ba03a204cc107085a1ddc3d580fd196200043ae872b1ab22afc04c40cd826a0e8c1d0814f2639021e3bb8f55033200640218087019e177c25c8535026902ce2f1816904f9010e02180df0165020e09380010022216430b808302f5016641d812701aa02bc02c40b38032081402140578776015c0c480d91a91029e0588322811f0354057806902ca023c2b28195016616ec283854508f2070426282c30199029605380a516c6142c0b14033801e0354006816505ee02040a8818702f620ec01983a280af0eec02b8c9b02f6062406c80e2820302340e740bd821a006409a90f9074e033c13d81248113065405e806704f608aa02cc10105ee01640e58d490111049e20a828102fd023e0b38188806733b4081400d801a487c00680330136023c09340c98aca158c0a280d300cd01de0ac80cb00ed014e7dc80c88003014c00040f781ee000202bc057000102ce0598000833b438c000419b857600020cccb95000106560f7800083270664000419183f600020c6c23d000102f605e800083130a5c0004187847600020c1c1d3000101a6034800082ff14bc0004113822600020bec195000105e61da800082ef0954000417389de00020b7cb3d000101fe03f80008193032400041699daa0002040c0810001059e3ba8000807700ec0004163a5b200020afd2fd000103d607a800082b30d6400041539d9200020a6d3910001052e99a8000829346b40004147a4ba00020a2d193000104f62028000827742a40004137a1c2000209acfb5000104be79a8000823733cc000410f95660002081cb890001040659f800081f30f8400040d981b2000206bc0d7000103be56880008007000c1b640e7865e000206fc3d5000103561e6800081a7085c00040c1841e000205cc215000102c61038000815f0dbc000409b86ea000204bc3710001021e0ae80191eaa039c24f85df0eb612e2021c617008500ce000800d0066368c90f4073800214a491a4063a46a0002021c0010032010a019c00d0066487a027c00101ae17f49ba85c50ac6159424580672326082c07083588067013c0398063006600042c48603008e13e423d8097081e48843208e2480c701cc019800d0f86040c031813b021e026c63b87ab010d026e4898424810f1a2c2ed40338066013e00681490ff900ce019804f001e337400093350032185c021c0a50022142c021404f800200cc2078375008e025c301858927223b2427c80670c2e0fc4027814b0136440c09980b70002011c301858909f211ec04b840f24422d4c563404f8a961312019c00d0066013a039c00d009f09c43fe403380020dd40238ec9001a065400780630066013c06a90ef050e058c462404f809e0742019c001001e0064039800f003200cc1d390f907462d8c20e84b9034a1d6c289875902ae0daa031c001001a06540314073850615dc7da877b00e5013e88d872f02bd00ce000800f07563ed4007877b0b3a060a006c00d0002003c1e6804f24ea00ca006c001009e0dc40078427079a0cbc00680c909221e2c387404f81be021c000803b009e000400783cd06e205dc92e803b04a603e47b580af03a2458c07740af8002003c1e6803b24ba0dc40bb8f6b01f2008c4064087810e1c9a03dc001079a0402007c7fd00f649c400087fd068641bc3fe807b001e13f43a09256806700cc0ac409b8a5a153c28184c281071ed4288895680f701ec3fe8d97001e01ec043815880f7003c3fe807b270a041c3a0918e80f70004007803b020e11ba032c40f000100ae000808100ca020a007c0010ffa0d0c007927120de1ff4007802b00f649c419d8271012f00049c880b11a9202e203dc0010ffa003c0a49271005601ec04b827116ae1d9c0a6407b80021ff4938814906760d0c0cc804701aa43bc7648285029a33043b38ac4801f000401587fd0686051c0078d97006601ec0e981cd013602fc7d980af0f62398406985870f16030438784330922069c064828e81a700040e68a0f00ce35bc069828e815f20ec05785870f161f7a057c7030001026e00087fd001e054a03dc001001e1ff46cb8033009a04bc0158343028e04d403d83ef02361c9c05f8fb30f32019c3878bd7092203241b181370c9e3fd203dc7fd06861c9c04d8060801f00040a3802b0ffa0d0c17b800f107600740a280af009607ec3f387e91cc201ec0408543038a0df470440af820e02bc6b480a2803b) (ReplayFast.packedGroup 6 0x20ec0038003015e0bdc0c881530fce185c0558e60803b00340048003007a0c2200ac00d0026002441d80070006025c00e801f009a03ec0bb80f90276161c29684330aa2005200fc0970b124c6c01b845f027d0026006800706f20ac4004831f002601aa004c00d001e000c00383790782192c04b87f706fe305c05b800901aa039a004c00d001e164c32584890e01001e0068007017e0024059837f003e166c01c869905fe42dc18f4009801a003c00483c1000e000c05f8017003e342c3b3806f0121007e00683090012000c00380170033033c0824009801a000c0038017133e02fc030811900320c7a003c00d000e0c7c0048019802606d2004c00d003201f4004401b8036038407e401b9ad2003a00cc00d000e0c7c00183c100320ef48b782aa803300341e08007063e004c1bf8c83001a003c1e080090006008c0c7400b8102023a004c00d000e0c7c0d7800b001a0024003831f000600c4009837f1912006c184400b877a004c5ee837e8013003400483df035e001c18f835300263dcc1bf4009801e00341e081af000e0c7c0048ddf07790026006800f00060f04057809d005a1fdc1c080da800f003418480070016000c3d58032800f0034007802f001601cc00383bd0562000c0d783b109121fdc1bf8e1116a23fac37886f30ee60022005c00f001a002c00380030782057400c863b101a1d9c07483088033003400c800f001a002c00383bd035e0ec40ae800301da203a005c065001e003404d8007000605f40ae812f0756203c3b380850611001e006800f03060f040018007001618ec685881103a21d9c1d587ab0126044a005c00f000e051c005816080271fdc001400b801a000c3b383090f560372003c00d000606341844003801a0c2400180070016003400783790c822dfc658400b801a000c16783090eee06645bb8122800f0c340068003000e002c043830880170034184800d000e0ef40d78003033211441ef4007801a001c03d8308800f0034184800d001e00bc0d7800706f2000c0bc83df0df60b3c3e184890452102c19c8353063e007c76880130782349c21a851b012e04b2003c00d000605e40504003801a0b3c158803f001e00bc0068003077a0084158800b06fe009c34c83790c82017406182cf187a0e0c2c48007071a1bbc02f903b07560f0c1e287670ee2034422590b3110e370409c80a9074605040c5841c804300340058027000e000c1678309001a0ac401080288067018c1dd905c805300340194021801a0dfc1de87c3029600a4032905d063e1cc41c1802101624e0c19d844304460472014c00d001e00bc1bf86990b360f041af863b08fa06ec408904b07860afc6204027801a001c00183bd004e0c2400680430185009e006800700fa0034001800700160dfc013831f077a45bc1e04027801a006606b804f00ee0064184400b801a0b3c158803f001a00a4005800700060b3c01383090296014a013c00d077a0ac43778379001e19042ca880d0ee61fc42a6830b2002009c71240538bc641740b485bf1a92019c2998fb9011100a6029800b801a003c005831f00060ef41e080290c7643ca005c00d059e0ac4005803e80a70154003400b801a002c00382cf06560c2404d80650bde16246718047029a13e407a84bb1a920fc4029813280ab003403e400b801a001c00183bd0052017406180d7033a04dc005853f026a06042678144805300340038003077a061400680bd0611002e0cd819c800f003416782b1007e00340d782cf05621bbc0058379000e4a3c1bf4007801a000c01482cf0562002c02a8007018e0034046863502d90156007800d06f20ef404a81ae80530034005837900520dfc2c9848280530034007800b06f2001c00183bd035e0ec416782b10bde017c2a580c70b12338c02384f908e60fc45e384c4801700340058057001a002c001800700ca0b3c15885e302d20cec063800d005e003c24483bd035e0ffc1d88171051205b419c822d1c9600a2005c00700ca0c3429485e30201001e0068003077a017416782b1018600fc00683c1000e0034007831f077a377c0d74007801a0ac40c980c68007000c0038373001a01641844007801a001c0058379059e00342ca805480170034003800b00af0dfc2cd848280ab0ac43778334802b050c184400b801a000c16782b1007e02bc0054003801e00bc006800708420ac416783c100ba000c1c6805506f2349c9af87730029015600682b1007e035403480571bf2105c07781970205000e00682cf000600ce01983de8007003c017800d035e0ac400383c10c76108416782430912120c20585a30b42342c9af8edd077204a403688ad023e08b46d483410006042486c4007801a001c03e800d059e0ac401f800d06120034057805506f2001c41d82cf056203dc04f837f0b26028c18f80ab01d637e42ea9031095a0e0a051c00d0076031a04fc83b015e03dc090854b0ade198405d91430276039a03ec0430611015604f8007805e003400782b1059e0f04003805506f2192c13b837f00f6074202ec00d061101560068007061202f41864007801a0b3c15887c3035e1224003832b007e0034007802f07820de432582b10dde135401d831f0fe2007c693935f077201f402a870503ee233c2db822d0216017203ec00d001e0ac49af8041801a003c01782b1003e)) (q (ReplayFast.packedGroup 5 0x32406640138022000c00987811e7604d42b1815e802700240088003000203cc4848155014a15940384001801e003400880d5003e0dfc000869900260de43208c21063e025c61d80e680270034000801f06fe00440a3801280030024006800f003e004406a80030002020c3b387811e761e0c1e080cd029e046420b817b0aee03fc2888157098e37ac0104011800e003c00681af00160f7c0088bf30779004600d801d0022003400783790c8216547ea8002802300340048003022e004200ec009001a006c0d7800300160f7c3fb837f003a008c767831f004a1e043c18118804b2eac00140238006016c0b7401d801a000c00583df009205cc08c8ecf063d006e0078007001a0f0400d863b0d1600746238382803b0034004800f0006005c7f783788037003c00680070782006c1c1801d06f2192c00f849d188d007e3fb8008803b002400181110f023cec09d85630229006e004800d001e000c00b87f7003a0de200cc6170115000e00184a500170034007801f001601bc05c8b61020e3cec00c80df028a036401a4019801a003c0058107077a06bc1d8801f101d004e644831e80170034007800b003e00d4004800d00160ac400983c100ca00463fb81b68017000c237800f0012003400f87f706fe002c00c80a700360de440686350c96022c1e086850aa2308478d831f0012003400f80a700360de4007800d0012026c023801f1a4e20341e0863500223ffc11b8c5880370024062807f01c2006c0ac80ca8033001c007800d00160ef41589423035d002e004800d001e1fdc00f80190106002c1e080219a4e0de200cc00d0012006400787f706fe00ec18f80eb09aa0ac40d7802b09120de42c987f1174a175442988bb008a010200fc007001e00343b3876900de0ac200cc71900130034184800d000e0b3c268801900de1d9c007800d0032007c1bc8009077a20347f5864b0c8206bc01283c0803f003400382cf09a2006400f800d0706003433f8006803f126408740198006078a009c00700f2003a004c003001a001c1678423020e1342003c003001a0e6a001c00d001e0024003837900260dfc2c98fed001a0c2400f802100060064004401f801a0c2400f80210012000c3bb819901c900860068309003e002400180990159007e006800f000e0de41e08009002600764a3837e80130034007802f0012001c1bc87c300260dfc47a80eb08490056006800f0bb60de2004c00d001e005400483bd0006110c02e87ab008606bc00f826b003a1d7a00fc00f001a0ef40d783b109120e4200ec7671fd500560068009077a001c0c24009801a0ac40048013002a00741c1804b00a2) (ReplayFast.packedGroup 3 0x2e800d001e0024017800700220e3400186fb00160f7c00083bd05c2007c1bf80130d32110c113816b05ba005c1bc80150c823dbc78d8dc101a200140c588871ff5005e004800d001e001c00083bd0886002c11383df05c2007c1bf801308520eac2cd86990006005c09e838301a60bfc18f8465078218ec7ab40138002004400180130f023cec09a80cd029e43e41d38b630eb212e2009c009001a004c1bc80030022007c00080f31212055400d8383003a01d409f8135118a15dc13d8018803b00340078007078212743258c468037002400880f302aa000c38781730e22125c24680670182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h122 h123 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u123 Z3085 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,(R Z4058 u53 53),Z866,Z866⟩,(R u27 Z1539 27),Z2266⟩,⟨⟨(R u71 Z309 71),Z3441,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4143,Z1045,Z1045⟩,Z1707,Z2380⟩,⟨⟨(R Z526 u91 91),Z3914,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),Z1879,Z2547⟩,⟨⟨(R u70 Z674 70),Z3987,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,Z2045,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z4090,Z897,Z897⟩,Z1587,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3522,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4163,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,Z2410⟩,⟨⟨Z566,(R Z3930 u53 53),Z566,Z566⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1914 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z4003,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57),Z2805⟩⟩,⟨⟨⟨Z161,(R Z3313 u127 127),Z161,Z161⟩,⟨(R Z950 u91 91),Z4107,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1622,Z2335⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,(R u71 Z1139 71),Z1778,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3951,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u70 Z1950 70),(R u52 Z2658 52)⟩,⟨⟨Z771,Z4022,Z771,Z771⟩,Z1494,(R Z2165 u105 105),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z999 u116 116),Z4125,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1639,Z2360⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,Z1181,Z1829,Z2481⟩,⟨⟨Z633,Z3967,Z633,Z633⟩,Z1390,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z804 1),Z4040,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,(R Z2218 u105 105),(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4077,Z875,Z875⟩,(R u63 Z1544 63),Z2270⟩,⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,(R Z4148 u53 53),Z1057,Z1057⟩,Z1720,Z2384⟩,⟨⟨Z533,Z3918,Z533,Z533⟩,(R u57 (R u27 Z1229 27) 57),Z1884,(R u52 Z2557 52)⟩,⟨⟨Z682,Z3991,Z682,Z682⟩,(R Z1425 u91 91),Z2054,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3301,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z4094,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1609 u64 64) u160 160),Z2317⟩,⟨⟨(R u1 Z385 1),Z3548,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1100 70),Z1748,Z2419⟩,⟨⟨Z570,Z3934,Z570,Z570⟩,Z1309,(R u6 Z1923 6),(R u123 Z2640 123)⟩,⟨⟨(R u71 Z732 71),Z4007,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1480 u89 89) u125 125),Z2124,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z188,Z3318,Z188,Z188⟩,⟨(R u52 Z958 52),Z4111,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1626,Z2340⟩,⟨⟨Z450,Z3666,Z450,Z450⟩,(R u71 Z1148 71),Z1786,Z2465⟩,⟨⟨Z610,Z3955,Z610,Z610⟩,(R u27 Z1378 27),(R u7 Z1962 7),(R u52 Z2662 52)⟩,⟨⟨Z778,Z4026,Z778,Z778⟩,Z1500,(R Z2169 u122 122),(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1003 u116 116),Z4129,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z478,Z3900,Z478,Z478⟩,Z1193,Z1836,Z2485⟩,⟨⟨(R u6 Z642 6),Z3971,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1394,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u1 Z811 1),Z4044,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2253,(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4081,Z882,Z882⟩,(R u63 (R u27 Z1552 27) 63),Z2274⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),(R Z4153 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,(R u63 Z2388 63)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3922,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1235 57),Z1892,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3995,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1450 u61 61) u157 157),Z2062,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3305,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4098,Z921,Z921⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1760,(R Z2434 u127 127)⟩,⟨⟨Z576,Z3941,Z576,Z576⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),(R u52 Z2650 52)⟩,⟨⟨Z749,Z4011,Z749,Z749⟩,Z1485,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2838⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3323,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4116,Z980,Z980⟩,Z1630,Z2345⟩,⟨⟨Z457,Z3746,Z457,Z457⟩,(R u71 Z1155 71),Z1797,Z2469⟩,⟨⟨Z618,Z3959,Z618,Z618⟩,(R u27 Z1382 27),(R u7 Z1973 7),(R u52 Z2666 52)⟩,⟨⟨Z787,Z4030,Z787,Z787⟩,Z1510,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2889⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4134,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1659 1),Z2369⟩,⟨⟨Z496,Z3904,Z496,Z496⟩,Z1200,Z1847,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z651 6),Z3975,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1413,Z2022,Z2770⟩,⟨⟨(R u65 Z830 65),Z4050,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,Z2257,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,(R Z4085 u53 53),Z892,Z892⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4158 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1733,(R u63 Z2394 63)⟩,⟨⟨Z560,Z3926,Z560,Z560⟩,Z1281,(R Z1902 u69 69),Z2594⟩,⟨⟨(R u71 Z717 71),Z3999,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R u57 Z2074 57),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3309,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4103,Z937,Z937⟩,Z1617,Z2331⟩,⟨⟨Z424,Z3641,Z424,Z424⟩,(R u7 Z1122 7),Z1773,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z580,Z3945,Z580,Z580⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u70 Z1944 70),(R u52 Z2654 52)⟩,⟨⟨Z760,Z4018,Z760,Z760⟩,Z1490,Z2154,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z4120,Z989,Z989⟩,Z1635,Z2356⟩,⟨⟨Z466,Z3774,Z466,Z466⟩,Z1168,(R u52 Z1802 52),Z2473⟩,⟨⟨(R Z627 u69 69),Z3963,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R u71 Z1991 71),Z2736⟩,⟨⟨Z792,Z4036,Z792,Z792⟩,Z1514,(R (R Z2196 u59 59) u171 171),Z2900⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3422,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4138,Z1037,Z1037⟩,(R (R Z1687 u105 105) u113 113),Z2376⟩,⟨⟨Z513,Z3908,Z513,Z513⟩,Z1210,(R Z1851 u116 116),(R Z2511 u53 53)⟩,⟨⟨(R u70 Z667 70),Z3981,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2038,Z2781⟩,⟨⟨Z854,Z4054,Z854,Z854⟩,Z1534,Z2262,(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u123 Z3088 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z4059,Z868,Z868⟩,(R u27 Z1540 27),Z2267⟩,⟨⟨(R u71 Z310 71),Z3443,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4144,Z1048,Z1048⟩,Z1710,Z2381⟩,⟨⟨Z527,Z3915,Z527,Z527⟩,(R u57 Z1223 57),Z1880,Z2548⟩,⟨⟨(R u70 Z676 70),Z3988,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1422 u91 91),Z2048,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z4091,Z898,Z898⟩,Z1598,Z2304⟩,⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4165,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,Z2412⟩,⟨⟨Z567,Z3931,Z567,Z567⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1915 6),(R u123 Z2637 123)⟩,⟨⟨(R u71 Z727 71),Z4004,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57),Z2806⟩⟩,⟨⟨⟨Z163,(R Z3314 u127 127),Z163,Z163⟩,⟨Z951,(R Z4108 u53 53),Z951,Z951⟩,Z1623,Z2336⟩,⟨⟨Z442,Z3661,Z442,Z442⟩,(R u71 Z1142 71),Z1780,Z2462⟩,⟨⟨(R Z602 u5 5),Z3952,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u70 Z1951 70),(R u52 Z2659 52)⟩,⟨⟨Z772,Z4023,Z772,Z772⟩,Z1496,(R (R Z2166 u105 105) u122 122),Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1000 u116 116),Z4126,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1640,Z2361⟩,⟨⟨Z473,Z3866,Z473,Z473⟩,Z1186,Z1830,Z2482⟩,⟨⟨(R u6 Z635 6),Z3968,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,(R u71 Z2000 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4041,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,Z2250,(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3178,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4078,Z876,Z876⟩,(R u63 (R u27 Z1547 27) 63),Z2271⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3470,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4149,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,(R u63 Z2385 63)⟩,⟨⟨Z539,Z3919,Z539,Z539⟩,(R u57 (R u27 Z1231 27) 57),Z1886,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z686,Z3992,Z686,Z686⟩,(R Z1426 u91 91),Z2059,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3302,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z909 27),Z4095,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3550,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),Z1751,Z2421⟩,⟨⟨Z572,Z3935,Z572,Z572⟩,Z1312,(R u6 Z1924 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z735,Z4008,Z735,Z735⟩,Z1481,Z2126,Z2833⟩⟩,⟨⟨⟨Z189,Z3319,Z189,Z189⟩,⟨(R Z972 u148 148),Z4113,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1627,Z2341⟩,⟨⟨Z451,Z3670,Z451,Z451⟩,(R u71 Z1150 71),Z1794,Z2466⟩,⟨⟨Z612,Z3956,Z612,Z612⟩,(R u27 Z1379 27),(R u7 Z1965 7),(R u52 Z2663 52)⟩,⟨⟨Z781,(R Z4027 u53 53),Z781,Z781⟩,Z1502,Z2170,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4130,Z1004,Z1004⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨(R u27 Z484 27),Z3901,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1194,Z1838,Z2486⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,Z2005,Z2765⟩,⟨⟨(R Z814 u145 145),Z4045,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1526,Z2254,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4082,Z884,Z884⟩,(R u63 (R u27 Z1553 27) 63),Z2276⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3495,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4154,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1727,Z2389⟩,⟨⟨Z554,Z3923,Z554,Z554⟩,Z1269,Z1895,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3996,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2067 57),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3306,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4099,Z925,Z925⟩,Z1614,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),Z1763,Z2435⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),(R u52 Z2651 52)⟩,⟨⟨Z752,Z4012,Z752,Z752⟩,Z1486,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2839⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3324,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,Z4117,Z982,Z982⟩,Z1631,Z2346⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,(R u71 Z1156 71),Z1798,Z2470⟩,⟨⟨Z619,Z3960,Z619,Z619⟩,(R u27 Z1383 27),(R u7 Z1976 7),(R u52 Z2667 52)⟩,⟨⟨Z789,Z4032,Z789,Z789⟩,Z1511,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2893⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,(R Z4135 u53 53),Z1032,Z1032⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨Z501,Z3905,Z501,Z501⟩,Z1202,(R Z1848 u116 116),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3976,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1414,Z2025,Z2771⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4051,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,Z2258,(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3204,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z4086,Z894,Z894⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4159 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,(R u63 Z2399 63)⟩,⟨⟨Z561,Z3927,Z561,Z561⟩,Z1283,Z1905,(R u52 Z2598 52)⟩,⟨⟨(R u71 Z720 71),Z4000,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R u57 Z2076 57),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3310,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z4104,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1619,Z2332⟩,⟨⟨Z431,Z3642,Z431,Z431⟩,(R u7 Z1124 7),Z1774,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z590,Z3946,Z590,Z590⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u70 Z1946 70),(R u52 Z2655 52)⟩,⟨⟨Z761,Z4019,Z761,Z761⟩,Z1491,Z2158,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z4121,Z991,Z991⟩,Z1636,Z2357⟩,⟨⟨Z468,Z3816,Z468,Z468⟩,Z1172,(R u52 Z1805 52),Z2475⟩,⟨⟨(R Z628 u69 69),Z3964,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R u71 Z1993 71),Z2742⟩,⟨⟨(R u1 Z795 1),Z4037,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R u123 Z2202 123),Z2901⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3424,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4140,Z1039,Z1039⟩,Z1693,Z2377⟩,⟨⟨(R Z521 u91 91),Z3911,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1212,Z1852,Z2541⟩,⟨⟨(R u70 Z668 70),Z3982,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,Z2040,Z2782⟩,⟨⟨Z856,Z4055,Z856,Z856⟩,(R u27 Z1535 27),Z2263,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3097,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z4060,Z872,Z872⟩,(R u63 (R u27 Z1541 27) 63),Z2268⟩,⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4145,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1715,Z2382⟩,⟨⟨Z528,Z3916,Z528,Z528⟩,(R u57 Z1225 57),Z1881,(R u52 Z2553 52)⟩,⟨⟨(R u70 Z677 70),Z3989,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1423 u91 91),Z2049,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z4092,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1599,Z2306⟩,⟨⟨(R u1 Z377 1),Z3546,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),Z1745,Z2413⟩,⟨⟨Z568,Z3932,Z568,Z568⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1918 6),(R u123 Z2638 123)⟩,⟨⟨(R u71 Z729 71),(R Z4005 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2117,(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z164,(R Z3315 u127 127),Z164,Z164⟩,⟨Z952,Z4109,Z952,Z952⟩,Z1624,Z2337⟩,⟨⟨Z443,Z3663,Z443,Z443⟩,(R u71 Z1144 71),Z1783,Z2463⟩,⟨⟨Z607,Z3953,Z607,Z607⟩,(R u27 Z1376 27),Z1952,(R u52 Z2660 52)⟩,⟨⟨Z775,Z4024,Z775,Z775⟩,Z1497,(R (R Z2167 u105 105) u122 122),(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1001 u116 116),(R Z4127 u53 53),(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,Z1190,Z1832,Z2483⟩,⟨⟨(R u6 Z638 6),(R Z3969 u53 53),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,(R u71 Z2002 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4042,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1522,Z2251,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4079,Z878,Z878⟩,(R u63 Z1549 63),Z2272⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3472,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4150,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2386⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3920,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z1889,Z2586⟩,⟨⟨(R u7 Z688 7),Z3993,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2060,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3303,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z4096,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z391 u137 137),Z3582,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1103 70),Z1754,(R Z2432 u127 127)⟩,⟨⟨Z574,Z3936,Z574,Z574⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1925 6),(R u52 Z2648 52)⟩,⟨⟨Z739,Z4009,Z739,Z739⟩,Z1482,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2835⟩⟩,⟨⟨⟨Z190,Z3320,Z190,Z190⟩,⟨Z978,Z4114,Z978,Z978⟩,Z1628,Z2342⟩,⟨⟨Z453,Z3690,Z453,Z453⟩,(R u71 Z1152 71),Z1795,Z2467⟩,⟨⟨Z613,Z3957,Z613,Z613⟩,(R u27 Z1380 27),(R u7 Z1967 7),(R u52 Z2664 52)⟩,⟨⟨Z784,Z4028,Z784,Z784⟩,Z1508,Z2181,Z2887⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1006,Z4132,Z1006,Z1006⟩,(R u1 Z1655 1),Z2367⟩,⟨⟨(R u27 Z490 27),Z3902,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1196,Z1843,Z2487⟩,⟨⟨(R u6 Z648 6),Z3973,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1401,Z2011,Z2767⟩,⟨⟨(R u65 Z821 65),Z4046,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2255,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z4083,Z886,Z886⟩,Z1562,Z2280⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3498,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1730,(R u63 Z2390 63)⟩,⟨⟨Z555,Z3924,Z555,Z555⟩,Z1275,(R Z1900 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3997,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2070 57),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3307,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4100,Z928,Z928⟩,Z1615,Z2329⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3632,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1116 7),Z1768,Z2444⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,(R Z1321 u122 122),(R u70 Z1940 70),(R u52 Z2652 52)⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1487,(R (R Z2142 u58 58) u170 170),Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3325,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,(R Z4118 u53 53),Z985,Z985⟩,Z1633,Z2348⟩,⟨⟨Z460,Z3765,Z460,Z460⟩,Z1158,Z1799,Z2471⟩,⟨⟨Z622,Z3961,Z622,Z622⟩,(R u27 Z1384 27),(R Z1979 u167 167),Z2729⟩,⟨⟨Z790,Z4034,Z790,Z790⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2894⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4136,Z1034,Z1034⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z504,Z3906,Z504,Z504⟩,Z1204,(R Z1849 u116 116),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z661 70),Z3979,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,Z2028,(R Z2776 u53 53)⟩,⟨⟨Z845,Z4052,Z845,Z845⟩,Z1532,Z2260,(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3205 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z4087,Z895,Z895⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z368,Z3519,Z368,Z368⟩,⟨(R u70 Z1089 70),(R Z4160 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,(R u63 Z2401 63)⟩,⟨⟨Z563,Z3928,Z563,Z563⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1909 6),(R u52 Z2604 52)⟩,⟨⟨(R u71 Z721 71),Z4001,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R u57 Z2078 57),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3311 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z4105,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1620,Z2333⟩,⟨⟨Z433,Z3644,Z433,Z433⟩,(R u7 Z1127 7),Z1775,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z596,Z3947,Z596,Z596⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u70 Z1947 70),(R u52 Z2656 52)⟩,⟨⟨Z768,Z4020,Z768,Z768⟩,Z1492,Z2161,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,Z4123,Z994,Z994⟩,Z1637,Z2358⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,Z1174,(R (R Z1821 u44 44) u164 164),Z2476⟩,⟨⟨(R Z630 u69 69),Z3965,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1388,(R u71 Z1994 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4038,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u123 Z2206 123),Z2905⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3425,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4141,Z1041,Z1041⟩,Z1698,Z2378⟩,⟨⟨(R Z524 u91 91),Z3912,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1213,Z1853,(R u52 Z2544 52)⟩,⟨⟨(R u70 Z670 70),Z3983,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,Z2042,Z2783⟩,⟨⟨Z860,Z4056,Z860,Z860⟩,Z1537,Z2264,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3104 u116 116) u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4061,Z873,Z873⟩,(R u63 Z1543 63),Z2269⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4147,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1716,Z2383⟩,⟨⟨Z530,Z3917,Z530,Z530⟩,(R u57 Z1226 57),Z1883,(R u52 Z2554 52)⟩,⟨⟨(R u70 Z679 70),Z3990,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1424 u91 91),Z2051,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z3231 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z4093,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1601,Z2311⟩,⟨⟨(R u1 Z379 1),Z3547,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1746,Z2415⟩,⟨⟨Z569,Z3933,Z569,Z569⟩,Z1307,(R u6 Z1921 6),Z2639⟩,⟨⟨(R u71 Z730 71),(R Z4006 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1479 u89 89) u125 125),Z2122,(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z187,Z3317,Z187,Z187⟩,⟨(R u52 Z955 52),Z4110,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1625,Z2339⟩,⟨⟨Z448,Z3665,Z448,Z448⟩,(R u71 Z1146 71),Z1784,Z2464⟩,⟨⟨Z609,Z3954,Z609,Z609⟩,(R u27 Z1377 27),Z1958,(R u52 Z2661 52)⟩,⟨⟨Z777,Z4025,Z777,Z777⟩,Z1499,(R (R Z2168 u105 105) u122 122),Z2875⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1002 u116 116),Z4128,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨(R u27 Z477 27),Z3896,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1191,Z1834,Z2484⟩,⟨⟨(R u6 Z641 6),(R Z3970 u53 53),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1393,(R u71 Z2003 71),Z2753⟩,⟨⟨(R u1 Z809 1),(R Z4043 u53 53),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1523,Z2252,(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z4080,Z880,Z880⟩,(R u63 Z1550 63),Z2273⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3488,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4151,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2387⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3921,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1234 57),Z1890,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3994,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1449 u157 157),Z2061,Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3304,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),(R Z4097 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1612 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3586,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1757,(R Z2433 u127 127)⟩,⟨⟨Z575,Z3939,Z575,Z575⟩,(R (R Z1318 u89 89) u122 122),(R Z1926 u166 166),(R u52 Z2649 52)⟩,⟨⟨Z746,Z4010,Z746,Z746⟩,Z1483,(R (R Z2139 u44 44) u170 170),Z2836⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3321,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4115,Z979,Z979⟩,Z1629,Z2343⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,(R u71 Z1153 71),Z1796,Z2468⟩,⟨⟨Z616,Z3958,Z616,Z616⟩,(R u27 Z1381 27),(R u7 Z1971 7),(R u52 Z2665 52)⟩,⟨⟨Z786,Z4029,Z786,Z786⟩,Z1509,Z2185,Z2888⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3412,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4133,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1656 1),Z2368⟩,⟨⟨(R u27 Z493 27),Z3903,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1198,(R Z1846 u116 116),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z650 6),Z3974,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1412,Z2019,Z2768⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,Z2256,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z4084,Z889,Z889⟩,Z1563,Z2283⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4156,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,(R u63 Z2392 63)⟩,⟨⟨Z557,Z3925,Z557,Z557⟩,Z1280,(R Z1901 u69 69),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3998,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2072 57),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3308,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4102,Z931,Z931⟩,Z1616,Z2330⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,(R u7 Z1118 7),Z1769,Z2450⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,(R u27 Z1330 27),(R u70 Z1941 70),(R u52 Z2653 52)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1488,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z4119,Z988,Z988⟩,Z1634,Z2351⟩,⟨⟨Z463,Z3773,Z463,Z463⟩,Z1163,Z1800,Z2472⟩,⟨⟨Z625,Z3962,Z625,Z625⟩,(R u27 Z1385 27),(R u71 Z1988 71),Z2730⟩,⟨⟨Z791,Z4035,Z791,Z791⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2899⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3418,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4137,Z1035,Z1035⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z507,Z3907,Z507,Z507⟩,Z1207,(R Z1850 u116 116),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z664 70),Z3980,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,Z2034,Z2780⟩,⟨⟨Z847,Z4053,Z847,Z847⟩,Z1533,Z2261,(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3206 u122 122) u125 125),Z35,Z35⟩,⟨Z896,Z4088,Z896,Z896⟩,(R (R Z1586 u91 91) u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4162,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,Z2409⟩,⟨⟨Z565,(R Z3929 u53 53),Z565,Z565⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1912 6),Z2610⟩,⟨⟨(R u71 Z723 71),Z4002,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,(R u57 Z2080 57),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3312 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z4106,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1621,Z2334⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,(R Z1132 u151 151),Z1777,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z599,Z3948,Z599,Z599⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u70 Z1949 70),(R u52 Z2657 52)⟩,⟨⟨Z769,Z4021,Z769,Z769⟩,Z1493,(R (R Z2164 u105 105) u122 122),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4124,Z998,Z998⟩,Z1638,Z2359⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,Z1178,Z1826,Z2479⟩,⟨⟨(R Z631 u69 69),Z3966,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1389,(R u71 Z1997 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4039,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,(R u123 Z2216 123),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3427,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,(R Z4142 u53 53),Z1043,Z1043⟩,Z1701,Z2379⟩,⟨⟨(R Z525 u91 91),Z3913,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1214,(R (R Z1875 u5 5) u53 53),(R u52 Z2545 52)⟩,⟨⟨(R u70 Z673 70),Z3984,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,Z2043,Z2784⟩,⟨⟨Z863,Z4057,Z863,Z863⟩,(R u63 Z1538 63),Z2265,(R u123 Z3084 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
