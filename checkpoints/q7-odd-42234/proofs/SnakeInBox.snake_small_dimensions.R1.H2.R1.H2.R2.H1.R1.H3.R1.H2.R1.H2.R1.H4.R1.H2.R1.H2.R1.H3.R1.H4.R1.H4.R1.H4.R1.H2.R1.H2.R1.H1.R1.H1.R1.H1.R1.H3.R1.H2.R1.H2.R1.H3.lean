import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2434507 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277139) (lf 548869) (lf 548869)) (lf 56627600613411) (lf 13356277955) (lf 59930162274341)) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (lf 12684992683) (lf 58829979639883) (lf 130857723322570)) (node (node (lf 10671546515) (lf 125355600674856) (lf 10671546515) (lf 10671546515)) (lf 103916265447573) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 6375612447) (lf 16912449638) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 120960977551514) (lf 3326217))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (lf 26940786647049) (lf 97926681115943859833552900) (lf 495453140528414790)) (node (node (lf 1319057) (lf 1106046) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 1053962173398221003) (lf 62129722662989)) (node (node (lf 7969822190145161576596) (lf 12080627764) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 414379549934632980) (lf 141303419347177)) (node (lf 14966841503) (lf 139100906021021) (lf 68725718556749) (lf 3277077))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 1630279) (lf 62129454227497)) (node (node (lf 1220629) (lf 14630920282) (lf 1220629) (lf 1220629)) (lf 7583703087) (lf 14832771277) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 128655343566906) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 1630359) (lf 8389492796)) (node (lf 3422871587) (lf 8523341871) (lf 6376087583) (lf 3309863))) (node (node (node (lf 630829) (lf 16912523388) (lf 630829) (lf 630829)) (lf 1053937981860438178) (lf 3837319128084159971396) (lf 1925227)) (node (node (lf 117108525670547) (lf 102264782405656) (lf 117108525670547) (lf 117108525670547)) (lf 3691405347) (lf 14027448523) (lf 62129856929839)) (node (node (lf 6241361941) (lf 131955623329876) (lf 6241361941) (lf 6241361941)) (lf 270248416591036442) (lf 119311240331416) (lf 69826371108926)) (node (lf 88253503491431971867082756) (lf 4228259873) (lf 51682952740896) (lf 3178821)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 1613893) (lf 486445941139210276)) (node (node (lf 1433735) (lf 14630838362) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 113813212455107) (lf 129758144315562)) (node (node (lf 18143619768329) (lf 138549740404776) (lf 18143619768329) (lf 18143619768329)) (lf 103366442524820) (lf 6107603027) (lf 131957436039342)) (node (node (lf 4228112407) (lf 15704506474) (lf 4228112407) (lf 4228112407)) (lf 4094074925) (lf 6241869901) (lf 3260685))) (node (node (node (lf 1122437) (lf 1187845) (lf 1122437) (lf 1122437)) (lf 3837174995301750308872) (lf 117111747289283) (lf 495452590436827174)) (node (node (lf 1543675923) (lf 11275477032) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 7315497035) (lf 68726792429645)) (node (node (lf 1269787) (lf 14630469686) (lf 1269787) (lf 1269787)) (lf 3825655861) (lf 121510599237829) (lf 9445818464107210014928)) (node (lf 270367) (lf 1135011022429913260) (lf 139103053766869) (lf 3227927))) (node (node (node (lf 79791760533807327459983364) (lf 14228168788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994520702001000833058) (lf 12027628456416746422278) (lf 7584161865)) (node (node (lf 46732801122323) (lf 1187942) (lf 46732801122323) (lf 46732801122323)) (lf 7583703081) (lf 15906611405) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 729173) (lf 141304224653533)) (node (lf 11476967587) (lf 69823216705591) (lf 69825364451359) (lf 3260715))) (node (node (node (lf 1679505) (lf 1105937) (lf 1679505) (lf 1679505)) (lf 3020251173) (lf 128106595147973) (lf 59930565173291)) (node (node (lf 117110136316053) (lf 125354526933016) (lf 117110136316053) (lf 117110136316053)) (lf 92484965266054652776169490) (lf 14966972619) (lf 69826572574799)) (node (node (lf 12684861595) (lf 14630568026) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 51133398278171) (lf 3162371)) (node (lf 125905424130211) (lf 34088887451680) (lf 6778806339) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (lf 96218610196643) (lf 55530505150531) (lf 130307497435301)) (node (node (lf 1695919) (lf 1106022) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 129206375243971) (lf 68727060930667)) (node (node (lf 3246879176145877778440) (lf 109963242962996) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 34638307680295) (lf 6107586579) (lf 62129856716849)) (node (lf 10805829783) (lf 8389107741) (lf 68725718605909) (lf 3211535))) (node (node (node (lf 1105927) (lf 10201636888) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 125907840344261) (lf 57731273498697)) (node (node (lf 1812127763) (lf 1187894) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 6241755205) (lf 110016824881924623227781164)) (node (node (lf 10404224882845128286226) (lf 16107044918) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655849) (lf 120960776315076) (lf 9445818464106941382832)) (node (lf 270361) (lf 1564735) (lf 139103053717709) (lf 3244315))) (node (node (node (lf 7379382255801213173892) (lf 15301910628) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 13893165251) (lf 132506789388489)) (node (node (lf 46732801187861) (lf 16107315312) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 6376005711) (lf 139104127590573)) (node (node (lf 2214830107) (lf 128656283091016) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 729161) (lf 140754468700348)) (node (lf 29139809902627) (lf 69823216672799) (lf 6376104025) (lf 3211569))) (node (node (node (lf 1679533) (lf 11275395112) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 128107668971721) (lf 495455339820105770)) (node (node (lf 7822230220957683957892) (lf 138548666662936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 29140480991253) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 14832378013) (lf 14630764634) (lf 14832378013) (lf 14832378013)) (lf 103366643761306) (lf 423388398255423514) (lf 3227907)) (node (lf 99517413531813) (lf 4765294659) (lf 6913024035) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 95668720124038) (lf 55531042054213) (lf 129757741613220)) (node (node (lf 270353) (lf 16107233392) (lf 270353) (lf 270353)) (lf 3154468903) (lf 129207314800843) (lf 59930565189677)) (node (node (lf 101715094446217) (lf 12080431156) (lf 101715094446217) (lf 101715094446217)) (lf 279253966913945622) (lf 51132995624981) (lf 508966138500743216)) (node (lf 12819095707) (lf 103916399665325) (lf 8389369941) (lf 3326223))) (node (node (node (lf 581639) (lf 12080685108) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 8412634141899923931268) (lf 7047274569)) (node (node (lf 10134659219) (lf 13422960712) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 13758980293) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 116560715481146) (lf 102814874558611) (lf 102814874558611)) (lf 466997) (lf 120960574849172) (lf 679987)) (node (lf 2885984291) (lf 8523341883) (lf 1135028616360984732) (lf 3309861))) (node (node (node (lf 630801) (lf 15704563818) (lf 630801) (lf 630801)) (lf 129204361715875) (lf 40136939708425) (lf 131957033566408)) (node (node (lf 86321931657363) (lf 1187966) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 7449731147) (lf 1957999)) (node (node (lf 2214830101) (lf 119860995244116) (lf 2214830101) (lf 2214830101)) (lf 2287666513556575436826) (lf 14564368585) (lf 69826438225983)) (node (lf 29140078370853) (lf 12819316894) (lf 6241787937) (lf 3178813))) (node (node (node (lf 647185) (lf 1105974) (lf 647185) (lf 647185)) (lf 7315365933) (lf 8560262142083443769480) (lf 131407546245323)) (node (node (lf 10256524826167014998022) (lf 102265856147496) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 270246767524986900) (lf 5436448841) (lf 69826438291503)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 4094124077) (lf 122610245001371) (lf 3350935)) (node (lf 6641602578041397330052) (lf 5033746499) (lf 1876069) (lf 3211601))))) (node (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (lf 30239724216359) (lf 13624713411) (lf 486445941139456068)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 58829979607107) (lf 130857723322538)) (node (node (lf 711652314142883974) (lf 11275124776) (lf 711652314142883974) (lf 711652314142883974)) (lf 101716973625493) (lf 132505178579145) (lf 132507192090799)) (node (node (lf 2080595991) (lf 1032294) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 122060489179290) (lf 3178765))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (lf 3837174995301750325284) (lf 112713432342723) (lf 495453140528414758)) (node (node (lf 1450129) (lf 10200743953) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 1679437) (lf 62129722662957)) (node (node (lf 7969822186296669536392) (lf 12482723894) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655861) (lf 396363501956268052) (lf 141303419314385)) (node (lf 1318945) (lf 139100905971885) (lf 68725718556701) (lf 3326229))) (node (node (node (lf 1122313) (lf 13422362629) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 56629748359235) (lf 7047258185)) (node (node (lf 29138736029715) (lf 15301640209) (lf 29138736029715) (lf 29138736029715)) (lf 3288703017) (lf 15906513101) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 466985) (lf 122060287819926) (lf 8389361724)) (node (lf 6644129827) (lf 8523341855) (lf 8523604047) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 1032197) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944578930204834) (lf 3837319124235667931144) (lf 61030211084363)) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 14966989007) (lf 69826572574823)) (node (node (lf 6241624093) (lf 138552693194836) (lf 6241624093) (lf 6241624093)) (lf 279255615845777434) (lf 1794139) (lf 17249042672)) (node (lf 88255274378863047984037892) (lf 4094107697) (lf 50583441113120) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 46734143692867) (lf 130307766132933)) (node (node (lf 1695879) (lf 15301640199) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 120410416455883) (lf 130857655943338)) (node (node (lf 18143619751945) (lf 11275321384) (lf 18143619751945) (lf 18143619751945)) (lf 101167217803412) (lf 5704933443) (lf 131407344681134)) (node (node (lf 6375596055) (lf 138554572243056) (lf 6375596055) (lf 6375596055)) (lf 4094074909) (lf 8389369947) (lf 3293453))) (node (node (node (lf 1220741) (lf 1089553) (lf 1220741) (lf 1220741)) (lf 128104447402149) (lf 125907840311491) (lf 1908841)) (node (node (lf 1812111379) (lf 12080021521) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 5436448837) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 15301640246) (lf 50031738724379) (lf 50031738724379)) (lf 3825655849) (lf 121510599237781) (lf 9445818464107210014896)) (node (lf 2214830105) (lf 1135011022429913244) (lf 121510733455517) (lf 3277079))) (node (node (node (lf 79791760605864921497911300) (lf 14630469637) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736874783114616866) (lf 12027736546106338197510) (lf 7584161833)) (node (node (lf 29139004497941) (lf 15704342545) (lf 29139004497941) (lf 29139004497941)) (lf 91882494582086001678942224) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 981886983952629915) (lf 119860189937736) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416614568) (lf 5973385241) (lf 141304224522429)) (node (lf 11476983971) (lf 69823216705583) (lf 12913288357382577569822) (lf 3309867))) (node (node (node (lf 1286277) (lf 1187975) (lf 1286277) (lf 1286277)) (lf 4094009387) (lf 110514274869385) (lf 61030076801099)) (node (node (lf 117110136348821) (lf 10201382936) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 16040714443) (lf 69826572574767)) (node (node (lf 14832345243) (lf 128657491050586) (lf 14832345243) (lf 14832345243)) (lf 104466222637226) (lf 423388948615282762) (lf 3187075)) (node (lf 99517413499043) (lf 34088618950688) (lf 6778806307) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 55531042021443) (lf 129757943210180)) (node (node (lf 927837191354318982) (lf 15704342535) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 129207314784459) (lf 62129722712109)) (node (node (lf 3246879176145877762056) (lf 116560312827956) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 30239992635415) (lf 12470404363979179180050) (lf 508967238281003088)) (node (lf 12819112095) (lf 68723570810925) (lf 68725718605901) (lf 3244303))) (node (node (node (lf 73735) (lf 11274616837) (lf 73735) (lf 73735)) (lf 128105521225897) (lf 125908377215173) (lf 57731273498665)) (node (node (lf 3422740499) (lf 12482723857) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 7315497029) (lf 132507057873125)) (node (node (lf 10404368998033204142098) (lf 16912449590) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 990910679573102740) (lf 9445818463007429755056)) (node (lf 88521290514576) (lf 4228341815) (lf 139103053717661) (lf 3277083))) (node (node (node (lf 7379454313395251101828) (lf 835589) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 927851487757353094) (lf 132506789388457)) (node (node (lf 83417800140907063963435012) (lf 16912449553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833321) (lf 7449747535) (lf 8855504637150434525356)) (node (node (lf 1946378261) (lf 131954818023496) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 5973286937) (lf 1153060608667254972)) (node (lf 55528088969251) (lf 96114251522628260181950494) (lf 6376104017) (lf 3244337))) (node (node (node (lf 918828892453732484) (lf 12080021511) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 8560262142083443769540) (lf 495455339819909162)) (node (node (lf 1237015) (lf 10201579544) (lf 1237015) (lf 1237015)) (lf 33538930286629) (lf 1712209) (lf 69826438324303)) (node (node (lf 12684861589) (lf 15301656676) (lf 12684861589) (lf 12684861589)) (lf 104466155389082) (lf 122610379350219) (lf 3260675)) (node (lf 125905692598437) (lf 5033730115) (lf 7181459523) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 401425) (lf 16912449543) (lf 401425) (lf 401425)) (lf 4228243499) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 119309428007061) (lf 128654940913716) (lf 119309428007061) (lf 119309428007061)) (lf 252231819058266134) (lf 46734814781461) (lf 141303419363561)) (node (lf 14966579355) (lf 103916399665309) (lf 6241820701) (lf 3178773))) (node (node (node (lf 1122439) (lf 442373) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 8412670170696942895236) (lf 7047274537)) (node (node (lf 10403094675) (lf 14227767313) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14832738507) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 119859250413626) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 1827033) (lf 6577340466)) (node (lf 3422855203) (lf 4228309039) (lf 1826911) (lf 3326245))) (node (node (node (lf 368645) (lf 16107044869) (lf 368645) (lf 368645)) (lf 129205167055019) (lf 44535120453641) (lf 131957033566376)) (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 6375989319) (lf 62129856929895)) (node (node (lf 4093911069) (lf 125358553464916) (lf 4093911069) (lf 4093911069)) (lf 279256166205636650) (lf 14564368537) (lf 8523726942)) (node (lf 55528357437477) (lf 105015844126878) (lf 51683221241936) (lf 3277117))) (node (node (node (lf 385055) (lf 12482723847) (lf 385055) (lf 385055)) (lf 3984766962290204688420) (lf 8560262142083443753096) (lf 131407546245291)) (node (node (lf 87421443301523) (lf 109962437656616) (lf 87421443301523) (lf 87421443301523)) (lf 252230719546621972) (lf 7583965261) (lf 110620845065368920025317422)) (node (node (lf 2214846491) (lf 15301853284) (lf 2214846491) (lf 2214846491)) (lf 4094124061) (lf 122060556427466) (lf 3178761)) (node (lf 8412490009117514285188) (lf 5570617411) (lf 59930162520133) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3162463) (lf 548883) (lf 548883)) (lf 56628003282983) (lf 13624729795) (lf 486445941139456036)) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 128654135607336) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 941365585509941392) (lf 131957436268750)) (node (node (lf 4228112411) (lf 131957099724906) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 1810525) (lf 3195149))) (node (node (node (lf 303109) (lf 1105925) (lf 303109) (lf 303109)) (lf 3837174991453258285064) (lf 117111478853827) (lf 468430992672604198)) (node (node (lf 1712273) (lf 10201735192) (lf 1712273) (lf 1712273)) (lf 4058562945784431853606) (lf 5167996997) (lf 68727060930637)) (node (node (lf 7969822190145161576584) (lf 13422362678) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 414377900465750036) (lf 141303419314353)) (node (lf 2214846489) (lf 139100905971869) (lf 105181121517887267174711324) (lf 3162391))) (node (node (node (lf 40134926082057) (lf 13422862408) (lf 40134926082057) (lf 40134926082057)) (lf 58827831894059) (lf 56630151028807) (lf 7047258153)) (node (node (lf 46730922074131) (lf 15302008932) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 14832738501) (lf 139104396091621)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 466969) (lf 1777753) (lf 68726725247036)) (node (lf 3615787041520735256611) (lf 34638576148527) (lf 8523603999) (lf 3195179))) (node (node (node (lf 1286289) (lf 1089662) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 3837319128084159971336) (lf 61030211084331)) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 16040730831) (lf 62129856897103)) (node (node (lf 3394471143134332141588) (lf 14228111444) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 105016045559963) (lf 52233044189267) (lf 2105596)) (node (lf 95119098552483) (lf 4094042145) (lf 6913040483) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 55530236715075) (lf 130307766132901)) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 129206509478091) (lf 1941613)) (node (node (lf 3246879176145877778452) (lf 12080037940) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103366241058964) (lf 5704933395) (lf 1974385)) (node (node (lf 6375858207) (lf 16107159664) (lf 6375858207) (lf 6375858207)) (lf 8389107765) (lf 6241869853) (lf 3326221))) (node (node (node (lf 1351813) (lf 1187973) (lf 1351813) (lf 1351813)) (lf 97318121808009) (lf 125908377182403) (lf 62129454243941)) (node (node (lf 3422724115) (lf 12080783412) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 50031738740763) (lf 835638) (lf 50031738740763) (lf 50031738740763)) (lf 3825655833) (lf 119311307415701) (lf 8892402629997261095088)) (node (lf 2214830105) (lf 1135011022429847708) (lf 139103053766861) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 14630821978) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 13490512067) (lf 62129453998121)) (node (node (lf 46731190542357) (lf 15704662122) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 5436465227) (lf 139104396091565)) (node (node (lf 981886983818403986) (lf 125357748158536) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416614552) (lf 5973385289) (lf 140754468831452)) (node (lf 93469629776035) (lf 69823216705567) (lf 14967070927) (lf 3326251))) (node (node (node (lf 1417373) (lf 10201653272) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 128107132035269) (lf 61030076801067)) (node (node (lf 6641530511650192507012) (lf 128653061865496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834789) (lf 16040714439) (lf 69826438324327)) (node (node (lf 10805813397) (lf 131956025983066) (lf 10805813397) (lf 10805813397)) (lf 104466222637210) (lf 423388948615282714) (lf 3195139)) (node (lf 125905692565667) (lf 32989107322912) (lf 7181492323) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 92370185240710) (lf 46734412161093) (lf 129757943210148)) (node (node (lf 1187857) (lf 15704580202) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 120410416439491) (lf 68726792478821)) (node (node (lf 101715094462613) (lf 119858847760436) (lf 101715094462613) (lf 101715094462613)) (lf 2287648496959042666518) (lf 1744981) (lf 508967238281003056)) (node (lf 14966595743) (lf 68723570810909) (lf 68725718605853) (lf 3260687))) (node (node (node (lf 188423) (lf 11275378728) (lf 188423) (lf 188423)) (lf 128105521160329) (lf 125908377247941) (lf 7584161895)) (node (node (lf 5570224147) (lf 12483436602) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 7315628109) (lf 139104396091627)) (node (node (lf 102815008792731) (lf 1032246) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 120960776315028) (lf 811091)) (node (lf 1335331) (lf 4228341807) (lf 995415378645057692) (lf 3178789))) (node (node (node (lf 237585) (lf 1089638) (lf 237585) (lf 237585)) (lf 129205167038635) (lf 1646665) (lf 128108474212521)) (node (node (lf 83418980732527781374738436) (lf 16912621692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 797232803100295312) (lf 5302214727) (lf 9298240007368015970476)) (node (node (lf 4093878299) (lf 138551887888456) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 729113) (lf 139104060407996)) (node (lf 29140078338083) (lf 105015844126878) (lf 6376103969) (lf 3309873))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 4094009381) (lf 7969930299079227113608) (lf 486447590205374506)) (node (node (lf 30238247673875) (lf 98967321215016) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 5436465225) (lf 69826438324271)) (node (node (lf 14832345237) (lf 128658162139236) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 122610379350171) (lf 3293443)) (node (lf 125906229469349) (lf 5570601027) (lf 7181459491) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 97926090784102505085681668) (lf 61029808365607)) (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 7449468971) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 6789122479188201341064) (lf 131953475846196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913847318) (lf 51132995510293) (lf 132507192074449)) (node (lf 12819095703) (lf 139100906021045) (lf 8389369933) (lf 3195157))) (node (node (node (lf 1237127) (lf 1089590) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 57731273269289)) (node (node (lf 10403111059) (lf 14228267092) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 15906480331) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 125356808634426) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 1777863) (lf 2072701)) (node (lf 6644080675) (lf 4228309023) (lf 6376087631) (lf 3211559))) (node (node (node (lf 368669) (lf 16107217008) (lf 368669) (lf 368669)) (lf 129205167022243) (lf 48933166964745) (lf 128108407095464)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 7449731143) (lf 69826572574827)) (node (node (lf 6241394717) (lf 14227914836) (lf 6241394717) (lf 6241394717)) (lf 279256166205636634) (lf 14564270233) (lf 8523726910)) (node (lf 55528894308389) (lf 12819218590) (lf 51683221241888) (lf 3309887))) (node (node (node (lf 647199) (lf 12483354682) (lf 647199) (lf 647199)) (lf 11879686315) (lf 1663051) (lf 130307900137643)) (node (node (lf 10268893331) (lf 116559507521576) (lf 10268893331) (lf 10268893331)) (lf 270245118056103956) (lf 7583965257) (lf 110621361578709332567638062)) (node (node (lf 2214846487) (lf 15704342630) (lf 2214846487) (lf 2214846487)) (lf 8389107771) (lf 122060556427418) (lf 3211529)) (node (lf 1368103) (lf 6644359235) (lf 59930162520101) (lf 3195219))))) (node (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (lf 56628540153895) (lf 111063963566275) (lf 468429893160960036)) (node (node (lf 1302663) (lf 14630469639) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 12175328513094859710530) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 131952670539816) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524836) (lf 1080978823360118928) (lf 131957436268718)) (node (node (lf 6375596059) (lf 138554169589866) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 6241869909) (lf 3244301))) (node (node (node (lf 565253) (lf 1089543) (lf 565253) (lf 565253)) (lf 3837174995301750325256) (lf 125907571876035) (lf 495453140528185382)) (node (node (lf 1204243) (lf 11274616849) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 6241755211) (lf 68727060930605)) (node (node (lf 7969822190145161560200) (lf 14227767350) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 414379549934518292) (lf 132506789224625)) (node (lf 2214846489) (lf 851282596235411612) (lf 121510733455565) (lf 3211543))) (node (node (node (lf 79790579942186610048679940) (lf 14227767301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831861283) (lf 56630151012419) (lf 57731139051561)) (node (node (lf 46731190509587) (lf 835601) (lf 46731190509587) (lf 46731190509587)) (lf 7583703085) (lf 15906480325) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 12483280954) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 5973385289) (lf 68726725247036)) (node (lf 11208532131) (lf 34638576148511) (lf 69825364451407) (lf 3244331))) (node (node (node (lf 1417361) (lf 1187847) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 3837319128084159954952) (lf 59930565173323)) (node (node (lf 117108525703317) (lf 119856968712216) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 13893198023) (lf 62129856897071)) (node (node (lf 10537361557) (lf 125358956118106) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 52233044189259) (lf 2105584)) (node (lf 99517145063587) (lf 34088887451696) (lf 7181475939) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 46734412128323) (lf 128108474179749)) (node (node (lf 1695903) (lf 835591) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 120410282221763) (lf 62129722712165)) (node (node (lf 3246879172297385738248) (lf 102266661453876) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 846777897163456660) (lf 6107586627) (lf 62129856946257)) (node (node (lf 10805829787) (lf 16912466044) (lf 10805829787) (lf 10805829787)) (lf 8389107757) (lf 51133398294605) (lf 3162383))) (node (node (node (lf 1613957) (lf 10200743941) (lf 1613957) (lf 1613957)) (lf 128104984289445) (lf 117111747322053) (lf 7047274597)) (node (node (lf 5570207763) (lf 442385) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 7315529805) (lf 110016824881924623630434348)) (node (node (lf 50031738707987) (lf 15704342582) (lf 50031738707987) (lf 50031738707987)) (lf 466999) (lf 121510330671253) (lf 9445818464107209818288)) (node (lf 270365) (lf 1135011022027194524) (lf 139103053766813) (lf 3195163))) (node (node (node (lf 6198790635083801870468) (lf 15301640197) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361732267) (lf 13893181639) (lf 7047028777)) (node (node (lf 46732801155093) (lf 16107044881) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 5436465223) (lf 139104127590605)) (node (node (lf 1286173) (lf 13422608456) (lf 1286173) (lf 1286173)) (lf 12416516248) (lf 5973385241) (lf 140754468831420)) (node (lf 1351717) (lf 69823216672815) (lf 14967070879) (lf 3178801))) (node (node (node (lf 1679517) (lf 11274616839) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 128107668906181) (lf 495455339820105802)) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661834773) (lf 16040845519) (lf 61030076833871)) (node (node (lf 12684894365) (lf 138553095848026) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 414381199000682522) (lf 3219847)) (node (lf 125906229436579) (lf 1597507) (lf 6913024067) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (lf 95668787273862) (lf 55530505183301) (lf 127558718357668)) (node (node (lf 139273) (lf 16107044871) (lf 139273) (lf 139273)) (lf 7449485359) (lf 129206509461699) (lf 59930565189709)) (node (node (lf 101715094462601) (lf 125356405981236) (lf 101715094462601) (lf 101715094462601)) (lf 279253966913945638) (lf 51132995625029) (lf 508967238012370992)) (node (lf 10671579287) (lf 95509714816837451367415836) (lf 6241820749) (lf 3293455))) (node (node (node (lf 319495) (lf 12080021509) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 7822338331541218279556) (lf 62129454243913)) (node (node (lf 5570256915) (lf 13422362641) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 14027432139) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 118761551593620) (lf 811059)) (node (lf 2617548835) (lf 4228341791) (lf 1135028616763637916) (lf 3227941))) (node (node (node (lf 368657) (lf 15704342533) (lf 368657) (lf 368657)) (lf 102816082649251) (lf 44535120453701) (lf 132506789159081)) (node (node (lf 83418980840616371454885892) (lf 1032209) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691421747) (lf 6375989323) (lf 9298226494919463764140)) (node (node (lf 6241361947) (lf 13422805064) (lf 6241361947) (lf 6241361947)) (lf 34638576050203) (lf 5973286937) (lf 1153060608667254972)) (node (lf 55528894275619) (lf 12819316910) (lf 6376005665) (lf 3195187))) (node (node (node (lf 385041) (lf 442375) (lf 385041) (lf 385041)) (lf 7315234853) (lf 8560262138234951729288) (lf 495454789460115498)) (node (node (lf 30238650343447) (lf 11274731560) (lf 30238650343447) (lf 30238650343447)) (lf 270246767524986916) (lf 7583965263) (lf 69826438291535)) (node (node (lf 14832607389) (lf 131956697071716) (lf 14832607389) (lf 14832607389)) (lf 4094124085) (lf 121510733373595) (lf 3326211)) (node (lf 125906229502117) (lf 6644342851) (lf 106993846205060452603936802) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 97926681079912863791333380) (lf 61029808136231)) (node (node (lf 1187977) (lf 1032199) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 1053955576194228418) (lf 68727060930661)) (node (node (lf 7969714099905612644488) (lf 138550545711156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253416822489110) (lf 414379549934633028) (lf 132507192074417)) (node (lf 14966579351) (lf 139100906021037) (lf 8389369885) (lf 3227925))) (node (node (node (lf 1368199) (lf 12482723845) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 8412670172896167501956) (lf 7584161893)) (node (node (lf 84672462880915) (lf 14630469649) (lf 84672462880915) (lf 84672462880915)) (lf 3288719401) (lf 14027432133) (lf 130307900350637)) (node (node (lf 102815008776339) (lf 12483084346) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 1826967) (lf 8389492828)) (node (lf 2886000675) (lf 8523341879) (lf 8523604059) (lf 3227943))) (node (node (node (lf 630813) (lf 16912449541) (lf 630813) (lf 630813)) (lf 837765199746654370) (lf 44535120437257) (lf 131957033337000)) (node (node (lf 99516339626131) (lf 10200989720) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 7449862223) (lf 62129856929871)) (node (node (lf 4093878293) (lf 128657088397396) (lf 4093878293) (lf 4093878293)) (lf 279256166205571098) (lf 119311307448473) (lf 8523595838)) (node (lf 55528894341157) (lf 4228358177) (lf 51683221176352) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 13422362631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11611234469) (lf 58829979623499) (lf 131407411765419)) (node (node (lf 10671562903) (lf 119858042454056) (lf 10671562903) (lf 10671562903)) (lf 270246767524872212) (lf 101553901283135817486237712) (lf 110621361574202983892762670)) (node (node (lf 4228128799) (lf 16107044966) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 999920078253801626) (lf 3227913)) (node (lf 30239321546787) (lf 3615931174303144902723) (lf 59930430971941) (lf 3227987))))))
set_option maxRecDepth 524288 in
private def p2434507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac017853696cb151c2848ade96c71d343998177050a0e9a5b0c2d905ae248a5afc5e50bce25f23c7c8210f1d2d76201849e96b700ac0b98a3694cb2144532891696b300ac0178538902f208440b4b5785b20bda5aac2c90e312d3e31686028e8b0dd43a24b478bca18cc57c4b3b9676236446a8b4711a216144588765014a028c39f868d169e1cba5a9c5ed0dda2baa59dc8d9168e234459a8083010216a445e88c911620cbc1ee83bf154a233435a8b3b0e962d4c18c875d05ae0b7c36c88ad116a1a042bb8a2496a72cd4433809510521d7436c86f70d021a0c2bb824106da22d416f83630ebe0c5c0c380b10c3a2694285873a967723641df88c911b22cec3ae4b5185ae0ca418c4b4f8db229c25a6c1f50c312ac61948ab0969710642304b498db21a0a5a3c8d9168b22c44648b438dc629c25a0c3b10eb92cfe36d88cc967b077417d4b3b814a028c36c86ed0e5e1ad44664b398b7e29ba59bc04504492cd646088d90b7e1d7c1df88b09403029404f8a009667153428f4b318ca2292a597c5bf0eb52cb61dc875c96570b6417c4b298bce18123c9c79300fd2c9e2fa873a964b1bb43ad4b2387921d7a590c4fd0bc52c7e040886b01d2038c0814ad3803205145694b1d8d1a2c6e2c2873e96330c2418681f5069d2c5e0798318962b1a7c3014b1386ea2c462c28742961f03cc05f4b0d840e0c6a585c7650e5d2c2634f873e960f1b6c2f68620960b13f42a885da96070b5c17b4add88822b7257ec0c115f92c06071830c95c715545714aff869603a41a74afd881214da57dc1dd13d92be60ee860695ef29d43974af594f62362579c68d0c0527ee22489fb00fd2bc6371875a95df152c5714aed819e0bea575c2070c452ba60ee82f69523153c5484ae78dc62322572c37706b92b8e0d885dc95c30b2438a4adf8832147a56ec6d90c412b6e36e875a95b3179c347860495af190c4f74ad58b0e1482569c49f0b052b461dc8acf83620fa2566c6ed0c412b2e16f8318959313f43894ac789fa1c62562c6ed0c452b0e1d98317043a0f9a560c4170c052afe2dd857a957b1a5454a4abb8d2a1d0255cc2070c492ade2cc8744956b166c559c50b0a1a26ca558c3b306312abe2f386970836180a556c5e70d1e18fc301476d90461db24e4c0cb035a04323b7c76f082627224dfc1af0f9b26fc03f47798f9a12143bc87f4955709d413783ec95530b5c18c4aa78cee19c42548484954b1bb45384aa383520ef41f54aa181960be254fc37707d12a7619c82d906ee0bda54dc5bb0af91e0e3c1806295330dd43a14a9787061d0a54ac5990e7d26e63218a888ed71dac4dc4a938d2a1cfa548c0cf0a412a3e1c68742951b033c17c4a8b8d221cfa544c4190c052a1e03f86fb0f2e202440d47f190421fc21d5c403097210f21d4c3ab00da0ea2542c7510e9e16cc51b4a8393be1272540c4c5086d29fe262843c86770cec53ec045022527162d789c494f716ec5374a15942a20ea53cc329142929de36c875c94eb1b643ad4a73850e01ca538c3bf0eb929be1df875e94c7298c4294a6d83ea194c30a4a6b87721d7a534c37505fd29961d283a314c9299e0fa86530d661852530c3450aaa298251cc4d1147129963658072900b20844024a53804e008c5294a63940e213a530c023004206c4089479980fe1de43cc4a5f8e22178252ec38306b9296e27e85e094b305142c14a578e72148a52ac40108a5294e2cc852694a31b1c0394a4f8dee1d6a526c5c30ec1292e2198612946f1b2c51b4a498dc6291e2f28620948b17943124a438df21d72520c2b5012528fe2208620947b15540894a3b8b86178451cc4d30eb528de36680728c531bb43144a35885e14c2519c2df062d1eb641087ac94630dd41f44a2f8b761d7a516c1a107b928ae3af84df0eb928a603f81330f221ebe41187ae944f0ec43af4a25873a0db2511c3050c3128862f68622943f10d40394a1d86fa1d0a50dc5cd0932160a50cc6d100e5285e2dd875a93eb009c01189f4942b009401182d705f5284e2df875e9423282c41b4a0f8936160a506c2d91417009401182fa94131b8c3ae4a078bca009c0128606940b162c3a14a03888a18823dfc81f0f7d2806219847a93ff1aec3a749fd89be18824fdc7930fdb207c3f649f98bda1cea4fbc6ed0eb927d628485228f9320643e449f385b20e0c17b49f1898a01ca4f7c4190c0d27b62f2860493bf12ec4ef4291852209224f5c6170c2a131c364807293d3185c30a84c7086d279e12e868a93cb179c347867093c7179c34a866e93c3179c33b49df897a1d324eec24d06dd276e347860293b31b6c38949d7818214824eac1cf05ed274e0e7861893a3030417d49cf828a15f24e6c207062d272e264868093931db400449c7819214824d8c00903be26c24e2c5ad00e5270e1d086c093831a0c345828b097a01ca4dfc791137b018c3b7878493771b6c31149b98ed200224dbc49b0d1126d606889b3801226c6031876910421e0a4d7c63f0c0926b63c788210fed1b0636186c100e526ae1e4875c93531a7c4d3c38d0e812696104820b1347002403f876d10461e424d0c79100fd267e2018680933b03a429b499b868623da4ccc95d0c6a25824cbc321060e265619783391219264e4c989730c6a25da4c9c62f0c7e25fa4c8c02b0176059c0a3808100e5) (ReplayFast.packedGroup 6 0x3543b987a08487076c1bc82c3048609ea611c79f0f0d308627e8464983f027404c85e0983b230400a801100261ff260dc84b110e22fc47f81dd067a304a60cc41d00121f9a60bc2d90e753036606813084f71a6413d4c158f521e4a609c2d90e760bec5ab85e90bd60344064837f0ed61e0c608c597181f106c28f4c0d8f5e2682605c5870e7614842b6856b0bd217ac2ed80ab099a268a604cc0906620cf44864c0991ea0ca447b4c0786ee2222602c25d1381300e27d84f70f9930061d9835c97ff2ffc47b834711bd2ffe199833111b52ff6497869512552fee1a3804504512fe62c5897097ef25ec322890a97eb294403984350c312fce15982b703992fc612e8bc70d052fbe5e38680958b17b45624be194d62f825f2cbe517db262434a897a97d726244c6898317d31b6c3374be78336051a5f2c98917be25ea5f1cb5f0d2a180a5f0ca6f12452f7e2f3860297032e044c2869512ed2f7649f892d05be0f241ad4ab992f6242c4c189350bca2ae25edc71b0e421a02471c5510aaa238a029c09f00a52e06348869f12e92ba60a38580951314dc0ba8530949309f434148a1952e1cfc34f8916913b00ac017853291331a0c44ac61910f3072443c489186160c2414381fa911b05f43c7488985b20cd4574488587660cac1f348818d020a0c345487d83620d041f6487984fe07e243ac2df076621c619589cc90db076c4f6486b8c5a2922434c62f140d007642e801c90c321244364845907a21aa412c86110d1208e432882490432164411481f908a208240cc839103d203e418881890172154407480990a2202a400c83510111ffe42088008ffb21343ff47f3905a1ff23efc82b0fe500ee014803a8063209c0184093803e1f7a029c02900a5013e014804e80a300a40284021812e0082023c097008d012e04b804a804300cc01040478066011a025c0330095005600a80928027004c04940118022024a00ec899003921b6442801c90d721e400e4869913a0072412c8a10039208e44a801c9043220400e481f90ea007240cc86d0039203e448801c9017223400e480990e20072400c87d00391ffe444801c8ffb21ac00e47f390d20072044c0890039021e043801c8083010400e403f807e007201dc03b003900c6018801c8fbf209400e408b8116007201ec03d0039018e3ef806280131f7c00447bb8fbe1eea3c0c7df0f011e8e3ef87a280ff202403f477590121dd23c4c8190f111dde40c87768ee720643b9478d903e1e323b8c81f0ee11ede40f87b68f53207c3d4479f903e1e7a3bfc81f0efd1e56411879485d3208c17447d79046203a3e2c8230fe51f0e41187c48f3b208c3ce47a590421f0a3cbc8210f4917de40585f68a27200428947958ffa144a3c6c7ff0a250ba63eb82e880ff1e5c03f47898f2a01fa031c78d00c51e1e3c380628eef1e2403140098eee00223bac77500111dce3b980088ee31dc400446318c622a224d2c03713492dc62f28b7094cb1b1453249c9866e2722314c5ed0c512bee3168b80889718cc57d40f9806a03e2165c09b0595035601180d481af008c06b41e1804a07820f1c02503c5083e01b820e841b00dc10644498072112220fc03908951076013841e8093009c20e402180420122023c021008d13fe04e84fe8097008402540d38046034a261c0a5098529560208a54950300bc5404a7f805e29fa229c04108a510ee017843a80a700ec0294505814a1412283c0a50a0d03b601580ec81df00ac07740f1805603c216ac0a305a9013e01d804e80a300ec028429184ce0a42081c03d0205085e01f8216886f00bc21b41b3814206ca10ac03f0429086601f8218842700fc109443d805e10f221cc02f087110fe017843e83f700b40fd41f9805a07e25aec4b916b90eae01783aa8ed300240f1876910421ed25ecc1b1066e0fa25ebc1770b7201c41d74bd58dba1d725e9c4990af52f462e6857a89cb1cac2728732979f18bc4ad4baf975e25825e6c3cf0eb92eee02681268f2319f42c04785977a1bcc03f879110461e145dd869d0d36018a5e5c6bd0d0212e43094bc983360db25e3c6b70d7201ca5e2c68d0e292f0e360874e978309541b5478f8f1e01fa5dfc28304c11086232846707e210825dec59f072a1d0a5ddc7410e7e0e541c9859d00c52ee615182a1062d2ede1e88bb58b8a1d7a5d9c3950e86058417c478b80c620243c54bb18e6a180a5d7c95f175b1a443a04bab8b1625625d4c5e512b51db63b68008974f0fec39d47e5903e1f925d2c29505260c5a5d1c25b06d52e861ba836a973f0dd406082f88fc7208c3f14b9d8d1e257a5cdc04d0239072e0e5836a973309fc1b54b978db2285a5cac2090be2188a5c9c5bf164926b627f89ad00fd2e4612e836a971f109c3094b8d8dc6285a5c5c58b16112e262798474970f0dd43a04b858b161cfa5c1c4310c2527061b9836b02d22702528c6c914a11fa641087e89703179437186228c8319045704b7f85be0f241ae4b7d80de01b43694b7b8b521d441ecc57d0af60a2c0b489df00e50f5e1ec808d07ad2de62cf874302b617725bbc5b30b6201ca5bac06f00e20e9a31bc4fd0db618dc5b9c6910e252dc6317862496df0c2c183817301dd2db61be894093d327a401786168987130c2824a898bca2a225b5c2df07660c5a5b4c1e90c29290601f8a4096cf)) (q (ReplayFast.packedGroup 6 0x191e4558873106e31fc3c789a100fe1dec40d8647192e23740d883e906f60de463e80c518ba1dba64bc1050042089448c820712193256646851e90b322b441c88f5122e30243ae875f0db216ec42c874f0e9a0dd45ba89c507ce0a0414282c9123a1cac39786510a0a246427086ed0d0e246a649c5490f1e26846328c93191a1482649c0cd018a1e0c207876c8edf324439d860705ca1dba648c5eb0bd21db2647cc6515223236285850d0ed932262ec84668f931e3c4d087930ee21e0c632840e87ef0fdc54e44cd899a091c3e48c891215322e1bb8bd89913235c44f886305b2158c19e854918d60dfc1bb8a9d05f207440648c89190e31bc099835c99131ec43d987710eee165c2074c87876624d23e4cc090f91191e323841913de320c30485e70bca319435186fa990b025c04d822899071064323851f0e6a27ba63fc2970542088a63bc29d0f9917de2a48c7687ef15243af85c30b8a1d7463581d1004a0b6463f81d903a2077401282d90b2e319462c878b13421cec37a86f9053a17dc1fb835b05ea148a63fc9c718fe142c28f8c8187ee1cea63fc7730ee21ecc3c98133053a0d8a63ec78f13421e0c632841b0a4d31de3c7879313421e0c632840f0ee2271e28689c6881f142c207851e8f930ddc5ab8c7714d617142e183b90eba07643e44c1586322ee460a80f88f9307441bb83b905b2158c63582f901920d741ad83e902660a7404c87b30f921e2412586ed111d31ee204861898f328e42ed4c7785b2158c453886f07720ddc63ac75d0ebe17142e18c6b05f20d741ad80c90cd531ce20c860890b3216463986d1138a0f62639c85907b216bc51b8c7290b3214435d86c510b21b7442e4c738d8225dc36e897498e3094c3414c6f86ee31b60d483e898d70b641c08c6981a20be2266c247099a2dec4c74c67802a004401f4c618ce212a433b4b7b96f6242260dc6bf0c31302e022846696f70cf4469889b181513361a88b7b10ca236448589650b520cf43a8874d07b20dd41458c1312f61aec26683a696f72dec60d4c5b8d4213ec3894c538bce1a5c3384c3b83ba179422586f918a530a62f386f51851306e47e833d110622ec605ca6b0b8a170c0a8c2d907720ddc0a84b7b98160cf460585a90ea21d34145837516b20d4453585bb16f615f42bd8069010a26446098539118a1aec5ae4c1383ba2d5a605c5a916b222a4514c3d90b7629aa3f8c98b0dc62602335c29d1451054617c835d07ce2f641f480ab02a20afc06a879f0f250f663a883d90e9913360b481730b0214e41aac4e916b9091e12384cd1242244c41b88731156247c48a87f1122e244c48a85870a1216fc2b6856b0ebe1d6c1aa86d90e7630ec335891a8fe315242c385090b7e15b43af812d07960d5460547578dea1d72266c2d9048e1d5c431889f11ae242c4c7896512e214242c3833d0a921cec290851f18c6034406483f7099a16f42e087f112f62a7420488d7113e218c0e781d10c2e18643b587710c561a3435d86c50f061e4c4c4898d09561b8438947f183ba304a266c3f70ad6176c25284cd0f061fc43b585f5090d1d5e16c82470eae29ac2df85c50b8625644258887117e25bc60d854912ce316c4d0879318c21cec6318c650a3e14841fb80c90ee206f454e4c658b36165c4de4c63867a0dfe16c837e98c32564443884b0a1614343b881d11539306e19e854905b207743228c1b18bf0bec62ec7350a36181a62dc3cb0eba1b6437a8c3b12d531660e881d91565315e285850d0ed531562cb8c448eaf0b6448488fd11fe14242df875b0db21d5c4808c3b120a27e448147578b7e1d7c1e583cd0a9214244378833114e302a123c757048e313448a4c4f8a221dc2123c757048e313c6038c4d12cd314e30389a1096626f2628c6af00c62052627c75711fe31362df8a6a987b1b743894afd918e223c3e6484d83ba2132460c64f12991d5e1238757124121363038afd05f51d5e4bd8c071215091e3ab82470b7e25bc42688c1150625ac4b486ed135624a2123c75710ca218c44f88d711b2242c4c7897112422a0c2de85c11312260c31d8246987317cc5b1c50f0e75091e16c85ed0e7614442878a0b0c461bc43c98771048e07440e24a0b840a08044d1475794d6219446c890b131e25c44908a83067a0b644c489830bda1cec288850f0eae282c4ab84330ab214dc060837705f1282e49088d706a21544505898d0d8a1d343a78585187a2d8a505c33d0c7617b458284fd0db6162438b8623058a282a3abc90b067a0b6446c8865187210cc2ac85370eae03045bb82f90da20dd43a74c399216255c2a882d9067a235c44f88630a2a0ddc54e8c3905f20744479876b0ab61e6c3ab80d50b0a06bc2ee4c4b834e1e3c3f04c498ab614c2623c589188b13e42ed4c43839e186a620c2c907cd1d5e3ab853486ff0dfc61fc1d905ed2a0e35d8a8316ee1d32505c03705b2282c100821d0ee22d5c1c0878695071b443a78287050218643418689085a13ac54147578a62030430582f906ea1d5a61ec4f30bb530ee35d86810e9a1d3c4ef81770b6930e60d8837717b221f42ee85e1076a0edc161858d0b1213d43e64c37857e1f3261ac3c9139930ce164833507cd30c63cf87b0985f0f2418c4c2d8c9630ae1648ac6985318144d086971379309e1e683cb0f9930962f3873a84f7) (ReplayFast.packedGroup 6 0x343e3ad8adb0dc625f2686c0c91921342e04e809b0e2d34261e58d078dd61d7250cc6cf1431341664281dd11852b362f68acc8b1f163c28f4d03819e148a680ccf719fa1e0c67fc59d0d4a1cfa67ec59f19f70e1c3a14cf996f231143c14cf7870a33d6353874099e710343b64cf18d3a1d021a0c34103620faa631c54905be0c6460a850d015202c4631852099df17c4100862299db14c465ec403097210e2561cac3197933ae3bf878699d306c406a4ce78bb606042f14ce589f612cc3894ce3839e31ea670c5090a3d337e2f9877095870544485833d05b20ddc54e8ac3126933760d781610bb9336e17c8cd9818214e266bc5590a61335605480f899a717944c149d1839e2742668c55b0a6933262d485349967156429a4cab8ab2328a0e1c1c3195532c62198536858b0b143538714980702746014ca783fa2bea619c377186531de1ba82f88cd719ac2bd4c218d66184a609c79f01a905466048151182621bc41988a707721d7c51585c5177a31da609c1510c8e304c1dc83fd19662562609c15114d616fc6108c131961308628a83b9194d2dee30c88790d1126463d2824a8257163409548878772322a095c12b0ad905460a88a6a8cd7066c2c0431f8bc212b42ee417b82ce02ec0764151863e14545bd85bf0b760c7c16c815111fe16a42be812907722b920a8c17b067e170c2e285bf063e14541dc866b110e22fc0a8466b8b760b642d4857d02522b92019c0390066308443f417b863e05ec3358cd28ec7081c519466b8a8a16fc2dd82d906a21d8c47f8c090cd51d8e19e85bb05b20d443358929186a25a2335c5a916b214c429a857d0af603040b380bb028e100c25c82f9011e02041ba849f0d821d520bdc5c30b8a0c7c16c817b0cd6226c46989090ec60cf43868933079226ac5dc8c1506320c5c03f80b50162081c40d873b06c619b437d466b99a2170c2e285bf0a2a19ac44388bf199119ae2c285bb05b20d442be857b0252335419e866b1146156c45785310a6a2dfc25c80c113220dd417d875503ba1b444614cd58b7615f4094857b16b20d4445488db0ab623dc298853516fe100c25c80e701ba0dd40a38755011e1b0424f4cd18b8617142df8515198e33444438cc9999223fa668ccd119a7242419e8933079228cc103898099a3331c2dd85a90afa04a433588f706ee2dfa335c2d9067a19ac01a8037063621da335c33d0b86171428a815087ef0b6417c835d06b603240c3866a863f0c7c53585bf110e22fc47f895907720fda18fccd1063e29aa665c6bb0ea90c7e2c282d90b760c7c47e857d025221bc41988a70b8617141dc875d18c70d8c1ae826b053a31944d04a0d896a26f218fc5c30b8a332c2ea8563063e026c457833d07920faa18fc5c305b20cf46318a0d18ca0c7c1e488771985334653582d90b8a170c66888a7106621bc47e88f70a9230241e489ab138e30545198bb9019e2a444d082fb036e3232668c5c30b8a332c668809d013215242f14cd18ac60b641dc831f87ee00d401b831f10ed0fde19e83f6999f074417d4ccd8d761862550c2d907022a82665c8bb1106332619e8150998f027404c85e2998b0e143a0826d06b5330e1e683cb13413306355886c985f0b7c6174cbf877232da0bdc17b197b32f4490435f86b60d7c1738132997b23d44868c09079228cc1038918997312dc2824cb786fa2b3a652c8ad002200540098818848f166450e417b848e05ec6528bf9152d32960bd8247196e0cf46524bab8b322eaa652c17b048e329465bc3fd11fd32960bd8247194a0ff4658c84b117e32c2652c3fd1825327e0b88126982722fc443884b194928a64ae86e312c10ff62c58a9682f732dc485833d145232dc4858563048e0ff40bd437f830602c4099417b952e0e0c16c82f901820dfc4b28c1312f62ef446b88630b0a167429a85390f0e1514219879f06ba255c64f80ab030605ec06a804502210ff65148cb712160ff41234ca1831205fc0884ba78bca18cc30343fd87062a5c5de87410b0a16741c18965182625ec16c88d7113e218c5ab837f05f207443c3878b01821e7c3e585350a721514204843312ae193c65c80d51942011423183fd174d32e605580af06c21cec14d8caa996f28a412383b9196e302465c4cbb8026200265cc75f0b8617145de886f1066229c63bc383152e1d042ce82d916ae0d6c3ae827718ed32de19e8ca6996b02ac06a4ca78ac62a5c2c28ca7196229e653c883a9847308c06a4cb39176211c2b1833d19630b641c18a97177a0d743af859d0b8a327a622c59d188932be00180d4995b13d42f04cab8cd2092a654c4330c35329e16c83831176304c4618ca70a8a154465188b6994f025c04e82f9018214e42048433116e193c2334ca5952e16745de83cb079a0b641c18b5706fe327c0e889bd0f160d844d087cb0b86092c3c2875a994710cc2984ca196ae0dfc0e889b2993f0b641bf82f90eee02ac64ec7b30265326e00180070a2532660bf85dc98f319b41254a29848e191e2cc8a96899b170c63c4247848e13344908839115a247c32389130b5228a264bc91d0dc6246242cc0cd02251dbe3a8874f0da22712323c91f115621cc41b88f506a215241dc88590c8a1d743af84df0b8a302432381d303b6031c37c8918818f15243c789a118ca3234290851f0836104c3c180c70ed9))) (q (q (ReplayFast.packedGroup 6 0xa442e810910a20c341ba801f106a00bc3468a651acd007e007800b001a202c0358839005600b418683751b4220f46de882b104e007c6cc83e707d20b0c15f8207062e1cdc18e86250c4605f46e4884109ba057425a87cc8213003c006800b1b4236f46df83e90212207c44e800f001a002c2ae8d70841f0b8c286873a821336f46d08dbf07ce00a4321810910820a4c42a8849082e182430181b7043a179410782cb0f7e1f4a42acdbf0212190c6de8da107ce09bc4f68854909336f46d08dbf07ce042442082930c860fa4014882b003e37140ae89bd0fa22d9c1658849043a31ca420c83d001e00340058dbd1b4201ac41c8a330ffe1d046e341098c8636f46d0883d113a15146df83e907ce01ac4158827003e09cc084815d096a1e1c3c187b710820c7418b817d0e6e0b8c1708771081a181c0f08221057e119c23184cf0f1d21064158109096a007c6de8da1113a15146df83e704e60fa40ae89bd0fa2190c014829316ce0b2c424821f08323222084cdbd1b4220f4007800d001622742a28dbf07ce09cc32183e900d620e4015802d1b92371420b84af0d52119c412821f1b8620d4185884106920b7c407810906313716007800d001636fc6e48dbd1b420fa41f38dc516ce21826e4c83d001e00340058dbd1b4201ac41c8a330ffe1d0c6e3cdc310492d9e0d78293005600b40358839061600a4415801f137a1f44165821b16ce0d3a6e2c6431b7a368441e889d0a8a36fc1f4882b104e007c20c85270a3e056439c850d0a1631743c38317036e1dc26dfc06b107200ac0168dbe98df178c26884fe906310644dc87350a4500a66d0883d1b7a01ac41c802b005200b46e2837507ce0fa415e82c9034606c441a88310692047411b80f303fa0c725acc5990e852276005800d001e01ac41c883d16b20b7c3ff8dc3104a31bc2c2889d0b3221226e2c06b107200ac016830c9b8700ac0168dc1873a0c32637c06b107200ac0168c6e9b7f0dd41864db98826147a5acc06b107220f4015800f001a002c0168db907661ffc1868375073a20945ac8742970f2e1c1864db99b7236f6197883c9b7716443a14db9907a0c64079806b107200ac014800f001a002c016830d06ea0fa40d1811f1ae136de28485910a4136d61648da389fa1c5a61fc389187d363e1c482f7164309bc1f34b1780ba0e2c17c83ed02c22c841654a31871621960d783e880d7368c4188b67109201ac58b886480d7368c418806b01fe00a4015811f031e064c0d18b67109220f4191800f001a002c43283bf1b1e1ffc518836c9af7156c29b406b9b4620c4007800d001601ac6bd4b17907a0efc6d18323176e1d745158db5107a0c8c16b8bb9077e368c4158827003e30544d080c918ca0e2417c406b907a21941df8da305ae0c8c4158827003e01ac6da8bb70ebe1d7451585d517720fa44d0838918c901ae41e8865077e01ac0d98da3162e20c26dac2d71056209c2a289c7176e1d745158c149b670b5c5584db18f6e078a6d7c4db0c4136b62cc8a8e962f0b5c191802b00522c5c08f42af855e1a0a6d5c25b0d1536a615c83dc9b4f0e341f34c69871631a254fc32307662a7a6d2c585151d368e007800d001620f41758105069a0b5c1918029005a06c46d0831707d607f415e82371002081c42a4da1907a0efc4324d9f8d3e1d1a6cecc8d1341366e379878e9b3318ec42a43d187a20c640c5875e9b2f12c439f4d95815604c26c9c39319e936461e880f7063100be017802d0ca6186a3edc7770fb5363e1e4882b104e007c526875d1456318a6c6c6a91b17168439f4d8987e61212637ca9906192ed61db8c6e949b0f345da46e98dd229326c3c3eb02b60f9a6c2c71707c2178a6c1c6e90b861d6a6c0c1d7191935fe1608bb90e2935f61c187409abb35742be4d7b90c22d9e2ad8b669af3077c1c482f69aef0f3c5dc875c9aeb096c3414b59801e003400585850b322d644304d738b5214e26b8c1b1101d35be2dd8be09adb0efc18b4d6b8e7e35a639d85fb0a3d2d265a4875c9acf1d044124d658c8a07743024d6398ae1ed40f04d618bd217ac3b54885811e114a0c8c2c91109048e0938123032206ca6afc41b082626ca6aec4e90b0106560ca81b29ab71aac1c787469653077c5944d598d7e1af40394d578c7a18926aac3a3074a01ca4f8c74f0e9a0e8c1d289f094e71d3c3a6861502ee29ca6a9c39f07422ddc03984c70e99354609e85809a9f0db4140837285330a640df8248977f0db41b882b1177d35360fa86149a970b2432587169a930c6469683bd0f1d351e3028d458e6e0bda6a1c4a5009126c60eb89b09a830e4c69fc6ab0e8134f62f58d3985b61cea69ac5e50c5a1b8c69a86209a6f00e469c4d358dc61d6c26d8d3700721d7469a818d0c5a179434f8d0b0f321fbc30184db1a770fc42244d39937a34c269bc6e30c5a179434f871308ae180a69ac29f15f534ce39d8319062e17bc07a80f71349040e0cb81029a63136c697c18d134134b618c829f063534ae0618d2985ba0be250fc5350a6e05dc50f4d27931234964c189bb8bda26ea691c42f19ad348600980150079171e2e38a4e812f027404b8467116d347e2e3875a9a3b14242b64d1b86b634660dc8269049506f60de81e29a2f03243b8466586b619943ae4d15866e2a32689c0f90631344623484010871) (ReplayFast.packedGroup 6 0x10cc52a88b1163e2bd42a147458a6a0c342c28744970f1fcc4628e8b03ea3a4c2968b869d271fcc4628e8b03ea232430b862b0ca6195446888b909fa1c4c748c6e311b13a3e2ad80ec9d1722a4745863b11913a361df8dc69d1722a404a8829119222c410383311d1e189431387410e7e1cdc745859d0b3e0c6c18b89bd03123a3446c4e8f91620cc41038867012a20a446c873f176e1d042ce859f1d1626f4746875b0eba0f3c6984e8d90ce025437c86f713413a2e13a827104453a260e481fa9d0f0e743aa47db8fb60e5a51fca3f08e93a162c28599117a03a429c4e8384ba1a0a740c5450a922cec70088bc9cff03a41864e7d8abe14d273dc55d08e92b2e1d98aca9cf3319428f47f38fe6236273bc3e907da0a541654e758c5e27b2739c1e10f6a39c63f4844897632ec428f4e6f85ae0c6a736ca331169394e2f58e529bcf379c37f4e6b8d1e1c4a229c4530d052b6631f8ad89cd31be43ae829f1cb134fe1c28d3e9cb7020c04080850b7616fc60e8e5b0af9399e139827907d9399625a84af0bc5398e13882ca9cc31dc42e28792995b170c6564e5f8b8a39761e1875e9cb7126c2294e598bca188a72bc60506ea073c18347f38fe6388a61bc6a30f052d162f2863315d51fce4648081010602144588b39183a2d1436c87f311520cac1df83dd0dc61bb410388d1119a1ad434086830936114c6e38a33115a289445a4b4591620efc05280a311aa2d1472b869f186e234272bc7f31152395c4688ae70c81395e4588b45077e02940518c3794ee2c2a5a2c8d511621fcc454832b077e219c04a88290d1a1cfc3a08bb714de28ac0b1859d0baa0e3c61b83ea94f7028c04f823f038e08f23f9c8b1168a234471186d9065e0efc433809510522cec46485e50c5e1bdc37c86ed119a395c32b88b90fe623545608bb714de1e3c6ea838f07221e0a3f9c081010602144588b39183a1ad434086830936114c53d857c88a702040328453002e09740a344538106019c3f9814504bd101620284529caf029405187310e5a1ad43b24e558d6a1d32729c1b70c09394637587169c9f05741f44e4d8ace19ba725c25f1c931c243414e47872239162d187429c870e3c3a0827307d939062d084150a3d02e6050809f00ca049c09280b901e138fe197831c9b7f0b046df4e3d9ad6107271dc3b114ed2f363758bcc9c7337441f44cf5871e33d271bc6a70e8209c438a4e3583de0c32719c3c1148538c60e0873a9c5f232457888d89c5b0df43a04e2b871e0f9a714c4d109be1c4a713c49b0af5389637589a09c4729c44584e2188fa15ea70fc0cf11492a363af875b0f060f041e18d9a94af0cfc54680cf14ad387613983e6966b16a459a4e1b828a0dc270cc79f01a5385e354873e9c2b164c39f4e138d2a1812708ca951179198e2b586630eb5383e3fc84fe9c1b164439f4e0b8b322a2a704c1450b01381e10c823a9c0b269c6524ccf85b6333a701c3cf0dd61d82087c347008a043a59ec33d1679380607485349bff01fc3e0820c9bfb1af4215868109da101a6fdc37d124537e61ce836a9bef1a3c3374adf8a9a2b7a6fac923128e2d4c4a04df382ea2a0400c80ee9be309743444de986160c1c0b98de89bdf0c1c6f6c399073601ca6f5c30b060e185430b8173098e37a614580729bcf1e6440e4d07852a341a6f2c36d06e605dc14080729bc713240bb8072989f143c6274de18b7e1524597851f0836106468e875f099a176c0c282a3135930361cf874e8ae315c42b5818502ae30326efc7510e9a0e8451b4ddd8d820e943a84ddb8a7218441864ac18d522b026eccc450bb6177427a815b0f99375e4588013002200544224dd58e86374e2ea83e89ba31d74515802b052e2682418c54d1061373e07483089b9b009c01286089b97018c40a86ac9b93229400980150022203a6e3c2d706460c5a6e2c1af0b3617726e1c46f150136fe16387cc93e31d541ba83ec8017002c4f84d538016354a6aac00b1aa934860058d209433002c50c4d59801635625e1c00b178529ce0058a72943f002c50f43d980160f623b7c00b0edd319e0058c6697eb002c5fa4a8380162a0a5f8c00b17e130160058c048113002c0444bef80162fba043c00b010d00f6005803c8117002c045403f801600fa020c00b00812dde0058b7694a3002c52849c1801627025e3c00b178d2dbe0058b6e950b002c5424a37801628da4e2c00b138927ae00589ea80e7002c03946c180161b024e1c00b1385323e06781b1108220b40898c8f0efa012a6dec17702d60dba6d0c55f01d936662af811e9ae312e424e4d6786720be2697c345159d32260b4814698e709fc12f4b9f8a9214825b3c6cd0e9d2c0e1948b0294cb13446974747871a1d1a4d8c41b082626c244ec755173e14e2424c5e510a2212442e889c909327b44368848913b282c4d0822304e626f242ec20518fe188a42ac181021921460ed884983a626ca420c1d705b60bea41ec6ab10730e3c3a048358f06012c0d58112905b0e240ef82fe90570e442ca8742855f34d400e4213855e084a413c1470af90abe15b82ae88c71dac023844308c504261e187cc80d71c04340402f8af600b62778680805705fc0c0875e80531a344d3401f85ba1cea006c29f0019003e0e081b705ed003614983e6801720b4015800f001a002c016806b1072)) (q (ReplayFast.packedGroup 6 0x5c60b885349c27179c7094e6d80ca35543a78e2f85120c32711c06503ea353430b84c71bd1387e1df898c93230cbc4c84ded80ca37b2703c28702ee0eb26fec3b3132137de03286c10d0537860328073138a123c2bd4cbb80ca005465d4c4b80ca35543628b82979306845e444218842312c2f04465888a13d42324ddd8b4e16026cac3bf0ec1355e34486810566097a6a1c0650026004400a87fe9a6301942d685af1aaa2f0a690c0651bba1d3267bc0650866328c30986171512132414480729983081c6ab44978036125c1304cb7826e15f2639cb2f0b0e14243718de0919b065c4664c6783422cea5a5c54d0c862d2a62cc15f137931562f38abb0d2a2a4c37a86051582058c13a8c3f937a17144d04c1d876228ba5f1c13d06e12d3e504891c967f1bb448d4b3b833215f259ac5ed0cdd2ca61c78afd858e0f9a53dc2990f4a1e0a4c8c37d05be28747168cf714660d741ad84b502ae1a443c1800d037e26420c3c56f0ad6061c6ca4a6583fa3962080c101010d295e0ce80be9483138465c4a0b81f6021a500c703123224844eccd3512392746143836a936b1e0c3d2824893631d7c3ad856b0546136454348d9921e0b7c48648d5927a077447c48d180da16e2466c0bd028d232619683b3196d231603280111a4122f62f28b4e9173142c0eb89b4916b0eac2c1857b02d622c626285b891530194009801500222092452c2b700cf0194033486d85d620a20a8c2eb02a1219e3308be290a31a64594470780ca059c03947058e0a0244383482984362b0a3f9c54f14ad1d1601288508a8f00944d844e78c762baa244c037141511e62448dfc880b214c57e43358bce37da11fc335187d08f62a38c54838718cc43641918c663302081c09d14c902e601c8d30814b0fcc6a140a384da070a050c4e70809027e0e48c72812b02f4081408580ca004c00880151015020e0328a4080cf004c63340658322019c45c87f3118a019431586550ca222a460488d111920b2459f88b1040e088c0e78619081210cc23780b88103166c290406580ce22e40328081117a157404a4081810a020c0408191194a22c419182d70e8a235403388b90fe623142198b3513a2185a04ac191069a2294042808301023294458832300ca151416b87f3118a028c04f80cf15da073c30b823f0812025445440658fe6231403388b91402029404f847b081202e44588085010602040c88ca5064611e416b80a30142019411e834d0a82047c06080f105f6005c0e78e06817302140418081032232944588323117a1524454834b012a02e470f47458e8a1a3441488bd0b320214041808103223a4211ec7f3118a019c45c86550146027c041823d14f60862414c06711721fcc52588c4812b021404180810322329443380951052148c29387390b2e166c62c82fa8323064445a8343115122d60c8832100ce22e43f988c50146027c0fa8655047d22b61e48a3283231fcc4628067117222c459d88b511aa22b431586550ca222a446888c905922cfc0c848ad91621fcc46288d911922a9446688ad1a9a22a445a88d5167622c43aa88d911920e741df82071cd922d64588c1d0fe6231403388b90e8a1a3445a8d4d0c2622a42048433117a166428f873911b223241038d6c916b1d143468b3b0fe6231403388b90ca2234474288cd13b238ba0c8c75506ea0e740c888b4983b155474088a4967f1a344568b3f0e292dbe00b81ef16dd2b9e1c68b0280d30304293406780ce01a474580a5014623643b2872f0db2388a229c7d71341019e46c80691d16019c0418081010a2b9c59d8755073a22d45358b2d0b7616fc36c8c1d0af615f45ae840308a52b9e3f988c500d2020c0408085194a2b9c32988a9119222c41df8c3d840e371a573c7f3118a01a47458615039e2cec3aa88b106ea2c0a034c069187a2b9c59a8e118ece1d32573c55111a2235446c8ae711a21d1435386a511b213f40338409012a20a4324875d07823614708859f1a6e1182034c069119a234474288d5187a1d9c59d874c80d3020c0428067187a01a422a84370e12267a748ca8f194926fe0d489be987b30f446c4e858d221d1272dc7430bba09e4728c02b1bb130f63468e8b115a234446684fd0c9230f2724c2f705fe389616e80d49c0b341c72849d98106021446c87090d06396c340406791921fcc46280670c263a2c468864909fa22b4466868d13b122b63f988c50d1a1aec71240678fe6231470288d10ca622a403383311161019e70288d11d161fcc46288c90aa2194c4548b3b0c5639244568619039e3a444588207044a236403387371ad9019e56288cd0fe6231430c81ef0106019c31186250db2116c341868104be396c2ed8e8511aa0e746654e918fe623147458619039e22940228225040e22c2724ce051c9222c2076c01701d927464e885389d171fcc462868d0d8a3892724c7f3118a234446486531152081c16b8d6d11b138963a288d49c0b154427e870d1676381434688d90ece1d3446a86910d4a1a9c466870d1676020c04080851c2216ec2df8c1d0af6396c7244e119b06219c04a882916f217843ad89bd00563892702c4fd0c561c4c74888c88e8b1d147084b8785b227e258fc5c3149d1d16042808301021d147024af581d229561a4830a8e8b2e1c3a28b1b0a611d163f988c51d1607d45c38745010a) (q (ReplayFast.packedGroup 6 0x91c4a34a61930e3c9c4c7482f94c220ba7bfc9890d2226327bec08f16ba3d02572c2d915c93dee56189468d0b00e43428acd111d2ba657483d69ef31d9439786589eef2d74201808a91ab23544874b3f967e24627bac935065224827b9c9431afa24727b8c9871edf1bb44c04f6d9ece2c2a7b5c941127a2ab44a14f6986920c227b3c46d097e141257cc97b1312179c57c4f65802200727b1cf11012e1d7c01a897b12ca262430388511b8a075c3c18c570ed602a42914aa98ebe2aa449a4f6182d223327afc0bb1e7d3d7654a895a983b18ac60e49db92f2261c4ed898a97032e043a04f5b92a215344af4f5988da12fc21f4f57897e1cba794c06f00e20eb2041cf0d18ce004c0418f531e9a3ca27a9c60f1ea53d561c689169e9707ac1464f2981062ba677583650eaa3c345ae8f290af5020e7868c6700262ba430780829e632e047a5897895d33d340468ae90036005c77581471e7e01bc79d843895d33c3400d8ae91e62183c7a98013028606842bf8b5d0926097421b86830ca21c227a9c2b51ea3095c0e64f3195d210241d58f310af53d2e4c3868f13153cc6798875506ca16027a1c97b13122ab44c64f318c560ec46f88f3095d33c347a1846908de2ba43078f4b16ba3d3400981a11e9a004c0ce85429e9f24e468a88e09e9b0ae415886829e9715ec0d080838026020c15881cc9e93242c490833d1e8f242c4c189cd12692ba600d843d075601bc5744f219e223c827a2c54912c93c863038f2112f53d0e00d843700de12e4574cae91e8306840cc857e95d3005c5744f3f82ce051a79ecac312893cee237853494bb0b6452e4c8b927e322c48c4f399316261c484893313023cde36d8f358bda139a799c59912b53cc62dd8f2f8ebe2f92796c21703993cae3038867123607744824f298c56102460ecc1d17c93c9e4fb89809e4b1d747908f1f004a219c4658893141a246a5f2cbe5131d3c8e78f875c9e433c443ae86071e3f25d437689729e3b263c787896495f32be44904f179e2e263a78dc60712f52be64858af912f53c6616a8b0a9e2f242c4bd8bed1aca248278ac979130224245a3891e9e2726344bf8ac513093c465af89750bda25ca787c5990a3d3c36048808f07b93c2e183830d069203ba784c5e70c0d3c1e4928931125e18dc4964f0585ae2732781c98b130e2ab44bc4f01874201ca77fca170af53bf609e817306e1372600880150db21bb441089c11dfa09540398e8102dd0f560378015002205ac1ea8dc91bca1ffa6e4c5851439289e50e87fe87ab0f54763806d02ee05ac1b8826100de37941d88585002a1cfc3ae875f0d1a1b642dd8681093a01bc09e857d07ba37920b7c13d0afa16ec2e7853f0a76375c0b78a2706d905be008803b06ea37b40b78173194a14d408f82d710c234546e44a27944e3b1a77ec25504b6097403784931dfa3bec34086bd09921b042c08143028a3b1c00a808511520abe15788089dfb124c12a85cd1dfa272c75b4efd8926095412e8a1b0b9a13b40a28eb7011613142034efb80e6124c5f74ef99bda2f8a77bc62f1cb13bd61e283c71341069e0d385dd03160442779c2051de31bc43114ec780263b1a777c419155e22e64f789c70a4e22e428f4b6787462d9a776c2df061a0e744a34eeb9aba2d742c04ee98b521dbc3a686bb143205a40b98ee79aba16045ae85389dcb1cbc39482a704fa194c16a4ee38ca6388a770c55b1c013b7e2ad8ed701d214d42628b771aaa3b760f8830e9db71f741e94ed98686310276bc0e91af53b5627e8d4a9da71a343a64ed182860212767c7d51ced26a60d8838d135239da645cc8b11d53b3634889a69d930e341f4485990b23b22765c2ab0e5d3b260d084ef05723b1e00880151045216627781a10572004a0d5c1ab10b13b163db87869d870dd45024ec18936355a325c64b12052cde1a38b369d7f07dc6f4861895ab152456a4d9b8dea366a75ec39d1d0e0c240728a369d7716442b74eb98e4a1c841464eb78afa15ec09e8da7892601ca506c38d1b4e0fa44d38a8f04e637440ae8a0c97830e7c5e04eb5868a0cbc46f4eb3868a23b2756ca851d5a3ac63a7874d0b623552757c7510e9a3ab63658d5493230ecc4c8425984b2004a755c3b906b53aa61b8819902913a9e3aa8ea587423a8e1cf80729d431d443a683a114313a7e23f87cc9d3b0e7c5bb4aff860e2bfc1864a878eba28ac5434e1d84f23872590c27516410cae19582e103fe35b274dc14900e606641cf8e9984a20daa74bc7010e06004274ace95120218ec4b94e958c5e19144814de392f21914484406580ca378a6f2c0651bc937a60328de89bdf01946f74ddf80ca377a6f5c0651bd5002e032800a9aa701946a94d5580ca355250cc065143135660328d58978701945e14a7380ca29ca50fc065143d0f6603283d88edf01943b74bf580ca2fd2541c06515052fc60328bf0980b01946024bef80ca2fba009c065002500460328010802b019400a4b7780ca2dda528c06514a1270603289c0978f01945e34b5b80ca2d6a542c065150928de0328a36938b01944e249eb80ca27aa027c065009d0146032805080e7019403946c180ca1b024e1c06513853a4e285850d13493a4631781df13da09e417b4e8b8bca18bc3014e858d6a1a1a342c893112e222c35986849d0301942d585a700e5) (ReplayFast.packedGroup 6 0x1c040098823104a20043ff8fcf06fa0d0c1dc8dd49edb29243974ad384c62b4c7e3865700de01c425c8fcb0b0219ac5f380171d2e1a1c12f809105a23db2600c66b092602345a2857d033e02fc6008f18968b04dc0a08c0100e52b4e32e846908de2b4c33583ab0a6a173c2be8167119a150a569c26315a61b643818e970e02004c65d80851bae2d144044ad384c619742378fdd085e14d47c78ca50b7612645694fdd87561a027edcac30eb6251a46acac311a93f3e3818ec714d6350a569c6831f9e09647eb824f15a622a27ebc07304be03840444fcf81d6038c0398c71104629ac3ff4ca58af63f442c04ad3802232ec6a18ca515a6202246ac93d11f223545d3893e9f4715f47c7870701763006638808696c33d7c1864ad386fa222246ccb6111b121661e4892684c721647db8fcf180211bc7eb843d00e20eac2c0806f17ce005c1318657010608540cd85cd1f461d3438d8ad29fb3235c431889f12f6251c4c1890b126a259416f820706621cec303850b1572396418b81d30eda137477a4fd79dd633247e8c19b1ebd300642c8fb71f9e16ec65e85810eaa04a41ba8be1128e24d416f8c009edf219c7b7875a90b32164797c5bb081218ac5f28f2f1f922ff41e48fd09fab25144c0898712663f4e37689aa9fa33f4449e4bfd97fa24aa7e8c86712812ff64978bfd17bd3f3e2bd8c6707553f361dc893c90b322d47e5865710b23c827e5ccbd087213142bd4fc9877225127dfc3b912813eee0ee891e9f6f16a453f4fa38022051a42ccc670b0a2162790c945121224cc19883b31f19319e2bd8f8f011e2d72569c725057522165ac895e90b33b2c3a18a9316d91c9e39386e30dba25f2393c97f0dda2612041c3d701062b4c63389c5073e1dbc3b3888507ae3c8442c8ad30c1e020c63389c5073e3e8c00a8401080617343934c67910a2b4c216842707ae100c04184c51f6e319a7d1c2b105560a32633c585076216e409e85830b763e8a393c58306d20d94146872718cd3ede5698083098a0f5c4428403085a194c30783b10b7204f40ba85831c7616ec3af8f489f27160c0b585b895a70f5c4428ad31e43100c3448f4d133e0da42c181a11f252b4e0418ad307ae3c844e2839f0ece1d3a790c08315a61614204862b1f5d2b4e442840307ae020c5698e811ea63c827d2c92b0652245a790c08315a616a442c87651f7e0f72569c88508060f5c0418ad3138a3c847a9c2550d113c8656983d701062714262843f08de22142008409073e18ac7db83b105620aac790828c95a72b4c45a4f21839e3c82633ceb9051a2cec38f8c1d89e20052569c8850812068460e8f4d133e1c0400a488587ae020c2628dc31f4a14bc7408fbb1f8e319c2198fab110a0f5c04184c501223d4c0448145017e14fc5694c6781063e942628fbb1f8e0f5c20485a91d0216147d58c66962b25ec4c68b15131d3f1e329865708713eee7dd8fa51f8e10cc32f4859834221627e3cfbb0cb53f166048f870eba1d7c515873f0e862cfc1ca8f050b8a3f0a782c97d120a3c144974fc393ee1a6c7e0c6f508093d2649a892105ae3d227ddc0831f4a16a47dd84331b861d947df88859f6e22141ee4fbf81223d9c59d4fbd8c0e202204ac0950a853eee04184c5087211b46888fa50b52370c3b28b3b1f6d3ee6344868309321b643ae8ec69f6f0f740ce81a10a853ebe78883da9f4b020c6e183d714fe2a0430784690caa19447d24fab9e9a0954341868909321c227d2ca7f1f563ebc7a68fa51f6e126434483690b053ede7a685431f6b06744624faf9f5e3ece4e2839f1f631d9c3b74faf8b0a3e6c79c4fad925e1a444984f9b951e3e6a7d5c4c51f2e16e47d4c76700153e9e4e2839f0edd2b8636d8ae09f4b15cc34084ef0e11370e2948dc29f471d7c4ab8b0513193e862e680129f3f3e5c2dc4f9d927225940a889129f33257c7cc89649f372474545891a9f3327dc4ae4f9782ea05dc1864f95839a02227c9c4ef00293e364a2893313021d8c4844ecb943a24f2633cf310e7e3c0a59dc2b91d952ba62a188cd0b052166047819916ba160a1edcf310e7e276a041c3b101062ba41ed88590c1e3d3459d842d18ce3e342748f7c9f1b3d344e78eb70afa022c12a83650d060a3438f870896772ba442c8f4d07b6020c1d88b3b034213a47c684271ef93e3659d81a107b62ba47a6808307623e147c94b3b95d221647a683db01060ec471389cf0af62cec04588231f0a19440428a09003938ee6f6830c90b3216463383db1c763e342748ae901060ec47ca84251ef93e5663383b1197a3e4e7ca84ef002a3e4a71dc3db15d2020c71389cf1d6e09543418e3b104521661ed8ae907620eac2bd8f9514ee21627cac68706d216021edcc6707b62ba27c9c0111ef90f6e7a683da9f170ec47c54f91807a150a5e9cbd300213e067c28f81086d3e3e2bd857d197a3d7c79d4f8d9e9a2ba2595c947165624827c0c0711aad3df6517882295d3020c574860f07ae3e047be4f8b8ebe208a7becf7d07b93e0604882b105562d74704858101120d9409e842b1f0113a600884e91c113e264e78f770af53e1e4c3893313022d4c4844baf8e8616645d746379312263c4ab898d0c6e260a705c98f13122594705898c9beb24fc6fa88f89f0b12e420184369f0724fc37189429f030a340394f2792ca))))) (q (q (q (ReplayFast.packedGroup 6 0x370c7ff8fa29bfb26044c586e31659370e7a7830d05023c1c3418a99161b1b647f249db9b8616143078469086619547cf8f3d13b616ec6fe49db8a8603cc46c8c0913b6400c47c893f161a248a801ca97124224643718258a0033ffc79e4f9f898a3e7a7ffc7430aff0df41c6890e878b139c49140338afe03ec019874d0eaa18ac1e284351aaa1d9c776c6531fcd0f161e2860f1f0a10dc3b3865316ea3ffc7764ff392720ee47cc4eed9306242c1a18ca5126a321c77689cc9f833e0c7f98fc111f13fce0a888f507723b627e0c923077e3b622bfc0fb006615fc3298e10969309045a4457f8e9a1d541e283750c1e197c38d8bdb0d0612e47c282811aaa2fd40b98cc91586251c487855b11c23cb45ec43c58ca21d9a019c0fb0c5600cc2bf86510ca63fcc20483c51fce3b8480088e317fe24fc4c0897d125a253c48188eb07920b7c67e8cc5181626ac1e88a2b09f23f02800c409078a3ff43768b2d1be90f1646b8863113e251c4c789831216255c49a8ac31dc20cc42a8820705be23cc4e68045166e0f1c1e28465044e119c4d08cfd04de13e44de4ff381f615fc32986510066183c7f98f851fff2afc5008b251ffb25044828c35125d3fce2048f7b131e25942a485990a4e3fcc3a14ffb877224da7fcc8850dda26045ac895c910b22144c34fbf8b762d863ad875f1f7e1bb43c6457f8afe00cc07d8b611e0e3d3a7fbcfdb1c153fd65d689309e0f1c9c7ea875d077e3c1a7f9c37501820c327a7c8d710c6251c4c68f4f131d2d8631586551fc21c9c50b8b611fcf2b0c6fa4b6188d211bc307857d1ec22d827f0c98d1312260c4858f3712693f6e3938efe9f07250c0a8891c9f0325040a8891a990f321c4a34d5d928a166449c478d877224fa2bfc033011e2d7433543ad8f1a1e4a019c3ad01f600bc2bf8032875b03ec01780330c1e3d9c329808d042e19ac3b283ad0cfe3fcc0a081cd010d15fe7b3857f1a871d941d6457f8db21c0c6a18b2d1d8d0eb6772868284b305442bf40bd9e5a1d72019c03301f6183c05e865f075a10d4017825891430e0c2bfc9ab121909667f0857f04b214ec008853506b2038445080730cfe0ab4146457f9fc215f412c8011027615fa12cc2591fe900be24c802e986b0b7c1988c3497a32c543ad40bd817a12645e840bd81f610c432a8fe10066183c05e85bb1aba37f67bd8ac31f063f6a6aec307061a0d3c07280db00e63f9c1278f94817b10c47f0846908de183c2be8543017a00f412cc2591f2900b624c802c97a70ce4506457f80e6093c166828c875b3e1421b8f810d021a241ac806f002e15fc047870880673ca407d860f0bf210243158dfd0cbe10dc1d48f2906ea19847f08d5d01c62954185853511c60c8429d857d17a605a414783ad04ca0a0434186d9105e3f9404b87410e8612d42cf878b137a204c356803317c2251c7a7c991126900ce01980970ba6375405c818d08c226846c189569abb32246ae8f4e9feb02247f34dfd9e5203ec307846f08d210cc32a8f211fc23d842e683a906ea3d3c29f801106b215e405f80db17fe2d646fe4f618afa3d842a14fe1811e3f847f9c5cf0af93d3e7ca825905023d3a7cac683114a3e543844ff186c23fbe1ad818502653fb6028834d046d3fae38b82730e25092e1b0835d0536092a7f3c0131a8622a46eb801d01261f7c4c8411d869604727ebc01311523c3c4304fb780da04ec7a7c08904bd37f645d884712c2249c6fe89389c973d3c4874be79d8a0782157c52302c2147a07dc2af1f6e03ec7084891869e22422bfc14704b213bc2bf48a186b2124c46a8683049e3f5a1acc68105661a22157c8a10b9e03ec1ac8659055e228258aca010dc624c45918942940324fc591892c855f1734157846f17ce10bc204862b140214d47408573049e1a22500c5cd055e2c5450042af80220aba58ac5bb049e1a0c36c875b12f6334c58a42af9152021400982af1d8d280603980e701d603840608e4b11b22802725c0131c95280604488d517e6073c75a82fb123e280448b4be794fe10f41d5806f00e216045f380171aad3c0e10881cc98cf004445480850026202400e869f1d15228607d835918ce196445a842f08de3c0c2c2852f1d023f9c4508fa29fd307940e64fe783e20c341ba82810d061b643a18fe5928a2cb44c74fe3836636627f0c08d0e122d127d1c98b1302263c7c7cfc914113c0e2bd84990a6a3e3c7d1808d0e1122864ed88a1161224f24edc943152e24721edcf310e823c0a1acc0fb081218ac4ed83db06b211bc32c4fdf9dd62f927eec92b1a6a24c27e7c30904620c327b6c5bb1e863bae393875a93b716147d743db9e6210243158f1107b6276c3018f3298cf03ec32d435998ce3bac7e8853484c713ac5ae40fb84c603ec7db8f6d1f8e195c03784b908763f2c2c08ca50cd61d542dd812917ce33241ba8e970d0e09042ad835914d623844918eb503620efc1f44359928e24d416f83b306b13db6131865d08de03ec7db8e550eaa1c6c7ee842f199235540b983a7050237da796c3bf12452b4e1c1836091ab096434140fb84c6102456984c514fe14bc74084391f8e11b47e7808d1eda3f7c2bb867f11aa3cb404380bf112203ec1a74f2d83d63cb27efcfdf010e05042c1819f833e02fa7efc2530d113db63b28f6c9f9f1d947b687031d2e) (ReplayFast.packedGroup 6 0x14c03985cd002a0934167828d06ea37b40788f67032a1cbc29d853f023e1b643ad8fd6805f19ac01783590029049e09380330106095c0b7819f039505be0418033024e095c21d85bb039605bc7e384b91c122dcc2c0416f8396020c019812704ae10ec0b784650cba11b4131443b9be215e44424263881210ec25c8ea5087615e41b9825504b619fc039817304c6300427441cb824e00cc0418b91039522963c78bbd0f0522368008efa8397095c0938033010622320cfc43b097210ec2bc88850b760dcc12a825b00e605cc0e5819f09d1072e405801d15e2208a0b7c60f04ae049c019808302de223412e81cb039922362dd888d0af20db20b7c257024e00cc041843b097215e4442843b0af205ba21dc58106ce1a22154cfa90af222140b7c02f06e6095412d816f00e5095e0938033010615ec2be8eb70972126412a82571f8e0dac12a8143139e0a1c7ca425784ae119409380331d6e09542be81430af61264041840906d6273c1438263180a2fcc0094263903220244058b471001095e09380330af612642be81431d6e095434188a50c1e273c791808910463ee41df8844824f0aa47c481270066020c13183550b0219ac12b8dc90cae10ec3aa8d5306ce1c6c3928e1f1f41114e59f82a31e2a1bb444986af0786114a78ac88f06720f0c3c784050f9e06bc73b4e1f84220aea6e4c2630b76049c23284090c562be4788875b200e2cfc30381dd15c3240c376890484af00cc13183550cd63e240418ae106d6095c7d04ae185522b847e3807108ca00cc13183551ff21602570c12708ca098c3158f111e2e16ec20487f284c70aa40198f89024e020c7e5857b1b9211b4131825106d60e7c1428b0a8fe73c448038f2b1c3e181a1edc52d1e2a219c79b42a9824e00cc7c4808308123db420483db1b91049e0198465081218ac3078f89002e2b84329865100a60aa43aa8375073e0e845fa8dc9032a3e14078858106ce07340fe85bb06963dbc0938fd70ebe2e64562891b12be1fcc47642a98c1e3e24570865300663d441aa866b0b9a3d9c3b282a89ff304f41d74ff79ff21d6a7ebc921126a259447982d71a293d462bd8dc916ba3c8c04882169e273d9c1544ae180663e242328e110c1e2b846938dc906aa19ac78985cd1ea13c4e10885cd00cd37262bd857d097204f40394d278c563c8c0fe8dc91e26343c6934dc9932a3724393875d173228847dec3bf125d372646b8863113e260c4908989131e37245104ae18c1e18ac32f84311f7a16ec7758ae09f7b15ec2be8b5d027a024403982171e453e260198f890b760d54704880b10422c944114fbb8b763b1c7bbca6f1bad2236704888d0d013cde4ba891b120a24bc0ee8b0287b709441b58375073e0f6a791c25103993a664bd890b168e2482115c22b0575387e7dd890899bf337c3c94dc99b923b344c64dc98eb22832633ce1f12612e661df892c94eb253c5528924878b0f144b0488584ba0dca232c0330106221423284c50a5e3a04407cded173238ea296c92b077e3c8a232c0331d0e2214204846508de14b44078cbd08723f2c6ee8e09097e16ec315865d18ce3c4453a81cf03ce3ef253ac65d0b7618ac18582331ef229d45f24c679be2202440585e50c0e073c1868b7386ce1a1c446c6d90eb6208a407c60f086a38ea232c8850a6a038c07580c11c0200cc7438083081218ac232880f097219ac2bd85bb111a0224045880b1d8e37243ad488d80662214315840901063a1c700853501d6038c0608465101e12e42bd842f00a219743358b730b9a3cda407cded00e60dac1288255200a2022232cb730c56183c21984350ca62fd46f788e31bda0994190836b04a2095440f803101261f7c4128f89101e202c40088210b7617b4022810f19f21194779888d02252dce2048b730cb210bc6338ded1d3201ca5b9c62b086610d46f6807306d60954128881f104a202c00e882109fa1b6c5b94f3783ce004c12b821105a20dac180823694ff16ec59248858066020c44284c514fe2a046f6865106da051479b4f6f8a7615ea08dc30d02360c1a77fc59912bd221677f843d094600cc743843b01063ddc70484090c563fdc32b8fd71be215ec33585bb0b9a004c12b836b06ea2f948038f6f1109401e78f875a8553004c7a88bf305521cba385c70b1e313f5e43088011016022440480310fbe209404580870bca15242cc8fd70c0e142c28687450a4e057c3a14c678112022c0438c66a00b20844338824a00739a43e64ae1931e260c4c6890b13123dfc5704f519ea2004a800c6d90eb63b1a77fc60f0066020c7bb8e091d0e3fdc3288653086e01bc03884bf1dfe15ec2e690010e162fcc04450018eca3b9478c872f2002022277fce091df637c436c8eff1045400615481cc9fef00cc74380831eee38247fb8fe59be2022c7d4c68106b21c2279bc60f0caa10c46f68e3b06d60db4383825504a22004410880b003a3cdc4224f7789720eac6f6860f06d60db471d81450e0e09541288f769f3f023c7af4f9d928e260c6e1c90b13b721d449a43c58b32262a07dc599130100ce07d803313b616a454086550ca216a42c284091f523dec7c18f9d158623e449f85490dc6147c39a83c493b700cc07d860f13b619443298a810a5e16148008585061a0dd43a18f2093b700cc2c280fb0c1e276c540852f1d02)) (q (ReplayFast.packedGroup 6 0x7dc0f78707091e202a382ce81087f07dc30c43af8ca2014c01782b31dae18ac32983af12a2241449788ed040e0f6e4e98b36875f0acc4fb83b1075e005c0a289cf1a9e10da1d7c053005e194c30c81f71d0215f42bd813d075d0ace32880530ca600bc3158705129e15441ed857d056610fa1edc92d176e3e1c48c8bbd12fa1614740873f099a099434d83db1f8910fe315802f087d1c163828c090e1724bc48d83bf1e091c164fb83b10c3221e425b843f0567156c1598530896f15f41b782871d0110fe0bd853905671614159443d938e110c244442980e22342200c54908510f6e1e784048567186443c8f870e861cfc1ba827906d60ec47e24147828e2592029c653005e014c4e7857b0afa04f41598619075f07dc0f780730916123c25b80890e15051e6d6892080a71944329802f0c56014a092cc090755014e02981470c32073c1ed81ef086e049420083ae886f160c25d8ded06070db41b882b104c104960a2816b0aee050c03981b30982049429e84070112022c385412589c6101c2a0811f06060492200c585069e3e1c3a18375061205d403980ef097629621edc61917ae0acc43c8be2875f260c4858957126a23cc1038b3687571d7459f83ab13ee231c4478853141a26021d5c8cb1126215c50689868567186443c825706d60ec47a482cd056626543ae8b3f1c3a269a166c981121224cc61e891e85673d244ca875d1f3228ac59f8e471d923c144d3802b1f85095e14383ae849b0a1c1b741478b0a18640fb8879050e0dac1d88a6107621d0c4cd8147033f2a3c490414784ae1d72041c0150286160a019c9571b462632017c3db00660eac01784c50566051c2d7843f08de344457483db00660eac01784c5087a0acc0a38583138a3d646888083073e3d4c0a1824d0cb61c142788015059a067a126c3db00660eac01784c5087a0acc0a38583028627141cf8f591a22020c3a7871b049a0daa0a3c3db00660acc45a4033805e131430784370066100c21388b1003216bc1598583028e023c0c788cd025210041ed8ae90ac2046c07888d9023a194c7d487670e9e0dd45f2cb4706ba2dce1dc8c86968f25044a3893f154a248a08ec0530239046e6aa811a916310dc01984030566160c017816b07b622c221bc437005e3ecc01784c501062d1c039813d1bc92d1e01783db098a234257bc98f13162604554cb43126510de30783db056600bc26286511f0a10dc200858302d6050c0398aa9073e1dbc391871b049a3ae2554c3db005e13143288f8505663e4a4edc8fd040e249a4cdca8f123511962f6862487b700bc2d485850106102431583db08ca196421280331f5e14fc740446587b600bc2d48e810a520acc041860f085a00cc232853f1a4e353c0a284e28a7f3d4c2bb8d4e87b700bc2d48e810a5e16ac29482b3098a1024315853f1a220f6c201842515d23d4c32e899b03e238ea4cdcbe5132a266c4ed49dd8aa225424edc981130e2a94499499b97fa0efc79247f388da072a126c24d18390f6e159802f0a52131429f85a91d02020c204862b006611947e38de5028a15dc2718f5304a22f941b5837507b514fe01785a91d0214a415984c50106183c329842d006612fc2c181450286138c12881cd042e1d940488f1289c701047c844bf8aee379221dc2810d110ace25f802f08760acc2dd858508123db421384e31dd62c144ab44e39dd62632159c4bf010600bc2ba82b3138a10ec0b7853f09c613142c2862b0fe610fc32b8f110b7610245b089651e8a147c2868fd88fe70acc21d84bf010600bc2ba89c502de14fc2dd8b610566194c041802f0aea271421d816f0a7e3e72335c9db128d14fe1cf89dc8567138c25f85bb05663bac70542b38b9a3d9c25f843b02de00bc26284e30b7205dc2ba85bb0b0a020c1598b61128e28744c742b386de0a9c1598b0a89df05fc6ec44e389c600bc2d4843b085a12fc79744e3810600bc2ba8d4f1d0112fe21d802f0ae60d640b7443b805e020c01984c50aea37920b7c5cd0b9e0052093c599124d00be09384030af6049c201801902de00bc2c0866b19121d52214c551129100be093816f080600bc797842d0b762d84211c947131e091c4b242f38eaa10a4751416f824e100c2c0813d02de10ec743802f07de102431582f30946108c21484bf06ea3c442dd899509c6235c431889f131225944bd89211e363d1449a8dc510a2075c16b87871a2e0be2271c99508da246c42b8f5b125e0efc7b18aa8897f1d540b7446d8eb61d7c3768b9885e7049c2018581027a0bcc0b7443b88560bce7518754859f16ec775416f82de049c201802f0b7610243158fdf024e100c017816f0e0a160409e866b0b76020c213842d0856197c2e68073002a0b340cf83751fee18da0b7c76502dd098e537892a84af2cfc376838d130108ae19482f315ae24920cfc24d04560a320cac32f133505be09384030b0219ac017816f027a020c1318195084601cc6f6836b049a09f412b8014832b16ec04184090c5619742e6801505a2067c1b58ded032a2f92131c12708061604335802f02de102431582630cae2be42dd87f284c7049c20185810cd600bc0b785bb081218ac32e8be50b9a00547b382d115ed095e27184ef0e5d072e537892e833f09341598f5700e5065625f8af682df04f42dd80190c1e109c21686530856) (ReplayFast.packedGroup 6 0x1c941d080730996122c0f483b106ca28bc2be41e986e60aec0a18012805b194c00e802f0c3203c4604887903f20a1c3aa8e1b005a16ec2ba824d076211b410940f19d0e07dc4e2402d805e007430c86510ca61c342fc862b03f201b414387550ede16142d487230e361004078802d1042207c40587df0126200440c8861159a2b144fb83c3099a10f2016c1f9050e01b41328879005a014c1d88f9903d20aa62bb837083d30ec46048583080e1a140418143051e06cc2a0853d0696048441781e884273c1448d41e98eba28ac59f8f050dda231c481892d11d60b5c1e88dc703fe324a029c1f9050e21e41b5402d892a1144278401d805e014c0f48213003a13b441182b3005a0aa47a681a11d8d13a66f6836c842737c412e87050926126434181ed00e61c2409e8f4d110900760f48053005e007430c81f503ee07bc10984ed11a216ec0168fa9092615cc2bc8ded08422f241b684e91f15234627682b313363adc7f2808b010e0224740849307aa16e200ec1e900a623440168fa90ae6126c1548f4d034202142748013171a0072154c02d1f52126c2b984930551266e27682b31fca2094249849904ba266c0e648d183d2014c017861909da0acc46888251fca26044c5825d03da124c3718eb700e61d741d88dbc91a300bc02981e90c3213b41598fe511a2124c24c825d133707b43418eb700e61c247a68dbc8567051445889cf0b063eac7a68493093201cc159801091a300bc276881901160224384868304aa369475b44ed8936101c34084ed1f511c166f8825d039a126434182b70e1107a602981e9131e0d4421b8921005e18ac30c81f5121626244c1898d0db617b47bf886311ae2a2c5d68beb0ce20b143118163094e29ea21bc9891306263436d85ed1efe218c46b862b15162eb46c98beb0ce2058c253878b0f960a644dd42cf930626242f68f7f131a2a2c45a8bea83d3014c16781e9005e18640298727168210da2ecce810a7110de0fa81ef116207dc39384370afa15ec09e8073091e200440588210bda139c42244379162161421b85770cbe3ce43a1837506d6098407f808883d3014c39382cf168207a212bc57d0af604f4247807283d31c14029802f0c5623442ec81e913360dcc1b5813d04ad266e458899b0afa160c25d8de4933704f403982610112123c2bd84070b0a11047cd8981130e2c1c4c548d18e0a00bc0f98618916b161471048b1828a273c6a7836d0b063a040bb888d897616e2382c0530e0a1c9c5a047058bb200bc029865f0e0a07e400b887906d60dcc0b4889506ea223244ace810a723684298488d975e3ce2382c8790e4e0a1c5a0836a8bb300bc30c40ff889a101a029c02f0ca6014c03584b701fe3b1c2e7806b096e3b1c0a185d90c3207dc0f7857d0b06124c24d80731bca0acc41145d980d612dc7638143075a22141268618875b0ec47a4424d90f209340fc40ff81fe014c329802f075a18640fb81ef0b9e16ec25b806b002a00447be83b1111a04f41cd836c875b22545cb8682856706742ec40ff80a61944329802f0c560acc30c81cf03ee07bc25b806b1d6e3a0420083ad130224244aa88a91266050c1038583166e124c24d88f100e6021c07f85d982ea02fa159c2b300a512de3818d74875b3adc2c2806b0bf21cfc3a1827906ea10841d681430b060dc4249867f0a0a350a210cf4d17450eb674085850cc21c3400a80111bae0f543ef8031099a2edc2dc8efb09461b64356875d101a0f3c3c742b38ca600bc1d6806b0c3221e434186d90e062d0443c84b702860aca1d6c653005e186403588790d061b64381875d07620acc0a1857d17ae0dba159c879002627440fc406b893201aa029c2b30ca2255c329898900a600bc31585d90a2a260c2f6898f1216227c43188d70b7617e42b185cd0b9e3b1c2a8828f188a24d419882071982288426e84430db20eb476b88f3008a108411384f3057a2c2a277c5851d021d0c2ee826509dd17664c1862b121617b44b28f451de6263c44f886311ae16ec2cc87430e7e177434e81a91bb10cee1c98cf08567014c2dd86510ca600bc31585cd0b9e0cec1598ed711c63b5c28a85bb0bf21d6c3af8c1f05461c1437986ed111e214c4c08903129e23ac5bc8c45068e01141ed8ca1084214e420280c10d3a044c2ec873e8e0b16ec60f889310ae261c4a883db075f14ec29842b38ca2014c2dd84010eb61d7c15982a30de61bb44c0894f12ba2de407d8a95047a177434e81a908090cee1d7833b118e223c42989811206253c4be8919010a1544147875b0f0a1d7c1ed81890a6214e42ad80c1021e23aa19dc3af0bf20cec59289dc867714543ad875f149e307c1518b3f0dda224c42b898712a224145bc8c4507b614c429c855b018223b408780450676062421089a10bb226f41c9874287b71d7c3ad82a30b0a3a043a185dd04ca39421d7c4010eb61d7c60f82a3167e0acc376888f10a626044ae878501f63262159c75f0eb60a8c60f889310ae261c4a8895f0b32396c54a40538ca2194c017862b00a60acc4c1890b131217b477989570a2a158c49a82071982111422183ad1dae0f6c47943ad9306242c49a82070662227c46b89211e920b5c73789f9031202d41d642b380a600bc15988b1075e1c12458c017028a273c07184370b4e07dc71d47058e0a15f42bd85390c32))) (q (q (ReplayFast.packedGroup 6 0x260c4c486db0c561c54346801d1ef509360fc82590d8a007412642bb8a7a1762126c9830ca619ac48541f9892a096416286bb0c3209340fc849504b20b1435d8619049a0aec2a045d983ee271466545419f620dd47e0853d850e1aec0f78d550926355a276cb2d1271139e2eb83ec897f0b7c5728ab1030602c44d242c5849a0aec16244ad965a2d1a162c45107722d1a15dc259003a28642d7813d049a1aec3938a9b0eb5093612c84950d8a007412682bb0c3207dc0f789c51aae332c2498d5485770964362801d0ca618ac6fa83b90576231c4478853120625f449682df065e29ac59685bb0b8a170c37a832b058a1d542be837502522f92162c9c50b5209947cc8c9318c50aee1dc89f71ff9093612c86c5003a194c24a862b1fce1b1430c824d0e9a1dbc14389c484b3096416282bb1e9d0eb63c78d008637160c0b58d58859f157c4ce42c5859e0aec12c84950c5614f422a8655063615046fe82c5162a137c3ac83ad12621b8c49643ad8db20b7c66283ad0d1a356435f873f029e14fc25686e30dd6240c4ae83310b420f4420244ad920e21c44bf43ad85be13b430c86830d0212fc0fb81ef0482027c249837506c60224039812901be02fc18480f3064230ba162c9ab0eba1d6c47b8877107622bc498892d07960b1467783ad0e821cfc3898e29070e12b461343ad925a24c4457883b10ee1a3435284ed0c3207dc0f78d57108a124c0538073029e1e1c69b87710bde188218dc93f128623e449183ad0dc6139c39b831a8a831c9c7c385410e4e3bac22889ab125e21dc41d88af126224b47d685ed175a38a41a94541927e23e44a08f35124514f616782bb04b2125432f81f51e0e306c30c868d1ab214fc29e8541130215de7c7898a8a8307d430c868d1c5914f64a28a9512710c6e43d88b3127e23e449186e309ce081c5e683d10eb617bc31384db13f50b3e12c82cf05760c6c46c83b90eba325c3f883831afa1a3425f431b85760c6c49144f18e0e14e218dc2bb127e09645a18942859f0aec12c82cf0c56195418d87271faa22844d58ff5125d0c6e3938945126e250c4a0869115910b3e79e8ac31f023e0c766890e84b30aec24a8653059e1acc12c8947121613c430c81f703de355c249849b00e6208c09d80df017e03cc4c1893505be081c198831a89e3263c32986b3092a242c490894707060b6430c833d13a9096624a8259059e1acc30c81f7057607bc32886530c56073c6ab849b092601cc278853d11ee200416f83c90276037c05f80f301fa2ffc18c453d8686355c24980730936073c278853d125a202c617813b01be2c3a29ecd57092601cc24d81cf09e20ee429e8763124914fe07585d88a7b355c24980730936073c7c6875d0ebe28ac64286d90df216ec341809f1f6e022421e857d01be161405f874301e603f41c28c2f11be20bc43b8927166e29341008c9289e324dc49f88f90ffe248c1d6813b01be081c05f80fd044a011447044bf96920d6a12cc2bb059e1acc32984950c56096221bc38305b20d6a12cc259086e24fa12cc4bf04b110de46c8c09142221ec45988f9121e248c10389cd06360f3c21b84bf8db2226221bc75b0c4633bc31380b90bde1db405483ab93a60bea167c2bb0ca63e7415d8fd5059e0aec3288653092a18ac1d54353870a0e1c1a98c61184d0eb647c833112450eae6fa8437097e25f449682df07920eac3328740875725f449689ab111e231c16f843706620f446cd83c9198a214c1c383ab0f0616741d644bf9ffa2d4c5668ac513ee20ec4578925088a110c1e6848905ce27e42a8850d015e02d44ed810f1dae237a24ac60b005d10de48189051fa623da1d5c8c7111e214c4be892d0d360b7c1e889ab1b361e0a167c62b1dda0aee00e860d059e1af46ac82bb027a37b47cb834b8f220dc215dc01d059e356435f834b057619540a7868d0c5610dc1d5849511ae218c44f898f12163d244908935131a0b241c68b0316aa0ef41dd871503b2134c25687cc886f16141d5c4370e7e24cc1df82cc857718ac34682bb0d1a0eac24ac46d0b763ada236c75f0eb6319c3718b98875716141d58437931e1d1c49043ab8e7e26044aa898b0dc62b22167c3ab069600741678655086e1b5425e84c91fb63f8221bc39905060dac1d884511fc10b3e1d5834b003a1834305865f059e1b5425e84c91fb618da167c07100da3afc1cc82831c760d2470d836b06e203bc1d882cf0aea0eba167c451059e263a1d5c01d06961a341a883ab0b763bac4c7843712411146393875c87572bdc7cd85850af611f44ca82cf0e4e0eac7de8b3517310d2e00e860d0d66194c363834b14a10eb639f8f8686970d2c1d68e3b1bde03941a743ad8b761a340f682ba869704f41a58f970af90d2e1a583b1075910f6740857c875b04947a4434b827a15f409e84bf0b050aee4c782b3934e2482109c955005b16644a4401d805e0074016861901e2084c12684ed0566271466583a100e6124c7048fe485670a1c7d5853f19950936329871b10f21a0a109cfa70e9900b6016801d1f6638420fcc1f3138a38420f6cc0908da1c2a0e3c821164a202a016c01d005e18640e780f1005a24840e381ed138a1d541ba81e9960624d20e3c01d0ca600bc30c80f1075a014a016c653005e007430c80f110f200b40f681c7138a1d343aa87230e36) (ReplayFast.packedGroup 6 0xefc493453d80be128c2e288bb0bca00e450385bb0eba12544898d550eaa1614198892711ca157436a43318362155473285e309563a2a139c5c513a2179401c85c313421f5c3f18a070d5e26f474589ed035e01241f886210c4a1d6410e83ea849b1ad4126809d0132026c2a485e30b0a27c2126c62b13a2179401c8a0708aa093402e80610386076c1398ba70452104c2e185c50a9221243c7850d0ef6008406285210baa1cec059810c82b7096400e865d08aa1c34315853d118e223c429890312ba260407d8a950b8617142a487430d521aac0ad8a6914f60cc44964a7b98fe1d7414a829f044529a60e986010a4e147c0af8ab282b7223c463878f02b6101229ec2590c5614f4419886f114e23f448488a1152a39a435589fa8a7b096400e853d0cb9056e3fb815b14c313fc2f1424d8c5611544e885e50072281c2e185c50bb209343c9453d8c56179401c8a0708aa2984469853d12c52986530809d013222ec2a485990bc529860c888a10c5627442f28039140e27ee2e185c5134226f44eac59f07221d0a4e9c73f0b0a3ada4e8c2050df239624dbc3b11f9237b41b58b9106da09540fd87070619267625a86029337095403948d18722393c3a148a18d52365c7454039807200dc312489991560cf468242598b760074092865d12e6240412c8867127a21d449548678d6a217412a839f136e386c4048b9100d612dc1b88199002521764e28eb684b325e44ad888b1186213c12c87351c663ccc2e185c50a922a543a1851f0a42268413c84b318b120061e0875c84b3256c44588c3109e198422a870d0c563ccc2e185c50a922a543a1827904b21be403f87931342204c3f686ad0d0a12cc64a47f18926132a3dec2c31c550e561ca8e44849b1fb43424125849a04940e547918b3a385a3bcc063137a1fec4d084ff005617823b1c62b08122bcc0174747937a13fc2cf81af0bbd1c2e4de87db18da2682332c27f1d110b167238108824b0934482897d003a25d442b889311960494788865d08aa18ac162866512be14f61a185c50b8614f43ae86f90f261fb434280c70e0b38740e1453d868617142e18759078233bc2ec87930386076c13982790efe08a443e8020858b261c482862b058a14f4198892e8a7b16ec482853d120a18ac2ac892f0dab081c312831d088203cc2a1453d8c561d64575892e858b257c33b8e6903220b1429e4685800e080422486248cef106c35486028a7b28ac72388571126232c61f42c592be215c44988cb0eb214f2126c125003a19741268903058a182e5cc875e858b25cc3158563058a2604332860a8cd706bc2f1460b9e2225cc5cc895d125a0cac30546658b523ab43908637805e335a305c75d0dea083c3058a2b10a6223c4638bdf08263982305c75d0dea28ac429888f118e1a642ecc5c5018d0b16429888f118e384c4338a93157609d4258816300c61e0c3fa82c513c617146cd42c589ae3622126c125003a3c4432e84550c561bb412682c50eb6229c43784898dda3bdc56689f7154a136c1e0818d00fe1e4c3e087ed041a0ba471843fb9c26219c5498abb159a39a44fb82750962058c69b42c59e22115437682eb0ac63bdc3ad8207159a22bc4fb818d09b608041038205006e1bb405c87930f861fb459682e90e760b14030824918a50ba626d83fb08910b163e287c305d1093600e86ed1e2218ac1624125803a3c44386862b024a1cf412688cb1126215c4ba897d123624146b281dd067a1a34017860b12be007e0ee833d0c0e104c6b284b310ba007c37b85d9078612222ecc33d0f1e2034357805d1d220b7442444899c3a1abc40688130f1e1e2c015838b07d1007e0ee833d0c0e104c42e8cef0c42188c3ad875d09b6063405c8489191a007a126c01d024a3c44315824d120624644b98d6503ba0cf434686990d2e00bc305895d1232240c19e897303ba1762305c5a90a721d540608a688bb3214c44788c70c161bcc2ec875f078630a4306c0d107160bfa2ecc6f30dea17142ec460b8eb61d740c683c10b861766429888f118e101406382db18d109363768125003a1974315875b0b7609342d483d90afa1c8401785310a72157c0bd424d958a27dc14f86ed0eb62b3426d803718123c442b1852d140e093445588f5122602e45a98cef07722abc3e187c5191a1cec174c2e9000a121433786770d320a62126c29f031a136c01b8851049a229c47e878f00fe0efc55787830f820344420820c849b214414f84db1a0a21b46b281dd0499150614c86768a7b1d6c3108cef0eba136c0c680c6892b1bdc61d42c592020966575892a849b02e430386970f861f141f88299090a27820f6ca93116a278a092c01d0c56158c0928f110a5a07b41dc8fbd17323e1c7958e691c261d6434a8ac5159a2a4c55d83f1096209d40db89e30ce2136c3bc824883f324fc3768940803b07e412c8495049a1aec00e8619128e073c15d8a9d124109361268259058a12fe29e8a19074a3ec21e3c0e30a710b160fc82c50caa255c10d8983131217b4126898d0db6227c43188d70c5624847ba8b071376110c2228541128e2a7460b82d906ee06dc17c800d015e1db43de89a1041a0f1c25f45418c5600743468ac8858b07e4126898d1306262436d862b12160b241628bc5049a096429ecfb11aaa16b470842c583f209344c6890b0592)) (q (ReplayFast.packedGroup 6 0x1ac25b8082845f18ac00f86570bca00e450385bb114e26dc117823314ca2cd4249830706ce160a59ac0731bda05d41874b0f91ea0dac24983b114ee1a1a4dbc62b003e195c2f28039140e16ec4538a6504b609743b2862b003e195c2f28039140e16ec4538b0f092613042c1872f0e0226da587c073161e04f42c14b0f803a126433f8ae98a0a3de2532c5bb11ea124c6f886870e021c0c2c189b7828a050c45487df04b123d677c8072914f1004214834b1c4e273c453894f12ba260407d89190832147c3a1852705ea3172453c255114e31c47f486d914c9229e40c88251b5a218244ccb990eb921be0f28c71039a1b64419c1fd1ded1d1e25b80128bbf011c2578466899f0a3470d81cf03ca2b5c40f434b87320b4c12a81f105190d1e6aa8750867b37b41a542c59b8a176c4de84cf0ff204920edc1451162286c1b985cf04b600420a8c3c1058904964d084ff0352177a00fc01d0cba049400f81db02a21a3435a86b9178e25e443789a7122d05460ed801d0cba049400f8b0f02a216a454d8af715d1054600e81db120225cc44588c3003e145409286610e1a25e41a38917067a2ef40a8875b149e1d7c37c83c31342269c1c68a8f0f3a1f5c2ce86ad03b20b0c11f82ff10fa389231bce811d6d054600e81db12020d1c48b833d024a007c561893d12f2222c461884f0cba2c3c0a889a7151e0f042ea859d1cce27ea07fc49b01fd0d1e00e81db024a007c017865d059e2404474834712f2222c461884f161e32fc49e87e3076205443af41db803a1974092801f03b616a435a863683b7007432e8125003e2c3c38681db10661a3435c8bc710de1d1c4c089a712311d1e00e865d0c5617943b1874690df3a0429f80eb1e7520ce0ed801d0cba049400f8b0f005e20cc481898110de2b0c48c893f03ba0cf43af83b1162a0e3466c82fe90df1d7c1d887e30f1920ce315801d0e1a1974092801f161e076c017874788aa1d1c419886f114e24243bc88db059e30243ad88f50dee1be450688a1078620f445247478bca11544db875b0dee1be4503889900721d7c53783c313421e3c3fb8933114206443a349b788aa0b3c2f28a0700721d7c1d889b70fc629ac45988e10ef32b8c2aa875b0b3e167437b86f9107a1de258ac5851d021d0c12a8ba083b7007432e8125003e2c3c2dd855903b61ae4740843d0e0e14d20edc01d0cba049400f8b0f03b626044818343162a24fc3c6837d1ba92c5600e865d024a007c58781db12060d0c429888f118e2e640a84b0f8d6e124c281842f0b4e132a0edc125003e16ec0ed86b91d0210f438385e50ec614e20edc62b03b62424453886f10660966450883d1cd227ea0edc02f003a1974092801f0e1a18ac12c81db0e0b0ee479641db8686179401c8a070eba1c1436c82a903b62b0c79e8a0d121d076e2dd85150cc2115416782730b0a076a154c09901360faa139c57d1c4e0f1c29c8b451e7d076e1a189d10bca00e450381db11e20cc413942598686049400e862b0552026404d889907d637b41d8825885530d0c31589d10bca00e45038151077e24cc0c881db914227ea0a8c02f003a1974092801f0b761d7436c815103b6389c4e78eb718e22064506882483b73a0412a868282a337b466b8e8104aa0aa4343401f82a2182c0a8801d024a19740ed801f04c52bde75286b50ea92ba6561893c803f1ad40178ae908aa1c34315801f11fa152457b4b0b802232ea57bc8a710de20cc2f2875b149e1be454585850b2e166c54d87791586099447c807307421d5200fc6b5005e18ac00f4af3899e188200fc01f14de249a00fc5e50eb61be45038039044e007a574c6b50926140c2d684ca951717742ed802b0f1e1fdc27f841b095e180a00fc75f149e179435a873d0cc211543868a6f0786007c5458ae90926140c2654ae995362432558c25917823c0254dcd550ea92a2e2a4878f0ef60d0c2c289c50bba2b8c13283e10042031c0e9822883b7054400e865d08aa1c340ed884f1186222c4ad89791e6615245bc8a950e861d6c52785db04f21be4257877883b7054400e865d08aa1c3431581db106621bc45388fd121215245bc88a1152a39a452786ab0ef129ee5278c270ebd27c667e8c2688eb1c8c23a45a3984e168c67d41db8bca054400e81250cba1154386862b140e00e44e8822703b6258c41e88a1149e1d7c1e189a10f1e1fdc3a34227983e152445d41db8eca1c343ad81db0db201c435b84930a063c6439782a70d0d076e2f28039140e19843af82270322076a3f1cded04b30db41b5813d1335089e4e885e50072281c3308a4f0ebe056c0edc9b7003e247a0adc8a10589054600e81250cba1154386862b0b7609640ad8151120625741a1824d127e1714429888f118e19845cc8b2d044e2a1c0ed8c7e849b1ad442e8255073e01ac2108ed106e1089e2a485c5150e1d7415f8c7f0542361c1f5834103a6089c2ea80210ef61df462b8c0f137905462dd870d0c560934419886f114e23f44f888f902a21f8c59686f914f60cbc47b4a7b8bca29a45908e1d0c0929a62e285c313421e742a4853d0bb2319402f80030662034c63e49f18d6a217412a839f1c3601ac2108371028632ea3f1c3bf11ed14f63ae86f913421e3c4de87cf0596361a126c3430c56093445d86b50e7a198422a870d0daa1c1429e82728dab) (q (ReplayFast.packedGroup 6 0x25044508e690b86171467e87cc870b16ec38681ed1196224c42b897d114239a41c28e81087a273c2bd8257027a050c41080730916004c16882110a82246c6a083fa8a83086c0f38539018203a40288237064220f41a9438583da1c341698385085107b62dd869503da373437686f3118e223c62a894e88530994465889310ae25f4453891a87f7170c2e288a4870b01c413285bb04360e640f88e3b1bde0a3406080e9064209041a98695152622d433a43539196224c42b897d12a23ef447688a1145614f42ab818b10a905e6063801d1e22007c32b862b0ac605e442788c3111625cc78f894d12ea25e44ad8ac5159a27dc14f84db088602e43e187c50b322a543a1869d0d360d4c242854082f3031c00e8f11003e195c315838510be226c4698981130e25544b18219158a2b344fb8ad708322abc2a6869902f10e161c28401157a294c465889304b225f21c2c95d12be22ec42383fa82f30a7c0db8d3701723234157414183e23c2a063c5bb003e195c00e81410d1a1ae45e380c7070a3d744bc40c782822f1c35c868d018e16ec00e801f0cae086c3158179070b3a0421e857b02ce0bd665e853882f3053c0bc82190e7e35f46ae41799b9a0bd421487410e7e0e142e185c50b3216744ae88831176400a0a0c0c70b7600740a08a2702f2204474088d5087926de48b8f33152d20460bc80c7102123562bd849300e604dc09d806b1011204600e897904573ccc7654179828200bc06386610b76007c32b821b0e1a18ac115817910be226c4c0895512c625142f28ad7043209dc17a82eb09e30b640eb85df0e76315c25a880d0d5d0bd64b189551302179456b854d043209dc20c894511a6226c42f86610e1a158c2e185c5046230441578c5084631ce42868d63036e06e472c87590df20d8c1ad878902aa3272115ce81087a15ec24984f082f3031c0a08a270b7618ac11582310b0a357440889b700d605e42e18cfd0b3216744ae88831176211c4898e690f1e35043c142318e861cfc13c82f48457050406385bb003e08c411588118afa15ec09d8da6845718ac21485bb0b861714115859912ba220c45d884704b108ae3158a2719fa1d0c39f837504f21aa440888d5196e01ae035822b00250e1e157878a8463007c0638141144e16ec2c283870e860dd453b849300e605d41188f9694ef160c05d8fce846308c41844a2780363b021c3c0c70b0a1d0c315801f0e7e10a41c386a904f20dd42e185c51022079c7cb88d583ce3c2a408c80b00621f7c0499002885320fc43d88b304b224fa115c70311a9050601780c70cc216ec00e870d04ca08ac42788c312f224f42e18cfd028210a448b8a971afa16746e54429927a222c461884f00e2099476585850b3a09cc4f88a76828300740a08978845701b4132802f018e007c32b862b045610a44c089550bca170c2e288271022247c5138825014e251416c855111a6226c42f89331f9226ac1948317182a1be4550861f134a268420689bd09f21182513cc710db23f243ae481183e23b5c4788811104a038c1868fc91d6a0dd456748278936101c56e8bee90232c3463844298b76031c115802f003e195c31584290afa204441380bb0a71209e71382d300da209c1d481e4902315ec169807104e607c436c867f0a723b5c146830100a2204411b4429818e08ac132801f0c56161421482f58e861cfc35485c30b8a0bd454b8387123222ac41b887320050bd641f890f10f622cc17a893e885316140f88a9916021614169806d005e18ac513849b080e2fbc22086d9148e274a115c06d04ca031c2dd801f0cae086c214814110be226c469898112aa258c4a285e515ae170c2e2857d0af604a446680a10a8615844998fc9020a0b7c4d5820f16fe0d8c60a873b037208ac6b141418852389c00f82d300e2007432b8b3b0afa15ec0a084991d2e2ba259dca271aba26dc63886d91659289e54c81e5144d209e043882683cb0794129828c902307f43ae8e590f19177e42f889b130225544b1891f0bca153420c8ad70a3e075c286850b0ee2315c5d888110ef6149c35780cf0bbd2cd6023846693a7287449f40c78b76007400f8657018e1a3435c86370e8e08644bc47478d1a274a10cc98112aa18c44b140c78b76007400f8233018e25e410c86370696245c5478585139e15f42bd87471011086600e80c712f2007c10c8917161f3ccc547486f892637c210cc9790b7608cc1a58f330e860dd475b8b0f04ba096c40481450b06286c52b849302ea01ca063c5bb0466007c32b862b018e18dc1a58219130224645478585139e15f42bd880b0e8f050c24c8746843316ec31b825510de16ec31b834b05a60954038826504662cd40a288b11c36160c14384990eca141459d8a5701ba08647f64b35903200c404987df104a229e2e185c511420bd65de9002818f007c32b862b0802031c4a7895d130203ec20c87430a3e149c1ba80c118ba073c117c2f5061a2462063c62b003e195c2dd88a7045e031c75b49b78b322182063c5e50072281c2dd8233136e097412d8b350b72124c2c181451032218440f87df104a170c2e28ad71cd235040eb80c6966b05d409e85830932295c412808707a9295e4588a57002126de59a89b70b712cd609e817706e108be315801f0cae16ec4538233045e3ada532c8f5136f124c34442338936) (ReplayFast.packedGroup 6 0x1be403f87d505960a7448b833d86ee0ce41f3429d938a16b444588c3109e35540f8830712560c8416f8d6d1d2634cc63142278d6a00bc32b862b044d08be35a802f0b5215f42bd87551c4e1d3429c84930e361c1c5a2839f1ebd089e2dd86b5044e16a42be857b0a6214e4249855b153605ea113c5bb044e1ad419e888f10a6253c4ae84190b8608bc39a85e90a46147c2c285d30af62d2c249841f15361fac6868918845f171420c85bb049a24fc35a870d15ae226444788c70b76198436c8759150e0a3c14e822f1c4e15f42bd849309322d14042422f839e161428f85270e7203041ad8375045d0cf62f282270072281c19e838707b61d743108e59031a0a7c36a84db08322b5c4dc8097036e09dc4d08c8d1cf10f6e2dd857b09261ad454d833d0bca079401c8a070cc21cf4386875909be1be42e283db08322b5c4dc809704ee1e243cc89a118ca1e8440a810a87b715f4094893915ca244a1c3c33d0b7617940f28039140e16142d78827070e1d743108e59031a0a7c26d86d508322b5c04b851f036e36721c3c9c50b0a1ad433086d90eb2137c37c8c710b8a331c4e282650b0a179401c8a070e7a1c342b187890f3226843d08815021624e443080a7070e244c16c873b0a261034221860308c213e43574387938a09942d6858504361c346aa81f1060e0c841a4853d06622392085c5e50072281c20c8ad71372147c29386af0a1a323402f84f91cca075c233810b01a50cf62dd85e503ca00e435a8661116e252449b85c30b8a0cf42bd84931536244416c873b070a1d641e586210f321fbc17443858afa04a4572433d926e271419e8ffb0eb90cf613285c50b8622dc2f28039140e1cf438686f90f3226843f78815067a244416c873b05d2323452281b71ca6181c25986ae867b1be43ac8265116e086c38682eb124a0cbc53441e58d6a08cc42e839f05a609540f284cf1c362182113c5450802076e2d4853082bb057473b416f964a2542063c16f018e007c32b801d200e18ac00e81db1e22089c463888f10a6253c4be855116f22b041098a8c844f18ac00e81db1e221d6c3af8a4f0dda1be4465889310ae25444ee833d04271aac30282750e81076e7b8875a82df031c00e82270ebe3f3400e822712f2031c00f8657129a084c2a8875f07621d6c36c888b1186213c1ed8c0503b605bc4044227844e031c5f0436994d6243a113c213018e18ac11389810bca1d8c1b4875b0ebe1b641d88c0503b620921b4c49b104e04f42d58580844f10a41138213018e007400f86570ebe0ec42a88b1506d21d6c36c875f07622c5460281db070a202c0b7c49b1c4e36ac0b743858ebe0ec40ed875b0db2307c60282a30c5617945038039149e0e146a0833d867a33e21c2c039183e2064277849b1aa2209a1b4c02f197a35445e34227818e007c11386571ff61d7a113c01f0cae25544a78213018e089c48888a11a822ef442188b70f0621fc527875b0ebe1be419ec3c30f1d089e0bc8e81044e1adc249802f1ede14c2113ce810fc623d403983690a7e0cf4017421988860ffa109c661018e007400f865704361c343158213070a089c10c8979136e24f210cc661070a17941c3885f113625544b18219128a247c56b827709e10e1e3308387149e0fec44188bb108e24e448982d90706228454b8d3f0ebe330c61387c302c2055c17e81d704950fee2f28a4f0a9a106456b8025114226e404b80390ebe1aac36b85a3121d0e1e421887f116e24dc4a48911114234fc1ca8a7a870b231c429894f12e625744c089190a9a35041ca875b0ebe0a8c1c28783102e1bec26e84d316950e1656087351c81089e11389790eb61d7c36c83b1180a076c404849b11021a04345825b02de1d1a113c6610cae086c386862b0bca089c42f889b11a625544b18219123e153420c8ad703be075c2ef84b50d5e20344098c57070d089e2f286570e1a18ac20088a1140e39a401c8a4f0ebe089c1c283fb12262de46a0810887f71d7c52783fa870b0e144a446d7872a075c3c18c570e760bc429142138cc2031c00e801f0cae1c3421482131136234c4c0897912aa258c10c89450bca293c56b82770ebe330c3eb823d0d5d084e21480c7003a007c32b85410426231c4478853129e257449f854d1a7e1d6c3af82a3079a03ec6ec87428a8329ac49e42138852031c00f86570c5617941098a4f080222845038e6900721d7c60f8541127234fc4f845418ebe0fee2f283fb1371084e214801f0cae24dc1098a1c8853007c0bc80c70eb61d7c36c83b10fc601bc77d43fb8d56056a1c2c21315150d4e20c88b88697149c28f80d1156505e635c834a818f007400f8657043618ac2b180c71e2205e4461888b12e63c7c4a6897512f22b1456689f7053e136c05c8443031a1e4c3e187c50f7e2a9c0df820d07920a6434e826b0e8105e6063801d1e22007c32b821b0c56158c0bc889b11a626044c389551ee207b65628acd13ee0a7c26d80b9088606343c987c30f8a1efc55381bf041a0f2414c869904d218120bcc179018e007400f8f110b76195c31583850d1a1cfc2c281ed0dae12f42bd41ed8d1a1d043028275039e1c341a981ed08510d4e038821b0a8238ec06080e903da0d4a1c2c7630cae18ac1c286570c5607b44a08d3f0c560fea1a9ceb306a5150613281ed07f7232c449885712fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17940948145024a050432e412585d618ac2a4826506a2227c43188d70e1a115432b890b06863bcc12b8125035e05941f480c10762203a092c783137a1c2c3c787f9031a049212bc6ef0c42136c16242338bca227c43188d70e1a18ac3ed8dc502be06bc29085270bc6106426884ff12ae1fdc32b87e918ae1a1448541ed8d6a0ac44e281ed0e361d3a118c01f003a25ec4c1898f04620dd455d898904663ca41ed83a90e861d042c2868d1c4e15ec01782730a720f1c36c867f060a208c41981cc8467263c1ba8abb1312095c31b86b904660fec588898e84af263c1ba896504ae107c3468ab6883f263c1ba8abb1312389c1fdc9cf104601ac0a1857c84af2c4c4c74231803e263c00e897b1306179443188d704ae08c44a3837d1c5a2aec3468bed0d521aac1ed85150afa04a467e87830f0e26f43d2879f0fa20fec4908f7511120b6417c89a9195e092a1fdc57b092615f4713802f04e61c7c33f8539078e1c1c7a5882287b7007c211438780060b940dc8ff086a70d841db81328463007400f897b1306179412b82b1003a007c118898f17da1d040b1838f13120d444bd89830bca218c46b862b0af611f44f186750c0a167437881b913690ac64e78e27104609745c88371033204f45e3806a84af263c4bd862b0b0a08c450e8257128d08c6118898e84af16144c782570d1a2f1c0ba8a8f0c0a24840e7830c84af08cc158806b04ae208c24c8a588563050c158843d061f09541b842b182860db41b8819d04ba208c05f858302ea223212bc06b1d8e208c12d8e1a84632fb439f41ed84aa08cc6388e1b10450796158836c838f39543a68a3716b605a4773416f839e0bfa085cc5f0e75031e2d48ddf0e4200bc1d7401f803a0794063801f021616ec8038fbf0b763c4439e865704361c3431581c70b52377c390802f1d0e1d54298853906ea3a942a280c1094605bc60f81ed12fa2464428875f0eb60f043798f1483db14c42a28c1f164a281c01c891b0672336c420882d05ba1d7c3ad8a4f07860f0422989a119e63a2a0e3cf110436071c2dd870d0c1616ec0b7873d164a281c01c88cb12be3d6c56b89b90d1a09dc743823d061e246a0b7c16f129d071e2b185850b5a2714132842882170794063801f0cae0074315810b038e08c4315835112ea253478f897311863c442b18ac5159a2c944fb829f09b6110c05c87c30f8a15ec553847d053209b433741c78c56007400f8657018e079408581c703da24fc2be83d902521c843aa837516fe24b2117c2d903ae0d4c55a873a83db07940e381ed0dda12b20f6c1e5038e18ac00e801f0cae031c08589410afa0f6409487210eaa0dd45bf892e838f18ac00e801f0cae031c0f2810b1e22086c4e781ed12fa08bc2be857b07b2050c390871b0e4a1d541cf8ea506ce0d9412b848b038e387c042438587861012117c94f139e18ac1178853111e231c4ae854d08322b5c55789b90d1a1a64743891903ae0d4c2cd85d318ca1e0c233877d18ae340c02341ed818e18ac00e801f0cae079408589cf03da15f42bd83d902861c8438d87250eaa0e7c752836706ca095c2458b251042387c009430f8d5e0d4c409859b0f1507b6063862b003a007c32b81e50216273c78881ed045f15f42bd83d9027a32f439085310a723a1c74741ed8cae086c386862b0ac608bc2008039061e1bb40f688bb0832025a187ca070e7a232c4af8ad7137209dc1fd859b0b2e3142117c84310fe2544376857b08fa19bc34c822e82173c4410d85630b0a16b44e285a904ca10a408582319e3e0e1a085c4010e7a086c3868563061e00e41188c1f164a1d7c527895112be25040858cc2861f086c463888f10a6253c4be895d155e106456b83530a4e147c0e789191ac6030439c8d55061e06dc1908d6d125908c62008a07007208bc20f803908322b5c04b851f07b61ce401c8a0712820e142e185c505d608c2214cf1106a210a446189731e3e25344ba875d1442188459285c3053e110c05c87c30f8a0a6455344298802133c503803907f6307c592895112be08f420c8ad706a6149c0e784291235133e463888f10a6253c4be895d155e106456b83530a4e073c48c8429818238ea1fdca07007208bc20083fb083f257c45d83da87f700e4503841915ae025c293851f039e030439c8dc1070a0f6e37681ec870b1064293891b06a6033c14e824d89f21df459a422f880222dc4a8894913ee2b3456285c30b8a2abc14f87990f1e1e0c3f7844905d2104c15742278d6a00bc54d8d210e461fc20f2c227018e007c00e81e5045e150435a802f049a2bdc03780710fe21c7477d424d938a15cc7a9422f845e0e141268a00870b08bc35a802f070a1d543a685390e461c6c0b987f100e60a0434143858cae0f6c315838514d624e21edc22f049b1ad4017875f07622ac424984cb0e461d32117c9c50ae61d6c36c888083cb089c063801f003a0794433854083cb07941268a0083cb18ac32b822f0ebe079436a83858ebe1d6c37c8a4f0bca00e45038a6b080224dc4dc8ad704ee0e120f2c5e503c9042e3ce87d702150e1660f8939047a3714084429d8e7636043034227803a031c2dd822f003e089c4ad8973053a16ec433893d0d6a15ec2498a9b122e3f341c2429d8b76219c49e829d070f3f343ae429d938a09942e285c31116230c10d870d0eb2) (ReplayFast.packedGroup 6 0x12c1c88cea84630d142aa869f0b32391c33b8ae30f061e1c71488050efe172c02581a6845f00fc00e897b131e007c4c6869f130617943b18ed7152a259210cc55511d508465788980838f256c2a788e882b71d7439d829f038237fa084c25d039900fe00f801d0cb218ac01f810912ee25cc371875b0dc625e444588c3109e38dc3ae83c119fe27ea0a0c59d0e7d0426315810912fe26040a0869f107a1cfc3ad8d830ebe16742cf86eb070905064c08853111e231c34f883d0e7e174c2ce87130dd627ea084c1250c5634d4467885b112e050448e833904b222845068a4f107a2ef47348108828334d444b885b119e179422a862b04b21de43b182cf11dd00fe00f801d007e25fc4b9898112ba03ec584403f8c5600fc42788c3111625dc4bc8f330dc61cfc71b875d0eb61a941e089fa807f18ac014803f024b2aa44c540c7877e24ca01fcd35119e216c44b8259149e00fa035caf1131500fe50385e50eb61d7c37186f9119e262c109815a8053258469a8962803f007c0148141045e16a410c8375038e1c84017803f12423dd466d82d9018e251a01fc029045e16a410c81c70e4200bc29c8725024a195c0a0801f00d60c141e38a9b01d20c0465285cd0b9e014411b848f1d8e084401f41c78b52071a117c01f024a195c4ab821b028216ec00e897b1306179444f886311ae18ac4b28f4508322b5c4dc8dc5047a09dc3c187870efe08bc49081d718ae148c06480cf08c508be00e801f12f6260c2f281250cae255c4b28141005226e42dd823d15ae09dc43188d71e8a37143c387b70f061eb410d856305d601ac0f08947045e0e1c1ba8218824b007c00e80290cba25ec4c185e50ec60494113c5a919ad049600e801f12f6260c2f2890b0c5600a432e876312ca04944a38f7b180e08bc113821913120dd46aa8aaf04861b2c281847d099508be1398028824b007c00e890b068618ac4b2806b045e2482035c02902820e7411989c50ae604943668f528053007c118865712ae00744bd862b131e260c2f2855115821d8c10d81410b76218c46b82570a2a00a44a38b7906fa287471685850d1a2fb43558787137a1e7c3e8806b12423dd416c89a90e760be405780d480d714e41e385cf01d601aa014c01f003a25ec0a082310cae263c4c185e50eca1d8c14e8921071a2aec4c485cd0b9e3b1c168870304b600a43978cb90d0d0a76315865712f616ec4ab898f0bca2b0412b8ed711e62b8c2c283ae84af15444c7886311ae25942cc8dc508322a3c5718d5b0f0e3c74293879f049b1434069406b904e01ac4114231803a197422a801f1216263c0a085bb12f6260c2f2886311ae1c3431583430ec60644126823111e60b3c2af8921071a077417f80c1151e161429942318aaa2b8c0d8859d0b3e08c42f0424d8b76179443188d712ca3d1433b85991b8a176c118c9bd0ff213fc2698af2845f25ec48581dd1306179449a82d7021508062af8e0083db08046778a4509ba11220a0c01f003a25ec4c185e5046207b40a0829d128e0dd412b89211eea0b6444482f9121603043b18e910a72251c490862b153a195c4ab889f10c6235c4b2854d049a165c1174257803e00744bd89830bca08c40f68141053a0dd46aa86cb005e095c29c80e911e60d140d88c8707d1095e0f682311aaa007c00e897b130617940a0829d0d9600bc3a68723099611f4251822713120bac4a3837512ca1524121865d12ae028420c8ad7039e3d842be85610252295406085230e722f92121c62b12ca15244bd85e5113e218c46b865712160d0c1218ef304ae166c63287830f0e1e7c1588f1b03a6315c291873b05ce1d1406983ff0362111c1f483b713410ac620985170e760b9c172876a853b16142d485ad138a3554132824c828307b4118801f003a260c0a0823103da0e841cf8de1003e27144e788231d4a1b2c017839d003a15f444a857b07b20d9c1b281430cba122c38d87251c3e3b1a0a0cea50d960e841cf8de1138a273c411886f073a3dd40a041ed846207b4139821984321d42139c01f003a25ec4c185e50b0a16a44e282650562093212bc62b0a92227c43188d70e1a115432b890b06863bcc12b829d035e0dec2f1827307d10a763c189bd0f1e1fe40d48a60849b18ac4b28549128e227c43188d712423dd47bd837705b2271c6038a9d18d6195c68a854703ae255c14e824d06950ac64b2854904ca16144a3897b1306179444f886305d60ac432e89570436106456b851f126a321c6b1832f036e28ca158c6571b8509ce1db89ac83db08c400f8983003a07b409282331eea050454282198e421d520a0c9210c5625ec4c488510bca227c43188d712ca2abc2a481410b361e0c3c382730cae255c20c8ad703ae315c29180c90af61dac23e821884e724844bd889f10c6242c57c81dd0826147466782fb05ba1dc20a0c549131218ac4bd8aaf124221442f2889f10c6235c386814084673a1c3908dde824b007c4c4801d12f6260c2f2889f10c6235c386862b0b0a16a42d689c50b5e25941328549155e04944908f750283271c77789570cae242c57c81dd1de6104c12b860d0bca1e0c3f486850ed5049600f8965003a25ec2a4873d024a0db41b883b104fe38ec6f780c10642148429387390832255c32b8f46824b007c4c1801d12f60d444b282650a9218ac55782eb0466)) (q (ReplayFast.packedGroup 6 0x3d921ffc41912ad0fee42c893887b72cfc49043d992a21bb44ab43d59e3e25ea1e3c95f0dda25921d7c5a907b10ea636785ad0e9909660688258870f13ac24f438592863b6447c4381836223b21b3c32f125d0d2e0b48072863712c44ce4313922e179448c43118936389c18d8a26860317b45f442cf8926272a158c59912b90a7649c89db1466249a142c699038509d631283130e75090e77f8986844f011416540fd80260f5201fc06d0a7d00f607e803c80731b9c72c82930e29007e373870f19ce268200ec039003a25ec4c1801f131a00fc32c84550cb6086c31587670486262434786db04ea24847ba8aad0e2610242798b0708820a141138964850b227c43188d708aa086c2a48c8f11e6013473d4275931a262436d897b0d1e0bac0ad896515b23d0c38a8713160e26ec20982c709ee06dc739424392f6260c2f2898d113e235c315823312423dd43b182430d1a1b0411889af1d16053c2d7894706ee2cac06082590a72259212cc0c90a8d090e119892112f6227c43188d708aa086c12188f30aaa323c4b285a90e99090e12189650b520a12121c97b0a921d344c689830466248444f886311ae16144e28273138e09944a38c6b153a151c02581d7047b1a841a5415b8b521d443a6839d1aaa131c25e8ca50a7100e600e801f0cb2115432d821b0c5600e4461888b12ee25cc371823d1e2225d456689bb164a27dc6c185c5053e1e643f782e90e760c440ad423d8072007400f803f12e625dc3718767165a24f411882731c2108de39c8c688097179402542318d8216bc10cc9c30ea1012e4f685470c0500e600f801d0c56158c14e868d0072223c4bf804b1e221c9c4be86030e261c5419a8adb0eba12ac51c8d071b121f14081404b807e00e400f829d0c56007432d865908aa090c11b8219123223ac025895d0d82156429a81730589012e19f897f10a6223c46380cf108209d41b3893e807318ac00e801f0cb6196422a803f048608dc14e82190d1a086c2b182cf0e4e08c411e80390a2a0ac412c805f11da3a2c435833f035a032c2aa83f10226012402587810fcd00e639385e505621c4c01c859b0ba62c944af423d8c56179411e42cf8c56007400f865b0cb2115401f8243053a1a3410d86c1029e0b3c18082b18dc6281c4f68e8b1a161c4c672886b03be13dc1584301803e007432c865b007e090c11b829d0bca18ac22a82190ec6335c180836793860b12167c5e50c56247464b88ab106e181438a8c5b15f609bc7298be684331a3410d85630b0a16a44e286c31e2200e410c89188073086c01c8727123a22ac48d82cf12262ec455783350e2a21ac77589f71b06362468387c5017108f622a823c8463247412c891a80731c9c11e8a071a1600e44358367070208c44af4381867e033c5488841191a343c3f582e886cf08c4476429d803a007c32d821b0cb2115401f8237053a090c48c82191c2109d619f82d9149a34245508d831a2a2bb413a85f6843323ac19f8853111e231c2c285a9138a25741328219019e2a444208527191a315c20d877d10690c06467885b112e2474477896112860cfc2a780cf05b21cec08582f90a1614340eb81df07021dc42a387870b2e149a14ec01f007e0a7470842d18a922392167c55511b90a76315801f048600fc2d4876704e60a7437182370e9e23641ba8b2d1c9509ce2d68ea50e9d096619a8adb08fa2afa11bc01f046e1c9c00e8f110486196422a865b043618ac11e827306ea096448c897d06721a3c389875b0bae2e641f44259803e18ac00e865b0436196422a82371e2208f402682cf0d1a0962167c01f0ece09cc00e865b0cb208dc788803f04360134393862b08aa08f4596874d0b5a0964752868f12810a162af853084e7007c11b87271132007c00e865b0cb200fc11b8f110ece1d3c346862b0436115411e855d050909662ae8272846f090c01f801d003e19642b18237059e0dd416883670d1a1b044e181731cfa0c0400e801f0cb2196c026827308e209621b3c01f0ece08dc3a6803e86cb15745dd4259809a157412c4301918e223c48c895d0f1a24fc19c82d918e90b461678237048600fc00f862b12fe17943b187670e9a1b044e181730a720a72167c237007e007c162c7670ea10ac61f88e710f050a1600e801f050a196214ec91d05620ddc4a142858cb60134139c6e30c561c4c27982598c5617943718763147d02f659680bc84af1b043aa4237848600fc00e801f0cb2196c31585a9138a16bc1328259053a0dd41cf8285056208dc19088d9142209cc12b4237809a08dc1588273194e2cb449f427384e60ac6467885b112e25fc48e89611286179419c83b905b2042c39d81d7191a38e419e429d803e00fc3b385af1785095e6858b2d10f624fc49c89231cb20efc5ca8d950416095a139c6d90dc6325c6fb893f04820ddc16c8eaa84b3007c01f8767138a16bc1438bc284af1ba42ec4243807e007c3b382330e4e090c50b83d8848708cc39385ad138a35543a7828308a212b41d88df8847b1c9c467889712fe2614244875a846734c4690423189122c92117c1f100e500fe01f801f131a00744bd898f0d3e0acc01f801f131a00744bd898f1306179432c865b043618ac11788f30ec606c434f8345107215542f2886311ae11542b1823112ca156429b8cd7018216140898d9f0662) (ReplayFast.packedGroup 6 0x1ffe0eb800310820bdc0af8c228ffb1db464688b08fbf19542834725806a00dc737887685471d6c151875e825f1f0c3b6812f0495154e32a8a4a89c71aec3a68613098a29ca20fc39d1d5237e21a0c39d0e9e1d444ff8a190da205ac7cb81ef0605024e5fd8ce3181502160d885530bc501061d1874e80772e744ad401180220212018c5a1002b1a6c39f4013917226f2008c01500260044422803b16160d0c31d84e31d8e004c00a801100821f7c0498031118a081c1df832b063a35b439b873905c629bc13e875d0c4a16ec0c586f913421e242a1876d0f56110c1f880f90e4a1564430851f06820b0c632427d949e1bdc26d862684bf1ce439a863b15d61d6443840838d762dea01dc03b1d8d019e2c9856f09521cfa01dcf7713b2020c36c80150026004401d80670b7e1ff400e8dd707ba021455286e31042107c35a86810d06124c558825f013e09f411d40838db20054009801111521d947bb85bb0b7e1d643fe801d1bae0f74042832f154a1b8c6ea8821083e0df435c80830ffd27665388dd689c71514009801500223eec271463780da09546fb40838c6e020a4cec9650b32263a40ac0cd0a411bce0758dda8d5b13141868f970a5e16d221dc06502ee10ea333c06502ee186421dc4c5080610ec03945f38a1236ec39f851f04f2057c25987830eee018c3d087e7102a199c35680d305de26742f9873a8d5b00140568e3c8ccf142428f84b30832102c356899d01a602b4055873b0cce1bca4cec51f0966271c4ce876a93af001405586f31a3a135e26b848693a306bc0aa83ec91170dec44549cb931e16fc4b749c397f2263a4e0c127126526de6fd8932936b0dc41b581991b511c163828c8693672fb44c749ad877e24a24d1c09105a9221e48688df110e248a350c6a1186d111649a8983040e39ba137c443088a268a0d6c58d035908764f687151ca609bc10e8be693532eac4b7858712c517ce6b085f30d59267669e82db164e1ab24c2c0651d61254e0398a19170525463a784c90b6925362268476926f02b40af89b2922314244b8417f9ab218640fb81ef1aae12ec039417d82fe05f418c48f58352297c55143ff92ca0ffc4bd46b98d72292439548d583ee185220fc015083d231e3e5824891871a6c34e8786904300540088013104122e63528d8a8d93194428244d39862034a168c6c90e590b3e2aa82d084b3096428f40fd839e134a041c0831152270412a8eb701fa0b3c2dc48b782660d8245ac1f50c3522c61f88522914f09fc13048a583ea0d241834693858e1a4c38a48998d322c843024897849219d244ac41915ae148c0e7889381823702447c5491271206e40d86fc911b27ac0f9807291170de44de48899092253c442c64312e5213e427894f0c9225fa440c04d1b3121fe0608d6690f70194717486f92f2291c4c04867930e179c4bc4859906a18da42ac1f718350e664bf893f073224b2427c6350c72254a424c62f0c722532283c3491c450e6642988c7132226020d9c6430c8a23ea0b8ce3b073209fc1b8416d836605b40b844c18982141a320c98d121619044bd4843877e0f0c43b807e906b095435c868284a309441b848339882242a36bc1e50dad209e36e833487b30f644a7481f903e23c2412c5ed0ce1208e49e893f128e250c69a8944903f23ac4778d3511d1206601583e88e631c9c538408f926a1cc449640838106050c4588885010d020e046808f0105205e4c6869f12f5204648c8921123e276448b43c7878e2572407c8571126232c3e64733909e222c46187cc864f0c9c57641e583ca0dc2156c7330e520ab416a480b8e861d0412186951e65152e1df8318866f1ed40f142738a960cda118c23104e520262158612900b12642c047f185c61dc23f5c1b111e500a6014895c8f0b1b1c5c1410983de04223c0c06d03ee27aa3bccded1bde0c240fb80e500e51dbe35e88f481e31aec078802f8c3200bc30a47638712300a29fc76b0fc214fa1d4c76f07523a920d6c1ad0bb90f862f0876107c21c5a335c66b137909ce139874c8107126c04147478ebe1d6c1d886d918090c8e1df83231419096612c82f68e633f74499402980522592397c97b0d762622035c06b131d130e39884c30e551c9600880150026207a13dc32316060be40eb827a876f0edc572408181a20202391c6a303be27b224ac63309291c8637a8784829b01347f14017802e0532087c557021d1c7e3278b368e3b1944625470b86923b7a379c5091d75108e38684228de33ba454146e78c66212219bc337191d1b6e0d78b1687ef137c1fb46d7828a295a369c09b1ba1053674d814c807318b401c46cd804a358a365c649158d1a160388e6c8cb318bc734460d8c6627422f4c071101d177e2f68ef28bb30b6456945a386a22dca24bc091092d15ce2528d888ac314bc6f94541880635c2032c28b00c914fe672841c8133026404d83ec8a7b1aec30a453383521772289c6e7001a188a278c6f104162882277c0ab0495122635d861309121852269c3771605133e788873a897b12f436944ad8e66139428244ab8f5a04ca247c1ef1bd5122e0f789e889133e141acc359013e1a22014c02912b503be05d816701dd11c639c89d70611118e26484c10e65114e2d689c51aaa0a243a7443d8ede0ea46aa442993161b8c4c744238e4e1b6c4c4441f8026))) (q (q (ReplayFast.packedGroup 6 0x166c28e8d290a8d086610c874c8d0b1ddc3c387b30ee20fcc0c344ef93861d0c4c7401b8036114a275c5a90ea911ae34d880e813f11ac08f40918a7a1aec1ac86130a8210c42138091013e114a179c5350a62039c36082f28983296c4c644538d061a24275849c88532b244c643ad8846260a1a6c4291301046e4f189568233104c30340df81be02fa08ac62f1305010602084ef124101062fc851507fe10243868375128e0d344e285ad0ece010434284531bd20a0c1b8857501de046c1a48119022a0eb426044ef8d1e179c46b889f071626bc2a38549138e16141a6c70d06ea0b1219ec3c10ead0c462e4878f1b36347a11cc0d5000613ba0accb7707462ddc0fb8159061905fe216861882b32ddc0fb85b3143214bc30c4107940e041c5bb85a90e9207dc0bf8618820f3a1c3798a1881330d344ca835101322a74382888715862dac0e7833d03fa0af400e823881330ddc4ca835111b2284454e82f90e4a0264083892911be24c4065855517b22ed40d883b507da2aac60185e10bc616f42c48dbe820f2a740e789950e4a0d4446c837705f228441a683b31b662a7c5b5833d0152056408381fd057a239c18882391fda195464588e90bca305c458850904f50ae615c8fb48d2b16442e9466b8e7a19ac4d941238692048a335c6951c66201458f8e5f0cd511ce22684728cd7275433548498c4a0a84310481987862062407c69d164a27dc69b8acc900b1aa434d89748fc32124442469592e61a544be477b8f66061a372c2e1164d19ae33589750d56203a335c69d0d2a1cca2a6c5db0bba12bc4df401f8dca1c3c335801e88cf02bc67440cf949e1bdc6d740478832190c2a687350c0e26e40ee81df03ae315c3bd8783096a12bc2938467019e011a194c32905ae0f423e6c6f7140517262e48e5c8edf0a444c28d2088af1c5c22b8b068217075c0858d3c8ec70c6c607471389be1c4a38cc4fd15921c647148713852e1e3a243c509166501f6284856d0ad6275c098807d090d1bae3218bde82a3030405f40319c8e00c43c181511b361d72374c8a10cb21f32351c6a30712077c6a289ae8daf1bac40046738b8a00ac2ee45f382be149a2e9c5f31b6d042e39a8739021514ce2ac8cf687ef19cc33a86e10dbe337a10ecc6b07ed0186030821c81ff1cf407f448b804624da0a4c63f1cd5038e2a88a5a810f038c04341398272021a09fc13f010d036606c808681bb037404340db81b6021a0a2c145010d02ee05d8086814f029c043401980320522227c9090e3e25521d6c44f0aba150a188c8ef11b630cc470406b8b0e14ca01fc03f0d761acc4e5806a818f031c4c741a19466243209dc1b111e103fe7168d5c807f1a343598d5903421aec1d685d3003a1afc35e831101fe04ec219803e82771d0439f83750b0a1b5c2dd857d0e0e04ec18681ef010d0c461d686bb0d66068435f8d590d1a1d0439f83750b0a1bcc24586d70b760c44247857c81ff109c07f46d78e7e2f444ce45d38d761acc0d08fa2875b1aec35981a10d1a1b5c7d183ad128e24fc37186350e261d6c2e9873e875b35f4490891910e620dc4558af10b8634241d646d79ee6262a247c13b010d107e24780df0611068636b841f1ab21a343a0813d06ea1a3437481a1163620140f280108dd30dd4346836f0cfa2c6c2c046d78ede1aec359841f1ab204f435f898b0dae258c74085810cfa0dc477e853b143d1b5e469889b131e247c42f85bb029e152436b89330652380c3b183bf071236543748c6511ea26823b1c2d70bba176c0be87628daf16ec49988d31136263c42f814f06720efc16b8b031c06371c37483e91b1e06dc0d485f6883f356409e841f13b205dc2be441f9ab204f450786bf0d76273c20f808700ca05d436b476f9ab204f435f876f0cfa160c6ac813d0d7a37b40f28bc9143600423b7c76f14c9107e4e784990b0605ac0a2807308f2021a13fc17516ee16a4071827f083d1b3e39c8b9e8a2f1cd439f85170c05132e36784350b62132a192c2d70bca0c94319884c85231d442d98bc282571f843f387a50f1e1dac03182910b821444095412381d2048a51cc1af0bc128ce1df8920944f242c6158956942f05cc1438305074d281e7508b770da2303215ac2b5042d207e40f88f293e304d41b9462d8c5a25924f4c4811d3d0fee1fd896492a30ee449d40bf817e021a443c887126924464a382d912411e16488896482cf0e746e083710176059c20f47238ca21e12380cf530c6e13ac2a0467b92a21d421d2c3a513d119e60728c9e8917006c245417f8d5a1d52005c3410d7634844ff800b02ee05fa06fc0df010d044636888d481af044408980a901ad0f5e38087030021004e5948e47002506661eb86b50e0619ec3808011033219e41b886d90d1a01947a083750e82263c597896e8c9b1a0c275868881270b243268b550d1a024a316c58712e1087631687230d4608724f5c37106d606641ee49e996fa1d3a4f1c98d13bb13f404240e181c2021a193c2d7064d0eb62e283ac825f04bc4d049cf9c4e273c043406b80d626024ecc25d06e1231637c83cb0eb922c62f78b6288e7109423946158c2a184c0fb843500e522a6477854f12c121863ad88f281170a240fd40898b7e255a043c0870116022400848458e7e263a32dc59112c9130632d84c108f520864ad863f12c1) (ReplayFast.packedGroup 6 0x1e0c26085390e323b5c060818b021a23ca019c69f0c922ab42308603117a182426e85eb0dfe269c0f087bb103900263b3898d00660104004895700ca17e4052896507fe3d0c01c823312e102960048957131a1d9c019804100ca17e42a8864902b61dbc4b889891e861a3c20b8a27014a1c2c47940a5931a255c56382c711ae218c44f81b1023613042c685c10e321e0a032c94711ae218c44f897b001610f44c4897100ca260c21180a512ca056429c80eb1daa28645a6890a814b17b432485870a1200e43108b050e76170417282e708ae0b041374065887a25c4204803912ca056421a83468073161c2434009808200cc4a38767131a218c44f8455001200e44bd800b131201944b2862d0f0a260c2a486350bda108c28f873b0c420b9417383f10a7d019621981590a7203ac50c8a230ea500e600480410ece01944b2876f0bf23d0c4c4898d0c7e25c422a81491312179c4c6868f11ae218c44f8983075a2fac510803918b62794349871507e60294729812a80cb00cc4a38065025d01ae2e0806a83b7112426a84db0ad504be00489710a12038e669873a8013010401989470ece263446b8863113e158c25f823302b625ec4c489650c7e1a3c2f386051e86038c0978c25029200240db8d24801314342098863113e00243fa81da829313dc36f814883b726242f3898d0d1e158c2b98bea825f104c31f868f0bce181417282e70d9e00242cd87f51abe09a434986750dbe15ca071c51b01333094032c2df1269010601989470ece26344908f7b1eea24441bb804112ca2a7417c80e301820a443788b7512f6076c03285a91cfa0262032ca9d06ee0be40eb81df0c7e19840608bb511ae218c44f897100ca08c42de89830bca22c4289812e80cb151429a853708762ddc032828108a508c606085590a6a14dc2c2843b16ee01942ee8ae30502068c479801b007a22020edc9570ece00cc4908f7b1eea24440208965128e263454e80e30de225ec1488b750cc20ddc17c80c1176a235c44f81db046214e42c2811b0ab623ca118c4fd0aa218fc204852908c21d3434688bd0d962b2416084dd1bcd076e29a8537087610e2071c98900661d9c4908f7b1eea24440208965128e0ddc4c688d710c6227c0ed897b0c7e075c556868f0bce0be407184090e76030466d80af07ea2ed42c285370eda15644d0855b02361b7c714886083b7086c2fc8ee912e226241bb8863113e260c1d68635170e144428786931442003c3b440418436251c1bb898d10c6227c28a8a9d05f2073c064804112f6260c31a81db02ce26241d68b870d26315c19b41678d7627fc2718ccd0e9a199c0b341db92f6073c2f881b71376188c4c4872f0db2138c666874d133e059e32a8a8081c70b0400683b50dc209141524041928e31ac54e8549131a235c431889f0c7e1a8c0eb8547008216142cb87831ac23b4c3014041847a2ec2019c7670082262411880830f0a25940718549006626344bd863f0a42098406081db12e2235c44f8167015a032406280ab0e7635a449088f30ada17941ce8309069217042de89350c8235fc6f34261810625940a780d117860e7449041db86423dd41a2839d061223cc072867a82cf08c4041878512f618fc4b285490a3e25c410c835111ae218c44f8c110a4203040b383750e9e19ec0b589d903b61a8c085868483b70dd41a8873d11ae218c49087db1b822894138808b07620fac7b487ea82cf1e144b285490a42030428f88d710c6227c0b38921073a37043a7867b039e1a340b589af144a17ac1d88afd1abd059e35182590e720b6c6af851e8107086474e8290806701044c4876701c60d444c688d710c6227c75083a90d761bc44ff84e3001625c44b2878506ea3a9431589211eea152425189df098a147c4e385210d02020c66680d10db219540e7803305ee0b1c16d868480831d9c0718351131a235c431889f008225ec1d48a07068225c44b28785124215244e3852101a2147c0b382ef071230e439d85f50d0a1dcc252877a82cf059c31a898282cf281c4b2854907521e141a08f750a3e248429080d1138e25c41a888d710c6227c0b38ea50946076c34285f51a71076e33083ad0d25059e1d48a0712e23a8446b8863113e1d3c33d868d0da205ac330836d03ca0dc41d8826104820f9c1f481b505820b1c0d489e907ed0106330898d0bf2076c490839d074a1d3c3a884c900e60a2443d82831bde059c6fc83710642056c1d88aad01de01041a4883283b7179c347863f11ae218c44f8339155a26bc0ed82ec80830d441ba8041066a2592176c3390bce0d4446b8863113e1cec17680af0a22143417c897112ca0dd419ac5a90ea10bb619c8aad0bce18fc39d83f50d1e26bc0eb81df1aca1dd400487cb0faa1f9c1768335071631a40d7804907da154416086da85db339425286c083b7075c0ef85e70d1e0d4416b82dd05e20bb40ed833519ca104425286e10eea231c33a41db8bce1a3c1a881af07d20fb40b283b1058204a40c2837307a609043ee83f70ce2136403f40e386a2263446b8863113e1614750897b04321d343a889890d1a0a2c1ba8ea5073a179c25e84a3098e24847ba89af155a077c0eb851d12ca336c16e83350b1a06bc4b88d73075e076c6ee817b0b76157c0718956866b179c3c587870f961dc41f983350d8319d437082488a3b)) (q (ReplayFast.packedGroup 6 0x66602a89bc830b01543c1418180aa00d4390415b80aa26920abc6890d162f1c0cc89f107ad03fe07f873e82ab06cc4608900829328044c141358c7625fa097c0db007a0482095c055006a0b7c4d58b23079230bc6bb83d109be305403f80b501621f2c39d8b7f06c609ac63c40f186b60d8c0aa837e816f142456a40378b0a3a1a01ac89f10ee0cbc01b8877006a0efc18e409d8ab232c204dc2e10fe101e612e8255027e04d4248807280ef02344f540758b42303a02cc55908662a2202bc1590a7210d46aa830c80ab235c02a88b3115e02dc1e482a880ab01541d8812e80ab01e403b807500b2015402b80f1080a052446b809b119e27dc465854911761d743af86d90b7621640ab409b81360274095414980ea01dc02b807900aa016420288d713ee232c0a488d31782307c50985bb10ba22fa0abca13117d052603c807700ea016402a8057183e16ec663840511ae162c2cc89f70eba282445f88bb11961b6442c88ce825f02dc154412b8dc618d438b411b8caa33da088c13900e503c646b83bf115d02de19788ae815f16fc77540a58a2e1cea051c4250a61024e335873e812314f404981110d76184c1ac809109723e145bb8a9a812703c415d407b8d061cac35c82a705a901964c78f7110dd014663785dc805f0bac5618cfd04360144012802f07060b645028d7d0e8609dc25a877701261ecc39d807b00ca000c0dc8352812f3a2c4c1407b87061d0c028843714ba06e42b4806580a235f413b83830e8612d401780250f161f2c3c387b70eee1ecc16c81e31576092c05b813300f60614095405185b20e0c17e802316ae01440178d7d0e8612d40b080650bf2028c05287771b961ecc3d0833f0e7619a41ad8361030a02ac04b8132814b0e0c3a1859905b20e0c17e8d7d04da0d840558cc5030a1d0c0b08b57067e03543cd87ad140a04ca051c2d907060bf43a181611afa2d5c0178519015e028c1368cc506c206142b481330f621e7c05240a3815e14640b084b500461ddc3d080a480cb0b641c182fd0e8605840118b5700ca146405780a3014b0cfc06a40a387061d0c6be84b5005e0b643cd87a10f5a1ddc6a0826d198a25ec1b083cd0ad204ca032c38316ae0cfc16c8d7d0cd619841c182fd16ae0bac0328fa4812f36ec06a406587061d0c0b08d7d096a008c01782d91a8234f43bb878b0f661e843e58239049616440324051805e0e0c16c8d7d0e862eb46c984b5012e1454051859500a22d5c17e80230eee1e2c3d087cb014901460518383175a364c3a18d7d096a00bc2ca80250f161f2c08d85690f720b64175873b1052014204bc097014735f434f8d9307062eb43a180a310da04bc0ab85d9023606e46d887c6825f00946be869f07061d0c25a8d93175a00bc16c87770f16024c3d987b90f961cec0f1811b016e06e47f74065872a0e0c3a18d7d05b21464064873b0266061403240a387061d0c6be84b51b262eb401782d905d62d5c17e833f004605843bb878b0f661e843e582390a32032439d80651eea0f2c1e680a3116d019621b8a5d00ca028a04bc3830e8635f425a8d93175a00bc16c8dbb0b2a211c44187770f161e1c3d087cb10da025c5ab82fd014b0cfc11c409787061d0c2ca8d7d096a00bc16c8097014904ae68c843682370e0c16c835d0bb20a6c68c40a581261cea04bc569189e06e42ec409384ee3b14028406580f604ca017c38305b221fc02c805500ee01e402b8075005e1ccc32388bb070635f43a185850a6a14e420480930a8a27cc2ff8559012d00be32388bb07060b641fe88bf1afa1d0c346858500ca024c01789f2812714d419f855b1145019606082fd005f073c01740518bfa06f2020c3f5190100e63778aea8067153c479401f8c76242a00ecd5500d20c32004c0090066255c00e801f12f600e4219899d108900e64c7873f0b0a335c4ce401f931a0024019801d131e007c584899d0b0a102466b8956803f22f44c1401d8066255c004898f131a1a7c7bf897b003a15142aa854911e625942198ca31dae16140cf401d931e1a7c4bd86a70d4a1a344ab801f12ca267401c8a1d128e007454789211a9a184c48584090862147c3f18739076224d44388982807326744b2898f11ae218c4b887850e86147c1be83910f061e1c6db87ad0fca061c1f9841c803f263c34f897b0d4e1a9434688d710c6227c2198553149618644c1890b0c5600740e78343059225c44e187430722088c00f82051a9613dc60185c10a9900ce004898d08aa00cc4bd80410d1a01444908065005e18644b889c309de102408d8375007223cc4b286ad1dc101964c786a70d221a942a8864909fa235c431889f039e07d40fb890b06860b246da809304460a8447980a500ca267458285e3003e060426f8de6814b263c35386910d4a154446b8863113e25c44e18b05003e17042de8de680cb3a047704051931e0e3402881cf03d101464c7838d005e13ba020c009131e0acc019897b001226343248455144e263c5c28971003a141c019897b0aa200244c6864908aa289c0fa898f170a25c400e8ac7057a235c431889f00a223cc11d81b1023607f4260859f0b3a24d47148dbf0316063471f40338aa200244c68649131e11542fc84fd0d3e10a46168ac705820b1c01983ff082e102446b8863113e269c3a08b0912420f8c0b183e50b0a) (q (ReplayFast.packedGroup 6 0x48c47f81ff1251089e113835d12de25c41dc8673165a29ac1fa82bd0961099e1dc82ed07ca1ebc0cc826706bd0af636c83b9109606c456883eb0bc60de41bd82bd052e10a42798261030a25b427c86c51296194439643f592e20fd45358b2d044e19cc4ac83b91096259c25f81b115a20fac2f1837906f60a5c2148261030a1f3c20d8e65059619145d844bf92e20ee459682270ce612c6494845794560b7c095800304950fd6113835d12de087448a8971077219cc5968a6b14560fd44b3845711ce12fc38581ff11fd115e5358b2d0772212c0d88ad107d60de41bd8429030a0cc44b443f5843a2454425815919563b844a588e7036202141f58545052e08ca113c35d12de25c41dc875f07660dec1bc83750b0a087448a83b9109617142e185d10baa2cb41f58297085208cc3cd87cf030a0a4425a84b112b23b8447380d7044e259c7458968844f332c655896b12962f5411343b38772374c535435d92e20ee42ff837d1baa1d7a1adc55f196102c616f83b315960d6c1ae83e907ce099c0588456836b13442b4412f833e0f4c3cf8570809b04144ac854910962eac1c783910e7e1aa40cf879f009a147c1268526809b24540828b090e7e175c47f8349071e212c1c886a900c61fec0c2896d0a92102420c841312960144026865703460fd40da855d129a04ba1fac73f0d520a946b583f50a41175e1c7884b07221aa403187fb033e1dfc2ff85490c8a199c0e985d68ccf320c028802107ca08a2324c0e91ed1191e3aa864186d609545bb462d85ba08ea2e5c5cb0b8608ca2e5c1810eb515a62e581e1100d155e1e78a42892f0dc43438139178d123619780f71595005e2d98016830726b43ae4133834a03dc086400f87660ddc16b8c691b662dac17c800f06ba03240c181330e761ec4285823a85e7155c53e40a3814615a215bc655056d037617980dc822330bc6c880f502b501e612d825500f2004424684970221182635481988bff0cbc49445fd8b0a3b822fbc5e5019e108a091c55f024608022f8c0f7040917ae1de82328bb3394c1708316843b0ddc16c8351067225c44a88b2d14d60fa41f3802b08521e6c17c821d15ca06bc0d88cb48baf212c13b81850c020a9478745d38b42174c54789148ba716844b88d8d0e7e22e44b3868d096625b428f8a6d0e7223fc4b48929135a21c22b8c523055e034a2b6ca8f12c515a62988535085e038403944d980fe3b6a0d3c1a709b1103620686028acf1ebc0a9455384160eec18b417d877a05f41f4454d877e28ac719854710e208c417187a901f1151e1038e3e8a8b13e42eb841107d102a619782d705f2363c5a88bd9033e02a4609453f865e0efc6e98a6e83ff22b40ff812a8a5318bc70e8b2113d90ade0f98ca8802b167400a42b58b92171c102421781520c6210ac215042e0ad415b8c048a3b009c01185248a371e9c2de85c1046603e46964069881201a20a9c0ab02a604c228ccb391249141e07a837906f60f32282c5c9054608ca201c4030c2513be3e1823289b3081423044c792ae260c479890b126a081c38f42518b6628da00bc5b116ee16a4752801704a1006e2d88b770b52094c00d44c38cae140c23d4123809a0d2433c8122898306cc3ea44bf8b7e24a2155c2ab098508e611c8460897b08c43df820c89730d2476e44ab941602fa252c0e9069207d418542ad855a12b44d18504892b10d424a443f81d610fc03944858ca232a21b4c369124109ae1f582710669000631a80010dc638a43ad400195b618d42528a09031a07a43fa82330dc60c0441287410e7e058c13584a70ace06640008484894b1b8c38a829315891256363861a872707641c98b028917218c42986ed10ad025e04b897a890f19ac3a0446b92f63bdc4c14101820202fa230c69d0d36061222bc1af035212ac0c24453835203e2224cba912b910f611c8184813708140c24035806a026a02ac0551b95011e01a8055008d10ee01a80550d2910de02a846a886300d402a854c862300d402a83108853015401a87128847015401a86e8883b00d402a85d2806300d402a803080c301540304417806a1ff2208c05511150ff602a86a087ef01543ff401380aa004a137c03500aa09ba1fac03500aa122a1f1c055006a2f4a1e9c03500aa357a1e8c05517cd0f3601a80550f91096602a803504b10f2e02a88c287930154421427b806a09ea1dac03518310ebe02a8c508647015401a8322875300d402a8dbe8097015401a804a84e700d402a8272874b00d4366439580aa00d44fd438380aa00d4543437f80aa00d477a436380aa00d45064353806a35821a3c03500aa366a1a0c05513210cfe02a8e92866f00d402a89b0866b01543ed432180aa00d463942fd806a01542b842ef806a313a176c0350da50b2601a80550e890b1e01a80550a8d0aee02a80350dcd040e01a81028567015401a8d488173015405c42a980aa34da153c03519190a9601a8c56852301546324289806a324210ec055006a0872141c055006a1252136c03500aa17da134c055006a31f2130c0351805092e01a80551829091601a8772847b00d43b6423b806a1dc211cc0350ed508ce01a8055134108c601a80550f25081602a80350f1d07a601a80550f31078601a80550f1101fe01a805500fd06f602a8776836701543c5406380aa018a0cfc0550f0d) (ReplayFast.packedGroup 6 0x4f402643ad875a263208dc559023513860a28574879f0f3c102449f942e14e20f7ced7085a156c76b8e01098a158c7cb816b03de0362201c3f50ece29fc16843878a1e05143aa88091d490b463298b6905a204f40a284030c260cb426282fa85a3194c2ba82a30a8213ac201849f070e01cc27082d305a10fd6750874f09d63a9214dc29b07e9173e21686128b9b128c2e68c60897b150425e42ad886a38ec30781f7055917361208ea506d505fe0bf80868b9711f417d45c78eba1bd41fc44bd89d601ca0e4c37103ca07221fcce5f145608ca046c08d039201da003c2330f8a179c4f08aa7000e0fe456686290c6612f22dbce5f068e1d7225fc4c9097e00422dac59b1029066e0cd814a8b5f0bec7e8804c8b5b0d545ae8f9f0ae916ae2af8a348b5306bc0d4809a8b4f03141e944718b0a1d2c238444f889e23c2006c5ed001a3bc22c1c5ed0dde280a2c0c6550c3515f61c781988af71c54257871680b7017402d41ed8c6607b203cce8300f1000634880008ac7158c2db45798ac616d200cc563003112862b184a0893b158c24e414b8ac6052a026c581009915d62be804c828b0514026448f891e01322a6c5a7009915162d5804c8a8316bc026451b8af2013209bc1370099143e2ba804c827b04f4026414382860132277c5a9009913ae2d6804c8993173c02644998932013225fc5cd0099126e24d804c8927124c026407d8e1a264a030c59100f9016e02d806083db001c0f6425984b20be2258c73d1015125e19c86a288ff2fdc55c432d8ca6223202bc15900ad04ce196813287a7009c1e943d1804a0f420b8c07102e10ed601383b488e71564239441d8b0e2d921e4c3c107910fde2d88d2287571afc46a435d88aa1f8217dc57b00990a8e2c1804c842308444c540d9807a0362146c93f16e224f20f3c1e71e0509ee72f82a30409094622d8848846b144428482d71606075c17787d31cee06bc0d8827a82db036c5cd411d823a3b820a6c9f5083901e634180790d01036606c80be827f1bf4090c1e91039047e2a7851f0a4203341e9411d9dae13143248af50e1637b47034107926a263c23f898d11e6218c197810712f6047449082d705da047c06080e7167a0bec42082f9146e242c0e78375071613ac3aa804d16ee0d7414689890482179c39d851105de0d7c0cf86970ce9047e4c7847f131a23cc6688251131e23cc6688b7704ca156c664804d1af610242c2847f131a047449082d7020e25ec19788630a2a047c1f784250e02255c4c486430aa21bac2f3869713061cec42683f709e21444177823d0fa6067c28d82cb071606bc4e88cdd02c9047e4c788f319a2005c6bd84090b6616c423f898d023a041c01e8439017e04fc4c1814d1d310476083897b1dc23b5c1ce864901d2005c2d485b116ee16cc20486ad17ee19940b885e9039e26d403b8f0d00321504303849716bd041e08e839d020d0476197892105ae04740608c77075504763628b310ab633446bd85b10b6610b400b803d017e04fc0b68121023e047411a888c875703040738a190eaa14bc1d5447f8e1a002221ec1590ea107260e488a687eb13bc12443e58f960a621cbc4c909761a1a1bcc5c70a090d7e241847f08790916012870d03be075c0ee80d581aa1cec2f289830f1a284a06ac50905de143c28887d3047a09143d0835f128e0ddc73b82f9036206bc06a435f8b7e284c3ad878d0dee14121aec39f04aa0a3218ecb770145037606e853485e710844f542ed867235e2146c2d30519058618f85dd030a05841c582f88543176c51c831b0309015e29c8057086a184454d42838332383a135ce19033d08361c68339151e1d042cf859d0d3a0d8c0cc8e5f0782172a0ffc6b30d062cc40c1c68114823b92026c971009a24540c18e8d1251060e4b8826b12d2060c3178971009a245472f8e33163e08cc19c81ff0006001c69e810b0f2907fe4b88969030618bc2f2804d122a397c7198b1f04621efc11982050672212c13881ff14621d740c2861f05060c6c106833105ae2d4413a8297816a092a138c62f0bca0ce4748852903be0b743ac8607047a0fc4523418392e209c40c141bf841a06fc0038aa684e325c4138804d122a397c4b48e33163e08c43d482050f9e1ed419c87590dc624a416b8e8d16a227346c782090596078c1f582fb03623352138c97104d726b43af42279c860876102822716f20c7c0c2404d809a07fe4d68970809b25c472f804d11ce07fc3af875d145609ac10e896e84d706c41a2855512e2212c6ea838f07d60a5c113c395028339940a0421d83620d142aa82eb0e7a0fac1f48297085209c43e787d90fee0e5c02f815f02c6178c38884ff05e60b2a026c1ff12760bac4b88105125226b4026873d073a087432488ff1cbe089a10ec32f03fe25c442589590a92397c537875d1456087410b85210b3617542cb826b0a7d085e150879b042e034c0af8864842f02b410b42a18f2e081466a82a10639087639c821c857b152429086cf043b1434125404d92520cbc4b889ad05d6212c4b782bd12b226a42a48a950ba619cc468804d0e860e3c5378a2b04390af64b889ad125204140ff893b1dc23b5c2628ded0c9223fc3af85c5044f15344b4421d80620e5436b8054809b25bc4d4804d0e8507fe2ff821d122a25c411385490aa215544ac894b11ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2242778cd7084a156429a806f00320fdc2ba8f5f01761c1c09b819704a60b142a18df7142e110436c81cd03fa2cb4146406f8112005c39e807112423dd4004870d07ee041c752806f012e16145bb8ae301ba262412a863700ee0f5a04bc07101120fdc7528cd70eaa1024346809681bb06c42ac897b10c617042de89830c5e05ec4288173126a0b5c19283bb187227e411a838b033102363af83b10c8d01c606e85bf01120fdc7528559002e284c1d887f30c82023403840dd811201be00b84ef010602342ac8cd700de14d2046c55f0b5614d475280e70589020e27780830ece1ad43aa804d1d49022600b808901ba24847ba8911128e25ec004837705f22a74176824512ae154443189210a2a1cf427780ed011a23cc2dd81b10196056206ec089087a0372076c4ef19a2312465e85ae81bb005c04484ef1ade0232044c0170e7a052c06e89211eea041c076855512ae06c402180090e1a25ec431893505ae0bb44c185e50aa605ec04481610be20aca044c1050b8208cc3eb81990d5e032c2c6819b011103b606e873d020e052c00b89211eea03b20b9c86307d628c40b9818482f71624198417388520814149846a81db15544ab897b0c8621440d8804310c624d416b80ed035a311c0b0819905660eec07b818881db25ec2f3893505ae1cec2888c390aca255c2aa808509f2170449a82d712f6190c42881b10086041443189830112154c0ad80cb1b8e0aa423240dd82f6020c3b386b5029603b42ad85bf01061d6c36c8e830ebe03741d8874b0c8103b600b817b01061d9c35a814b02e61d7c3ad874707621b643238ea5094603b4053818e83370d74206418f932a238c3af882f0342098c28c818f1672237a0c7c1ad0c8606c4656827b0a0a061414481df1cce18120c4c3eb174a08120bdc7f302e716fc0a5c351002e145439e84ef011a16ec26484bf051e05cc0a589891242218c7ba810712f6255c2aa8ae30362190c42885e102b213d466e89c91462058c0c482f905ae13620a5c01709de023426484bf029605ce277808304b61d9c33c86b509263a9a0acc5dd063e16920a5c01709de02342dd87f2811b02342ba82fb0ab605ec17a40ed89221a02026c493009a02fe30f814307ad027e39c82fc811b33b417d40718a6a05ec0388173073e03b418e407184ae2764036831c80df05ec13f405782e605a413f853880370a6c4f24017802e35542d88ee10035010e27a85bd0bc100f641783e707d21fac01581b1035e099c470401b802e0e743828375003610f401e401b8036005c6aa839d0e0a16c41ba849305f616ec3af803c8037005c1ce870506ea006c697867a803712e400b839d1aaa128c1ba882f0e0a006c01ecd2f11e5006e3f9875d0b8a07e41f383e9035e099a00cc08d0a69005e00d8071002e03a4186855f0ede015c2778b770b6616c43b381eb0a6e0064212803d017e066c0a58543031e027a00dc05702b22ddc32a801700ae1dbc3a4801b010e14ac29780c102b213bc03884b90ece01bc2268359008611d423b43598e0a284c47981b11479015e30780178e7a005c08286491cfe015c332835909de0e8c50981071f390e8e1d88df90e090d667708017802e015c21c8017196601c21aac62f12f509fe02683550ae9005e03880570cd2161427786851e2212e400b87050a1e218c4c488f3126a251c4c18ae305be17042de873b187214440ad8316802f14bc27783f7002e09fc57f80870cae113423985010942101a162c2c5146e1d521a5c34b001102362d785ad0a6101c60388b77011a1b0c3b781590b6216cc2778767074603a400c8ed7197a0d6473f4019978209540b880771e1a006424e8678874701c41d18159087319545bb43a380e202345bb86c30036021c1f780c111c61dbc3b3815909de161425c806f0e0a022450987eb0bb9023603881590b6216cc5bb84ef091a03a41d18ed7087202343828a131f39023671d808d02e11236038815916ee123432ac30d03d61952246c4b900e213bc0ac848d018201c425c84ef02b2161400b808707de02243f98ae311e50226471882f0b7e17042de808912f623cc49a898303620214086811301ea116c0ad8b708d0b02bc0044655861a07c4448408b9c761924045407180e2183e3aa876f0d6a1d9a287c5bf16c11236417843d126a25ec4798957128e26244c18b6b0c860b7c24684f10b0608244fc82ef046110f63828a1280e3015c3a887550ece1a340388a37081232f404b843d0e0a2d84509860e887b143c182c5bf0fe5015e21e80570ecd01c632a853880df1ad400d876f0e962ddc0bc8aff04fe224202bc6c502b22a6c02b875500de01c41828bf48cf7284c479467987ae3a1233ac343121519a63a887550cab03ac51b8766811b023400c44b99d6a1c2c0ca43a3874612e231ec9b3134e263a0b7c16f0c3117ae2e0823287770eec2f54339867228c4054463380e62ddc29a81730ea90d2e509834a8b4b16940de8802869713bc3b38a2f05171d343a8828b05f615d44ef834a88bb081c31e8cc10bbe0894111845b08ba0b0c2d485e28c53194c45a462389261a2230fc13d0c222fc40a2461189361a022f7c4931f51082e5ca820b0bde08ea105cb950c461884105826e8c1f16ec17d45ff8d0220d424980728bd3173c5b484e08baf126417d45d3897e174624982fa8a1f) (ReplayFast.packedGroup 6 0x179c0d8803701fb1a6455589ec806f037401b811e81a70d242388ebc810b120427f80d30f461fea038c52102a63472003c7f30b7e17142e1801b0e1a005c0428995000e01c429640cb954a24aa038c0af1e2201c43ae8b99034218bc0964071815e0f6c038897d0c5e041a003c95f12b625741e38ff312263bdc317835114e21d741e0885100fe0f9400340858b8a170c00d870d002e1cf404180850eba3ef41e083bf17320e8c4958241000d02161758f1109160f543ac85c50b8601c41b3892f12fa1be41198529052202140828217057902162a485290b8617140f487fb00fe204c476838106620144357863080e31d642a485c50b861bb437a8347125a08cc3cd87cf065e01c43228097035e06c42ea808481070f1c041408d955e032a042c20f010a0b5c1254089817201fc00387c30f8a1f0414c8285037d021610780d3057901c63fb8aaf11320a440c280850b5213fc1f484190be5016e7578b67097900ee27585d080371d9c00d803b00b61b64271862b002e002c4ca86bb0e9a16144ff817706ea002440c8b2f165a03d42768943111e20fc48783a70102099414082870c9a059c3848385051e09846c2405b8d761d344ff81770d061a0414089df00e500ee4c98009002e00ec4ca8a63024204dc041805b12e6245c3ad85c50b861524040875d1c6602240384081846e0202044c59709f63612038c73307523fac1c484e680b71cf400b8009007626544c98121026e020c2a48a6318b601c42a48a6301fa17142e18c5b0a922cb4531891906263bdc435805b0112023411981e9010a1fbc27e8d3b05d20aba09bc99314c625844bb897f123a1d6c096c5e50a921884085875d1c6602e41538271010230441544121802e002401d89951326298c5148c970a92048437180fd12e5048601d8009192e005c514801b132a264c531876712ee25fc190810714d6250c10c854109d63a945e141078df21bdc2e28759021628c4294826c8077006c3b38009002e00ec0838a29165d041e69085850a921334083410d8d761a0c34088791f0a3332038c76107c237141e183c109ee01c2083cd210076161472f8c4d0b7e02dc68e85670a0902be53c8836810b16a414885e2807734842a084eb1aaa2f0a00dc01b00121c9c3b380af01ea02f200dc0090e4e2cb4090801b021a250200dc0090e4e264c5318121165a006c597803b1f7a114201dc5490eba2b6c3498e5f0dae360c11981e90f8a0a443f78d8509fa00ec4b98b0705d234ec28f403b820e2ab200dc0090e4e005c4af803b1f32021400d41218e4e29c4498410d9b06397c36b82330f8a1b7456d8bd5165a16fc7e68f6b020f15cc41340fd8c7e125c36b8e5f1b06042c119826d054e020200dc9611042006a07acea107ea150450c40ed85b20ddc68d8a9c81cf0a940c240dd8d1a28dc301814f07a5032e4288184818735dc1c140a7865e24d2050cc671262241c61e897e813f251c048853d01fa248204bc3eb1cc60fa2046c233040a06641fe841b117902261e082c10a26361c2bd8334810b0ec46fc8241104a2e6200dc01b12bd020e538892680ef0cbc5b54071840a01be1d483fd0e29015e284841b0b1d014e09086fa803700ec4ad89130bce26bc0ef81d70035010e0fb889280372b6c5ea86dd1c52063400d40198f4a061200bc01901121b1459880430106006404486c50e1a005c4ca851500a610f44318957128e3dec48889830c720ddc10d865316d20be42e780a711622a7403b81cf0a7a26244fc800d0b0608c403f879f04761f5403881d505960fb2029c0430106006404486c5002e26542fc84ef0eaa0dd45ba805312ae251c7bd8911130618e454e8bb50436194c44e81cf0a7a015c13f898900e604a4006858304ca0d8411881b91b61014e00b804309de006404486c50eaa2dd402985bb099212fc5b083d70d06093c29d863280a72dd41ba857505f605a405088cd0a86156c1968705158634bc4704043803202243628b31012e020c044870d002e265439e805310c6255c4c181070aa218e40d88043010a24d416b8553011a01bc118807f1036082a046c0c301ea0432042c017003226540448083012e014c4ab85510e7a041c0d88043130618e41a886c5010a2b8c2f0858509e61d541ba8ea5001a34ac69784350996227423e809e810b014c4c18017132a020c04b89570aa21cf4083863910c624d42e085ed0362010c16b8553116227e410285110aca056c042862509f2116c08980cb030a0e245558b0280a7005c00c8089012e1b142df875f0eb603741d886d9011a1d1c41a8ea50742014a06ec0dd012e16fc5c981ca81bb025c2df80ba80a72fd45e5865300a5035616d862c8177182c4c140978106006404486c5002e2654277875506ea3a9421a8539018205ba041c0171242020c4878c4d0106006404480170d8a13bc3aa8375012e10cc24f8484812f248448783b91a5e23741b485bb0aea0bec2ad8cd11ebe065c05085428107005c041892116722432041c01701060f6c49081a10eb9022600c80090ece1bc4503808907720d2a044c94112861b74597875b09de16ec1454077825a0eda038c1af08cd01be1de80f716a10066044806f003225ec00b89111eea24844a3837705f2030454e81d705da00243868f7b0436218c2ac853501aa13ba00cc06f087a00640378d6e8033)) (q (ReplayFast.packedGroup 6 0x13842a085fe803b397c057895b124e25742248913077e29bc7198529163e0b5c5a88a310e761d742dd83f9016a15d40cc824b0b0a0cc2006c01b0006015c5f0801700361c34001805700861c14330805b010602f403b86b50b7638cc1fc800d0b8617140f487ef040a1f3c39d803b1aaa2a6c2c2854100e60994042892b10760a9c04688f703e2265c00e408d83da074c56b401d84ca086c0f88097003a106c2d440858b8a170c71982050f9e0cbc43882cb07d606c422b40778bca187403b892a801b1e7417587370e720b7c17382e5125620ec11e841300760abc54d800d0199020e491893d107e0cbc2f285570ebe170c2e283f90a5208c414880710e760cfc6b640718e7236e401a405b925a24fc19782df164617140614043924e25741df832f127213b45918875118a293426f8457040a010a02bc6b5017e0e7474383710a8213ac4cd40078b0e16fc1bc85c90f5e142403840038006005c0038f4500a7152401040078006005c003843d12ca262449a89470a120b7c4fc8982800f000c0038989167224ba003c0070006006c36285f9002e014c4318965126a14242c3832f0dca260c28f85210bda27e420480c1041e0b5c490839d1d0e18a46e081c902d6242c0e781290af215bc2518483090211741da4053860a000a010cb39124d000e00b80031e8a000c2a480170105000e001898900361c347de892f06ce00844a080bd1456397c16f8bb908ae08140298871008706c43e780968043000c00d89891f7a24bc003897d0042246c16b809910e22412010c003002e016c4af4003800617b44c18021000617b402b8007008602f4336891917ba0ddc49f40438e0a17d42f6873700361b145368195017a28ac37a866d125a214c5ee893f1cbe04ac283854a8043000c2f68983000e006c362805700061cd40108995015e17d42f687370fe624b448c8b991cbe170c6bb8a311b1e09b2010ce870b0a15042758521008601ca001c057000e006c0108863126a0cbc04289210102000c00789468007260c49a832f05ae154c431808d0132242c31d844510e208fc57583bd0dde08cc118826d05221ea4571800301f1026607a86c505a2194c5b484bf070e07941ba874b160609fc621408d930624d42dd808d121618ec2228aeb0316137c2b4408d8d8a0b42042c01b000e1b1402d8a6d1f39016e00d80070d8a3a1c2c2854109d601cc0fb8c7b0039008602d89950fe617142e180af000e015c00d86c5010a243449680810dda38cc05e823108061dfc47b863b159a33bc1368389047e076416182dd045221f41378020810b0efc1078aa50eba246437a82d71b8e28c46c7824b079a06dc193405b8fe6170c003805700361b142fc870d0e7a016c49686ed13ee02f41d883c907463a1c2e6881304821504275867100e60994358405b8b8a170c1df832f154a083c3ae85b70b8e214c37a87cf00b61ce4153824b065606c404b405b8dea214c107832f0b8a170c372873b047a0b7c0fc8e870b0a150427585210a3e103c039840b007209942024057802e00de0418964801b16142a084eb0a3e148403982650b4d001e00b800712ca15244bd89890bce006c00685090b0e107402b873b0a3e1484209803712420b5c49a4037815a152403585870a121c3417580371b8a2bbc2b580850bb500de056897b0e1a16f44c1862f014e03044ab886300720aec01b890b034606c4479834906c900e60d7815f00a20fb41f487f7052a081201bc5e70bc60a0c34c8aab0c09003600b800712ca15244bd898910c600dc6e2800d132a24844c1862f011a21442f3810b0161003600380a7002e001c4b28549006e37144bd898910c6006c4c1862f155e00344a38099126a1c145b585290412039a006c96512f618bc55782eb0a9237142f388630e1a1cf41a880390b0626e444a8699022e0cd402d800d0b5100e61a8896512f618bc55785491b8a179c431870d007206a40d888f301ba242c14285df030a08143d287e90dde07b4310824909aa278201cc35112ca25ec3178aaf05d615246e285e710c61cf42f080fd00b60a0c01c8934819b1cec1738570806f001c4bd89830c5e005c4b285491312179c4318037132a2484085808110a20234058c2a50e760b741e9852305e23c2201bc007014e001c4c4801712ca25ec4c1862f155e218c00d80370a1a034c4a380cd126a2b2c058818b01f210443d340cd800e262400b801b006e034c4a3873912ca25ec4c1862f155e15242f38863036203f4083890b0bbe045c2cd837b035603342f183ed07d2059410f822102060d5c0e282a6822f1434285818505921fa415289ef03d9041e00b8007131225ec4c1862f0362006c01b80d312ca2abc386821b128e218c49a870509e202c404b84110fa1034e39c897b1306179c00b896510c6006c38680d311e624d406e847f1216136c438820707760e8c153824103a6071206ec39d06923da475e830701ca13ac11740d386a20bac4b2873d12f6260c31781b101fa2abc2a48863126a13c4069805b0332086c43880b908fd034e0d8859b019a178c09981b480b70cd40d98ece806f016c4b2898912f6179c39d82eb130618bc55785bb0a92218c49a820f0dca13c416f8947112a255c01b88f301a6157423f890b0882136c142854301ba04bc2d48e870b360abc23885e30812045c5c440378c5e) (ReplayFast.packedGroup 6 0xc4ce412b80062702094c00310cd04960018398811f000c0474029800600a2090c003048504660018576822b000c166410d80060f12085c0031ee1041e0018f868207000c6ae40fd80063cc207dc0031e4103e600180fa81eb000c7e440ed8006378a073c00310bd038e001898681bb000c3b240d98006247a06ac00311e1034e001896281a3000c4c540cd80062602064c003131d02fe00189548177000c2dc40a9800625e202fc00312110176001894480b71aac304402f8eb6393439f40178006005c4bc8f55000625e44bd87430a7e24aa00bc00300b60024408805d130225fc3c8802f1a822ef45848b8b1b06208c2c2801712fa006c1478405065224b202ec00300b6264c5318811001217940678e5f024a35045de842280b7016c48c8983000626041c687430a7e24b202dc00300b614543178a6300ba263c490802f177a1e44547863d128e16142c580770aea12fc001898f005e251c1c6825b126a0dcc1d880a880bb000c31785e500ba247c1098e5f13aa17da02ec70d017602fc3178e690bca033c72f82050f9e08cc3eb823100ba017c1c581af1cee07742258ba705ee1abc06a83f1159902fe3178e690bca033c72f82330f3a145405f838903be3a444168d4705ba33a473340bf8c5e39a42f280cf1cbe08cc0cc831b066218bc2f280cf017e1ce406183bf0eba0a5c5a840c3800624ca05fc0030e760b5c49940ad80063f244fb80ac81772ef431785e50426397c2fb40b78a9a1adc026402b8c5e39a445085e5042602dc01583c311a2130404b40b78c5e17940678e690bee01fc1c887d502ba1d0a05ac2b510560612058c18506be1e9444b40ad800625147e480ec81230244394409f8e0a02bc1f140998a8a006a048ca410d0102161918924810317241a388010621016e4ca800300b6258c489884712ca0c8c493405b8006020402d8b0f12f1016e2a480811b5a000c42f898f130238cc72f805a810719ac54a40818006247c41b891712422a542cc85490ce61aac3a184cd0722108c48c4077827a2f1c05f405385f6126c2704043882a149a01cc5850ae9006e25f80118bae15d40a18010802f2b6c41385bb0b9500360cc81b3077608cc3dc83170406078a005c5bd0bd5001e2df85090ce6001a001c043000600e4005801b002e014c4b289351e8a248428485870a3e10246668c21039e19443298b03021a0dd400640538006002c00d86610e1a005c029802100d7172428485bf0b0e001e19b8c4d000d010e00d80030072299c0ca800b0cc21c3400b804312ca24d47a2890b0a12161c28f806b0812333461081cf130618ac328820712ae0894111845908be0afc31380770bb5010e0218c4d0015010e001803900361ad400b8043059e100444786510e3a3a1c17983ab0c26254c12e842702d60362021c01b0006002c330870d002e00842e485090b7e161c00383368073002c00d8003002e1cf402180390b46284c4b2897b126a142416f80e280872654330870d0086218c4b2897b126a3d144908509016e161c08a82d701a2032412c851f058e0e2420d83af030a0d4c30240438cc21c342df803b14de011a01dc02104c6142419085870ce60cda01cc00b00721c1450989468073002c00d80030d6a005c1ce8e870b0a00e401d89651e8a1424571852111e603046e08f690cca0dc44da816b072e15e201dc0390016005c0108263064202ea01cc01b00061ad47438585073a002c330870d002e1cf401d886312ca25ec49a8f450a1216f42e0832f0a3e148456f841b0182260c6e083090072073c73a83af0a52399c1d181b10cca0d24479403b8b7e002a006c71b13fd002e00b801b00061ad400680430016020456186530a7a2da40f984890c26109c391832d091e00ec2dd8a6b013e24d2040c99511b21c1400d870d002e251c491888f107e24e46b68319127e21c42a98a6f003b170c2e2833f0159002e35a800b012219445ed84931f0a2a6c42a801c8087006c00186b50086000c00d86b5017e02040418f4d1459020e752836f04aa00743aa40818d6a02fc752830f007501de26f813e80b702042f2862f019e042c0588231013209b2025c2050f361524434862f0bca09a40c2876306620932021c4eb009900ee01d8575003b1504039400d80361c3400b800d1e8a00742a48042803b005c00680471e8a0efc00e40478a92249a00ec003002e003400d80851e89003e1ba81e4801b000c330801b0e1a005c39e800d10c625944bd8935022a0cbc4c185e5003a1c144a3852916d621d41048057001e011c608804a80af06bc1bd83e880970f441d78e74808f179415283a5101a39d4303841b0d5d00762f2832f022a218c330870d0e7a015c49082d701023a44107810b0e76007402582a7054a0ebc25783bb0542136c4fe401d865e0b5c18b8209139a0c6474880810bca083c39d804b054e011c1d78e650f4e09cc229400d8006198400d870d002e003400e87050086265446c80af017a397c515805b0df208cc04187c300ee03b439d890d067e0c5a058c5e50c5e2c7c085873b054e08ca056c5c30b8a078403f87ab0faa025c0d885d519aa148200ec00300361ad405f8017001a26540578e5f003a02145cc83c1077e068458f8231046624ac040862f0bca042c153826d0e7602660ef811901a9021635a875d0ebe1b642dd86111d06))) (q (q (ReplayFast.packedGroup 6 0x3472b8740824b0d1409f41198c6a192a06fc0df00190446061833301a9005e00b811d0222046208ec32f0185046600b832f025e04ac3a14111802e3ad407d819482070d0c02f40ff8d021a0c03d849309321b2477240fb823a003207ac08514c6260c4bd812d126a0ffc4b285e50426083c293867704d503c63288b8e800f14242a485bf0b0e198c00340bd801a215421f809f0a7102d6485864f12ad00b60498f330c8600b2057c69f0219025600680e906b5012e502839100950246771800c8097160c2ef8090807b17f40064017802e03340648119001a005c064803d01f6299c08580bc802f025400b809500960492050c95d0a9e23aa025c0950e0a00f42fc8a091286216c0254095815e3c9c05780a1012a18ec05a88fd048e23e205ac03d01fe1a3405d4095807a02bc06e80a10e0a03fc05e89f70d1a1b6405a80bb012a16643a18b6d03061a0a05dca6d001902d601e80af01ba028405e86d901fe1a3438289f70ca202d404a85990e8601ec5b640b5801a028401e85f914ce1f7c07f882f016a250449c8e331c8e10da05ac3b9009502be006803d015e260c4a389350e0a0b7c464887111e6129448540af81421c1406e803d0bf21d7436c81ff03f2122c02540a1829e24fa035c0d301921524035409d801a07d42c0409b826a241a00ec01d129e193c481409592ba0fec14e405d801a01cc05d83ab10aa15d4234846f0129015e0068433195602740a58b1d087d012e5048a1d009638b44fb8e1d096a0152025c3b911a100f6042803d0136039c066805d019202a406988c5149a2c7c11980f500ae14a4148804a813700f40508e9514c6026c1158f270bca03fc35486ab0cb2033c0a380ff0206223c1ca8430814300f410d809b045618bc07f822b0d3e026c531802b1e4d026e15889d280ff19640c880b480830d544c1403d808200f474a8a6300fe026c4c1893512f6242c23f85e505be1e4467e819115d627340cc84dd06fd026e74a8a63013625cc4808c351255026e69f80a1125a05243c88cfd149a0b7c6bb85c3013501fe74a8a63127e248c4a388f9127a06445db8b1f13aa108a020c0e7019a017406480a9018603d431785e505be155c509875d145627dc52688ad185e01fc0f0845702221f2c3d9804101e23464303403d843602bc1be8a050079053e1be83b3143900f6006837d0e0a28742c28ee11c5a12d401e414b8a9a348a08ac54d0ba502be0a7893f107e251c49e870d0055028669f8146810b0bac0064017931a218c49a8341128d0036006800902ce021400b8115015e0c8a042c00d018e052a00bc017001a00244ca81670142364c50a846d177a171436b815e802f0034004899502ce005c08d884f015e11b404281650b8a13f4702816082cf003448c81a1169d05960068c6706c501662dd805880c3135c03040438b42010a0b0cd93177a057e6c1823319fe06620aec43700b1052e0668a0901a100364ca800c80d72cbc376806a828f33f452685f6827319442ac809d086632ac0ba847b0a06056208ac127151d0246022809081c312cc1c7805481b318ec46d40ad8bda10dc01740598e7e19bc2c285ca803b18ec31c88fa801f118470a8184801b003400e870d002e17e4006800f00b202b40638114815b1524056400f801a003c00ec1470191003e3868017001a17e40078059015a0334386821b1c66036407380c701861d7c16b8317003a2d42056c0170bf21c342cc8a9514a619cc3a184cd04f236b448c8e471c6600c410280550f3612cc732851f0a4e06c412640599226034c423895d0296269c5de8b1f071a08347198e5f0b3a081402a879b1c8609dc0d88e48801f152448980d3071a249c29f8742801b005c386800f00b20324490838d0e86167c2ce80c9134e260c485863b071a1d0c2c288630bf232ac4ab893505ae2b9c1c9817d03a201542c1800c802303740084059801e2b0c056801701ba00440708059020303340718aa5018501663f980af020229d409c8059123104e600a85ed0dda27dc31c8621034228845de833b053e0aa2080c91b1f7a0f8a070c6510a6500460ff86d90e061d6c3ae85bb0b7e0ec400880b700ee3792056c05d0afe1d0c29f8922813f151403940918b16069c5c24059977a25f4496833b002a05740c2400f81ba005c329800f1242036448c8059121a02445528c211235016606c890f0afe0ecc7ff400f802e0374329800f0192033458f8e331cbe01fc3e580ad0186031c552816101c61acc070400f802e037402c85150bf21c34007898310c6255c49a863905ae0e345818bb3151e1d0413b859d03320ce402a85830775003e00b80dd013e003c048c059086a10b4048816501c3016421a842d0122194c25682d300e60c140af40918ca61acc048832d16d20f5c09c80e10201003e3298c210fe616ec2df800f14a204f42a28574801f2da42e7861b039e07cc00741658d1a29445c2815e80b3194c21985591956016452882b7195201cc261822d08c5058661089f701c5057e09e854504fd003e0a2800f0a8a1534039400f8a7217a406084bf001e0bfa0aecbb703021d6c3ae85c3079d000e00181ee82b7000c22741598006158a0a9c0030421053e00188228297000c2b64065800601920a1c003069904fe001881e8277000c09d40c78006031a09bc003108904be00189b6825b) (ReplayFast.packedGroup 6 0xb40394003800e0024001801500862ce402340158006001c00480150e4e010c3ae83bf008d005600b8031002a085407280070012000c23685bb0086011c029858501722edc2e180848173001c04ac96112ba1b545044047800e20ec4988927025619cc67a86d71c8e057a021c007008e0efc3ae8549145100560018031000e005c00a81370042049c084837501721d043a1868d021a18643488f8508563bfc6f880da800700c40038123008602540018cd10cbe15142c2873f0d1a03b2018c031000e002401485990a9219cc266808f010b041419783bf0eba021415e4031800e005c02180fb19a235ec01884c50d1a03f404880b50cca0bca006cb190019000e001800c829b079c006414194ce0032042c085042d04de452800c824f1f7c0064123894a0032090ce35001904263bc800c8207107c00640ff8756003207cc30b0019021e043800c81b7036c00640d7810a035a076c615001903ae274800c81d302141e840e58212003205fc179001902e652a800c816b38ec00640ab95fe0032053cb6f001902466f6800c80d703ac006404381d2003201cc30d001900b60fb800c804307d4006401586920032003c007005a1c3400a80cd001a000c0354015802e00b4048800700be00e405f864f0086037406480c7020e1d7436c80fe800f0034003802112ae154401688630e1a041400a843b0006259200ac02110c6260c0038957002e00b404880b50cea242c49a82070aa2037402180a712ca04b4723873f0e860dd413c803d131200542ef8583079611940cc84310466110c05c818b006a0c5201ec0dd00ee12dc07f82f3097e19fc1514031807a1cfa010c00d0062001c016870d00060414200858b029a0082021c00d0d6629441cd813d01ca38d45df4031810a00b40488195000e17e4386810501ba029c20080ab14561d7436c80ed078e2b8424583d91c8e2a5472f87bd006201544978217008503b635980fe81571b541e083c3077e391c41d812b152a13343a1820504f20f7c0a08184814f003400b809101d23b5c77082ad0a8a2942048c00d06920242036c0850b22142400b83510a3a38346dd8e470b9209e4036408b91fa18ec4ae406d945600c402a8067096612a429281870156134a003c02d002e025438681050072029c0168095002e00e42c5870d000d00e600680dd0fbe00e4359816500ee03c407f80db09560f5a01cc00d0ca21c8c3c08ded00e604f40728e35060500b6042806d0072034c054802d020603240738105002e0d4472f80c7018628ac3ae8217057a166c29f859701f214a419a4039801a01b401c80e9005a03240768017018e284c3ae86d91dae3b8465e85450a9a041c4f385ff1bda022a01cc017007201b407ac0f5019104764ae85c9024501fe2c88593108e23f44ad807f12b901b6386810500da0474090858b080205340b6896482430034016806d0cba037400b803d0e860dd473f866506d627ac4da8f0d05550476016806d02aa1c3408e8083020a25ec485867502410476006801701d23b8400685850a8a1534049807300ee05c2036c02d0e1a041400b811d12f62fdc4858675024201b401c41218f22218c09689651e8a04dc6ad87431c8e016c0c2877d0ff2199c30081d3054a147a08ec02d0e1a0474090858b000f1cfc003802082470e442fb4121802e01b600680e919a23b5c2c2842f012637b40ac8e3b00da05ac4ec81fa823b00b400b803901073a54090811d02ce020a090c04714de152474a8a6311fa256c4ae81910f2218341ca411d94c623f44ad895d1cbe18340c8879102c217da01cc00d01d2157c10085370a8a153421280731c7607ac0a28170805b00e4064802d01eb031c5094039801a00b41a4870d020a00e407a89570b1615443a1814d06ea373c4b240f5807200b407d84010b161c34082814d02d900e6006802d0e1a04140918039014f218c4b28f45087500e63868038807715240b485bf0cc200ea01cc58b020a053c2a4814c805b00b405480850192039c082801706a200e405f8e5f023a031c061875d1456085c07d80d310620af425a8e1d0b360cd429f4039801a02140648017020a048c069811d018e030c5378bb70eba28ac2dd821702160af403b8038805b086c08280a702de1004016897b12ca255c3218b59072203d2016c167005a0214335874101260e441c78f33024e048419783bf0bb2179c709831b07a1059e00b804d02cb003403b8164809b005c03b804d06e207941b683b1145a0f743ae82a3033a1b640b3416f801a0d2400b8dcf06ea37b405b848682db22242008a6312b62524224895d107a1e443e68e5f1cd2108c0b0c39516f1029e00680170e1a041422a812302c2218c4bd812d126a25947a280a7026e391c6ad874301261aa402d819f06ea01dc3d387f900e20db40288d6b076206a42868d1282d3052c0494149801a005c03b8165002e01dc0a4837103ca0db451683dd0546067433f8167893619f406f85fe82c31c340a78083001a005c03b816102cb09744ec8ded0d6e188a0b0c00d002e01dc0918349009a07941b68a2d07ba064c151819d093605b20a7c00d0246086c423895b124e0cbc015895c82973ccc31780f88293003400b8ded0a06005c03b86b709261ca45cb82a2809b003400b83751bda1d0c25886b70b0a01320a3c17f001904d65e7895c825f)) (q (ReplayFast.packedGroup 6 0x384670400b8016001c2df846c8017001c0028003002e003428a846d0b76005400d882f004e002c1d88a09002628ac36b88eb125a0044119402789261af42f78df1054611e40a2401b8a2a000c2a780531686237a00ac00312fe23bc42d88a90065003604a80050006005c00a825b00360244006842100d6356200dc6bd0c45005600b801b0b0a1cfc34680050006015c08a80150ac202f2005c09106da0dac09e899a800f002c28a80050006009c0038863130623cc7a289890bda391c49a84f1041e004401586ef0c422e5426a8447047219ba015c2050466118439f87410b4215f2008c003034a0ef4099802b07d1001e3868003000e1fcc2dd8e470022153c4178031067a00f45cc8a2b067a153c54a8e5f03621a7410e403d8bda1bb40ae4031800620bc008803312f900ae1ba80c10019004600188eb11da2a9446f4007800a17e42c885091b76383428e82791c8e00442a78ce10966001c02a4011800623ac00888ec804f145438685f90006005c0138dbb06ea003406080ef1b6e0db42a783b100da3d12013c6b3096e050403b803d003612fc15184bb0121004637680268017002c0028003002e00dc0178045009e04e40088031105e00aa018c003002e0014017804f027200c2022c0050006005c02b88e3005e0d3c01888f31216255c26381b1008a073c08980c101f100c600188e3105e1fcc72f85c3006223ac5cc890312fa06c43de833d043900c6001882f006200ce7198b1f0362397c113403191da236c5a988de805f008432980bb092a294403580b48057260c479890b1312012c4ab40279c6602b2008c0030272238a005c0050d660504001801706a220bc005895d12ca239447e8e33069e249c4ed86d5014e0cac5378d6d04fa1d7446887bd0a8e16ec12f873705c61b6407980f704ea01e40f08231046609bc3d980350332252409883ef0946019c06f805c8017001435981410006005c5988027042a03940088ec30015004600880168017131c0e781470071001600280c90016034c00180d50056034436b854f0152397c6c1820503d21fbc06880c901ce03340a9814310d6316c037859b0b6a2774174402b8e1a001406680050192002c069800301aa153c09d8a3b1cbe0d1405480e70bca39a410281e904661f3c3f7802b00be023415385b51822061473381c28057086c06380968017001400580ae805303440648025818e2822005c00b004a0014064810b165d009600280cd001604a407180a9002e0d44064810b14e21d6c77b8e6900ca033c4fb818d0111002e00280f5004e005a003c08103090016005866b000e00a400280470e7d0016014800b1e2219ac0038003002e0d4428a802f0e7e1d0430285930b2a0dd41c781cf004a06140cf80390c061f94060802b1216260c479898903a6177c17780b1099e0014059810f009100ae015808112f900a60058f110cd6001c0148f110cd625cc4bd89751e3e0164592402980060d3c097400b8016001c0018bff14c600a4001813f001206c472f8e431476087471986d712fd00a60018555027d002e0148661000e298c01880470e7e1d0c13c80330016259408e895a8067001c00180470e861cfc13c8a6307220134029802b00662592029c0030141013600181c6808f01fc32d4031800e000c53180290e1a0b3c0188965121625ec4c188f3025a356c2f28ae303620cc472381170bc62b7c2688282806300a40038082805717242fb4029802e009c2c58007002e1cfc3a1868d06ea10844f586650155009e05b8077012207941b8801b04aa027a005c5090b22005c1a887430a3e0e441c780271b6e1cfc2598063037a1fd43d9818707e60182003c0070436002c3358f1100521c3404d805317021cfc4d78391071e168407481bb014900a60058f110cd6001c10d80031d6a1cfc5318741017200ac02681630a2e01d41098605010a1cea005c00b14c6001c0148a95011e000c09f80290a9e205c23683bf0062391c2e285c30eba06c4023870f0bc5002e33080070436000c386800b1d6a298c02685910a1236ec39f8279005610ec6db8ce11c8e03142598055023e067c56f8d6b0bf6104c0e087ed05c2076c312892c80570134001854f11e623a401588ea809b000c472896512b6016c4ae400b8e1a005c003821b000601dc0b282cf14c63ad4026896512f6260c479812d126a356c2f286771c8e1d0c0d8819f03660dd403887d506da154c1d88096800f001c005808f0e620022029c97712e625ec00089748017002c39f858b0e820dd42c280170036079412d89b50d16053428d8052800f002c0038b85013100be788897b12ea3c7c01740999e22002c28a821b0e7e298c04c80b992e625ec065897481331d040b1860504260c6c07481bd193606ec39d40078016005c5c280068017002c34f89730e1a023c5a1881680b70d14015400b801601460018eb48017298c04c800b125a2ce44c1400b8a2a086c00180b912f623cc35586a90bca162c3a1839100b6067c3cf87f90aaa06c457180d700a2178c128800a817300ac59c892a813319ac10d8003013225fc4bb8817024a216c0154099802e001e05f80b700ee024403981e50131000e0038003015f034406480c71412033204dc95d12ca00044af4085837603a2023c97712fe1aac21140438232026a018c0af1e6500562a68545016a) (q (ReplayFast.packedGroup 4 0x139415c401180021664045400f80060024167800502820084000862b006e003c3a18375007201a430b400f8012166401b400d803e260a005c121007205140168302801300140008009109e046c0214009800a00043158017005e14cc00e40058012000400281350296024c00580010012001409a807d1112264c31580dd00760522005c0410001002600080a90c5e0332002c005000202e43178853130625f43f9833d0f2220f41ca40058002222474a8993002e02fc002825d029a055c4f58091085e12ec66b40058ab20004315801701460014048807302d62a240f2836d084a0f740ce80de800b156421785030a6e11cc04340018002033401480030002035400480d30a9e044406180cd0192039c0028017018e38cc5528a6f00221d7451582310466038c36c803f028201e4741805f065621c42a3825f0e6e0b8c01a80f304ea105c1f781508013000406480cd001200940684009800203240028003002e00bc1a78107019a005c017805f0186081c001803f042a2cc4072815b039e051c07c400180a20002003c007001a257a003c081001e118441c400180020024003801706a2218c4c18f7f131226341d6873f0e8226ec41283011c6e058c14c84a700310006003800908a22e647de800118cd0026003800b001100362c88dbb1c1a) (ReplayFast.packedGroup 3 0xa000400180cd019218d431d80d100be05040804003800a00040038043004200244cc884f00060b3c2cc8743152a0dd4346803900d20272003c009000a17e4000870d001e0074045800b0a121644008800d002614843a180230722001a009c0010116000c029854f01b100360068000802300043158003002e03fc359872301e20244039834f0205002e000800f0012007400280110026005c000808b003a001400182cf0e861cfc1ba868d01e2002c000862b0006005c06080ef0a4e072420486168027005c000862b01fe1acc03b81650e4603c425b80dd01d601cc16a807b01be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434507 : (runProg 6 (evenMask 217) (s2434507,get4 s2434507 0) p2434507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h48 h58 h59 h60 h61 h64 h96 h105 h107 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434507 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3703,(R u1 Z7 1),(R u1 Z7 1)⟩,Z902,(R u65 Z1670 65),Z2560⟩,⟨⟨(R u71 Z301 71),Z3956,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1091 70),Z1866,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u107 Z513 107),Z4041,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1307,Z2043,Z2835⟩,⟨⟨(R u7 Z695 7),(R Z4156 u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z3359⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3866,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z963,Z1718,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3978 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),(R Z1902 u69 69),Z2765⟩,⟨⟨Z576,(R Z4062 u127 127),Z576,Z576⟩,Z1375,(R (R Z2140 u58 58) u170 170),Z2896⟩,⟨(R u71 Z732 71),Z1517,Z2346,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,Z1746,Z2660⟩,⟨⟨Z421,Z3998,Z421,Z421⟩,(R u32 Z1172 32),(R u70 Z1946 70),Z2787⟩,⟨⟨Z619,Z4085,Z619,Z619⟩,(R u32 Z1392 32),(R u123 (R u107 Z2216 107) 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z806 1),(R u32 Z1543 32),(R u48 Z2386 48),Z3505⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3936,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1053 u69 69),(R Z1820 u164 164),Z2700⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,(R u57 Z1231 57),(R u71 Z1988 71),Z2810⟩,⟨⟨(R u6 Z651 6),Z4119,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2275 u112 112) u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z866,(R u32 Z1595 32),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z913,Z1693,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z309 71),Z3962,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),Z1879,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2070 57),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u7 Z703 7),(R Z4161 u127 127),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1492 32),(R u48 Z2331 48),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3900,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z977 u148 148),Z1724,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z370 1),Z3982,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R u6 Z1915 6),Z2770⟩,⟨⟨Z580,(R Z4068 u91 91),Z580,Z580⟩,(R u60 Z1379 60),Z2154,Z2906⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1529 u96 96),Z2361,Z3425⟩⟩,⟨⟨⟨Z163,Z3918,Z163,Z163⟩,(R Z1025 u5 5),(R Z1768 u43 43),(R u60 Z2664 60)⟩,⟨⟨Z431,(R Z4004 u115 115),Z431,Z431⟩,(R u32 Z1181 32),(R u70 Z1951 70),Z2792⟩,⟨⟨(R Z628 u69 69),Z4102,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R u60 (R u48 Z2235 48) 60),Z3198⟩,⟨(R u65 Z824 65),Z1547,Z2398,Z3522⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3941,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1063 6),Z1828,Z2707⟩,⟨⟨Z463,Z4025,Z463,Z463⟩,Z1237,(R u71 Z1999 71),Z2814⟩,⟨⟨(R u70 Z667 70),(R Z4134 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2283,Z3317⟩,⟨Z875,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u57 Z2496 57),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1699,Z2586⟩,⟨⟨(R u71 Z313 71),(R Z3968 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z1884,Z2755⟩,⟨⟨(R Z552 u140 140),Z4051,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1333,(R u57 Z2083 57),Z2869⟩,⟨(R u71 Z717 71),(R u32 Z1497 32),Z2335,Z3384⟩⟩,⟨⟨⟨Z88,Z3904,Z88,Z88⟩,Z992,Z1731,Z2650⟩,⟨⟨(R u1 Z379 1),(R Z3986 u91 91),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u6 Z1923 6),Z2779⟩,⟨⟨(R Z601 u5 5),(R Z4073 u91 91),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1384 60),(R (R Z2164 u105 105) u122 122),Z2910⟩,⟨(R u48 (R u32 Z758 32) 48),Z1534,Z2372,Z3445⟩⟩,⟨⟨⟨Z189,Z3926,Z189,Z189⟩,Z1035,(R u107 Z1783 107),Z2685⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,Z1196,(R u7 Z1967 7),Z2797⟩,⟨⟨(R u6 Z635 6),Z4108,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R u60 (R u48 Z2240 48) 60),(R (R Z3207 u122 122) u125 125)⟩,⟨Z847,Z1553,(R u48 Z2436 48),Z3546⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3946,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1842,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z472,Z4030,Z472,Z472⟩,Z1277,Z2005,Z2819⟩,⟨⟨(R u70 Z674 70),(R Z4139 u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3321⟩,⟨Z882,(R u1 Z1644 1),(R u57 Z2503 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z950 u91 91) u115 115),Z1707,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3972,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),Z1892,Z2760⟩,⟨⟨Z567,(R Z4057 u115 115),Z567,Z567⟩,(R (R Z1345 u59 59) u155 155),Z2124,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z726 71),Z1512,(R u48 Z2341 48),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,Z1742,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z396 65),Z3992,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2783⟩,⟨⟨Z612,Z4079,Z612,Z612⟩,(R u60 (R u32 Z1388 32) 60),(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨(R u1 Z798 1),(R u32 Z1538 32),(R Z2381 u112 112),Z3495⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3930,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1043,Z1803,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z448,(R Z4014 u127 127),Z448,Z448⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2806⟩,⟨⟨(R u6 Z644 6),Z4114,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1449 u157 157),(R u107 Z2251 107),Z3231⟩,⟨Z856,(R (R (R Z1583 u91 91) u96 96) u127 127),(R u48 Z2450 48),Z3598⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3950 u91 91),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),Z1850,Z2729⟩,⟨⟨(R Z496 u43 43),Z4034,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1292 u58 58) u154 154),(R u48 Z2022 48),Z2824⟩,⟨⟨Z686,Z4151,Z686,Z686⟩,(R u32 Z1483 32),Z2317,Z3328⟩,⟨Z892,(R u1 Z1653 1),Z2541,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,(R u65 Z1673 65),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z302 71),Z3957,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1093 70),Z1869,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z521 u91 91),(R Z4042 u115 115),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1309,Z2049,Z2836⟩,⟨⟨(R u7 Z697 7),(R (R Z4157 u115 115) u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R (R Z2328 u105 105) u125 125),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3868,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z973 u148 148),Z1720,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3979,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),Z1905,Z2766⟩,⟨⟨Z577,(R Z4063 u91 91),Z577,Z577⟩,(R u32 Z1376 32),(R (R Z2141 u58 58) u170 170),Z2902⟩,⟨Z739,Z1525,Z2348,Z3420⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,Z1013,Z1749,(R u60 Z2661 60)⟩,⟨⟨Z424,Z4001,Z424,Z424⟩,(R u32 Z1174 32),(R u70 Z1947 70),Z2788⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,(R u60 (R u32 Z1393 32) 60),(R u107 (R Z2218 u105 105) 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z811 1),(R u32 Z1544 32),(R u48 Z2390 48),Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3937 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1055 u69 69),(R Z1823 u164 164),Z2703⟩,⟨⟨Z457,Z4020,Z457,Z457⟩,(R u57 Z1232 57),(R u71 Z1993 71),Z2811⟩,⟨⟨(R u6 Z653 6),Z4121,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1454 u61 61) u157 157),Z2276,(R (R (R Z3311 u112 112) u124 124) u127 127)⟩,⟨Z868,(R u32 Z1598 32),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,Z916,Z1695,Z2579⟩,⟨⟨(R u71 Z310 71),Z3965,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),Z1880,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z538,(R Z4047 u127 127),Z538,Z538⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2072 57),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u7 Z704 7),Z4163,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1493 32),(R u48 Z2332 48),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z981,Z1725,Z2647⟩,⟨⟨(R u1 Z373 1),Z3983,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u6 Z1918 6),Z2771⟩,⟨⟨Z590,(R Z4070 u91 91),Z590,Z590⟩,(R u32 Z1380 32),Z2156,Z2907⟩,⟨(R u32 Z751 32),(R Z1530 u96 96),Z2362,Z3427⟩⟩,⟨⟨⟨Z164,Z3921,Z164,Z164⟩,(R Z1027 u5 5),(R Z1772 u43 43),(R u60 Z2665 60)⟩,⟨⟨Z433,Z4005,Z433,Z433⟩,Z1186,Z1952,Z2793⟩,⟨⟨(R Z630 u69 69),Z4104,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R (R Z1423 u91 91) u96 96) u124 124),(R u48 Z2236 48),Z3200⟩,⟨(R u65 Z830 65),Z1549,(R Z2408 u43 43),Z3524⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3942,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1065 6),Z1829,Z2712⟩,⟨⟨Z466,(R Z4026 u115 115),Z466,Z466⟩,Z1269,(R u71 Z2000 71),Z2815⟩,⟨⟨(R u70 Z668 70),Z4135,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),Z3318⟩,⟨Z876,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u57 Z2497 57),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z947 u115 115),Z1701,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3969,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z1886,Z2757⟩,⟨⟨(R Z553 u140 140),Z4052,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1336,(R Z2086 u43 43),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z720 71),Z1499,Z2337,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,Z1733,Z2651⟩,⟨⟨(R u1 Z382 1),Z3987,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2780⟩,⟨⟨(R Z602 u5 5),(R Z4075 u91 91),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1385 60),(R Z2165 u105 105),Z2911⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1535 32),Z2374,Z3446⟩⟩,⟨⟨⟨Z190,(R Z3927 u115 115),Z190,Z190⟩,Z1037,(R Z1795 u115 115),Z2686⟩,⟨⟨Z442,Z4011,Z442,Z442⟩,Z1202,(R u7 Z1968 7),Z2802⟩,⟨⟨(R u6 Z638 6),Z4109,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R u48 Z2241 48),(R Z3208 u125 125)⟩,⟨Z849,Z1560,(R u48 Z2437 48),Z3547⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3947,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),Z1846,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z474,(R Z4031 u127 127),Z474,Z474⟩,Z1280,Z2011,Z2820⟩,⟨⟨(R u70 Z676 70),(R Z4147 u115 115),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1480 u89 89) u125 125),Z2304,Z3323⟩,⟨Z884,(R u1 Z1647 1),(R u57 Z2505 57),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,Z951,Z1710,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3975,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),Z1895,Z2761⟩,⟨⟨Z569,Z4058,Z569,Z569⟩,(R (R Z1346 u59 59) u155 155),Z2126,Z2890⟩,⟨(R u71 Z727 71),Z1513,(R u48 Z2342 48),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3909 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z1743,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z399 65),Z3993,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u70 Z1940 70),Z2784⟩,⟨⟨Z613,Z4081,Z613,Z613⟩,Z1389,(R u123 (R u107 Z2202 107) 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z800 1),(R u32 Z1539 32),Z2382,Z3496⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3931,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1045,Z1806,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z450,Z4015,Z450,Z450⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2807⟩,⟨⟨(R u6 Z647 6),Z4116,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2253 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z858,(R (R Z1584 u96 96) u127 127),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3602⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3951,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1079 u150 150),Z1851,Z2730⟩,⟨⟨Z501,Z4036,Z501,Z501⟩,(R (R Z1293 u58 58) u154 154),(R u48 Z2025 48),Z2829⟩,⟨⟨(R u7 Z688 7),(R Z4152 u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1484 32),(R (R Z2323 u105 105) u125 125),Z3351⟩,⟨Z894,(R u1 Z1655 1),Z2547,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R u1 Z16 1),(R u1 Z16 1)⟩,Z905,(R u65 Z1679 65),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z303 71),Z3958,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),(R Z1874 u5 5),(R Z2749 u113 113)⟩,⟨⟨Z527,Z4043,Z527,Z527⟩,Z1312,(R Z2059 u112 112),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u7 Z700 7),Z4158,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,Z2329,Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3896,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z975 u148 148),Z1721,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3980,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1132 u151 151),(R u6 Z1912 6),Z2767⟩,⟨⟨Z578,(R Z4065 u91 91),Z578,Z578⟩,Z1377,(R (R Z2142 u58 58) u170 170),Z2903⟩,⟨(R u32 Z745 32),Z1526,Z2354,Z3422⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,Z1019,Z1752,(R u60 Z2662 60)⟩,⟨⟨Z425,Z4002,Z425,Z425⟩,Z1176,(R u70 Z1949 70),Z2790⟩,⟨⟨Z625,Z4088,Z625,Z625⟩,(R u60 (R u32 Z1394 32) 60),Z2223,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z814 u145 145),Z1545,(R u48 Z2392 48),Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3938 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,(R Z1824 u164 164),Z2704⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,(R u57 Z1234 57),(R u71 Z1994 71),Z2812⟩,⟨⟨(R Z656 u142 142),(R Z4122 u127 127),(R Z656 u142 142),(R Z656 u142 142)⟩,Z1457,Z2277,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127)⟩,⟨Z872,(R u32 Z1601 32),(R u57 Z2490 57),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,Z1696,Z2580⟩,⟨⟨(R u71 Z311 71),Z3966,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1881,Z2753⟩,⟨⟨(R Z550 u140 140),(R Z4048 u91 91),(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2074 57),Z2859⟩,⟨⟨(R u7 Z706 7),(R Z4164 u127 127),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1494 32),(R u48 Z2333 48),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z989,Z1727,Z2648⟩,⟨⟨(R u1 Z376 1),Z3984,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u6 Z1920 6),Z2776⟩,⟨⟨Z596,(R (R Z4071 u91 91) u115 115),Z596,Z596⟩,(R u32 Z1381 32),Z2158,Z2908⟩,⟨(R u48 Z752 48),(R Z1531 u96 96),Z2363,Z3441⟩⟩,⟨⟨⟨Z187,Z3922,Z187,Z187⟩,Z1032,(R u107 Z1774 107),Z2666⟩,⟨⟨Z434,Z4006,Z434,Z434⟩,Z1190,(R u7 Z1962 7),Z2794⟩,⟨⟨(R Z631 u69 69),Z4106,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R Z1424 u91 91) u96 96) u124 124),(R u60 Z2237 60),(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1550,(R u107 Z2419 107),Z3525⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3944,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),Z1837,Z2713⟩,⟨⟨Z468,Z4027,Z468,Z468⟩,Z1274,(R u71 Z2003 71),Z2817⟩,⟨⟨(R u70 Z670 70),Z4136,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2299 u61 61) u173 173),Z3319⟩,⟨Z878,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u57 Z2499 57),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z948 u91 91) u115 115),Z1704,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z315,Z3970,Z315,Z315⟩,(R u7 Z1118 7),Z1889,Z2758⟩,⟨⟨Z556,Z4054,Z556,Z556⟩,(R Z1343 u155 155),Z2117,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z721 71),Z1500,Z2339,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z997,Z1736,(R u60 Z2652 60)⟩,⟨⟨(R u1 Z383 1),Z3988,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2781⟩,⟨⟨Z609,(R (R Z4076 u91 91) u127 127),Z609,Z609⟩,(R u32 Z1386 32),(R (R Z2166 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨Z792,(R u32 Z1536 32),(R Z2377 u112 112),Z3488⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3928 u115 115),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1039,Z1799,Z2689⟩,⟨⟨Z443,Z4012,Z443,Z443⟩,(R Z1210 u96 96),(R u7 Z1971 7),Z2803⟩,⟨⟨(R u6 Z641 6),Z4111,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,(R u60 (R u48 Z2242 48) 60),(R (R Z3209 u122 122) u125 125)⟩,⟨Z850,(R (R Z1581 u91 91) u96 96),(R u48 Z2439 48),Z3550⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3948,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),Z1847,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z477,Z4032,Z477,Z477⟩,Z1286,(R u48 Z2016 48),Z2821⟩,⟨⟨(R u70 Z677 70),Z4148,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,Z2306,Z3325⟩,⟨Z886,(R u1 Z1649 1),(R u57 Z2506 57),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,Z1715,Z2607⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1126 7),(R Z1900 u69 69),Z2762⟩,⟨⟨Z574,Z4059,Z574,Z574⟩,(R (R Z1347 u59 59) u155 155),Z2135,Z2891⟩,⟨(R u71 Z729 71),Z1514,(R u48 Z2343 48),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3910 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,Z1744,Z2657⟩,⟨⟨(R u65 Z405 65),Z3994,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u70 Z1941 70),Z2785⟩,⟨⟨Z616,Z4083,Z616,Z616⟩,(R u60 Z1390 60),(R u123 (R u107 Z2204 107) 123),Z3158⟩,⟨(R u1 Z802 1),(R u32 Z1540 32),(R u48 Z2384 48),Z3500⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3932,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1048,Z1808,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z451,Z4016,Z451,Z451⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2808⟩,⟨⟨(R u6 Z648 6),(R Z4117 u115 115),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2258 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z860,(R (R (R Z1585 u91 91) u96 96) u127 127),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3952,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1852,Z2736⟩,⟨⟨(R u107 Z504 107),Z4037,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1294 u58 58) u154 154),(R u48 Z2028 48),Z2830⟩,⟨⟨(R u7 Z691 7),(R Z4153 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1485 32),(R (R Z2325 u105 105) u125 125),Z3352⟩,⟨Z898,(R u1 Z1656 1),Z2548,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,Z907,(R (R Z1687 u105 105) u113 113),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z308 71),Z3961,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R Z1875 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z528,Z4044,Z528,Z528⟩,(R (R Z1317 u89 89) u122 122),(R Z2061 u112 112),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u7 Z701 7),Z4160,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R u48 Z2330 48),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3897,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z976 u148 148),Z1722,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z368,Z3981,Z368,Z368⟩,(R u71 Z1139 71),(R u6 Z1914 6),Z2768⟩,⟨⟨Z579,(R Z4066 u91 91),Z579,Z579⟩,Z1378,(R (R Z2143 u58 58) u170 170),Z2904⟩,⟨(R u48 Z746 48),(R Z1528 u96 96),Z2360,Z3424⟩⟩,⟨⟨⟨Z162,Z3917,Z162,Z162⟩,Z1022,Z1758,Z2663⟩,⟨⟨Z428,(R Z4003 u115 115),Z428,Z428⟩,(R u32 Z1178 32),(R u70 Z1950 70),Z2791⟩,⟨⟨(R Z627 u69 69),(R Z4089 u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1395 60),(R u48 Z2234 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z821 65),Z1546,Z2396,Z3521⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3940,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),(R Z1825 u164 164),Z2706⟩,⟨⟨Z460,Z4023,Z460,Z460⟩,(R u57 Z1235 57),(R u71 Z1997 71),Z2813⟩,⟨⟨(R u70 Z664 70),Z4133,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2278,(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127)⟩,⟨Z873,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u57 Z2493 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1698,Z2583⟩,⟨⟨(R u71 Z312 71),(R Z3967 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1883,Z2754⟩,⟨⟨(R Z551 u140 140),Z4049,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1321 u122 122),(R u57 Z2081 57),Z2862⟩,⟨⟨(R u71 Z714 71),(R Z4167 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1496 32),Z2334,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z990,Z1730,(R u60 Z2649 60)⟩,⟨⟨(R u1 Z377 1),(R Z3985 u91 91),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2777⟩,⟨⟨Z599,(R Z4072 u91 91),Z599,Z599⟩,(R u60 (R u32 Z1382 32) 60),Z2161,Z2909⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1533 u96 96),Z2365,Z3443⟩⟩,⟨⟨⟨Z188,Z3925,Z188,Z188⟩,Z1034,(R u107 Z1777 107),(R u60 Z2667 60)⟩,⟨⟨Z437,Z4007,Z437,Z437⟩,Z1193,(R u7 Z1965 7),Z2796⟩,⟨⟨Z633,(R Z4107 u115 115),Z633,Z633⟩,(R (R (R Z1426 u91 91) u96 96) u124 124),(R u60 Z2239 60),(R (R Z3206 u122 122) u125 125)⟩,⟨Z845,Z1552,(R u107 Z2421 107),Z3545⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3945,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1839,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,Z1275,(R u71 Z2004 71),Z2818⟩,⟨⟨(R u70 Z673 70),Z4138,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),(R (R Z2301 u61 61) u173 173),Z3320⟩,⟨Z880,Z1640,(R u57 Z2502 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z949 u91 91) u115 115),Z1705,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3971,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),Z1890,Z2759⟩,⟨⟨Z561,Z4056,Z561,Z561⟩,(R (R Z1344 u59 59) u155 155),Z2122,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z723 71),Z1506,(R u48 Z2340 48),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,Z1741,Z2653⟩,⟨⟨(R u1 Z386 1),Z3991,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2782⟩,⟨⟨Z610,Z4078,Z610,Z610⟩,(R u32 Z1387 32),(R (R Z2167 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨(R u1 Z795 1),(R u32 Z1537 32),(R Z2379 u112 112),Z3491⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3929,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1041,Z1800,Z2692⟩,⟨⟨Z446,(R Z4013 u127 127),Z446,Z446⟩,(R u57 Z1220 57),(R u7 Z1973 7),Z2804⟩,⟨⟨(R u6 Z642 6),(R Z4112 u127 127),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1442,(R u60 Z2243 60),(R Z3210 u122 122)⟩,⟨Z854,(R (R (R Z1582 u91 91) u96 96) u127 127),(R u48 Z2444 48),Z3555⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3949 u91 91),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),Z1849,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z480,(R Z4033 u91 91),Z480,Z480⟩,(R (R Z1291 u58 58) u154 154),(R u48 Z2019 48),Z2823⟩,⟨⟨(R u70 Z679 70),Z4149,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1482 32),Z2311,Z3327⟩,⟨Z889,(R u1 Z1650 1),Z2511,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z957,Z1716,Z2613⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3977 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R Z1901 u69 69),Z2764⟩,⟨⟨Z575,Z4061,Z575,Z575⟩,(R (R Z1348 u59 59) u155 155),(R (R Z2138 u58 58) u170 170),Z2892⟩,⟨(R u71 Z730 71),Z1516,(R u48 Z2345 48),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3911,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,Z1745,(R u60 Z2658 60)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3997,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1168 32),(R u70 Z1944 70),Z2786⟩,⟨⟨Z618,(R Z4084 u115 115),Z618,Z618⟩,(R u60 Z1391 60),(R u123 (R u107 Z2215 107) 123),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z804 1),(R u32 Z1541 32),(R u48 Z2385 48),Z3501⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3935,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1051 u69 69),Z1812,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z453,(R Z4017 u91 91),Z453,Z453⟩,(R u57 Z1229 57),(R u7 Z1978 7),Z2809⟩,⟨⟨(R u6 Z650 6),Z4118,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1452 u61 61) u157 157),Z2264,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z863,(R u32 Z1590 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3955,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1089 70),Z1860,Z2742⟩,⟨⟨(R u107 Z507 107),Z4039,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1295 u58 58) u154 154),Z2034,Z2832⟩,⟨⟨(R u7 Z694 7),(R Z4154 u115 115),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,(R Z2326 u125 125),Z3353⟩,⟨Z900,(R Z1661 u161 161),Z2554,Z3701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434507 ok2434507)
