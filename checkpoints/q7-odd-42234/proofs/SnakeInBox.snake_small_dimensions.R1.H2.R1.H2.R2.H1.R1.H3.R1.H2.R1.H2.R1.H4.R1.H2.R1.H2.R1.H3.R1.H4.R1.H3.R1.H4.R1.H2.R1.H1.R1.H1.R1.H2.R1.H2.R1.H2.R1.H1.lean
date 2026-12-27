import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2312686 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 11806208975238779568160) (lf 130857655943338) (lf 116558433779736)) (node (lf 10805813403) (lf 1663051) (lf 141303956185273) (lf 126458467762266)) (node (lf 8560081976655523119240) (lf 118761551593620) (lf 3244301) (lf 8560081976655523119240)) (node (lf 4228325415) (lf 1040463) (lf 3424599) (lf 4228325415))) (node (node (lf 148439304618014) (lf 55530505183301) (lf 130307900350637) (lf 136350717116456)) (node (lf 10671579287) (lf 7315497029) (lf 68726792364093) (lf 139653681234026)) (node (lf 7315267629) (lf 119311307448473) (lf 3326245) (lf 7315267629)) (node (lf 106115288604825) (lf 1603336999258325028) (lf 3359079) (lf 106115288604825))) (node (node (lf 5838675991) (lf 56630151028807) (lf 7449927727) (lf 119859653066816)) (node (lf 2885984291) (lf 647239) (lf 1720444884832075838) (lf 2885984291)) (node (lf 4228259887) (lf 1810525) (lf 3473719) (lf 4228259887)) (node (lf 68723839311901) (lf 130857454854342) (lf 3457393) (lf 68723839311901))) (node (node (lf 119307817394325) (lf 1646665) (lf 1144045712428351662) (lf 117661971955796)) (node (lf 10847144907794660253730) (lf 14027423944) (lf 3195139) (lf 10847144907794660253730)) (node (lf 8781505959783715651750) (lf 139103053766861) (lf 3227975) (lf 8781505959783715651750)) (node (lf 8523358271) (lf 1049465172316979368) (lf 3219847) (lf 8523358271)))) (node (node (node (lf 145140367032329) (lf 141300197630113) (lf 7315742797) (lf 128653061865496)) (node (lf 10805813397) (lf 15772262603) (lf 140754200363192) (lf 139652607492186)) (node (lf 1400875) (lf 14497276102) (lf 3162383) (lf 1400875)) (node (lf 170428060712982) (lf 8523571231) (lf 3375457) (lf 170428060712982))) (node (node (lf 13825851550) (lf 1459221259950293061) (lf 139104127590573) (lf 1736788)) (node (lf 1318945) (lf 14832738507) (lf 1711436585126035516) (lf 1318945)) (node (lf 11879686315) (lf 1117012018962530456) (lf 3424553) (lf 11879686315)) (node (lf 105565532782744) (lf 129757943210180) (lf 3506535) (lf 105565532782744))) (node (node (lf 10604445847) (lf 1468229559387799623) (lf 110621361574202983892762670) (lf 136352327729216)) (node (lf 1315075283132653602) (lf 16040730831) (lf 17181958334) (lf 1315075283132653602)) (node (lf 4228243495) (lf 6241869853) (lf 3309885) (lf 4228243495)) (node (lf 1423205656064000028) (lf 136904835916005) (lf 3391859) (lf 1423205656064000028))) (node (node (lf 7969822190145161560200) (lf 1477224663142154248) (lf 202317387923504) (lf 128657088397396)) (node (lf 15436464295) (lf 6107619411) (lf 3350935) (lf 15436464295)) (node (lf 3288703017) (lf 1135028616763703500) (lf 3457353) (lf 3288703017)) (node (lf 12953575599) (lf 109412288176133265261609034) (lf 3441021) (lf 12953575599)))) (node (node (node (lf 368669) (lf 9445602264933595480224) (lf 8389501029) (lf 105564391079976)) (node (lf 14832607389) (lf 129207314800843) (lf 8523849851) (lf 138553766936676)) (node (lf 15772016811) (lf 14430027926) (lf 3293455) (lf 15772016811)) (node (lf 4362543129) (lf 6913040483) (lf 3490145) (lf 4362543129))) (node (node (lf 46731190542357) (lf 15369609413) (lf 1135037413930401964) (lf 1884262)) (node (lf 4362346521) (lf 15906513101) (lf 139104127525053) (lf 4362346521)) (node (lf 15906250925) (lf 6241869907) (lf 3309867) (lf 15906250925)) (node (lf 1548443) (lf 1892455) (lf 3441003) (lf 1548443))) (node (node (lf 10330428900450345598996) (lf 118211393167559) (lf 140203773485263) (lf 117661166649416)) (node (lf 15302230181) (lf 1071971074416656582) (lf 141304358969537) (lf 15302230181)) (node (lf 12819243183) (lf 6241820749) (lf 3547567) (lf 12819243183)) (node (lf 16980091053) (lf 136904835915945) (lf 3408249) (lf 16980091053))) (node (node (lf 119857371906203) (lf 119310502125705) (lf 203417839222866) (lf 119861129461846)) (node (lf 10920724719606218145800) (lf 1531274456545771540) (lf 3514795) (lf 10920724719606218145800)) (node (lf 97318524526761) (lf 1135028616360984732) (lf 3342667) (lf 97318524526761)) (node (lf 140200686117023) (lf 109412288176132714901618730) (lf 3359103) (lf 140200686117023)))) (node (node (node (lf 1679517) (lf 1663175) (lf 8389500973) (lf 119858042454056)) (node (lf 516127) (lf 5436448837) (lf 8523833435) (lf 138553901154406)) (node (lf 3020251173) (lf 136903762043081) (lf 3522841) (lf 3020251173)) (node (lf 8120639513) (lf 6913024035) (lf 3391845) (lf 8120639513))) (node (node (lf 14228357269) (lf 125908377215173) (lf 8523735147) (lf 2080894)) (node (lf 88521290514584) (lf 8707854109071898132676) (lf 139104060407996) (lf 88521290514584)) (node (lf 8707709976289488486564) (lf 120960977551514) (lf 3260721) (lf 8707709976289488486564)) (node (lf 1400987) (lf 1612349146651181126) (lf 3342703) (lf 1400987))) (node (node (lf 101715094462613) (lf 15503843527) (lf 1144045712696983758) (lf 128656283091016)) (node (lf 6912548903) (lf 663629) (lf 141304291852480) (lf 6912548903)) (node (lf 16040452267) (lf 8389369885) (lf 3293509) (lf 16040452267)) (node (lf 1135012671898615964) (lf 128108474212521) (lf 3506553) (lf 1135012671898615964))) (node (node (lf 6241394717) (lf 8560226109437932765320) (lf 25233924152) (lf 136353804124246)) (node (lf 128104984289445) (lf 121510599237781) (lf 3227913) (lf 128104984289445)) (node (lf 97318457409704) (lf 745503) (lf 3473749) (lf 97318457409704)) (node (lf 1581121) (lf 130857723322570) (lf 3473791) (lf 1581121))))) (node (node (node (node (lf 1122313) (lf 11806208975238511067168) (lf 1941613) (lf 117657945423896)) (node (lf 10537361557) (lf 1486237360290627659) (lf 141303956054201) (lf 128657491050586)) (node (lf 8560118005452542083208) (lf 120960574849172) (lf 3260685) (lf 8560118005452542083208)) (node (lf 4228177943) (lf 1040415) (lf 3473751) (lf 4228177943))) (node (node (lf 1433759) (lf 55531042054213) (lf 139104127639757) (lf 139649252048936)) (node (lf 12819095707) (lf 7315628109) (lf 1711436586065690716) (lf 138555109113976)) (node (lf 4094009381) (lf 136903762026649) (lf 3227943) (lf 4094009381)) (node (lf 136902151184553) (lf 1603340847750348836) (lf 3408231) (lf 136902151184553))) (node (node (lf 5838659603) (lf 56630687899719) (lf 8523735119) (lf 125357211287616)) (node (lf 2886000675) (lf 909391) (lf 141304358887615) (lf 2886000675)) (node (lf 7449485359) (lf 6241869909) (lf 3522871) (lf 7449485359)) (node (lf 1423172670715166748) (lf 130857454854310) (lf 3482023) (lf 1423172670715166748))) (node (node (lf 119309428007061) (lf 40136939708425) (lf 202317522370640) (lf 119860995244116)) (node (lf 127005338443943) (lf 5839167571) (lf 3219847) (lf 127005338443943)) (node (lf 1450033) (lf 139103053766813) (lf 3342663) (lf 1450033)) (node (lf 69823350956079) (lf 1117020816129196200) (lf 3375485) (lf 69823350956079)))) (node (node (node (lf 110512261243017) (lf 7121298999747529801888) (lf 7315742765) (lf 138548666662936)) (node (lf 14832378013) (lf 129207314784459) (lf 140754200232120) (lf 126459138850916)) (node (lf 1342097980676988962) (lf 14497276054) (lf 3211535) (lf 1342097980676988962)) (node (lf 1396149973103722518) (lf 761937) (lf 3408225) (lf 1396149973103722518))) (node (node (lf 1543675923) (lf 14295834821) (lf 1135037413930598604) (lf 1753174)) (node (lf 4362346527) (lf 15906480331) (lf 141304224653533) (lf 4362346527)) (node (lf 11611234469) (lf 1117012018962432152) (lf 3457321) (lf 11611234469)) (node (lf 136352328261800) (lf 129757943210148) (lf 3539303) (lf 136352328261800))) (node (node (lf 14362542231) (lf 13893181639) (lf 140203773485287) (lf 138551351017536)) (node (lf 125905692598437) (lf 13893198023) (lf 17114710206) (lf 125905692598437)) (node (lf 7449468967) (lf 51133398294605) (lf 3350935) (lf 7449468967)) (node (lf 12953559213) (lf 128108608659657) (lf 3506547) (lf 12953559213))) (node (node (lf 10671595675) (lf 1477224663142137864) (lf 1007715) (lf 136353669906516)) (node (lf 1384489) (lf 6107586579) (lf 3416479) (lf 1384489)) (node (lf 4362477613) (lf 995415378645057692) (lf 3490121) (lf 4362477613)) (node (lf 12953575583) (lf 109412288176133265261609002) (lf 3473789) (lf 12953575583)))) (node (node (node (lf 630829) (lf 9445602263833815416992) (lf 7315693645) (lf 109962437656616)) (node (lf 8117414157133615939732) (lf 15772377291) (lf 8389615723) (lf 139653278580836)) (node (lf 128654538801323) (lf 119311441764553) (lf 3326223) (lf 128654538801323)) (node (lf 8120705081) (lf 7181475939) (lf 3514795) (lf 8120705081))) (node (node (lf 117108525703317) (lf 15369674949) (lf 1135037413527748780) (lf 1917034)) (node (lf 106113677910173) (lf 14832738501) (lf 140754468831452) (lf 106113677910173)) (node (lf 12684992677) (lf 8255152219) (lf 3326251) (lf 12684992677)) (node (lf 1564843) (lf 61029808365639) (lf 3457387) (lf 1564843))) (node (node (lf 10330428900450345598984) (lf 127007486189767) (lf 140203773485231) (lf 119860189937736)) (node (lf 1368103) (lf 1712209) (lf 141304224751809) (lf 1368103)) (node (lf 16040468655) (lf 8389369941) (lf 3178821) (lf 16040468655)) (node (lf 16980091037) (lf 128108608430249) (lf 3424633) (lf 16980091037))) (node (node (lf 1286173) (lf 128107668906181) (lf 3080313) (lf 125358687682646)) (node (lf 10920724719606218129416) (lf 1531270608053633044) (lf 3547567) (lf 10920724719606218129416)) (node (lf 106114751783085) (lf 745559) (lf 3375445) (lf 106114751783085)) (node (lf 17114325167) (lf 131407546245323) (lf 3383707) (lf 17114325167)))) (node (node (node (lf 1679533) (lf 13557612740) (lf 110016824868412175078228012) (lf 125355600674856)) (node (lf 10805829787) (lf 6241787981) (lf 8255266907) (lf 139653412798566)) (node (lf 4094009387) (lf 119311441666201) (lf 3178789) (lf 4094009387)) (node (lf 35737953443865) (lf 1876069) (lf 3424613) (lf 35737953443865))) (node (node (lf 1237015) (lf 125908377247941) (lf 7449960495) (lf 109964048269376)) (node (lf 105563922088092) (lf 1695823) (lf 2089087) (lf 105563922088092)) (node (lf 1433647) (lf 14765744282) (lf 3309873) (lf 1433647)) (node (lf 104466222497946) (lf 1612349146651181094) (lf 3375473) (lf 104466222497946))) (node (node (lf 101715094462601) (lf 15503909063) (lf 1144045712696983726) (lf 136352864600136)) (node (lf 56628003266595) (lf 663625) (lf 141304157634752) (lf 56628003266595)) (node (lf 12819226791) (lf 121510733455565) (lf 3342661) (lf 12819226791)) (node (lf 1564735) (lf 136904835670185) (lf 3539321) (lf 1564735))) (node (node (lf 4093878293) (lf 8560262138234951729288) (lf 25233924152) (lf 138552827412566)) (node (lf 128105521160357) (lf 121510330671253) (lf 3293449) (lf 128105521160357)) (node (lf 105564995961004) (lf 712783) (lf 3490133) (lf 105564995961004)) (node (lf 35738356260913) (lf 130857723322538) (lf 1245208) (lf 35738356260913))))) (node (node (node (node (lf 40134926082057) (lf 11806208974138999439392) (lf 7315742821) (lf 119856968712216)) (node (lf 12684861595) (lf 13893214411) (lf 136904835801273) (lf 136354072559706)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3293453) (lf 8560118009301034123400)) (node (lf 170428463513638) (lf 8523571287) (lf 3539287) (lf 170428463513638))) (node (node (lf 1695903) (lf 55531042086981) (lf 139104127639725) (lf 1572928)) (node (lf 12819095703) (lf 14027432139) (lf 1711436586065690684) (lf 139654620758136)) (node (lf 7315234853) (lf 136903761928345) (lf 3375401) (lf 7315234853)) (node (lf 136902151184537) (lf 130307766132933) (lf 3424615) (lf 136902151184537))) (node (node (lf 5838725143) (lf 56630687948871) (lf 8523735087) (lf 126456722931776)) (node (lf 1351717) (lf 14027448523) (lf 17181958382) (lf 1351717)) (node (lf 3154468903) (lf 6241869901) (lf 3178813) (lf 3154468903)) (node (lf 1423205656265465900) (lf 127558852591782) (lf 3506545) (lf 1423205656265465900))) (node (node (lf 6789122479188201341064) (lf 1477224663142154308) (lf 202317522370608) (lf 125358553464916)) (node (lf 11678318759) (lf 6107603027) (lf 3227907) (lf 11678318759)) (node (lf 3288719401) (lf 139103053717709) (lf 3375433) (lf 3288719401)) (node (lf 8523341871) (lf 1117020815994978472) (lf 3391869) (lf 8523341871)))) (node (node (node (lf 13423018121) (lf 9445602264933595545776) (lf 68726792478821) (lf 139648178307096)) (node (lf 12684861589) (lf 14698537163) (lf 136904768684216) (lf 128658162139236)) (node (lf 11745468587) (lf 118761685827734) (lf 3244303) (lf 11745468587)) (node (lf 1515577) (lf 663585) (lf 3440993) (lf 1515577))) (node (node (lf 46730922074131) (lf 15369576645) (lf 1135037413930598572) (lf 1785946)) (node (lf 35736342732825) (lf 14027432133) (lf 141304224653501) (lf 35736342732825)) (node (lf 15906218155) (lf 1117012018828214424) (lf 3162411) (lf 15906218155)) (node (lf 1564861) (lf 127558718357668) (lf 3359083) (lf 1564861))) (node (node (lf 14362591383) (lf 14430052551) (lf 131407411994831) (lf 139650862661696)) (node (lf 11544101029) (lf 16040714443) (lf 141304359002361) (lf 11544101029)) (node (lf 11879702699) (lf 68725718605909) (lf 3440961) (lf 11879702699)) (node (lf 12953559197) (lf 128108608659625) (lf 3252619) (lf 12953559197))) (node (node (lf 14698127515) (lf 128106595147973) (lf 1007699) (lf 138552693194836)) (node (lf 26940786663461) (lf 1744981) (lf 3449251) (lf 26940786663461)) (node (lf 4362477609) (lf 1135028616763703452) (lf 3162443) (lf 4362477609)) (node (lf 17114341567) (lf 109411845445267746617638954) (lf 3506557) (lf 17114341567)))) (node (node (node (lf 147339658756124) (lf 1630405) (lf 7315693613) (lf 116559507521576)) (node (lf 270367) (lf 5167996997) (lf 8389615707) (lf 128658296356966)) (node (lf 1417261) (lf 136903762043093) (lf 3424537) (lf 1417261)) (node (lf 3825541145) (lf 6778806307) (lf 3539297) (lf 3825541145))) (node (node (lf 10470228117) (lf 117111747322053) (lf 1957999) (lf 2031736)) (node (lf 106113677910169) (lf 15906480325) (lf 140754468831420) (lf 106113677910169)) (node (lf 15906218149) (lf 121510733373595) (lf 3178801) (lf 15906218149)) (node (lf 1564827) (lf 56631493189671) (lf 3309933) (lf 1564827))) (node (node (lf 10330428900450345582600) (lf 127008023060679) (lf 140203773452495) (lf 125357748158536)) (node (lf 56627600613411) (lf 663631) (lf 141304291885304) (lf 56627600613411)) (node (lf 11745452199) (lf 6241820701) (lf 3195205) (lf 11745452199)) (node (lf 139101174472877) (lf 136904835899593) (lf 3449251) (lf 139101174472877))) (node (node (lf 2214830101) (lf 8560262142083443769540) (lf 25233924152) (lf 126458199326806)) (node (lf 92919941079177) (lf 1531274456545656852) (lf 3383707) (lf 92919941079177)) (node (lf 106114751783081) (lf 745551) (lf 3391829) (lf 106114751783081)) (node (lf 17114325151) (lf 131407546245291) (lf 3408255) (lf 17114325151)))) (node (node (node (lf 13691617436) (lf 1613893) (lf 139104127639781) (lf 126455112319016)) (node (lf 10805829783) (lf 7315529805) (lf 13946306041455445885018) (lf 136355146301546)) (node (lf 3288703013) (lf 136903762043033) (lf 3195173) (lf 3288703013)) (node (lf 66524816023593) (lf 1603340847750594628) (lf 3457381) (lf 66524816023593))) (node (node (lf 1677910035) (lf 1026937276964864197) (lf 8523735143) (lf 116561118134336)) (node (lf 105563922071704) (lf 5436465227) (lf 8523833407) (lf 105563922071704)) (node (lf 3288719403) (lf 120960977551514) (lf 3359031) (lf 3288719403)) (node (lf 1548349) (lf 1612345298024710182) (lf 3408241) (lf 1548349))) (node (node (lf 119307280507017) (lf 127008023109831) (lf 1076488969238724782) (lf 138551887888456)) (node (lf 6912532515) (lf 114912858317001) (lf 3162371) (lf 6912532515)) (node (lf 16040452263) (lf 139103053766869) (lf 3162439) (lf 16040452263)) (node (lf 4362592303) (lf 1117020816129425608) (lf 3187075) (lf 4362592303))) (node (node (lf 6241361941) (lf 8560262142083443769480) (lf 25233924152) (lf 139652339056726)) (node (lf 6789194545579406164104) (lf 120960776315076) (lf 3178765) (lf 6789194545579406164104)) (node (lf 105564995961000) (lf 1040471) (lf 3539285) (lf 105564995961000)) (node (lf 35738356162593) (lf 1071986469458493610) (lf 105563317338136) (lf 35738356162593))))) (node (node (node (node (lf 145138219417609) (lf 141300197744817) (lf 8389501035) (lf 125354526933016)) (node (lf 14832345243) (lf 14698520779) (lf 140754200363224) (lf 138553095848026)) (node (lf 8560118009301034107016) (lf 1540278906820018198) (lf 3326221) (lf 8560118009301034107016)) (node (lf 170428463513622) (lf 8523571279) (lf 3318163) (lf 170428463513622))) (node (node (lf 1695919) (lf 1459212463857270853) (lf 139104127590605) (lf 1638472)) (node (lf 855771900802187414) (lf 13758980293) (lf 1711436586065559612) (lf 139654889193596)) (node (lf 7315365933) (lf 977398781112287384) (lf 3408169) (lf 7315365933)) (node (lf 136901614182553) (lf 128108474179749) (lf 3457383) (lf 136901614182553))) (node (node (lf 118208171548823) (lf 1468220762757857351) (lf 69826438324327) (lf 128655746220096)) (node (lf 55528357437477) (lf 14027448519) (lf 140754603065534) (lf 55528357437477)) (node (lf 4228243499) (lf 8389369947) (lf 3277117) (lf 4228243499)) (node (lf 1423205656265465884) (lf 130857387475110) (lf 3359091) (lf 1423205656265465884))) (node (node (lf 7969822190145161576584) (lf 1477220814650114056) (lf 202317522141232) (lf 126458065109076)) (node (lf 15436415143) (lf 5704933395) (lf 3326211) (lf 15436415143)) (node (lf 4362477615) (lf 139103053717661) (lf 3424585) (lf 4362477615)) (node (lf 8523341855) (lf 1925227) (lf 3416479) (lf 8523341855)))) (node (node (node (lf 13423149193) (lf 9445602264933595545760) (lf 59930565189709) (lf 1376296)) (node (lf 14832345237) (lf 15772278987) (lf 1153058409375531192) (lf 136354743648356)) (node (lf 15772000427) (lf 118761685827734) (lf 3260687) (lf 15772000427)) (node (lf 4362543145) (lf 193520221159456) (lf 3473761) (lf 4362543145))) (node (node (lf 46731190509587) (lf 14295867589) (lf 1067481769849749676) (lf 1867876)) (node (lf 4362346525) (lf 14832771277) (lf 141304224522429) (lf 4362346525)) (node (lf 11879686309) (lf 1794139) (lf 3195179) (lf 11879686309)) (node (lf 1548459) (lf 129757741613220) (lf 3391851) (lf 1548459))) (node (node (lf 1253401) (lf 15503794375) (lf 131407411994799) (lf 116561655005256)) (node (lf 15302197413) (lf 16040714439) (lf 141304359002305) (lf 15302197413)) (node (lf 11879702695) (lf 68725718605901) (lf 3522881) (lf 11879702695)) (node (lf 16980123837) (lf 136904835915977) (lf 3375481) (lf 16980123837))) (node (node (lf 14698143899) (lf 128107668906183) (lf 811091) (lf 139652204838996)) (node (lf 10920724719606218145828) (lf 1531274456545771588) (lf 3482023) (lf 10920724719606218145828)) (node (lf 11215908654132681343016) (lf 1135028616763637916) (lf 3195211) (lf 11215908654132681343016)) (node (lf 140200686117039) (lf 109412288176133265261412394) (lf 3539325) (lf 140200686117039)))) (node (node (node (lf 1417373) (lf 1663173) (lf 8389501005) (lf 117659019165736)) (node (lf 253975) (lf 6241755211) (lf 8523833451) (lf 136354877866086)) (node (lf 3288703019) (lf 119311441764505) (lf 3490073) (lf 3288703019)) (node (lf 8120639529) (lf 7181492323) (lf 3375461) (lf 8120639529))) (node (node (lf 14228324501) (lf 125907840344261) (lf 7449960551) (lf 2064508)) (node (lf 106113677893785) (lf 15906611405) (lf 140754468700348) (lf 106113677893785)) (node (lf 15906349229) (lf 14765744330) (lf 3211569) (lf 15906349229)) (node (lf 12819194011) (lf 61029808136231) (lf 3285391) (lf 12819194011))) (node (node (lf 88520954929301) (lf 14430101703) (lf 140203773452463) (lf 126457259802696)) (node (lf 56628003282983) (lf 5436448841) (lf 141304291885248) (lf 56628003282983)) (node (lf 12819226795) (lf 8389369933) (lf 3227973) (lf 12819226795)) (node (lf 139101174472861) (lf 136904835899561) (lf 3473785) (lf 139101174472861))) (node (node (lf 4093911069) (lf 7969930299079227113608) (lf 25233924152) (lf 128657222615126)) (node (lf 128104447402149) (lf 121510599237829) (lf 3178761) (lf 128104447402149)) (node (lf 106114751766697) (lf 1040475) (lf 3424597) (lf 106114751766697)) (node (lf 1144019871287591070) (lf 130307900137643) (lf 3441023) (lf 1144019871287591070)))) (node (node (node (lf 647215) (lf 46734412161093) (lf 130307900350669) (lf 128654135607336)) (node (lf 12819112095) (lf 6241755205) (lf 2072701) (lf 138554169589866)) (node (lf 4094042157) (lf 136903762026697) (lf 3309861) (lf 4094042157)) (node (lf 66524816023577) (lf 1603340847750594596) (lf 3506533) (lf 66524816023577))) (node (node (lf 2080579607) (lf 1630279) (lf 7449927759) (lf 117660629778496)) (node (lf 2617548835) (lf 663631) (lf 8523735103) (lf 2617548835)) (node (lf 3288719399) (lf 14698496154) (lf 3424567) (lf 3288719399)) (node (lf 68723839311917) (lf 1612349146650951718) (lf 3441009) (lf 68723839311917))) (node (node (lf 119309428007063) (lf 1035945575865450695) (lf 1144045712696787118) (lf 139651399532616)) (node (lf 6912598055) (lf 14027440332) (lf 3187075) (lf 6912598055)) (node (lf 16040583343) (lf 121510733455517) (lf 3211591) (lf 16040583343)) (node (lf 4362592287) (lf 1117020816129425576) (lf 3195259) (lf 4362592287))) (node (node (lf 6241624093) (lf 8560262142083443753096) (lf 141303956185305) (lf 125358956118106)) (node (lf 8560118009301034123428) (lf 120960776315028) (lf 3195149) (lf 8560118009301034123428)) (node (lf 105564995944616) (lf 712735) (lf 3359063) (lf 105564995944616)) (node (lf 11806208975238779568176) (lf 129758144315562) (lf 109961363914776) (lf 11806208975238779568176))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1a40ec7550981206e14883f88d7b061435e847690330a4422683f8902f0a4439381b70801205612883088b87043c1ff45b38b8616ca409c00b00d11bc606986f09023068c3f245e78ba216be2f385ae901f108c25a45098a1200823efc2430fbd141600a85870a09203620384a490170d1c331480981160072403c31d091520163a8846290070f5c246480184b60f023f9c2550fe51ffe24884a489c3138400045598b0e1562271c16f002a138c29b47f3862200ec3f945578b9a155a3fec0e3078915562f085548ff7020c01c47f9892a1fde1a384a28feb112c26547f3878a034c0c447f1822606ea3f7c0dd07320eea068c12b01a11fb6126830c8fd70a4c19b47e987b61e2a3f3c24d0611026e04d808101711bfe37f84728fbf1f7c1dc47e587ae12223f1c1bd094917ce23185a18be616823f0c28f04351f7e23783068fbb1c6c2de442d8042142427b442b8856006c21647db8d921f6608786be8faf07d436147d589261b923e9c0210a1214d22aec5dd0ab90e8e11383a28fa30e4421e83ba885f006400b842e8dbf0cdc09b8085810a1b7c00e47cf814a1baa3e6c36706ca00723e5c2db086e101c231459d872216723e4c1f3098d1b3e17286ce8f8f0c5417f47c587220e4c34a45098bba14222cbc3b90b2e0e723e1c4cb098a07b426d46ef8dde11ca3e0c1b5067d1efe26684c48f7b124c20684a28f77124425147b982da11a239fc41104461756251873f05dd15de2ea85768b3717542cd45158baa14523dbc49108221cf429f84a28acf17542b347b586261ae22a1c5510a851ece24b84c08f63096c02483108f5f0684105479b899e1e6a3d6c2db0f5702c41c7447b88f616823d4c3c907851e9e23385c18b8617023d2c2db04c91e8e16d875388c61d4c2df47a188e61d3c177479f879a0ea2022c187008a0612286c50d0041174e2e984728f3b090c18347018e0211ca38ec7970d5b1c74239447b8d5a11ea3cdc1ed09911e662c6838e8b270e3c2c8c5930b211e5e249840709451e5610e839c8db30a4c35f81b9067d179606c81888b931b642f244eb89d61724238479388ea1bbe20885d28a7f1bbc2f144ed89da14fc0c445f38be616ea3c8c46107f11e3e21b8397077113c627885908f1b03b4232427d84aa0f3c18c827c8f170c64246478981b20eea38ac0d908e20eec38a85c88f0f175429f47858bee16962ea85a48ec31d8423c44f18eea13c42e2478382da03c23c0c57f0b9d1dfe0b684648efb0b8c17745c786ba0cda27ac4f50b8e11c22ccc39308e617442758599080a0e7a3bdc1bd097115b617182f089fb0054141856d09f91d5e3ab839e8a9f1b6c1cf44f389e6153a3bcc44707711cc611187308d5f1abc2cd477785b6118a3bac2db08d11dce2e884728ee3111c1dd476f81b20ef2207c393081e08941ce476d830a14fc27685f709811dae1c98769880a0e72270c5e109c1142e28580208a67010418344e982160a541c083770a660a0c27485708ecf048c08e82048ecb073c25a474d892e111c3a647638156077c10146b189fa00522e9c6b10ba5137e111839c89bb137c26e47618bb215ec178475f873a1ac42cd459d84460e742ce82ee8adb17742b6470f83ae1c3a156c2b1055a0ea23aec1d5084e10a4364801d0eb7075c25b41d5896612d40ea86c986c61b223acc25307811b6636c84788eaf1b6c23947558bee1d4e39684728ad3170c2b4475188060ea23a7c70d0ba11d360f084c08e970c742464749894617c42f145818baa16022bfc5f30afd165e37785968e8f0e5c3a2c2430771144e01084e90a2515962d085f30ac915d62ba85e70b151d0e0e784b68a531754294474184720ea239fc6af0aed1cf621e873b87220ee239cc3910779149e39785268e6f1154262473584aa0f02399c15b00511cc616d826a8e5f179c2cc45178b26145a2c4c6ef0b111cb627685d28e57174c2ea854c8e5307840c240f382da03ca295c5d70b4e0eea277c4ef0a551c9e148833e8e4b10a400e472389a21c861e881a309111c7e253871d8ba21c6e2f385e48e330c542464717862a121a38ac4eb0b451be623c86f90a551c4e21a83c28e230a4c19f470f83aa00722bdc4f10af516762ce85c30af11c362f385748e1708cc17e4709847e0c42383c43d08fa1c1626087038b9e17c62f985f08e030ee437fc6ef0b9d1bf623386fb8ba617542df46f98b86175a291c5cd0a451bde1e484868ad713c42b546f5863e121a122c24505860ee2379c255078915862e685608de308fc1e246ef8be61682376c391073d1b7e15486de8dd70c5418546e9827a042a373c56d0bba154a370c2cf0dc11b961c9840507d51b8e1c9840d07d116b62f185f30b591b860af80288dbf0aac25946dd821a06ea36dc5990db3179c2e84045808a010c36b45a78b86169a36bc0dd01be1ad635a80008dab07d426541af835e12e2369c4ef0b391b4623686cf84460bba366c0d903091b2e1d783a907ae0332364c36100391b1e0e984228d8b133426446c388a61144014450b8a1613fe00a84e389c613fa360c4370775137626e80008d7f0a4c1ff46bd8b9e14f62f9853c88471094211801c8d770a4419b46b984aa0c22125c24b0d6f0a3410d46b5804213842f0850a8d67142c01046b189461abe27685e88d5b17cc2e746ab842e0fe2354c1930c49) (ReplayFast.packedGroup 6 0x24ce10c833692630f5c191892f834e123246ac123023e03ba2d5c8d50b55139e1e4848c8393139c0e4442d885a001a276c4ed0bd124b611183530ebd16e61ca80bf073d11262dc8448925713442624929880a11922acc5590a75249e1a987ba924b0484093820485470a8c14e838e92470e441dd4729882a1ac2100c18f072203641dd85ab0a861ca20d7c1af07f501e603c82008b9708cc2e5492185c61e8247dc16711f503ee1d483af01f60f8a48fc44503ca1e2a079c005033603ca3a8c21d0ea10b0e15f82c308c5247601a830292371c0c3d94919824207fa3afc4110ebd175620385d4922f120c082491586a61e5a489c7cb06a616f438d879692230b6c11184630f1a0e72487c21d0751243602680669217107c11883f9059e086a484c40507d116e628985b88283050444b49078df61192482c31505f9240e15b8091003924060e884b491ff038c1e148fd88ea1b6c3b54101886e18ca07ec101090a03f247dc16b0a1523e6048808703751bfe37f882691ef023401a48f5886e1dda479c2fd06060c8401a48d191a211ca478c4110dd902e604580b891430afc45048ef804214c408b48ed88960f1a183c2c1060d1d3e020805085e71d3c17948c7889e231a475c3530ef923a622884ca869b0b9c27542f185ca0d3417848e782da239616d846691c704740ff45018a02001a470c111080107de0af81f691bf10e43d948dd87a2123246dc4e1114523660f0870691af03941e3409783ce025a3c0c781060d139e273854691ab150c0c448d38a7a06220e1c4e70a8e070a468c4f50b9d14ae06c81970a5611d238ac437072e1c5214dc15302f10a6614c829b0ef9233e466820100f201d42b648cd80fe01ec2b648cb86360c2a0fec5d90b22175c2e0846703fa0e3a464c2db071d231e08883fa918b0d74181454f8a9e11d2461c51b019122a60b680d911520eea460c31d117f069c24548bd82da03ba441c27b110609fa45dc1ed09a2132245cc4f50bc5161626987428b0706fc25445658842107c00e45338aca09a2078c0d90082090c00285330b06161427785070a8603c402981fd031522de1ae84b7096607440e988b5856a0072459c06d067922c623188ab8df611d20a2c1450186042a3dbc16d08cd1e3639785bc853f0704056820483f70a541134149892210441c8843d0f1a13040a483b90b2e1edc2d185a5053e1cbc38d85bf0dda1294232807f024614140fd854903850526248843d0f1a0b0445584c102920264289856305820df4123478d887a0e4424884110bee17d42fc859b0b4a1c6c2e086ed073a1f443c684a3094a048c05f829f00fe22be282851f019122b618a8308915710f42088777087a0e4424884110b7e16f42dd859b0e3617c4376839d094612942608123044201fc0a484ff1145052621e8411029205043e888a98b42119201fc53d030e061401e803f0dad229e2688806914b028402448a38582228604c86b2913f0f64005827a8d830e5c360489d843a0bf244dc41108c511c62bd8470913317042314897888a1302392c4270e491e363e884110f1a1bb23bdc3410ef522560cd80b1040503561cc80d50775224e43e83028a0313e428042a185b20a84231489186260bf22b7c3250add223e20b8462911b0b6c309488b82d21064232488985b610f42314887879e1cd2442c3190d71220e16382de910314e41ff487f85ae1024231487d810600d243dc24904d121e61e5873490ef107425c4875883a0eba439c0d30bae169c1df4165888a0592405c353101521c611c82fc90df0e4c319486d887a18c2435c4390c6521a6018805490cf12dc25a84290d91219605885fa812f025c0c3475b8eb6108c0ea4863864a2172430c2e30cf9217e1c9867690bb0f54243475b86c61d6a403c1a5100d216e055820090b30014135485788260b6423146df896e12cc36f833a8d6b0e6435a435186aa0d4427f485585b610e423140d781ae035435a4853875a0ea409a80cc90a31f34259484f81b21dc2426c2db0cb1211616d884490970874424c0c50759211e048836a908b0f241ea865690870f241e048418466086a41fc40b09fd05960b28466907b20f41b3836508461c3c25a4001845200042ad483d896612dc0eb842290770d4411282ee907318b441bc3730c5520d633183730cc120ce312819d0c1d20c60cb860e905f20bc1bb837d0ce120be33e83730d1120b616c82d50a1520ae24a84930d051dc61cb87708bc31784350840d0d2520a6350869b104710dc1f445e18d421a4c2efc3930739177616d800504d1173620384110d19023e180808f05f9172e10b822f07f2154421945b78526086a2c3c31f0adf0f54246455187f204b4200454b8162066c102453982560332297c14d104500562a580148003152c00045218a961482010c587004113ee2c384fa8a0716dc28144e78b6e139a296c5b70a7113962e684e489f3173427c449d8bc2127228ec5e10add14662f0852e8a23178428e450f8bba14b2283c5510a3112762ef849c88e3172c23840218a220082281c50f0041005628380148a03140400a44e78a060052000c4e70001139627280008b2f0e442cb4827886e1d1a412c19308ed1e2e24884c08dc7124c371476587aa1e2a374c4d30ec9045e08b86e8904704a40bd41d981220dc400d81d89043002c033481f84ba)) (q (ReplayFast.packedGroup 6 0x8ac3c647d98fb22592504c23304560f723a6c64b0d321d3434f4a07842e170a502c3c9079e08f2501c1cd0375075626981d494030844240820a93fb043c1fe415582b205541e346dd83a21b722efc9b50d3e197433689fd0d21053e2ef8632821b04341f081b1019e04e40a9814e93ff0e9c11889e1839a278400e49fd872610e4488409b89aa026a4fdc1cb13c304344f049f983c219224fac10d13ea04e20a7c14f078d27de0f086468c4706e41ff460d8d36188c32f867d0c9a03c430649f581ee05824f9c1e10c89141e020850693e316bc1f549b38c8607844d9499b86a619a24a6c6750c2e18fc4a6867688c30fe44ee84608f1b1e344cd893a93df10f410049978ace16944cb87790ee216944f780d90486185a3c8c7890c1d1aee4ee86bb0f2127be32c89bb0c250bce179867a93db0d4c34c49eb86fa18fa4f4c69f0cee23ac33449e7880e11924d1c6a50d421a6c4d1862293cb15ac2e2498f931e1a92430c8610cdd278e01982fe93c305cc09c49978d2a1964426899704c90486233812108c5277e0d580648bcb199c2f2861485e70d4c330409b841a08440d0809a80fb0bcc03e87a093bb0fe40ac83fe8d5f1aa423a45e18d261a8435385e10d5e1ef229fc9a90a7e276247ec33f0b3f021c1b8457b8af6167c332876b0cd1167e2bd88fd0b3e24843b5869c93b7085c3e049b1873a1cbc2de84648ed326444ed89b10ed1217e1be86768ed31a84352871d0d4d1b6e4c886db0ed20df442f867293b71a7432d86970cf21a8c3cb853f104d06b618486e1098905f60f681f302fa06b2427c157021e0fec1ff829108c11af6352869d0c42213c34b41ad836606b409c4197832e1af23aec4d30eb9274e33489d30cdd27663cb863293a70b1c33347738fba1f2a0cfc4cf0eb905ee0cf817a8ed3274c3b989b50ed1275e05189d5842e0cfa4e9c68f0ebe1a8a369c4d3100d167e33289210d1d15ee2cf86d30af6175c239866b0efa19e23b4c72f0e36128c3b449d188e61c0c3c549cf8d1e1a9435181490d2d27363c282c6901b129c1a9880d0cd1272e35086a70cde197c489869a93930c44184831d1149271e335869d138e1a8a435c86b0c71271e32d89130d2d271620386a093631d544d849c38c62189c31989130c51270610b83368f1b1e3435349bf8caa215434647d58faa18c24dec69f088e1a6246bc3d111ad26ee06c86c093731a4c33786a10cbe1a9c1c9892c8bab19ac351867905c617523b4c6910ed21a7a2f0c5e10d4d26de2fb872d12f926d62e68691080a1a7a2fec5fd08e926ce30d868b0d1a213e1638785109d267e334863d0cca199c4a68614932326444cf49b1898210f44c9415782be055c1fd499f933e1a9a4d7c62b135b0df431c49ab8b421f2a4d4c6310c5618cc413862685e70bcc23949a7872e0eea4d2c669072e199a4d1c437072e14aa136c27304da0c224d0c3530cc9267e24884970d3d1b6e35286a708e61b6c2f04833906611f24cec4730d2d1e3632f86a10d3617843c687ca9337264c0a4899986fa19ca4cbc2430ced265634d899386fa19d23e2c7c50d1a0e5c34549918922124c35045d58d3a1754335498f86fa19e24c6c1770271262e25c84b3039e136247ec6730ed619da2eac3530ba91ad631a86330c5e1aa447e403f807e13d40f286b4809b0284026498980d2200c007447b88f6248a4c3c77d05de0b94338495d85b6257239ac44b0e6906760ce816d1155261622a8983878e0f041e680e493030c24185825d008e00a24bfc0af016214024bec83108f922ae455877492f70f341e1497982b603924bbc21704f125d6180808f006921a60148257062102b6056886892e713dc004472b89b613220bdc72b1129040e0828103025e05ea4b8c45508ae00a2395c72b08f925be15b84d312de0844106808b034a0074096809b037525be15b8131003a23e40a681789013068c106820f02ee20223c0c2e30f0211ca45ac7c7120a023445a496d86760cdc036828b003917f60cc81930bf91d8e3b1882c92d7134c41e489582da22520e6c1cd039600720e9c1d303a200724b4c4b70966074c3924919824e2462471c12311c5259e09381c28d7b036435e496586be0d6c00e49638f9a10c24b0c42307f5257e1848311063601224aec4070f2e256e3ee846292b30f141e0815d01c9255e1ad833c92ab255435384950d11255624884990d0d01160c9804492a708e443883a9075a023c15b813500391bce1e986f292a3115c26548ef880e18ca3eac4470c65103631781490c6d0b5e06c80dd019107fe1cb83e8837f06fc0b581fe84430b5c11082648653002c194439f8446165a09ec3530f7a17ac2d987d50b8217a42cd840d07260e7c231846501820b5409e88ee929f143c085494d888e08024a5c2231293090c2cb48b99172128a4a3c01706e11e9611187a4928b0e441ce4101820218c2152c2c5054a0b7a4a1c217067e0cdc04382b306e1250622884c4927f114c263493d82be1172083c00b020d242e0ae802888b7202c2514459810600721b6c459004e116a1b4c36900320db22eac4930ba903c60c780f0850b0a144854909872624223bcc3970ef10b1e22387b284f709ec163827e8eb31d64014493b8d4e0df433d457d819a0eba283c0510a0e15f249cc0e9020924de16d84370be6209a49ac31b04fd) (ReplayFast.packedGroup 6 0x1f4408e85b9115d0b1e201832f06ba1b2421286310faa18cc314849708e617442eb85cf0e5e16bc2e085a70be2103c48484650e7a0b1c1c082830282147445146af8d8a1abc4c546178c66185c23946af8d5e024436283df06c21b243ea81d30c6611cc24b8599096a174406284d90b5e05dc41446af81220f74362810d0fb61dcc14586af05ba11823edc7db0d89216e1b081d30969216636484ab02ee083230bc4970ba216bc30b8908905304e408486e48fb30d8425947a7884612e2362c7a70c7115462a886c48f4f02443178091139e18dc248841107020e0c23986ef0ba2175c1c5835706b21c6c2e0846908c61ffc0a1811f0a151e7620b83570f751e660a4866c8efb052433d477383a612e23b4c37d0ca11d3617e8303062e21f23a4c35d05f91c0e003826a8db70a4c2a846c592ca25b20e0c077071d01e62ed84f30ba21c6c0e08079094d1af6364896c8d5f0a2c15c46a589fe072442d86b28c470bf4181832110f9180e3c4861a8bc716bc38d87bd0d7a1b8a2e9c84d08c5026e2cf84628123026c048872506c601b419d43a785860b042df85a50ef109be188826f061503e63068965112500561d280148137024404d8421074e0f6431a840312da0d0431c897d0ba21c6c07c43a788060e9c34b86a50d46196c21e896d06821eec2f582db11310e9e201896d068211cc2e8871b0c7203e63dd8636813702441d280f901360f641b689a30c060e9c00d8131025a280c03786228137024404d83a788620aac15b833681370f8c07c8091074a005c0e5813101361a5c351869d0cb6271c1d383410ee61e5a0ffc5c10f95026e07c81cb012204c400b83e313220e94201809b074e07fc31b43a786060bf401a81a100c2135410941ff8682174a04dc637012204c407c863907c6072c00b801b06e21f5419d809b03b6274207cc091080618d435480f908ea1a9c381874c81f326442f187d906820cdc14086a908ea17442e785af01f217c43ea83a713ee07fc4f945e38bd2178c39685f10c721f5426086af13f21a92306c965067517d6146833687d306d4146833e812304340d88091021a0ebc1f480cb0d92262a1f4c091021a0f8c1d7836d019a04cc43384d904960fa42f0c1eb03d200a21f4c0cd025e14e414e806f0d890246048810d03630a4c10d83f9059e1182048c0910c7103e634d86a1072e271438d85af0f2e1af441440f78e921302048c7d5132202440ed84c10bee17d4396871b0b5e11cc34b86a30d3a0e5c20387970d7a0fa2048c5e107b2043407d83af019603e407b80910db61bf2048c99103620cec19f82a909aa007447c80910212083430688d883630db4036806f037206c400e8161050e00a419b821b04ae0d043b4809b03c227aa37ec33b066e01b4143801c8db725944e346bd8682185e14083368c1b1f5435484750ba2173c2d785f1098227dc4f98397080e0faa2f0c603021a185c03785e08c071f544c886030c19185e30b810d07c6033429c87d513220db409786bd0c1a188a362c0e702c200a235ec6030c47039c0b0824b0051185e08683ae8c1b076c35e460383b626dc26045e1875e0a7629c829d019915ce171879c8a7f08641884531851a00a21f8c01b128d0e9e3ea84c0853b04cc0dd414593ca2162086c015028a27041598a0507920f3c10b833f06ba259410a83d106820874311810d019e06c40dc89b511ae09cc09c843508aa058c4c885e1029e128c34f8691072626c20a7c5e90bd6166c2e0814f137d05164ed8015028a132c10b845512a209ce014806f067d05164e0814506ba1b241598341043a0a7410a8217047a170c13983090af50a764e081450d9207441b1801505660e9c1e583cd10ce0b8410b84d9067e08544ff806f00520b4421a81b90272058c31a897d0bae1704233826d85b6189a0a2c217128627040a2821505ee0c244b28341043a170c36d41458466250a00ac9db12920514362853f13820acc00a823d028a09b44a481d507b6085c3648341043a170c3e28639133e26cc4a682e30efa18cc2b9849709e9051629f8015042e270415989490d9208f413982150682087418485c30af5045600789de810f185c33a867701b2269a00ac53f13820acc4ed8087002a132410b84cd11f90056116894913821b240e88115010e067c24f83a7073614fc1a089db043a0cbc10b83e3067e01bc26581b9086a04e40b1817100520aec0a2801508da0a74335865b05de0b6c3d38578853b11cc3d085d70b3e1e9a0a2c657133a0b6c37e40158c6a11cc35485d10bae176c38685af0b82169c279846508ce0a742cf87a105ea11bc1dd801500f601d41028624802b141400a85310b6a15c40a2841b05060fc22cfc2db0c9d021e29f89c105660d0410e8a0b07ae0f540078217042a0cfc043806f003a170c2cf81d503a202ec433847f09022724486860306fa21843064603932a19f4328863f0c06265c16d80b10f31282e1d389c105662524364836303a2219c26c89e1045a085c17085c3042a0db419f82d1141301bc014494993820acc4a4801d00da27524a4c53f13820acc4a348d98d461a9c32586990d5223623ecc8ef09451e3606c86148a7f28244e08233042a22b43c689db099610d41ae83410456087410b833f0c4626d429f867b0cba1a644a486908f1b28244e08233042a22b41ae821d0fb2))) (q (q (ReplayFast.packedGroup 6 0x16243c34829936e18f23c3c52f03c2111a297c947109a0e3a07ec7d50c8607840b840d1863a0c6400689c90622012401180a50376034429780e901f91e1619b82d106c20b8204dc00101362122223c9cd0ef105c6345868d0ef21e143d9409b90ce160400081710cce18f4332866f0cd2111c202899f03c2069c4e9874b0bf20f6c2e0809a82e31604433800102e21f9c3c345418a8218940c7c18f0c1d15062a086248f0f1f643e283e111d212343ea818d11d615060f08309061608fc01d85411052062a2a0c7d50a821e1c2d385f70e761ecc34a41718b020db40b848eb936e190a0b8c001034e1d2c0b888be91d31f1434d86930cbe266c350417186120c2c2ee821904ae011c01483610d92074c255833f02e206d44fa4867800223a4475895b06c2074c433847f10a6085c19f8215139123ae47488eb000123f62d089ba91d70c241858849042a08640238853066e0cfc1b0836303a61fec05d8867090225b2474c00107ae215c4ad48b3875212e411881d290af0d8c3648725109f032c1d5484986120c2c10c86bb914a0cfa2eec9330611160635d85810bb9206e0a981048bbb127c2ee89ab0fd51aee35d8636902f0c643efc3db090d1aee20782930db2108c25588b28b031604230829311fa1aec3ef833c8b03118420e81d30b0212e209ec13d0b850006000862a8173084c0f580b88003000445d89ac8fbf01b42b247db8d161a4432a89130d191f664d986928f331e6433345dd928606c22e2c019002e10c2230c41f05160a142304593875e04341d54001800218aa2c0c6c9021e170c427813d866a06ea000c0010c6102462a681f50b0200a2000c001012210d421b863301af276c26581f5102e00a2048c001087a18e2000c629012200042f480d7027a192c1a9837d0c9a160c3cb86468b0715344f5858188a2205a2a6c9db11d2277a09ec3070279141e11683a881af02444d6830701ae00042f485bf0c52183c31b877f06a6276420189db1036277a06bc629000216fc2c680910a0e189c4d683070c6e0b6c1a98463071e0dfc20b80af01ad141e31480010bd216342a68091135a0c1c49686370bf60d4c058838f134615bc28384190b0515be0ee81670405035e1bd80d585b623ec233402d86a20e2c09040018c4a26b431480910aee0c1c31b88eb043a0d4c2b685a50b02159c1cd87d90c1e05b406a80010bf600b431382430fbe0efc1bd837f0056035a016c60f0a520f542b7818d01b221240774001816200b400082430bb9000626e8553000208a416c85930b891f662d28577060e18dc475821d06a615b41eb87d9125a189c16d874508d60ea420189488fb303ac2d285810bf602c401680410fbe169428a89a30fde010426e897300a51d3e0fa84c88d4b03a40814307899a0b1e43387d903a5024604889ae827b0df432640918c5e04f42668091058e1f14201849f020218c431586290c4a0c1c247c8a90c1d0c1e31881011296189c31983db091e12242fd818d01620c1c2a685bf1252215c231816b02ce0b5428383550d4a077c416450781620dfc41680310a0e15b2183c04105c614542c085a50e9e0c1c491802d0fb527fe3dc8463086e187a4fcc16708c927de21a87be827b18c431586290c5e18dc0a48639027a276c4e889de827b18cc080837f027927ce01189de93d707cc4f2c1f500510c96192892f87b624ba4efc29304e5276e229811113af0a4c20049d191d20a442288337067e0fc44ca89cf836e0ff24dcc3910e8a215c11349ab87e226523bec77d0ce51e663cc866e908b101c4228948927f07bc49f499b886e26aa481c1a70fc90ac615882de820f05dc0658106846f08dc00e44b189621ba245ac9031169123e1ed8325091d26261d8899a92df26444dc462386ba188a42cc90310b125b62b78988896312c44b748d381b2234a06dc39901b5258e1d8896c916b04dc45a4295856e258a141c2950505240e09b8902820f06840834229854208a23b3c467071a080a092c11d024a1d9c1c68468939710741d540db8882036c1dd49c78d16271633389bf8d2a26ac32b49b78c8e26ac31d49b1933e19ba4d5c4051221123e0d3848e934706442fd40a39126132c05189d706760cfc1f882a908620ea2496c1a70add1cfe496846f0e7d1e663cc8664934318bc2028632933b183c3bf86248eb7134c3ad447188e20bba4cdc627135226ac31944ed81b213b20ffc1ff1396177c0a489a092b70cec19b8219139107fe4da89cb0bbe1eec4ad85eb0caa07fc346499782b603a24cac2b7086525b63ea84370d4114ce29983b892b705244e5494d8446197a4a4c95b0945111e33484470cdd1b7e1ae86de8fb3109c3ec45218a4203220f8c1f10051251e05886088327064c32349298c5e040449448d9899e1d6a451c62f072218c244cc2cf059a086a449c0250046117240dc4511035208e1cb882280cf027c052806690c3048c0e1485b82ee082a414c60f01b218c22a8c2910aa11f6e1bf86d68d8b09444af46af93361a7a29bc5370a2203221efc3df0605185e2d385c10882248c09f846480e701cc31c440f858e024642d84b280e7024431780730c690b1e21183630d8e12da039c6310d8a1abc16380730faa185a1efc87d067501ce04883df0d8a1abc20180eb084601cc1c8886d08e61d5c2e885d70e5e17042d3846510ae) (ReplayFast.packedGroup 6 0xd04207800d0f82132c21a84ed0c76257432344ed8c62183c4ec818f09d9103e318862f0202189c31985e30b7a1f2a06bc0d7081e123e18f83d512a5103e2c1840e840f005410340d79176189406b8195099a19d418f89b50db224bc31887c50c6610dc24746d9863e08ac4ba4675802a15464ed8207805211442a8408981760224045c08b05fd035e20786310c4e18ac09e82db1146081c21a80d68bbf00a4485881a832b13240ca85ab8fae1312155c217080106560ca84c9055613122d0c323117d12262d088e6832b0654227c7c902be1322223c8f70375103e4c4863084b30f5437a423d88560432103c5f30e89065622e84c48083090c06c8195008216ac3b74113889e23fa05ec001017a081c0fa874f11761fd4266806f03ea008c19d811307e21fc2103c001017a080401480bd000211540a787bf128508060f9895082b707640ad89510051076622a8259078106de159823c82ab0b6c4a4413d882218ba089c1d9067502f608983e9022606d40008113040202f40aa833f043204f422340bd80020f2405e81130e2206dc3f589ab0d7d0806089800102b600540ae806f03ab086419f415b840e1ccc37083c2817b044c05e800082ab057c22f40bd817a06d419d833f06c6103c10c844702be04f60ad83c6817b0c9c0da8363067e103c10c815c8097012c05e80a68227000409e8113004a09741848311063a0122089c0010226080409e815507921b7412d833b0912057209ec0010226080409e80011286053e12c86b6827b19d40008113040204f41f881d50db226d41a085df079e053a2efc9b502ba093c0a7c96f10be177c4cc87bd0ed2053c11186288db30f241d4821502b919d609e80010226080424489ab0ce9122633a856500da23e41fb833e840312c42698720827b17d40898001066e0cec03787eb0052161437e821902ba16241e480cf085627ea089c001040226bc37b813d1356250c24488190225122600089af027a08040aac9430dee26ac33a811387e2096c10d82a906e223e40aa8112827b00044d786f7040204f412e830906321b6209ec13d0dba096c4ea848902b91bde19d86dd84b6272236cc001004e00941b0823d1132096429887848ceb0054463802882bb0f141e0815d08bd16261e887fc8a830f3c127895889131b2409e821b066a1b74223c45f11ad04f61b081d30d920d8c211810f027910ce3218647072623aa207c4230db10c9e19b833b043201bc103c3c512160f02100c0010792081c12d83c5078208044ac80e3059a0a4c22f420780020f2420784d70866009c223820700021bdc193890301c910ce00083c9081e135c244843310c606a420784d7000210cc1e4854107e216240ea85068b13093c11685b68a8300041e4833b00de00a4071833704320f12219c00107921bdc19389030866214a230c2cd05960f02223c3c3059e0f121cfc39f0d9208b4048440f80020f24207839f00020f243648091086708544ac440f80020f24206c857073f1bf421488b285570b343e0424b872e0faa103c22d049507fe0f080d9087a1db20b8c10f0aca0ffa09ac09107520aac00e410380360aac365409b8efa19d2048c3ad026a0ea200ac023004a277a006c1a71005000600081b1013622ec000809b002a024400689d103fd03a602488688123000404d80150146256c006802903e6276c26589b50f8a024421a81590b1223e41b882a9040208fc1dc85a30b4a16fc2e985e3040e19b2051c0250daa27cc44940918fb6199200ac4cd0f7e103c264874f127a1b841668200801b000404d830712b60fc400680a30122000404d830712b60fc400a40a3860e276c00a400d8002026c18383d70322212400680a302e2009c07481030906131416682cf040105c601481f3099613244858153122d028e01289f301450346318840d0c7102e600c80170865026e00081b1013600044ad83f102e202e4068801583aa03341d580150d95075615b843083630c643f3417182e2026c0d8417181361184000879912b5026e05c809b0002134c258880703d605c418c854082e3000404d84d3100e02e425881eb00921c2404d80b90962076c3ad81710cce19bc223866882e3026c05c84b103b60754201875d0eb61e1c3ea81710b120e7c2238658840f1a4432e81e98722244205cc0010136068c3f480b90fb2034400081a30fd2256c05c881110060f5c18e800d0fda07a410389388fdb00041f887df009214fc188833f00da08541b882b707511f7e012802300de09cc08982a914051f66000809b01721f640d8c0011286256c4d581b08fb3000404d80b912b611843ccc3710e8701b438840b98346134c0ea81cf0e86201c364885902ee02e2258c4d309621d0a2c0c22d10a5150602487ec8403272419f4191834e1d2a0a2c63d0322180204dc0010b02026c0a2831903ff270c31b41458b0200040a281ff0fb2150431c41ff8b02026c0a280d109ae1f7a0a2c09b09ae000424380150612177410c83f1067e01b400e82b70d9503463cc87c512de1f6c0ff87d5137d026e2c0800110ce1f1404d831d06321e1c3ea858901a226c43ec88eb040205144cd8612828b1964304861f109a088c0a288e6905310144cd877f0c2516263e289c681a3000418c831d12b60d041b0858903a608fc068478791d219ba2c4c7c50faa03f441489c50772)) (q (ReplayFast.packedGroup 6 0x2182183c4730ba2175c2d3871b086e1b0448a83930d21018e031869885af08a44ed820100960cbc15ec66d0cd2124c3338473080e10dc2e885d70e3616bc2e08797101a208c232846306ae0d6408f82bd09f908a6100830705ae04ec4ed83ed0c8a192432383e508e60e5c21b86ff0736175c2e085a704510fb60f984cf09910f963e284730bae169c31882450c6611cc2eb85a70b8210dc37f86c1005a0e4e23985d70b82166420280bf08ca03b408e853702dd0c1e31a830702aa10d416b82010c62276c31984730bae17042d3839b02760e5c3a38229848a00b61bf85130d66156c114802d1241035643f80d4860f276c100813b02aa10d431981258f8a11cc2eb85a70c6209141bf81f90d52008428f84730bae169c4dd87ef0c5e11cc2ed84f30bae17042cc812501910b5e100804b027619ac33383070c7a23640cf82d70cd10c9e1528976860f012c10086670cd6276c4d282870096276c334843708e61bfc2eb864f0b4e0eec3c682f387b21032143c66b03f20a1a089c3d102250b5e21b866508e610142cc85d10bae1cbc2e085a70ed6119436089b9023a03b42ac816e85ab19dc356829480c727b4031429585e61e5c33d428788e6175c2d385c10ba21cbc334863d0cce199420285990ed610dc36089b90efe11942dc855b02d61482103c6610c9e209c333404b850e081c025428793b6012a139c6a90c69090e0cc85fa847b1a7c411869881ff032c07f41ef87960242030c1a11041012e030804b047a08e4139834112ca0d7412181ef0d3a1a8c34b87970bd216944dd862107b20242121c06104720f2c14a423d80c2098402582ed065e07bc34e868f0726101411e86a304861a5c21b85e30b7a118c16a828706820cdc19d828100da1b8c2d8859b0f2a23ca143c49307261e5c3af85eb0b6605cc3714273867601b4479424380961a8c10087c3086a1154014806f06760cfc1a082810f2e16b4371423d80c20d7419d89c10c4506560ca85d083df07bc1a0835d08e6174438d89d90c6d07be19d806d00c2270447941ad87da0fba0b9c1fb0dce0a0a07dc87d088d038e127821a81af136c26340a3886e1b04232811d05ad018633a80608107133c41e406181ae012c030865b0d3a1a5c04186a309260b6c21b84070f9616f42d7882305020cdc1a089488107018406b804b06ba0cec14383370c920864139865b0d2e1a7421b82db072e19e412188270a6616a42d2856b0b7e099447288e7043a059c462837b10fa0dfc027842c80c3038c025806106ba0d6c4b2835f0682035c0f681cb0996028c21a80fb086a05cc1198899012200a41f18473019617442eb89e10e361704201808281f7197434f82db08e605f42eb85d90d2217042c888e508c60e3c0b18403015208cc07d820a81c701841ae80e301ae012c26d87c30146132449e86e1035a0b3418883170d75038e06b80e282e726d423985d10bae1c6c2e080838946124c2e940638d2a1ef43454061847a020c19b8217067607bc18182fd10fa018c03081730df90a1e26786de84e717741888317114905560f984ca8107012c04180f989b6113a041c337042e0cec06b88c50e92020c01a831701c711cc2eb85a71351035e33a80e301ae055422a845704b60c441198273050e00a4023829501f20f34183835d064d055602587c306ba0c1a071c04b060e0d741f289b506b60d043e1843508aa038c014874f03ea01bc23984db067e17442eb8a03050216bc2e0810902aa174c1f6c46b07d904d610b83a90b8a04d20aac40f08e6196c0aa86a2881f17442eb871b0b82103a2c1c3a50219103e25187770cb90f9622b8951098a07bc26d417d880a1d4a06bc67501ad053e0a7802881af035c025820102fa0f34183896506b60d743e18455064f012c11980290e9e07d403784db053a280c09683ae860f080411e417d81ae05f408682170b8e10aa0bec0d700960f94100804b029e09cc01482870e9e07d4037833b0c1a0d7426d81cd02ee05f20b9c1cb02e6082a0adc7750c4d035e06b8201042e056a16fc5e708e50a561d48091052a1bf206bc20101ae0d7411ec33b066e01bc29840d78096035c3e18455040208f4504833a847b07b402587c308aa08044b2835b039600a40378a03067e04a410c895902fb05f4195897482fb02d43d740e3936a196c34e86a30926055206bc04b0f86115410084db09d9033e071897a8097012c18f80d7079e0804067802508aa1d62067c22b05fa0d6c16f824f04e9012e02580d70113096c456404b8cea012c06b83c9060e08cc04883a910a6259449883030b8a00d2025c089042e012c06b80cf0402056e0ec8272819f120408688b70855022606b804b11760804044874905fa26d41a080cf034e160c07284810c6e1c4c20740cf92ea022606b804b090612143a7815a8097012c119804b01120bdc4e0408989161234266823c8097035c02583c909ce024419180f88097022419380d7117603e42c184cd0856005c067817d0402132c22a804b0051160e06b855184021cdc276c74f00510c9e06b88bb07a213b40ec835f064d13b60ad81f5009701bc025408981ae22ec19188dd0e920bf44da800f0682022403384cb086a18dc207c99d0b7a065638d89d88113022448640d7832a133431b80d7115a093406b86eb01461544456803b062a22ec42485dd0432) (ReplayFast.packedGroup 6 0x25d215ac2db068e252214cc1ed0961099e27785690f061bc41334295856a0bf2143c2230bfd0a0617e82ff056a116213ec4110ff109d624d84ea84db0f341e2425381b21db2122c04108de03c211bc30105661f1a116c3770ca508a612a827d110e0b240ae42258e3e11d20dbc16d05b60014058838f0b1a163c29485670b821e0c13483b711c906b612d8842834f0ddc33f419f8d4e0ddc3434195862a12340d1819389ae1c5a07ec0fd0322064a07ec19507ae0f6c1e8819301fa1f3448287c7006608bc00e40fd862a0c2426684d3062a08fc10c8215120a1d2425585c30f8a03f4349865f0d361a8416d8963077210142f940fd8f8a1f5407e819f034e125c24c8682834f13040f083770c81067e2fb85f90b4a17041dc86570d2a0b6c202846283270c540c94195862a16840c9c97502fb0854456411d88261ca2076c6ed08ca16e408e80ed115d05664058687068619b20aac107046d054e127822d04f1053e0d0800b127104ae15b836a824b02dc4094073805a01ca051c25305ba09e2013c027004605d408287330415026e04d867c80c7069c46e405d83c2246c412404b8cde2534349402d809602f40168634808b12243c4402d809600b4051804503da132c1668337067e01b41b882b31131011601680a307d21caa016c0a3005a00940a7895f005a028c022814f06120c4401d8063024a067c025812b00ba017c2fa828d0d6e0d043548785043a160c23b84350d4a173c29e85e50f4211bc35484770bae169c2e087910c8a195c473861c829f0b3c16587c10995049612e8984808b028c02280a3004a00b409286c50257012c1968848824b028c016812506362052092c79b024a012c0ac86690cce10dc0aa4125805a028c12e8311004a018c024825d0612009418d814e8147018c01489f30145042610e82f481f3011c46540a380c6279407c806313ca012c051872a81f3018c01684cb005201bc264833b09560cfc10b8225095e06ec09583af021208641888047050210d43cd85fd0ba216bc31989a10359010e220817c805b010c01680f908a21f0a07cc0f903ea018c01440f98a9a00b2022c451008a1312021c0430059011614883370d7a12ac4fe404380c6010c22889de8087018c36a84cb098a00a41488337067e12ac4e7402d8c6a010c02582d50096010c022832f057a00b42398353032900b634f802d0d31011602180450096018c0f687c308aa028e014806f06760fc43ef40458c6a012c02184730ba21c6c02282950ced0116025804308e6173c29e85d10e36028c26d832f057a03e4016864706f613240ed80448147010c26d873700c613b2021c79b0c6a054c092867703260dec025866908ee173c29e85d70b4e1a54323849f09760cbc08087ef0086037c0ee81848087173c2bf837f0bae17042e886950d66127427080a3069a0e6c02140a385c61f14275402d88e6175c2e08437072e169c12286c10dfe0dfc06f86b30a2200b420280a30b310496092862a82d705ac2058464824b054c35484770bae17042d38125073606dc11486450dfe10dc1cb86c1048a0a62114c1530d5211dc2eb85a7024a06dc2e8870d0b82018c13682bb04520a1c13a429981be00b213ac4770ba21c342ed84f30bae170415d88cf06fe09d420488fb0ecd0a1e1bf828706aa15b4318802f0dae1b02143c37f03ba1acc13a8409107d09d62328463053223ea114c1530201081e0368724836f012c33389bb040e0bcc30a412580961aa423b85d70b4e054c11481250c8a0f940db8642824b09d431786a908ee175c2e0840508ca059c0924275886e18c2136c45d0daa00a2114c2870c7906de21b817d81be248a0a9c79b02a5056631386b5044618ba0a9c06302a607d40da8531067d053e02585f5036e053a0a9c15902a60f2c1cf415382b2132c21a804b00c605f4037833f043208a40a9895884530f4c31a84730bae17044d0899c82fb115401441598996115421a84c900c60564014806f06760cfc1128217095612bc1d7812b03750566031804b005201bc19d83410af605540be86a902b20e344d088b082fb196c111868e82b311cc2ec859104da0e3a0aac66b0cd2167c0be866480c7012c05e80630c69054e10b82a5064e0ca413a413b8c4e1e94317406380c6012c4ed84730ba21c6c09d86af13b21a7a09dc04b0c5211cc2e8871b122a18da031c229027608041f681f300461aa423b85d70b82169c03184cb086a05640a982d702aa089400d81d108521dcc09c834101960f8c429821d0f420c1e237879085af07cc2658435004e276c10080230f8a0ee411f83110612257c024843307ba017402f87890bbe187c414860280c7018c3154229840218c2112c6c90df90556126895e8277012c31440638276012c19782290402018c34b89db0d461a74249866b060a175448a840706f60dfc2f585130b6615c4141882280870dec1cc84e1008615cc3c083b30059018e02582290402276c16b8063073604ec23985d10e1a1c6c07c82250d5e1a7c0aa846b0946129c20b8419119a0dfc1bd850a82ab11cc2eb85a70b820e6c09d824502aa10d43a2802c844b11cc2e8871b01f211cc2eb85a7072e091421b86ff08e6175c2e0802c81f31a6448a869480c70c1409d87c5136a11cc2e8870d0e36018c07c81f9060e27a4357869f0d1a08942548757119a)))) (q (q (q (ReplayFast.packedGroup 6 0x4c44aa84030c72013401b406b8d022224329404d826215944178315011e0e9417f403782b221b407b402380d6010420e81310842159420f81db028a0964026815106d207340118853042e085401b8081029a082c0498483114a0c34417408185c202040598a0302220fd41688028829b108420f81cd0422214c0bc829b029a0aaa0a8c04d03b601ac02081310842159420f83a5039a008c50080810166280c08883f70052086c12b882e804705e414d814d00461004024853f105d01360ed806b0842159420f80b7009a06940e6820b02a205e40a6847f037611644b6404d80d606942b280b704b2003c0a281db083a04c4210841f0e960da40e6804d04161fec0bc814d14050516247804102621074201819f12aa18e4116814506820d1c1be8671062a1c2a0a2c2db097e2522035c41d026201044aa8625031e094c3184041883a04c4201804103e201aa074c64105ca18f2035c63707aa189403585eb0b82189c16d87b90c1d01ae3fc862c808301ac20e8131008205642018853042a0874184883504be261c2bb85e909461254316406b883a04c4020815904b2098c18e81f10c6205140bf847f03e603a420e813102b2159420186d503ea01ac429843507ea087431b81bb037a12a42f485770b4a0c1c17741f388a6214c10b88e082ff07c4210817f1282039c27681f308a604440b04263826220e212fc68706e619ea0f8c4d1127e1314264845103e109661ea8580847b05b404540f186e618b2045c7dd0ee901963bb877f0c750106247856500820c54119808e80831594098806509a201041918033001e022c034848105fd022e2b2813100ca134402083230066022a020c62b0c4a010411e83730c321a040788604847b0dcc32940658aca096411e85ab098e11441f9825f10810136049804d00c905160a28666847b0c5438b83a5011d065606983c682e70a4c19e41318e86159208bc11703a21b1c4284117896e0d9c407410d8aa6143c08b4057800212341ef802d07da161c2c182fd0682015c35086a70d36197c20382db12c6252202bc001091a0f7c016848b09ae161c40180010b060bf4180808f0c661f54000896506820f7c1f68173021a04c42d38133025e17e41be84c103b6280401a80570dd618aa0b9c8450d3104c601687d50b0600041ef83ed021a169c2d285f90b7e0df426081db039600d41d781311402015c375893b0f961942086c7d500021de411f837d115a021a04dc429017a0f7c215819507b6043401683df136a0fb40b9823d013624141a084a30bd6170413186a10d3623d432f4263936a1f543bb8262832b0f7c214802d08aa068c05e819509ae1bd4223445587be02f4214802d032a123418f844682e70f7c4da81730d21111e01683df081b026c11ec9b506fa1034350417387be00b449d83df0d3200b435389bd0d3e0bb419783ed074e22b411f873d0b2e168c2d285af0b7e08f423182db02e510a621480bd062a10ce01689ae885b18940f0863888530f4424388dd03460f7c01684d6881f0cfc10b897480c70c8c03143df87be02f2206c65f126e1a6a1efc35d081a0c8c1ef835d138110361ae89c105f90fb61f6802d07dd0fc632384970c990fbe31984970c710d36415834d0d3d0fb6319849b0c590fa64b487cd085224021f2c6110e2a191a129c3b10c4a183c31c886d03c2094a143c2870c0d0f762fd86250336183a1aac77f111a27fa1a6c49b0d0d0ca6325860b0f5a197215ac4950569051631e86150c02193c0a281b6857b0c5415e402581fa0f5c0d88025083a272c1d48231042e0d32012c0fd0c5203f40128001073e0f5c0c880fd06aa00940008329020218b4313834305b602b4177858f043a1704402432981fa0094000862d06aa0f5c0c8870d0b160d0c05642b98aea1eb2081c817099a18e2012c2ad01fa0f5c018819104b60f042c4810300490ab6266855082070ca420e8231055a040c15c402588be00943d843c58446189a1d9c61905ca1852020c46f05d2194c30c860500821a021cfc62d05ca18a21cdc86f0c5d056e0b6815a850f0a1c300439989e21eb2095c4b7025612d21cac62b10720df4016863887271334431437f8966211c25a437b83b605ea1b8c31910b90d56269881082a3083c109815102f10d361ff853903a600c443b43298792272c20e81d3075212e410b803111010c9e11883a885ff08cc42940e187220e5407042cd87f60b341ff42f3889a207a16ec8f10a4e22f216bc0bd105d03b620a80ec857718b431b80ad05ca12542c6858b0aee1c6c177875108b5098e32e86550292195a018c0bd06d200c40afc4cd0c5a012e1bb8638806318a402580bd06820b5426284c9086a057c0fa8029057611542288839102e2304018870d0b1602b62fd86250f5a189a018c6310bf618b431286270c660b6c1bc89a30f5616342c785150b4a17043c780d5015a00c413182f485ab18e40f4c0bd034f0ddc316404b817a0da431481a3039e1ba42698403056e202439081ed05aa012c344843d105e1fa432987e503d2069a025c0bd06d218a426987210dd20adc0e7880903da068c16a8377105e1fa402587e5034d0b5634083770d350b3e33783770cc5069e0d3869285970c44185825506590b260e681eb0421012e1c8839b0d120d0c17282ed0cbe012c2ce847108061ba44aa42bd8466) (ReplayFast.packedGroup 6 0x225a072c44b040203943d441cb898a0296264845103ea02920d5c70f1319066e3188633020223f44f341798116011209fc5050b6a106a096c4050c8504a608787cc81ab02bc05580d482370c4c18441158956278c21140a7862e2602052c44f0051027e11c8852813b02ac47d4073846a224202fc3a705be017c03980990d66125c21e8823049602742f485a50e5a1dc40c08474813b1ffc251807f02360a5c27f4073892e10f440e405f872e125c21e805f0bf2237c0a0814703ba279a02fc43d0b82169c232813f0ee1016621e85d70b9e17042f8814108c90056037801506ba0cea00ac06f002a10cc0ea88ac802b005402c807300de017c19d81d5068200b44c88311008e18d42fe85d10e36024431b405f805a01cc02c81df04e62644037893b06760d042e4809080b301cc037802d03d6027c19d860d03aa0d041ae835b0396280c0948059016a0274207831100be083426a802d063e11fc04d80a480bf063402f81a3063e1214052c9590819017e4c8893b012217a4396847703bd01660f5806f06760d6c501860d025200b41ae833f042e072c05382c904160164052840e80b3017c02c8300814b120c26a409f83d601bc149833712ae25940878a028123173425140738466027c039806f0c1a02440bc80a4813f01bc306823300de027c04883d7014b0a741d781370259027e01687cf135d01ce037860d04660244039806f0c1a06ac119809102f20c040f5833b014a027c0cd81ef022a0bdc0f7832a835701bc0f5833b0c1a0be417d809100e60f2c0f98179001e06ac03341f380de0cec1af803483c707440f180cd02f20b1c256832703a5078e16384ad0b25077e33c898f06e600b434241dd93e216f20ecc8310c6901c6038830c839b0b941a187608393101c15a411387a2044c3fa81f503b200a20dbc405116106a611582fc833f05040b7403d807a06220cbc4730df611a20c5c3a9012210c202ac07700f60152011c3d50046141a02dc3d50c72062c0cb83ed05ae067c0bf876507aa016a0cfc1a90ec9065e4e5841d0a720ea410b83fe831702f42698371105d057611983a881d308544ba406b8c8a03a41f2405b84aa08a40ae805b00d5022e045886b005a20e20bdc4070fed05a6297864682b71c342bb858b0bd2128c194408b811610d4400810082a305a420c8774825710bc095408b811627dc435408b82a210d4045892b10d5022e08083c9136a0f440ad808b0d3e1a3432c861f0d06191c11e827c811704041e489b507a2056c307808b0c6e0d1c316408b8c4a05b431b862701161e5a0adc3cf02010546016886a829b0f241d44145892e10e448440f184aa03c2093c01b084e15f2078c3cb12b1035e18d86b88103183c0008635010218c406b842d032d035e30780010c6a020431885fb0c4a063c06b84350c6a1894307837b0995035e06c85fb0c4a11e42eb85cf0b4e14f43c483bf0fde05340c2803d03ba236a040c0810096189400086350102049c31b860f031e03c42fe83730c56175c2e081450076035a0a2c1450c66112c36a87b0828b080430781450daa00a412e8310828b10d40a240d786e618ac2eb85c102a2035c0c341518402112c3fa86d503b600a40c580d305e5035e31981db0c6e18940b680d7086a279a0a2c16d13cd049e0408837093e020419780010c6a17ec312818f0c1e05b40a280b102f620cc0ef81dd0bae17642ed85c109de1644279854b02a2049c0ad807b06921ed4314839f0ec1056e0e4882d05461ee2093c25511aa049c09180d30efe23b421a863310f2166431741518bf61894058815b015a0a8c1a48150828b012c04040f1800218d42a185db0bf9020600086350c1e1894316802d085a05ec2fd40018002031c3158081011318b404480bc810318940d480010c1e063c063862b009617ec31280810c4e0014016862d016205b407883150c520d0c056858d0b2a145429484f300a61e0c0c1889481e300b431684e7091618bc266863708220d1c1cc40c7935a00b40784081879e123418c8394800306a40a280010c5a031c04086270eca20da040c5fb0c4a183c31881450c520004040862c818f0514000862d0c52183c31885fb0c4a031c313808186860202063c631035217ec312818f0c1e067c3158319018d067e0a2800101e105163078631035217ec312818f033e06dc18f80c78c5e0364245816d13de18e401684cd0c5a18dc13e82dd082217ac2f780c70c2e05120dbc60f0c4a063c0d4819f0c6217ec31382450c560c541f0848c833f18c406c85fb0b0e189c00282450c561bac01d878311a614920cdc25b062104b609681ba82ff1894318860f031e07fa0a5c359044902861de814b077101c6050807082f30f3403940f381e6163a0a8c19b02da02c4279854b124a12840e440f3833600142778267109603ca0a6c3b50311050e16d877708d20b0c0a18508828b170427987b9053e1d8a07bc44503c61302076c31312a5004e00980ec81670e44454409388960fe2040c19b036d01ae128831b061d0136172834b043e1e82020c41d0c6d00de1ca841d0c6e008c1eb8191080610740988037008207c40d8862902b20aea020c15907ae06444aa84a30bd6170402081a30eca18e41bb806a808305644aa84a30bda164426b8817015900de01183d704c6064415e4023883a18dc020841d0046)) (q (ReplayFast.packedGroup 6 0x134c09540258032003400a803107be1b4c0e784d3096204ac3e78024806300d400688bb01a1009602480e90619006600c80fd0c6e003400a809b0c5a022c2e682ed006a1fe42f485eb0b3616942e085b30c6618bc31889450f96043200cc629000218dc0188585017a18b400682d50976133408188c103fd003602b8019001a015c05e862d004a000431b8299009500960068057017a18b401a801507da19a433386151376168c38d817b0c6e0a64038400d804a0034040402580ae006601280a4801b003400c80650c6e08c4022400d80ae0c74006805b0149006602b806300320294022c31d001a015c05e8035002a0fb4369808900b601ac01a8015011602f431683ed008a18c202dc39300b5011604782e50089023e04788e70e2a1962047c5bf0b4a26ec3194089802a022c00680bd0c5a00d41f686110c3e18741d9839709ea16ec1bb8639099a0e4c1bf840306a9018e0318088808b199c4d286150c7a0114327408980ae0292032c31d001a000402b86150c9e0194453807080cb00d40008667002a26940bc863c80c70c7400680570e4a02f4365812703a20dac25c4057862a08cc385808f057a24c4032805707d21c9437484cd00c618e2032c01b02261b2a02bc931006a00541b7802d0c72015c0d28063806a00541f6817e806b01942018063006a08cc0a6406380c6019420180150b9a18dc1ef815f0969018e00a806500c6173431b8403006a074c1b284b3099a18e41ef81a680c70194201806307920eac09980cc80cb0e5404480150116018c02582ad012218dc3fc85eb0b8222140324063806a018c1e881a30e320e52031c0f3072a018c01a83d10325018e01a839501e618dc0318015005a18b40fd80930b9a1fe42f68591068e02b2049c0f307a200d40318015046605340c582b7012503ce01a80fd01e613344d740f387be00d407e8114806b00d40008637055a0b5201ac0bd059e00d41568636806b005433480bd0c5a022c20382b50c9e22141ca4015802a00d4052c637000218a2038c0bd059d00d603880350c7101c600a81e8806b1efc26680a4802b0e5400a8315025100560798015003a03d41178289024a27740fa8034802b03cc18a8015140e0bf200ac015062a03cc03881d1021e006c35f836e80e3043c0dd85c30d7e086403840f3862a03cc00a83f507e622d40dd80fb084615940be821b0602096c43e81dd01a103ee00b88f9050103ce079810f072a0c5407d8113003a04a60be808e82270adc14a40fb87f21aac144808f003903ce4eb811301e60054200821705fa0c8c07d4113802a23e409483fb08460dba079c11301e604a615b82a907f903ce00a811311f203ca089c2ab060503ce4b085cb06de0c0a00ac1b5002a06cc1ca87cf01e6100410c88ac802b07b431c8015034d03d618a823681e71b0c0fb4015802a1c9c2f04015802a00b40fb81730db62592077c62d07be078c25c8207067503963e681a881c710ec4fc40c5897204a41fd40bb848e0efa05cc12102dd027e16c888e8127006411d891c80ab11dc2ec851700aa052a033c3d912a500de1e58239006e0eb4127806701ea09b2033c23907961d040a980e3058a0ac201bc3cb013d00ae21d86b280470d1c38e400f8056061a000c00f0c62019c1ca820b005a18b4172835305da000418e88a7001a1894307818f004603640b68627138600dc04983af018a14e407783fb0a5210d42df88e48127087410b82ef07f215e421a85c111c900061ca81b100ce003c105802d0c5a0b941a982ed138600dc0f880ad000216341eb85770429019e007820b005a18b4451862f092a0b941a981ee8047183c011816d0335003e1ca800f041600b4316849505ca019c08980930b9a22143918353093e056c17783c50c5d024e033820b02260f44016862d05ca0d4c24f813504b6086c10e82ef0aee17a448a863280cf082c033809189a21542033c20b110a00b43168067011602441e4809280cf082c0078885076200b431684bb00ce0f241f383dd05da12541728353042204f42f485eb0bde15dc2e084f305de08ac1ba8379089215bc058828680cf082c22580670fe9024e10580e50416003c442808b005a18b4049862706a607240b4860901e6187a049c63b0392191a048c49506a6173404885eb0b820192007c00f064a1504007c20b001e1fd4045820b005a18b405c8395035a024a05cc20b08ae0e5418e8980801f082c11484c3001e0f3c1928066801f003c05c8191072902e6007820b0452130c03340938b9a0ad4313406792f20f0a007c20b04521344016862d092a0d4c24f83c907a2120423f800f00ce087c1008029012602e405d89811219024e147809284570194208865511ce186a10fc3d10792022c04887dd043d08a62a8820a843f0f242e68064842b243c177413d827a1fe2108c3530c861cfc31d41ff83fe1892105c2ed05a907fe2fd86270c5218bc1a182b90d9d04363f7810c83f7095445641dd82fa00b40ee890500360aa44ca83f913ba11440fac029008e1baa0f9c5190d650686016862c822b1544417406580ca1ddc3094083907a0c5c08a80830f9a170c10c8308810720f408a808312d6262a092c2570fc100ce01981a1024907be20888b8821b126c21b88230496119408681fa825704ac25a41eb88861aca0eec315120a023c1b741d583ca) (ReplayFast.packedGroup 6 0xe6c24d81110ba213ac17287b50c51008e001800f0c4e068439a8836802b003c31380030796012401a800108ee173c29e87f30729003e02480350c4a068400a8403000211dc2ec85910bae15a42e0800f0c66000c1d8837906ea0dcc16d8022805715840154015801e18cc01a80010c4a000c1d881a1009211f42ec85910bae15a42e082db06f20dd41b98015004722ac0ce814301c613dc286856100461eb4015c00710f5008e1a28076802b0dd41bc804908fa176c27985d90b22175c2e080230c6e0b6c00a838f01f21dec10240158816102405780d509fe00aa007c04904c200d4000862500060ec40d084bb07ce0b6c23e85d10bb2176c386859109e6072c02d849f06f20dd41ca87f503b6003c2018919002a18a41a18091009a0e3c057813e802b000c0ab844b006a06bc1a080a70159003e23e85d70b8222ac3bb81670891000e02480350c4a00b423a85d90b22175c2b485c10c6206840078015086a000c01d80a08007000c3178049006a00b423a81a1001e0dcc31585d10e1a024431485d90b220984018833306160c5c056400f816200bc21a800e805f0684001862f009200b423a85d70b4e18c439d8373005d003e31381a10082000c3178049005a11d42e7853d0bae169c0288631087e11041bc839506e61434039802f0c521ce40c180dd039a003c27240b18342000c3178049005a11d42eb85a70c620dcc017873b086a0286024802d08ea173c29e84cb03b6061a017c1a10c4e028411f802d000618bc31880490c5600bc08d8628805f11d42eb85a7039a0de412380ab0ac615740178513023a185a050c375034100c60018049006a189401684750bb216442e7853d0bae15a42e085d10c62228c0d084eb05ca0ba4314862b0062028411f80b10236189a055c0ab048d02c600a83b7031102ae2af856309c2036c28940a183420ba4315805105ca18a402080030c5e012401a8625005a11d42ec85910bae169c2b485c10c62228c39d80a1086a10fc055862700e701cc18981d301ca109406240ab8162088405580af11f6142408e87748063068400188a3009218bc01a8625005a11d42e884eb05d218ac31885d70b4e00ec188823f00621ce2058c2db06620e3a018c18308ea174427582eb05ca176c27985d90b22173c29e872f030a037426e855300621bb41d08413023a089c0578349119100c60c280dd11c600c2028c0350002000c024862f0c6e06841a380a48083068401a8625000600b4319849b009218c431788a30202268423a847b0a9e17442eb80bf0e5e16bc2e0861700261b943bf80c9129e146a016c0350001000e02480350c4a18c40d080010006189c23e85d10bae176438d85c10ad2164400a8435020201041fd802d07f1005616d87b708c6119c0b3805104820de428684f901f2005405882a10e0503e61c782a300ef0d2447d405185b6119c0b381210f6e09a413282a112fe0e3c1bc83750692142a001c051009200d4312807701f2183c00180010c62036437c878281f3000c01a80490002189400585fb016211f42ec851700a600ec185839480ef014400181a1009200d4312800104e203e423e800b0bb217ec28b80b100a600ec188883680a3068402480350c4a01dc000805108fa17642c880f907b20e5418d83130bf618a40588343071e0b4c126827881f30e5401a831b010101460d08049006a01dc0008051072a11d42eb85c101f20b4c12682768083100c3fc804081f3183c01a86250f721edc201843502020fec262853910ea016a028c0350092000431281a107b2220c13f82d3055e21c4314847506860dcc2ec862b0b220e3c028886480ef012410e82390c520b941a187a080a3093444f4035809211cc09280510bf61e6c31b80190ba21c6c0d08035094e27641ca85d90b2201dc1c781ed05b6132c31380f90d8501463cd86370032174438d8049034200d425387f90806045431783950bb2164428b870d0332049403d807705e20e3c028862905b600ec313826f0e8104960d0879b006a18dc2e8871b0ff2105c00c84a703f2259a08ac1a10ba21e6c38d827d0c6d044e06983ba822311dc02440138022004a02fc40700bd04360678982802f005c0b8410b866e18b2083c33b0c59040e146862c81fb0d8c31640fb866a18b2036c06d0c5901be037862c81eb0d7431640f386c218b2074c2910c590336149862c817b0a2c31640b3893e006425340a5893e00643c9401b803606aa04ec3d902a900ce190803281370f6408340938796054a048c3430d9d01ce1b28072811f0ce4316408b867e18b2000c00104e5022600081d880e30004165406b8002262a032c00109b1018e00084d480b7000426d405780020cb2024c0010c69011600083e2806b0d1c31b403189d61b3417584dd118500b636a8111051e00a2012c00103bd006600c834d005a264200cc0190c5a125431b4019805a18e424887eb003200b449d40198e2201b400c806f00da0a4c098817113ba007414280288033000401682930d4e11ac351869108e617442eb872f0b4e00642db821d05660e7400e84030b85006611f825b0e7a1a6200ac0af013900360f9810a80030e540008625004a003400a808b003200d4318860f134202ca012c00d0c5d000600a808b001a0fb40128315063202f40188637136a0564000859f129100c605e8015039e))) (q (q (ReplayFast.packedGroup 6 0x2e22281ea800f007c000800b0bc20044313800f0c72001c31b8013004e0634045837711de1134048401f8002002c2f080130022189c044800f0c72001c07581f9015211cc16d80470c5e0f3423080208017003c003800b037a00040c6801f00c60832010c5d906ee16441c783410215007e0088627001e001c31b800b037a00040c6816300c611cc16d820f0bb2065c054859109420e3a008c07300ee004a003c073002601dc3138089001e18e400081f901d601cc027800b00260ec424f84730bae17042b482db06fa001c2218445003e140c2a381c50022071a00fc00f070618e2003c12108ce07142a285490a8e157427d852d000e05bc134801f0491004e005800f0c720004318886d004218bc239814903f217442eb872f0b82169c3e8873d0086004c0e2854505820e0c28440218062000403980330042007405b800f0c7221b400581bd031a006431c806308e602f41074031806218cc0198021003a003c31c800b037a21dc020c37701f90086007863910da18c402080210c6501060078639001606f4020887706ee03ca020c00f0c7221b4318801908e6175c2e785a70be213040c083bf047e08c4144821a8067022400581bd004e00040bb80cb027200c408786328063003c31c886d0c62008623985d70b9e169c2f889a703021eca005c061008218bc01880210112003c31c802700e603ac000800b0c4e017c435400b801e002c0198321086a21ac1fd83f9021e0a9400e82a704fd0186020862f00620084044800f0c7201cc075800110d621b41e9862700bf07e402380830729011e00c8637082200e2020c0310112003c31c8041079a21b2020c021004e0572018c021001e18e401380010062010431b403188e6173c2f88089001e18e42eb85c10ba21c6c075800103f21244253878b071602b2010c4730c52003c31c802700e6175c2b48021006210d4435886d07f20e5406b83c1042e08fc1d4813a8063017c02386370b9e17c400786390c5200842eb85a70ba21c34013839506ee0184018804b80da03f40834031800202240e78027031a00c4025801c80c3003c030404b8c5e0004044800f0c72073c0138073031a05dc42d804b03b6189c26084b906821b42018c4b901e600740bb885b0062265c07f405f801e18e41bb800100e6009c0238637001e02dc01085d90b22175c2d3839500be0074030c0f300d5017e0138089109e00040c6808900e6009c0e784b5041202a4007804b0c4e0b6c058838e8097002c06b81050c62228c08940218c520e54182804b0112003c31c85cf0be207542eb85a70ad21704039804f01d600040fc83810706143401084f90ac214ec00380610c6221b4260805f030202ea030c089079a0f4c31787310c4d012e007863908d611b4025886d009618c42eb85a70b820224007863901d600040fc838107060eec1dc80df0a1a00842b0853b048e017e16d80b911c9012e2eb85690ba21c34397808900e6013c07583cd07a618bc31382231076137c16d826b00fa10542804047801e18e4248862906a61ab4253402780e60124013800f008e012c03b80d08097011c013800f009618cc1f7839b04c2003c31c80270c5e1d5446f8181072a0ddc06b831b0c621f4405385a30c521cbc07a889d0ed5012e211804b01fa016a025c00f0095016e03680cd011d011e000808901d6009c027800f0c7218bc313804708061e8c43584730bae15a42e082db06fa0e0c3158143010613dc3148007044609aa023c6270112003c31c80270c5e100c075800103f2006431b803985b61e8c2398197088a1bbc2e8835906ae1c6c271811f0949009e0448049001e18e4013803910da107400082430aca02dc02f8403031a011c00582b10125011e04586268073009c007886a804f022401386290072016c3134027811200e431383d9004d00e602484030f45009e024808905da090c02f8001031a031c315802701ae02d405b80a10c61009e18d800b008e01a40148039011a009a023c04706360182040c00b07b224d202fc00f0092100c000818d0486017c05b80810c4e022c20e886b0f45022e16d80190c6e018c23981970ba2058c38d87e30425020602f82430c72100c0008089006618a4040841d0c6e1ab449340818486000402f80b70c72100c2e281d70102058c04580770c61017e12186390806022400087250aca18dc319886b00be18c41e687a30c4e002c04d809d0146007205fc0e9021502f60ed870481630d0403540af80da041a056c383070212f425f8467024205043e9819e815702f408540a7887a11cc38088d10bae0b8c17382c10706169c05540a184860c6c044800b000206341ec809d113e09ec11f802902ea04144398472812303a41fc408b887a241c2394081831a0224000824300160f64013814f00ef035c1ca405b80b60e52039c2430091016e1ec80ec80a30ebc10d810301f6178414e401b80360ebc0dc8217011501364b484b501e6074a006c147001901060e784b906ee03d2018c3cd109d00b607e802c805f102c20486b0805b03cc00e4023825a191a00ac677080a19ca007c003001e189c00a80350092000423a85cf0a7a0f4c1ca825501020c6c187803b008e06244b88194802b005401a804900020684016862b05d211dc2e880230c660e6c13a402d802a000c0078627006a00040d087350c66) (ReplayFast.packedGroup 5 0x3431b80a50c1e11d42e8871b0822129403f86390b9e17c448f85d70b821cbc1ab8381070614340e18557024605441d1401b80360122005c6b300160afc44d401b8c5218bc00680130c6e0d4c3774019819a042a009c019001b0124009879b0019005e21a825b0219004e31c80130036005c00f800708ee175c2d386330c1e0e544dd80d70c61004e00384770b9e17c42eb85a70036005c1bb8013009a008c01680f309560b841be86330872237c0ed8027010e0db402283ab01ce14e4097829d02c201bc07d802904ae0b42013c00d0036001c01384770bae17042e785f1002e17642c88023068217441c183810c66125c1bb8013009a12ac3868629072a189c0ea82db10aa14241c7802f04b601d4084805080470ddc009805b00d5007e1ca801b002e007c3188633072e007200fc0270036004c12d80f100ae0c2200bc013001a10741bb8023005a03cc00f80e9002d009e009837701ea03ba00dc01306ee03bc00d80cb0059006e006804d01de12ac00d802c804b0b6c056401d8c1e21b42958630802700741f7800708ee00742e885cf0be20e041bb886b0c5e18cc0db80270a3a004a010c0bf00bd00761bb8023001a03f40798423003a043c0104023801a073c019400d801e003200ac03b00e10036006863906ee005402581d3001a0194407401581e602aa006c049001a18e4032837700990036239800d0f8a18e43ea85d10bae1cbc2d785a7002a0fc432386430046191402186e51212011c02c83bb0186046427440158c7200343ea8015060a00941bb86330b9e17c42eb85a70b82174424b87b302d60e0c07b83810d66144c28e83510ac607f416d80270d16091c3c740278b5e1cbc013876a804b009431440158c72003442f87d50b9e17c42eb85a70b8217442d7872f0f8a125c0b5837d1332264c00a83bb0b7200c2013c28302890036032800d12d2009c25a81d305660182013c065001a25a431c80410e4900364d0800108ee173c2f880270b9e17c42eb85c10ba216bc31c83ef073618cc312886b0eae0fac1c088df070605ac060800c809b25a402680fd0e4901863cf812680bf00a4037810680b702bc392403191be10e4161809900c1009e321868d00b61a4a012c00f0c720ddc01880650c72045c0128001004e017c07a402780ca045c31c800100be009a02ec63310d60174312405f80be0e1431f4061801a1b9202fc47d0b9e17c41c2867700b7078446f40478b32190a021c64300460e72019c05b0f4d00c607a81070216085c3a6402780ca12cc25b8137021602140834021859a007e08785c30bc203ec501401383aa22842604007800e0122008c0cd07f1)) (q (ReplayFast.packedGroup 4 0x540c4401b824200b42334009801200bc121800f0c6217ec31c860f12fa007406c85cf07060e04237853d007a006a004c03501d600bc12181f90c7221b431885fb06fa11d401481e703ca0e042eb85cf0bb2142428685c10b4e17c428b84f70ac20094056800901760e340c18052805f003401780350c72022443686310c1e0df44be802901b20e0c1c085d10bae17640f2850d0d661c6c2e085a70b221584445809f017613fc16d8359038202ca017c035001a07e431c8007003203ac436863106fa11d4014862b0ba2175c2e7870d0e3617042f8809f015a0094169838b0c4e02043dd80230636019c10e896700f60bd431440218f761fe41a080208027004c02a402d8026067a014c0130e0d009e00980f68047004c112401f802601e200dc013007d003600686368033003c005c00d00360bb431b862f0c72007c07580a50682008c00581f900320172005c013014a104423a85d10e36129403f85cf0be2247c2eb85c10e5e00e41ab83830386002c09185550745008e00980a5082211d42e8871b094a01fc2e785f1123e175c2e08387069e008c27f83890015008e23a85cf0be2247c29e85d70b821044091811f0a9e119404b850d0a46038425f8184803f0034317863700360bb430784750bae170420880a5003e0e2c3dc401f8026) (q (ReplayFast.packedGroup 3 0x11d42e785f1001a10b400b878a8003000c0248639000a00040028631085a00a2002c049001a00d41ca8007002218e4004860f08ea17442eb871b0b8200542fd80190c4e0b6c002815102ca004c1c1801c803303c400c401588ea17642c885cf0be2175c2e085d10e36002406b8627123e0e0c16d8151003a0d640e080228023001c07580090c7207e400c802508ee17442eb85cf0e3617042f8853d07060e0448f85090a6a005431382db06ee006c21a886b019e00442018020804b03ac18283b1009e035c313847305b6175c2e785690be20e0c1c0891f0a12143427b802a803b0e04359879d09fd005601b86f301a6) (ReplayFast.packedGroup 1 0x248007000a1894000860f02da003c31c84750b9e17c401385db09e6174438d800d085a007c0df8203012a0072000c39500020014007800b0c72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h44 h47 h48 h52 h56 h58 h59 h64 h89 h93
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u27 := (R (R (R Z4048 u26 26) u90 90) u91 91)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1610 u64 64),(R (R Z2752 u113 113) u125 125),Z4021⟩,⟨(R u70 Z661 70),Z1852,Z3096,Z4134⟩,⟨Z1000,(R (R Z2167 u105 105) u122 122),Z3375,Z1000⟩,⟨(R u27 Z1327 27),(R u48 (R u47 Z2390 47) 48),Z3719,(R u27 Z1327 27)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1705,Z2786,Z4045⟩,⟨(R u71 Z723 71),(R u6 Z1924 6),Z3178,Z4161⟩,⟨(R u6 Z1073 6),Z2264,Z3496,(R u6 Z1073 6)⟩,⟨Z1418,(R (R Z2565 u52 52) u58 58),Z3784,Z1418⟩⟩,⟨⟨(R u27 Z484 27),Z1752,(R u56 Z2813 56),Z4093⟩,⟨(R u1 Z798 1),(R u47 (R u7 Z1976 7) 47),(R (R Z3233 u59 59) u64 64),(R u1 Z798 1)⟩,⟨(R u7 Z1118 7),Z2329,Z3577,(R u7 Z1118 7)⟩,⟨Z1497,(R (R Z2641 u113 113) u123 123),Z3829,Z1497⟩⟩,⟨⟨Z566,Z1799,(R Z2857 u120 120),Z4113⟩,⟨(R Z921 u3 3),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3319,(R Z921 u3 3)⟩,⟨Z1158,Z2363,Z3645,Z1158⟩,⟨(R u27 Z1541 27),(R Z2696 u120 120),Z3868,(R u27 Z1541 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1633,(R u56 Z2756 56),Z4027⟩,⟨(R u70 Z670 70),(R u97 Z1884 97),(R (R Z3100 u122 122) u123 123),Z4139⟩,⟨Z1004,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3382,Z1004⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u47 Z2398 47),Z3758,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1716 u2 2) u33 33),Z2797,(R (R Z4052 u26 26) u90 90)⟩,⟨Z739,(R u70 Z1940 70),(R (R Z3184 u58 58) u64 64),Z739⟩,⟨(R u70 Z1086 70),(R Z2272 u112 112),Z3510,(R u70 Z1086 70)⟩,⟨(R (R Z1422 u90 90) u91 91),(R (R Z2588 u113 113) u122 122),Z3791,(R (R Z1422 u90 90) u91 91)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R (R Z1772 u3 3) u33 33),Z2832,Z4099⟩,⟨(R (R Z866 u2 2) u26 26),(R u71 Z1994 71),(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R Z866 u2 2) u26 26)⟩,⟨(R u7 Z1127 7),(R u48 Z2333 48),Z3603,(R u7 Z1127 7)⟩,⟨(R (R Z1506 u26 26) u29 29),Z2675,Z3835,(R (R Z1506 u26 26) u29 29)⟩⟩,⟨⟨Z579,(R (R Z1824 u44 44) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4118⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u57 Z2076 57),Z3328,(R (R (R Z950 u67 67) u81 81) u91 91)⟩,⟨(R u56 Z1176 56),(R Z2376 u112 112),Z3656,(R u56 Z1176 56)⟩,⟨(R u93 Z1562 93),Z2721,Z3876,(R u93 Z1562 93)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1637,(R u56 Z2764 56),Z4035⟩,⟨(R u70 Z679 70),Z1892,(R u57 Z3106 57),Z4151⟩,⟨(R u93 Z1045 93),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3388,(R u93 Z1045 93)⟩,⟨(R u27 Z1381 27),(R u57 Z2490 57),Z3762,(R u27 Z1381 27)⟩⟩,⟨⟨Z434,(R u97 Z1725 97),(R Z2803 u120 120),(R (R Z4057 u26 26) u90 90)⟩,⟨(R u48 Z758 48),(R u70 Z1947 70),Z3204,(R u48 Z758 48)⟩,⟨(R u70 Z1099 70),(R u47 Z2277 47),Z3524,(R u70 Z1099 70)⟩,⟨(R u93 (R u89 Z1460 89) 93),Z2594,Z3805,(R u93 (R u89 Z1460 89) 93)⟩⟩,⟨⟨(R Z550 u44 44),Z1777,Z2846,Z4103⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),(R Z2005 u111 111),Z3297,(R (R (R Z896 u66 66) u81 81) u90 90)⟩,⟨(R u71 Z1144 71),(R u48 Z2340 48),Z3620,(R u71 Z1144 71)⟩,⟨(R u93 Z1516 93),Z2682,Z3859,(R u93 Z1516 93)⟩⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z1834,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z4123⟩,⟨(R Z976 u52 52),(R (R Z2140 u44 44) u58 58),Z3337,(R Z976 u52 52)⟩,⟨Z1190,(R Z2381 u112 112),Z3670,Z1190⟩,⟨Z1570,Z2726,Z3880,Z1570⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u97 (R u65 Z1679 65) 97),(R u56 Z2768 56),Z4039⟩,⟨(R u47 (R u7 Z706 7) 47),(R u6 Z1918 6),(R u57 Z3117 57),Z4156⟩,⟨(R u6 Z1063 6),Z2257,Z3439,(R u6 Z1063 6)⟩,⟨(R u27 Z1385 27),(R u57 Z2503 57),Z3776,(R u27 Z1385 27)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1733,(R u56 Z2808 56),(R (R Z4062 u26 26) u90 90)⟩,⟨(R (R Z787 u72 72) u112 112),Z1952,(R (R Z3209 u122 122) u125 125),(R (R Z787 u72 72) u112 112)⟩,⟨Z1105,(R (R Z2324 u105 105) u111 111),Z3548,Z1105⟩,⟨(R u93 (R u89 Z1471 89) 93),(R (R Z2615 u52 52) u59 59),Z3825,(R u93 (R u89 Z1471 89) 93)⟩⟩,⟨⟨Z556,(R u97 Z1784 97),(R Z2853 u120 120),Z4108⟩,⟨(R u27 Z907 27),(R u56 (R u48 Z2025 48) 56),(R (R Z3315 u112 112) u120 120),(R u27 Z907 27)⟩,⟨(R u71 Z1152 71),(R u48 Z2345 48),Z3639,(R u71 Z1152 71)⟩,⟨(R Z1533 u90 90),Z2689,Z3863,(R Z1533 u90 90)⟩⟩,⟨⟨(R u6 Z648 6),Z1848,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4129⟩,⟨Z990,Z2156,Z3353,Z990⟩,⟨(R (R Z1212 u72 72) u120 120),(R u48 (R u47 Z2386 47) 48),Z3712,(R (R Z1212 u72 72) u120 120)⟩,⟨Z1587,(R (R Z2747 u113 113) u125 125),Z3884,Z1587⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z1612 u64 64),Z2753,Z4022⟩,⟨(R u70 Z664 70),(R (R Z1874 u5 5) u33 33),Z3097,Z4135⟩,⟨Z1001,(R (R Z2168 u105 105) u122 122),Z3376,Z1001⟩,⟨(R u27 Z1339 27),(R u48 (R u47 Z2392 47) 48),Z3721,(R u27 Z1339 27)⟩⟩,⟨⟨(R u71 Z311 71),Z1707,Z2787,Z4047⟩,⟨(R u71 Z726 71),(R u6 Z1925 6),(R (R Z3179 u58 58) u64 64),Z4165⟩,⟨(R u6 Z1074 6),Z2265,Z3501,(R u6 Z1074 6)⟩,⟨Z1419,(R (R Z2567 u52 52) u58 58),Z3786,Z1419⟩⟩,⟨⟨(R u27 Z490 27),Z1754,(R u56 Z2814 56),Z4095⟩,⟨(R u1 Z804 1),(R u47 (R u7 Z1978 7) 47),Z3246,(R u1 Z804 1)⟩,⟨(R u7 Z1120 7),(R u48 Z2330 48),Z3579,(R u7 Z1120 7)⟩,⟨(R (R Z1502 u26 26) u29 29),(R (R Z2642 u113 113) u123 123),Z3830,(R (R Z1502 u26 26) u29 29)⟩⟩,⟨⟨Z569,Z1803,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4114⟩,⟨Z931,(R u57 Z2067 57),Z3320,Z931⟩,⟨Z1163,Z2365,Z3651,Z1163⟩,⟨Z1543,(R Z2698 u120 120),Z3873,Z1543⟩⟩⟩,⟨⟨⟨Z187,Z1634,(R u56 Z2757 56),Z4030⟩,⟨(R u70 Z674 70),Z1886,(R (R Z3101 u122 122) u123 123),Z4147⟩,⟨(R (R Z1025 u5 5) u29 29),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3384,(R (R Z1025 u5 5) u29 29)⟩,⟨(R (R u27 Z1347 27) u59 59),(R u48 (R u47 Z2437 47) 48),Z3759,(R (R u27 Z1347 27) u59 59)⟩⟩,⟨⟨(R u1 Z370 1),(R u97 Z1721 97),(R Z2800 u120 120),(R (R Z4053 u26 26) u90 90)⟩,⟨(R u48 Z749 48),(R u70 Z1941 70),Z3198,(R u48 Z749 48)⟩,⟨(R u70 Z1089 70),(R Z2274 u112 112),Z3512,(R u70 Z1089 70)⟩,⟨(R (R Z1423 u90 90) u91 91),(R (R Z2589 u113 113) u122 122),Z3792,(R (R Z1423 u90 90) u91 91)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),(R u97 Z1773 97),Z2843,Z4100⟩,⟨Z884,(R u71 Z1997 71),(R (R (R Z3263 u111 111) u123 123) u125 125),Z884⟩,⟨(R u7 Z1129 7),Z2334,Z3613,(R u7 Z1129 7)⟩,⟨(R u93 Z1509 93),Z2676,Z3840,(R u93 Z1509 93)⟩⟩,⟨⟨(R u93 Z609 93),(R (R Z1825 u44 44) u52 52),(R u57 Z2923 57),Z4120⟩,⟨Z951,(R u57 Z2083 57),Z3331,Z951⟩,⟨(R u56 Z1178 56),(R Z2377 u112 112),Z3658,(R u56 Z1178 56)⟩,⟨(R u93 Z1563 93),Z2722,Z3877,(R u93 Z1563 93)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1639,(R u56 Z2765 56),Z4036⟩,⟨Z682,(R u97 Z1895 97),(R u57 Z3110 57),Z4152⟩,⟨(R (R Z1053 u69 69) u81 81),Z2251,Z3390,(R (R Z1053 u69 69) u81 81)⟩,⟨(R u27 Z1382 27),(R u57 Z2493 57),Z3763,(R u27 Z1382 27)⟩⟩,⟨⟨Z460,(R u97 Z1727 97),(R Z2805 u120 120),(R (R Z4058 u26 26) u90 90)⟩,⟨Z768,(R u70 Z1949 70),(R (R Z3205 u122 122) u125 125),Z768⟩,⟨(R u70 Z1100 70),(R u47 Z2279 47),Z3525,(R u70 Z1100 70)⟩,⟨(R u93 (R u89 Z1465 89) 93),Z2606,Z3806,(R u93 (R u89 Z1465 89) 93)⟩⟩,⟨⟨(R Z552 u44 44),Z1778,Z2847,Z4104⟩,⟨Z898,Z2011,Z3303,Z898⟩,⟨(R u71 Z1146 71),(R u48 Z2341 48),Z3632,(R u71 Z1146 71)⟩,⟨(R u93 Z1517 93),Z2683,Z3860,(R u93 Z1517 93)⟩⟩,⟨⟨Z633,Z1839,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4125⟩,⟨(R Z977 u52 52),(R (R Z2141 u44 44) u58 58),Z3339,(R Z977 u52 52)⟩,⟨Z1191,(R u48 (R u47 Z2383 47) 48),Z3707,Z1191⟩,⟨(R u93 Z1575 93),Z2729,Z3881,(R u93 Z1575 93)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R u97 Z1687 97) u105 105) u113 113),Z2778,Z4041⟩,⟨(R u71 Z714 71),(R u6 Z1920 6),(R u57 Z3122 57),Z4157⟩,⟨(R u6 Z1065 6),Z2258,Z3488,(R u6 Z1065 6)⟩,⟨Z1392,Z2541,Z3778,Z1392⟩⟩,⟨⟨Z474,Z1736,(R u56 Z2810 56),Z4090⟩,⟨(R (R Z789 u72 72) u112 112),Z1958,Z3211,(R (R Z789 u72 72) u112 112)⟩,⟨Z1110,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3550,Z1110⟩,⟨(R (R u93 Z1478 93) u125 125),(R (R Z2616 u52 52) u59 59),Z3826,(R (R u93 Z1478 93) u125 125)⟩⟩,⟨⟨Z561,(R u97 Z1786 97),(R Z2854 u120 120),Z4110⟩,⟨Z911,(R u56 (R u48 Z2028 48) 56),(R (R Z3316 u112 112) u120 120),Z911⟩,⟨(R u71 Z1153 71),Z2360,Z3641,(R u71 Z1153 71)⟩,⟨Z1534,Z2693,Z3864,Z1534⟩⟩,⟨⟨(R u6 Z650 6),Z1849,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4130⟩,⟨Z992,Z2161,Z3357,Z992⟩,⟨(R (R Z1213 u72 72) u120 120),(R u48 (R u47 Z2387 47) 48),Z3713,(R (R Z1213 u72 72) u120 120)⟩,⟨Z1589,(R (R Z2748 u113 113) u125 125),(R (R Z4016 u26 26) u90 90),Z1589⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z1613 u64 64),(R u56 Z2754 56),Z4023⟩,⟨(R u70 Z667 70),(R u97 Z1879 97),Z3098,Z4137⟩,⟨Z1002,Z2170,Z3378,Z1002⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u47 Z2394 47),Z3724,(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u71 Z312 71),Z1710,Z2788,(R (R Z4050 u26 26) u90 90)⟩,⟨(R u71 Z729 71),(R u70 Z1935 70),(R (R Z3180 u58 58) u64 64),Z4166⟩,⟨(R u6 Z1076 6),Z2269,Z3508,(R u6 Z1076 6)⟩,⟨Z1420,Z2579,Z3787,Z1420⟩⟩,⟨⟨(R u27 Z493 27),Z1763,(R u56 Z2815 56),Z4096⟩,⟨Z845,(R u71 Z1988 71),(R (R (R Z3258 u111 111) u123 123) u125 125),Z845⟩,⟨(R u7 Z1122 7),(R u48 Z2331 48),Z3598,(R u7 Z1122 7)⟩,⟨(R (R Z1503 u26 26) u29 29),(R (R Z2644 u113 113) u123 123),Z3831,(R (R Z1503 u26 26) u29 29)⟩⟩,⟨⟨Z574,(R (R Z1820 u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4116⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R u57 Z2070 57),Z3321,(R (R (R Z945 u67 67) u81 81) u91 91)⟩,⟨(R u56 Z1170 56),Z2372,Z3652,(R u56 Z1170 56)⟩,⟨(R u27 Z1552 27),(R Z2699 u120 120),Z3874,(R u27 Z1552 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1635,Z2758,Z4031⟩,⟨(R u70 Z676 70),(R u97 Z1889 97),(R (R Z3102 u122 122) u123 123),Z4148⟩,⟨(R u93 Z1032 93),(R (R Z2220 u105 105) u123 123),Z3385,(R u93 Z1032 93)⟩,⟨Z1375,(R u48 (R u47 Z2444 47) 48),Z3760,Z1375⟩⟩,⟨⟨Z425,(R u97 Z1722 97),(R Z2801 u120 120),(R (R Z4054 u26 26) u90 90)⟩,⟨Z751,(R u70 Z1944 70),Z3199,Z751⟩,⟨(R u70 Z1093 70),(R Z2275 u112 112),Z3517,(R u70 Z1093 70)⟩,⟨(R u93 (R u89 Z1455 89) 93),(R (R Z2591 u113 113) u122 122),Z3801,(R u93 (R u89 Z1455 89) 93)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R u97 Z1774 97),Z2844,Z4101⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),(R u71 Z2000 71),Z3291,(R (R (R Z892 u66 66) u81 81) u90 90)⟩,⟨(R u71 Z1139 71),Z2335,Z3616,(R u71 Z1139 71)⟩,⟨(R u93 Z1510 93),Z2677,Z3854,(R u93 Z1510 93)⟩⟩,⟨⟨(R u93 Z616 93),Z1828,(R u57 Z2924 57),Z4121⟩,⟨Z952,Z2117,Z3333,Z952⟩,⟨(R u56 Z1181 56),(R Z2378 u112 112),Z3661,(R u56 Z1181 56)⟩,⟨(R u93 Z1564 93),Z2723,Z3878,(R u93 Z1564 93)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u97 (R u65 Z1670 65) 97),(R u56 Z2766 56),Z4037⟩,⟨(R u47 (R u7 Z695 7) 47),(R u6 Z1912 6),(R u57 Z3111 57),Z4153⟩,⟨Z1057,Z2252,Z3434,Z1057⟩,⟨(R u27 Z1383 27),(R u57 Z2497 57),Z3764,(R u27 Z1383 27)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1730,Z2806,(R (R Z4060 u26 26) u90 90)⟩,⟨Z771,(R u70 Z1950 70),(R (R Z3206 u122 122) u125 125),Z771⟩,⟨(R u70 Z1102 70),Z2311,Z3545,(R u70 Z1102 70)⟩,⟨(R u93 (R u89 Z1466 89) 93),Z2610,Z3816,(R u93 (R u89 Z1466 89) 93)⟩⟩,⟨⟨(R Z553 u44 44),Z1780,Z2849,Z4106⟩,⟨Z902,(R u56 (R u48 Z2019 48) 56),(R (R Z3311 u112 112) u120 120),Z902⟩,⟨(R u71 Z1148 71),(R u48 Z2342 48),Z3633,(R u71 Z1148 71)⟩,⟨Z1522,Z2687,Z3861,Z1522⟩⟩,⟨⟨(R u6 Z644 6),Z1846,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4126⟩,⟨Z980,(R (R Z2143 u44 44) u58 58),Z3341,Z980⟩,⟨Z1194,(R u48 (R u47 Z2384 47) 48),Z3708,Z1194⟩,⟨(R u93 Z1576 93),Z2730,Z3882,(R u93 Z1576 93)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1693,Z2784,Z4042⟩,⟨(R u71 Z717 71),(R u6 Z1921 6),(R Z3129 u29 29),Z4159⟩,⟨(R u6 Z1069 6),Z2259,Z3489,(R u6 Z1069 6)⟩,⟨Z1393,(R (R Z2562 u52 52) u58 58),Z3780,Z1393⟩⟩,⟨⟨(R u27 Z477 27),(R Z1745 u66 66),(R u56 Z2811 56),Z4091⟩,⟨(R (R Z791 u72 72) u112 112),(R u7 Z1962 7),(R u47 Z3227 47),(R (R Z791 u72 72) u112 112)⟩,⟨(R u7 Z1113 7),(R (R Z2327 u105 105) u125 125),Z3572,(R u7 Z1113 7)⟩,⟨Z1481,(R (R Z2618 u52 52) u59 59),Z3827,Z1481⟩⟩,⟨⟨Z562,Z1789,(R Z2855 u120 120),Z4111⟩,⟨(R u27 Z913 27),Z2038,Z3317,(R u27 Z913 27)⟩,⟨(R u71 Z1155 71),Z2361,Z3642,(R u71 Z1155 71)⟩,⟨(R u27 Z1539 27),(R Z2694 u120 120),Z3866,(R u27 Z1539 27)⟩⟩,⟨⟨(R u6 Z651 6),Z1850,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4131⟩,⟨Z998,(R (R Z2164 u105 105) u122 122),Z3372,Z998⟩,⟨(R (R Z1214 u72 72) u120 120),(R u48 (R u47 Z2388 47) 48),Z3715,(R (R Z1214 u72 72) u120 120)⟩,⟨Z1595,(R Z2750 u125 125),Z4019,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1622,(R u56 Z2755 56),Z4025⟩,⟨(R u70 Z668 70),(R u97 Z1883 97),(R (R Z3099 u122 122) u123 123),Z4138⟩,⟨Z1003,(R (R Z2194 u44 44) u59 59),Z3380,Z1003⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u47 Z2396 47),Z3756,(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1715 u2 2) u33 33),Z2796,(R (R Z4051 u26 26) u90 90)⟩,⟨(R Z735 u111 111),(R u70 Z1938 70),(R (R Z3181 u58 58) u64 64),Z4167⟩,⟨(R u6 Z1077 6),(R Z2271 u112 112),Z3509,(R u6 Z1077 6)⟩,⟨Z1421,Z2583,Z3789,Z1421⟩⟩,⟨⟨Z507,(R (R Z1768 u3 3) u33 33),Z2817,Z4097⟩,⟨Z858,(R u71 Z1991 71),(R (R Z3259 u123 123) u125 125),Z858⟩,⟨(R u7 Z1124 7),(R u48 Z2332 48),Z3602,(R u7 Z1124 7)⟩,⟨(R (R Z1504 u26 26) u29 29),(R (R Z2646 u113 113) u123 123),Z3833,(R (R Z1504 u26 26) u29 29)⟩⟩,⟨⟨Z578,(R (R Z1823 u44 44) u52 52),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4117⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R u57 Z2074 57),Z3327,(R (R (R Z948 u67 67) u81 81) u91 91)⟩,⟨(R u56 Z1172 56),Z2374,Z3654,(R u56 Z1172 56)⟩,⟨(R u27 Z1553 27),Z2700,Z3875,(R u27 Z1553 27)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1636,Z2759,(R (R Z4032 u26 26) u90 90)⟩,⟨(R u70 Z677 70),(R u97 Z1890 97),(R Z3103 u123 123),Z4150⟩,⟨(R u93 Z1039 93),(R (R Z2221 u111 111) u123 123),Z3386,(R u93 Z1039 93)⟩,⟨(R u27 Z1380 27),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3761,(R u27 Z1380 27)⟩⟩,⟨⟨Z428,(R u97 Z1724 97),(R Z2802 u120 120),(R (R Z4056 u26 26) u90 90)⟩,⟨(R u48 Z755 48),(R u70 Z1946 70),Z3200,(R u48 Z755 48)⟩,⟨(R u70 Z1095 70),Z2276,Z3519,(R u70 Z1095 70)⟩,⟨(R u93 (R u89 Z1459 89) 93),(R (R Z2592 u113 113) u122 122),Z3803,(R u93 (R u89 Z1459 89) 93)⟩⟩,⟨⟨Z527,(R u97 Z1775 97),Z2845,Z4102⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),(R u71 Z2003 71),Z3294,(R (R (R Z895 u66 66) u81 81) u90 90)⟩,⟨(R u71 Z1142 71),Z2337,Z3619,(R u71 Z1142 71)⟩,⟨(R u93 Z1511 93),Z2681,Z3858,(R u93 Z1511 93)⟩⟩,⟨⟨(R u93 Z622 93),Z1833,(R u57 Z2926 57),Z4122⟩,⟨(R Z973 u52 52),(R (R Z2138 u44 44) u58 58),Z3335,(R Z973 u52 52)⟩,⟨(R Z1184 u8 8),(R Z2379 u112 112),Z3663,(R Z1184 u8 8)⟩,⟨Z1569,Z2724,Z3879,Z1569⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u97 (R u65 Z1673 65) 97),(R u56 Z2767 56),Z4038⟩,⟨(R u47 (R u7 Z704 7) 47),(R u6 Z1914 6),(R u57 Z3116 57),Z4155⟩,⟨(R u6 Z1060 6),Z2253,Z3437,(R u6 Z1060 6)⟩,⟨(R u27 Z1384 27),(R u57 Z2499 57),Z3775,(R u27 Z1384 27)⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z1731,(R u56 Z2807 56),(R (R Z4061 u26 26) u90 90)⟩,⟨Z777,(R u70 Z1951 70),(R (R Z3207 u122 122) u125 125),Z777⟩,⟨(R u70 Z1103 70),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3546,(R u70 Z1103 70)⟩,⟨(R u93 Z1468 93),Z2613,Z3823,(R u93 Z1468 93)⟩⟩,⟨⟨Z554,(R u97 Z1783 97),Z2850,Z4107⟩,⟨Z905,(R u56 Z2023 56),(R (R Z3314 u112 112) u120 120),Z905⟩,⟨(R u71 Z1150 71),(R u48 Z2343 48),Z3635,(R u71 Z1150 71)⟩,⟨Z1523,Z2688,Z3862,Z1523⟩⟩,⟨⟨(R u6 Z647 6),Z1847,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4127⟩,⟨Z981,Z2154,Z3351,Z981⟩,⟨Z1200,(R u48 (R u47 Z2385 47) 48),Z3710,Z1200⟩,⟨(R Z1585 u91 91),Z2736,Z3883,(R Z1585 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),Z1704,Z2785,Z4043⟩,⟨(R u71 Z720 71),(R u6 Z1923 6),Z3158,Z4160⟩,⟨(R u6 Z1071 6),Z2263,Z3495,(R u6 Z1071 6)⟩,⟨Z1394,(R (R Z2563 u52 52) u58 58),Z3782,Z1394⟩⟩,⟨⟨(R u27 Z480 27),Z1746,(R u56 Z2812 56),Z4092⟩,⟨(R u1 Z795 1),(R u47 (R u7 Z1967 7) 47),(R u47 Z3231 47),(R u1 Z795 1)⟩,⟨(R u7 Z1116 7),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3575,(R u7 Z1116 7)⟩,⟨Z1496,(R (R Z2619 u52 52) u59 59),Z3828,Z1496⟩⟩,⟨⟨Z563,(R Z1797 u67 67),(R Z2856 u120 120),Z4112⟩,⟨(R u27 Z916 27),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3318,(R u27 Z916 27)⟩,⟨(R u71 Z1156 71),Z2362,Z3644,(R u71 Z1156 71)⟩,⟨(R u27 Z1540 27),(R Z2695 u120 120),Z3867,(R u27 Z1540 27)⟩⟩,⟨⟨(R u6 Z653 6),Z1851,Z3095,Z4133⟩,⟨Z999,(R (R Z2166 u105 105) u122 122),Z3373,Z999⟩,⟨(R (R Z1215 u72 72) u120 120),(R u48 (R u47 Z2389 47) 48),Z3716,(R (R Z1215 u72 72) u120 120)⟩,⟨(R Z1609 u64 64),(R (R Z2751 u113 113) u125 125),Z4020,(R Z1609 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
