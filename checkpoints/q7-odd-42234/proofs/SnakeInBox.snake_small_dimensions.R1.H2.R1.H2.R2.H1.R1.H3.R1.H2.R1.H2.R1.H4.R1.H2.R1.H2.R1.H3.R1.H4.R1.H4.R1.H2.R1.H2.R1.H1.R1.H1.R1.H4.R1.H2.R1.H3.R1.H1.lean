import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2313024 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117659958689846) (lf 286739) (lf 286739)) (lf 11879686309) (lf 7449862223) (lf 136905372803301)) (node (node (lf 47832447049751) (lf 139654083887216) (lf 47832447049751) (lf 47832447049751)) (lf 279253966913945638) (lf 122060220711062) (lf 16040911055)) (node (lf 14832378013) (lf 105015911309487) (lf 8389369885) (lf 141304358887647)) (node (lf 56628540153895) (lf 1035945575865442498) (lf 9445746397715736690848) (lf 3227961))) (node (node (node (lf 13423149193) (lf 136351925076026) (lf 13423149193) (lf 13423149193)) (lf 7449600047) (lf 62127843418185) (lf 15973843146)) (node (lf 963870386419851410) (lf 66524279136281) (lf 8120901657) (lf 141303419347177)) (node (lf 10805829783) (lf 6644342851) (lf 53332690001999) (lf 1157564759124345056)) (node (lf 127005875364007) (lf 128106595131529) (lf 15906709733) (lf 3342667))) (node (node (node (lf 13825851550) (lf 126457259802696) (lf 13825851550) (lf 13825851550)) (lf 97318524526761) (lf 1080987069898670284) (lf 16175177957)) (node (lf 7969822190145161560200) (lf 279255615845777434) (lf 1794139) (lf 2040037)) (node (lf 88521290514584) (lf 6778626117) (lf 123710025195679) (lf 3195149)) (node (lf 101716705222793) (lf 13893198019) (lf 130857454854310) (lf 3309935))) (node (node (node (lf 1677893651) (lf 126458870415456) (lf 1677893651) (lf 1677893651)) (lf 3825623061) (lf 50583038361620) (lf 69826572574767)) (node (lf 120409073901723) (lf 11658900734477227884572) (lf 120960977551514) (lf 68726725247036)) (node (lf 6778298403) (lf 12027736550504854519879) (lf 1843297) (lf 3195163)) (node (lf 12550758563) (lf 14027432133) (lf 62129454227529) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 16040730831) (lf 136905372803273)) (node (lf 87421443301523) (lf 101717107859607) (lf 8120901719) (lf 140203773452495)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 123709890977949) (lf 140754603065534)) (node (lf 10846928735012546469922) (lf 44535120453641) (lf 6778806307) (lf 3277119))) (node (node (node (lf 147339658756124) (lf 1753174) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 12396716465226540220488) (lf 15973564586)) (node (lf 3246879172297385738248) (lf 66524279021593) (lf 123709622509769) (lf 141303419117745)) (node (lf 12819095707) (lf 13356277955) (lf 69825498701855) (lf 3187075)) (node (lf 1035927981531652258) (lf 7969930299079227113608) (lf 128108474179749) (lf 3342685))) (node (node (node (lf 3422724115) (lf 119861129461846) (lf 3422724115) (lf 3422724115)) (lf 97318457409704) (lf 679955) (lf 15906676941)) (node (lf 32437673615379) (lf 104466222637226) (lf 423388948615282762) (lf 17249018089)) (node (lf 2885984291) (lf 1026932878649893058) (lf 140202833862863) (lf 3326221)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 130857387475110) (lf 92369177608216))) (node (node (node (lf 1946361877) (lf 139653010145376) (lf 1946361877) (lf 1946361877)) (lf 4094107669) (lf 47834326425623) (lf 13503584177088541343790)) (node (lf 6241361947) (lf 138551150198956) (lf 68725987057755) (lf 141304224653533)) (node (lf 6778363941) (lf 127007083520195) (lf 436900847076180000) (lf 3244321)) (node (lf 4094009387) (lf 15906480325) (lf 66528037642313) (lf 109962437656616)))) (node (node (node (node (lf 1122313) (lf 1523770) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14966972615) (lf 9150666052579048063176)) (node (lf 118208171548823) (lf 101167352037526) (lf 66526426882121) (lf 62129856946281)) (node (lf 6375612447) (lf 1144019321196298414) (lf 139103322218653) (lf 141304359002353)) (node (lf 100616656707747) (lf 3837319128084159954952) (lf 59930162520133) (lf 3227973))) (node (node (node (lf 13691617436) (lf 1884262) (lf 13691617436) (lf 13691617436)) (lf 12819226791) (lf 132505178595529) (lf 62129722662957)) (node (lf 101715094446217) (lf 136901614297241) (lf 119311441666201) (lf 9445818464107209818288)) (node (lf 14966841503) (lf 1613893) (lf 69825364451359) (lf 3260675)) (node (lf 3837174995301750325256) (lf 8560262142083443753096) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 3422773267) (lf 131955757547606) (lf 3422773267) (lf 3422773267)) (lf 483379) (lf 6107586627) (lf 132507057823949)) (node (lf 87421711769747) (lf 1548349) (lf 414381199000682522) (lf 16711884985)) (node (lf 11208532131) (lf 47833655337027) (lf 122610245099679) (lf 3260687)) (node (lf 102816082665643) (lf 7315529805) (lf 57731273498697) (lf 117657945423896))) (node (node (node (lf 86321931657363) (lf 138553766936676) (lf 86321931657363) (lf 86321931657363)) (lf 32989107339284) (lf 396364601467912214) (lf 16175194319)) (node (lf 6241361941) (lf 34638576148527) (lf 68725718605901) (lf 1153060608667254972)) (node (lf 125905692598437) (lf 118211393151171) (lf 123710025113761) (lf 3309861)) (node (lf 7315267629) (lf 5436465223) (lf 128108608659657) (lf 126455112319016)))) (node (node (node (node (lf 145140367032329) (lf 123157785346106) (lf 145140367032329) (lf 145140367032329)) (lf 4228243499) (lf 1712209) (lf 9150666052578913616040)) (node (lf 118209782145171) (lf 3825655849) (lf 8120967257) (lf 508967238012370992)) (node (lf 4228112407) (lf 1597507) (lf 1135030266232406172) (lf 141304358904033)) (node (lf 127005875314855) (lf 128107668906183) (lf 486445941139456068) (lf 3227975))) (node (node (node (lf 148439304618014) (lf 2080894) (lf 148439304618014) (lf 148439304618014)) (lf 62125695672361) (lf 132506252353741) (lf 68726792429613)) (node (lf 7969714099905612644488) (lf 33539064487963) (lf 136904298930329) (lf 811059)) (node (lf 1297089471455674396) (lf 55530505150531) (lf 105785658228184424664121374) (lf 3178761)) (node (lf 128104984289447) (lf 13893214411) (lf 495453140528185382) (lf 3309933))) (node (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 6241689621) (lf 69826572574823)) (node (lf 120407060603027) (lf 68723570860077) (lf 122610245001371) (lf 68726792364093)) (node (lf 1351717) (lf 56630687883331) (lf 140202699579551) (lf 3227927)) (node (lf 12550774955) (lf 14027432139) (lf 62129454243881) (lf 126454038577176))) (node (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 122060287959238) (lf 132507192058031)) (node (lf 12684861595) (lf 69823216705567) (lf 6510321693) (lf 8523726910)) (node (lf 125355869667493) (lf 963883583378350274) (lf 9445746397716005191888) (lf 3195179)) (node (lf 11879686315) (lf 6375989323) (lf 132506789404841) (lf 139649252048936))))) (node (node (node (node (node (lf 548883) (lf 123157516910646) (lf 548883) (lf 548883)) (lf 12685025453) (lf 14027448523) (lf 132506789388489)) (node (node (lf 10256632915856673923090) (lf 138555109113976) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 279253966913945622) (lf 1777753) (lf 16040911023)) (node (lf 12684861589) (lf 105015911309471) (lf 105181121531399715726917660) (lf 141304358887615)) (node (lf 56628003266595) (lf 1646665) (lf 9445746396616225063072) (lf 3277117))) (node (node (node (lf 368669) (lf 138550948364346) (lf 368669) (lf 368669)) (lf 11879702699) (lf 62128917192781) (lf 15973843114)) (node (lf 1253401) (lf 3825541145) (lf 66526963769417) (lf 141303419347121)) (node (lf 12819112095) (lf 6644359235) (lf 69825498701911) (lf 1157564758855909600)) (node (lf 819750800968704162) (lf 128107668971721) (lf 130307766132933) (lf 3178833))) (node (node (node (lf 1204243) (lf 136352864600136) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 712787) (lf 16980517101)) (node (lf 1269787) (lf 105016045559979) (lf 52233044189259) (lf 2072805)) (node (lf 123156108132508) (lf 11953940561512800755778) (lf 123710025162959) (lf 3244301)) (node (lf 6789194545579406164104) (lf 14698537163) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 1677893651) (lf 131956428636256) (lf 1677893651) (lf 1677893651)) (lf 4094058533) (lf 50583441014804) (lf 69826438291535)) (node (lf 120409073868947) (lf 139100906021037) (lf 122060489179290) (lf 17249050861)) (node (lf 3020234789) (lf 12027736550504854511682) (lf 53332690051153) (lf 3244315)) (node (lf 837765199746654370) (lf 14832771277) (lf 66527500738633) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 13893198023) (lf 136905372803241)) (node (lf 100615582834835) (lf 105015642742935) (lf 5973401625) (lf 140203773452463)) (node (lf 1302559) (lf 140200551833775) (lf 139103053766861) (lf 140754602934462)) (node (lf 10847144907794660253730) (lf 3837319128084159971396) (lf 6913024067) (lf 3309887))) (node (node (node (lf 1417373) (lf 1785946) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 12396716473473078771788) (lf 1941613)) (node (lf 3246879176145877778440) (lf 11511308765289750265880) (lf 136904298930391) (lf 9445818464107210014928)) (node (lf 14966579355) (lf 13624713411) (lf 52232909938767) (lf 3195139)) (node (lf 1384489) (lf 8560226109437932765320) (lf 1062977070777794724) (lf 3162463))) (node (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 131953275027628) (lf 6107619411) (lf 15906676909)) (node (lf 50031738707987) (lf 104466222637210) (lf 3468402267056396386330) (lf 17249018073)) (node (lf 6644080675) (lf 125358017388738) (lf 140202833862815) (lf 3162383)) (node (lf 8560118009301034107016) (lf 7315497035) (lf 1908841) (lf 102264782405656))) (node (node (node (lf 1946361877) (lf 126459138850916) (lf 1946361877) (lf 1946361877)) (lf 3825508373) (lf 52232641372183) (lf 13503584176538181550126)) (node (lf 4093911069) (lf 138551150198940) (lf 6241869901) (lf 141304224522429)) (node (lf 10773348923201055662114) (lf 118211393167559) (lf 436900846807679008) (lf 3277089)) (node (lf 7315234859) (lf 15906611405) (lf 66528037642281) (lf 117659019165736)))) (node (node (node (node (lf 40134926082057) (lf 109963645616186) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 16040714439) (lf 9150666052579048063144)) (node (lf 118209782161559) (lf 855785096552431766) (lf 48934106505241) (lf 62129856946257)) (node (lf 2080595991) (lf 1144019321196298398) (lf 1135030266232520908) (lf 141304359002337)) (node (lf 127004935774371) (lf 128106595147973) (lf 59930162520101) (lf 3342661))) (node (node (node (lf 385055) (lf 1966192) (lf 385055) (lf 385055)) (lf 16040452263) (lf 132506252353743) (lf 68727060930637)) (node (lf 119309428007061) (lf 136901614182553) (lf 136903762043033) (lf 9445818464106941382832)) (node (lf 8191210140627843104918) (lf 4899512387) (lf 69825364418639) (lf 3293443)) (node (lf 3837174995301750308872) (lf 1663051) (lf 495453140528414790) (lf 3342687))) (node (node (node (lf 5570256915) (lf 136353804124246) (lf 5570256915) (lf 5570256915)) (lf 417827) (lf 6107586579) (lf 132507057823917)) (node (lf 102815008792731) (lf 4094124077) (lf 122610379350219) (lf 141303956185305)) (node (lf 11476967587) (lf 47834058006599) (lf 140202699612367) (lf 3293455)) (node (lf 11745468587) (lf 6241755205) (lf 57731273498665) (lf 119856968712216))) (node (node (node (lf 10470203538) (lf 139653278580836) (lf 10470203538) (lf 10470203538)) (lf 30789681315860) (lf 423386749323493398) (lf 16175194287)) (node (lf 6241624093) (lf 34638576148511) (lf 68725718605853) (lf 2089087)) (node (lf 94569275629730) (lf 127007486173379) (lf 141302345474265) (lf 3211559)) (node (lf 4094009381) (lf 6376005711) (lf 128108608659625) (lf 131952670539816)))) (node (node (node (node (lf 110512261243017) (lf 125356808634426) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 53331750412361) (lf 16040960203)) (node (lf 118209782210711) (lf 3825655833) (lf 6510288921) (lf 508966138500743216)) (node (lf 6375596055) (lf 4765294659) (lf 1826911) (lf 141304224686305)) (node (lf 100617059360931) (lf 128106595147913) (lf 486445941139456036) (lf 3342663))) (node (node (node (lf 1433759) (lf 117661166649416) (lf 1433759) (lf 1433759)) (lf 1369121227842879528) (lf 132506252353737) (lf 13429734148748914294828)) (node (lf 7969822190145161576596) (lf 279256166205636650) (lf 136903761928345) (lf 679987)) (node (lf 88521357631641) (lf 6778560579) (lf 123710025195735) (lf 3211529)) (node (lf 128105521160359) (lf 13758980291) (lf 131407277777095) (lf 3342701))) (node (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 50583441129540) (lf 62129856897103)) (node (lf 120409073885339) (lf 68723570860061) (lf 122060556427466) (lf 8389492828)) (node (lf 2751766563) (lf 56630687948871) (lf 8265145767599913156766) (lf 3277079)) (node (lf 102816082649251) (lf 13758980293) (lf 66527500755017) (lf 131951596797976))) (node (node (node (lf 47830836387863) (lf 139653412798566) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680295) (lf 122060287959190) (lf 140203907735759)) (node (lf 14832345243) (lf 69823216672815) (lf 68725987057741) (lf 8523595838)) (node (lf 1368103) (lf 1035941177416278210) (lf 8302034753247350751392) (lf 3309867)) (node (lf 11611234469) (lf 7449731147) (lf 136904835915977) (lf 102266795671606))))) (node (node (node (node (node (lf 548899) (lf 125356540198966) (lf 548899) (lf 548899)) (lf 15906250925) (lf 14027448519) (lf 132506789388457)) (node (node (lf 10256777031044749778962) (lf 139654620758136) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 252231819058266134) (lf 6510288983) (lf 17114718415)) (node (lf 14832345237) (lf 140200551866551) (lf 123709890977997) (lf 141304358756543)) (node (lf 56628540137507) (lf 44535120453701) (lf 6913040483) (lf 3162431))) (node (node (node (lf 630813) (lf 139650460008506) (lf 630813) (lf 630813)) (lf 11879702695) (lf 62128917192777) (lf 130857723052202)) (node (lf 18143619768341) (lf 8120639529) (lf 66526963769369) (lf 141303419314385)) (node (lf 14966595743) (lf 6644392003) (lf 53332690001951) (lf 1157563659344281824)) (node (lf 1035923583082487970) (lf 128107668906121) (lf 15638241477) (lf 3342673))) (node (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 745555) (lf 16175177933)) (node (lf 32437539397651) (lf 103916399583387) (lf 52233044189211) (lf 16913465572)) (node (lf 123156108132504) (lf 125907571876035) (lf 140202833862871) (lf 3260685)) (node (lf 8560118009301034123428) (lf 14698504387) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 1946329107) (lf 136354475212896) (lf 1946329107) (lf 1946329107)) (lf 4094058517) (lf 1761367) (lf 69826438291503)) (node (lf 837756402579759250) (lf 139100906021021) (lf 1810525) (lf 17249050845)) (node (lf 55528357437477) (lf 113812943986883) (lf 53332690051105) (lf 3277083)) (node (lf 1417261) (lf 15906513101) (lf 66527500738601) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 138550679928886) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 14966972619) (lf 132506789159081)) (node (lf 118207768879251) (lf 104465954168998) (lf 53332287348809) (lf 9372026984762097385646)) (node (lf 2214846487) (lf 140200551833759) (lf 139103053766813) (lf 140203706269886)) (node (lf 10847144912193109418018) (lf 3837319124235667931144) (lf 6913024035) (lf 3350935))) (node (node (node (lf 1679517) (lf 1835104) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 114912858317001) (lf 68727060930661)) (node (lf 3246879176145877762056) (lf 101717107875993) (lf 123709622509721) (lf 9445818464107210014896)) (node (lf 12819095703) (lf 13624729795) (lf 69825364451415) (lf 3219847)) (node (lf 3837174995301750325284) (lf 8560262138234951729288) (lf 1892455) (lf 3211615))) (node (node (node (lf 3422740499) (lf 125358687682646) (lf 3422740499) (lf 3422740499)) (lf 131953275027624) (lf 5839151171) (lf 16980484301)) (node (lf 10404224882845128286226) (lf 103366643761306) (lf 423388948615282714) (lf 17249018041)) (node (lf 6644097059) (lf 125358017413317) (lf 122610245099727) (lf 3211535)) (node (lf 1400875) (lf 5436448837) (lf 62129454243941) (lf 1245208))) (node (node (node (lf 204821) (lf 131956697071716) (lf 204821) (lf 204821)) (lf 4093943829) (lf 423386749323591750) (lf 16175194343)) (node (lf 6241394717) (lf 138551150084252) (lf 8389369947) (lf 16980484285)) (node (lf 95119098552483) (lf 127007486189767) (lf 436899747296051232) (lf 3178789)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 132506789404901) (lf 123156577386536)))) (node (node (node (node (lf 145138219417609) (lf 117660227125306) (lf 145138219417609) (lf 145138219417609)) (lf 7449485359) (lf 16040845519) (lf 9150634525732254580904)) (node (lf 100615985488019) (lf 104465886920854) (lf 66526426882073) (lf 508967238281003088)) (node (lf 4228112411) (lf 1144019321196232862) (lf 1135030266232520860) (lf 141304358969585)) (node (lf 100617059377319) (lf 119311039013063) (lf 55531981545509) (lf 3162439))) (node (node (node (lf 647199) (lf 2031736) (lf 647199) (lf 647199)) (lf 16040583343) (lf 123709085556937) (lf 68727060930605)) (node (lf 101715631349897) (lf 136351858475160) (lf 136904298930377) (lf 9445818463007429755056)) (node (lf 1318945) (lf 55530236715075) (lf 69825364418591) (lf 3326211)) (node (lf 128104447402149) (lf 1486230763086635074) (lf 495453140528414758) (lf 3178861))) (node (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 417811) (lf 6241804309) (lf 9298240007367613317292)) (node (lf 120407194837147) (lf 4094124061) (lf 122610379350171) (lf 1153058409375531192)) (node (lf 11476983971) (lf 56630151028807) (lf 140202699612319) (lf 3326223)) (node (lf 102815948431523) (lf 7315497029) (lf 66528037642343) (lf 123155503644696))) (node (node (node (lf 10470228117) (lf 131956831289446) (lf 10470228117) (lf 10470228117)) (lf 32988704571412) (lf 122610110881991) (lf 140203907735783)) (node (lf 10805813403) (lf 69823216705591) (lf 6510321741) (lf 69826438225983)) (node (lf 125355601207458) (lf 127008023044291) (lf 141302345474257) (lf 3309863)) (node (lf 7315234853) (lf 7449747535) (lf 136905372803303) (lf 136350717116456)))) (node (node (node (node (lf 11275534473) (lf 126456320278586) (lf 11275534473) (lf 11275534473)) (lf 4228243495) (lf 62128917192783) (lf 15906463915)) (node (lf 819742003801809042) (lf 8120639543) (lf 8120901705) (lf 141303419363561)) (node (lf 6375858207) (lf 5033730115) (lf 53332690034775) (lf 141303956250849)) (node (lf 127005338427555) (lf 128107132035269) (lf 468429893160960036) (lf 3162443))) (node (node (node (lf 1695903) (lf 123158724870216) (lf 1695903) (lf 1695903)) (lf 1369155862660497452) (lf 1008921229322191048) (lf 13429788193594314162220)) (node (lf 7969822186296669536392) (lf 279256166205636634) (lf 1117015867454570648) (lf 6577340466)) (node (lf 123705863954585) (lf 5167980613) (lf 123710025195727) (lf 3227913)) (node (lf 101716168319113) (lf 14698520779) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 84672462880915) (lf 138553095848026) (lf 84672462880915) (lf 84672462880915)) (lf 3959840787) (lf 50583441129492) (lf 62129856897071)) (node (lf 102815008776339) (lf 8389107757) (lf 999920078253801626) (lf 8389492796)) (node (lf 55528088969251) (lf 12027664488512367419458) (lf 9371954918370892693662) (lf 3326231)) (node (lf 11745452195) (lf 14832738507) (lf 66527500754985) (lf 136349643374616))) (node (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 34638307680279) (lf 118761685827734) (lf 140203907735727)) (node (lf 10805813397) (lf 69823216672799) (lf 68725987057693) (lf 69826371108926)) (node (lf 56627600613411) (lf 1035945575462789314) (lf 9445746397716005191840) (lf 3211569)) (node (lf 12684992683) (lf 6375989319) (lf 136904835915945) (lf 1490998))))) (node (node (node (node (node (lf 141841429446674) (lf 126456051843126) (lf 141841429446674) (lf 141841429446674)) (lf 12684992677) (lf 14966989007) (lf 128108474212521)) (node (node (lf 10256777044239291965458) (lf 139654889193596) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 279253416822489110) (lf 5973401673) (lf 17114718383)) (node (lf 14832607389) (lf 140200551866543) (lf 139103322218715) (lf 140754603065566)) (node (lf 56628540203047) (lf 48933703852103) (lf 6778806339) (lf 3211583))) (node (node (node (lf 630829) (lf 1638472) (lf 630829) (lf 630829)) (lf 12819243183) (lf 12396644407632502292552) (lf 15839346858)) (node (lf 3246879176145877778452) (lf 8120639513) (lf 66526426767385) (lf 141303419314353)) (node (lf 10671579287) (lf 3615931174303144902723) (lf 69825498701903) (lf 3162371)) (node (lf 1035927981531660455) (lf 8560262142083443769540) (lf 15638241445) (lf 3195229))) (node (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 132503030833321) (lf 680003) (lf 16175177901)) (node (lf 50031738724379) (lf 105015911211163) (lf 51133398278171) (lf 2039929)) (node (lf 2617548835) (lf 112163609419970) (lf 123710025162911) (lf 3293453)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 1071984270166769830) (lf 3219847))) (node (node (node (lf 172051) (lf 138553498501216) (lf 172051) (lf 172051)) (lf 3422855189) (lf 52232641470535) (lf 13503521126143398363182)) (node (lf 1286173) (lf 103916332482716) (lf 6510321755) (lf 17249050813)) (node (lf 6778331173) (lf 118210990497987) (lf 436900847076180048) (lf 3211553)) (node (lf 3020251173) (lf 14832738501) (lf 57731139051561) (lf 1376296)))) (node (node (node (node (lf 13020446866) (lf 139650191573046) (lf 13020446866) (lf 13020446866)) (lf 1433647) (lf 16040714443) (lf 136904835670185)) (node (lf 100615985504407) (lf 104465954168982) (lf 66526963769431) (lf 1974385)) (node (lf 4228128799) (lf 860289795624386718) (lf 139103322218701) (lf 141304359002361)) (node (lf 96218610196643) (lf 3837319128084159971336) (lf 1876069) (lf 3178821))) (node (node (node (lf 1679533) (lf 1867876) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 123709085573321) (lf 62129722662989)) (node (lf 101715094462601) (lf 136901614297257) (lf 136903762043081) (lf 8892402629997261095088)) (node (lf 14966579351) (lf 111063963566275) (lf 69825364451407) (lf 3227907)) (node (lf 3837174991453258285064) (lf 8560262142083443769480) (lf 61029808365639) (lf 3277151))) (node (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 450611) (lf 5839151123) (lf 16980484269)) (node (lf 10404368998033204142098) (lf 104466155389082) (lf 423388948615217178) (lf 16712016089)) (node (lf 6644129827) (lf 1630279) (lf 140202699612375) (lf 3244303)) (node (lf 1342097980676988962) (lf 6241787981) (lf 66527500755045) (lf 109961363914776))) (node (node (node (lf 237589) (lf 136354743648356) (lf 237589) (lf 237589)) (lf 32989107339300) (lf 423386749323591702) (lf 17114734831)) (node (lf 4093878293) (lf 1564735) (lf 6241869853) (lf 16980353213)) (node (lf 125905692565667) (lf 127008023060679) (lf 141302345490641) (lf 3227941)) (node (lf 4094042157) (lf 1695823) (lf 136904835916005) (lf 125355600674856)))) (node (node (node (node (lf 145140366901257) (lf 119859250413626) (lf 145140366901257) (lf 145140366901257)) (lf 3154468903) (lf 8781650092566125297862) (lf 9150666052579047833768)) (node (lf 118208171532435) (lf 1515577) (lf 6510288969) (lf 508967238281003056)) (node (lf 6375596059) (lf 1144019320927797406) (lf 1135028616763637916) (lf 141304358969569)) (node (lf 127005338443943) (lf 128107132035271) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 647215) (lf 2064508) (lf 647215) (lf 647215)) (lf 1450033) (lf 132505178579145) (lf 68726792429645)) (node (lf 6789122479188201341064) (lf 1531963) (lf 123709622395033) (lf 811091)) (node (lf 1297054836638056472) (lf 5167947843) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 97318121824393) (lf 1486237360290627659) (lf 468430992672604198) (lf 3195245))) (node (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 5570600981) (lf 1957999)) (node (lf 102814874558611) (lf 8389107771) (lf 121510733373595) (lf 2072701)) (node (lf 93469629776035) (lf 56630687899719) (lf 140202699579599) (lf 3162391)) (node (lf 11611234467) (lf 7315628109) (lf 62129454243913) (lf 125354526933016))) (node (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 32989107224596) (lf 122609976533143) (lf 132507192058063)) (node (lf 10537361557) (lf 69823216705583) (lf 8389402717) (lf 8523726942)) (node (lf 125355869642914) (lf 127008023109831) (lf 141302345474209) (lf 3162411)) (node (lf 7315365933) (lf 5302214727) (lf 132506789404873) (lf 138549740404776)))) (node (node (node (node (lf 13423018121) (lf 131953878499386) (lf 13423018121) (lf 13423018121)) (lf 7449468967) (lf 53331750395977) (lf 16040681643)) (node (lf 963857191877664914) (lf 66524279136297) (lf 5973286937) (lf 132507192074449)) (node (lf 10805829787) (lf 5570601027) (lf 69825498701915) (lf 1157564759124410592)) (node (lf 127005875298467) (lf 128107668906181) (lf 486445941139210276) (lf 3195211))) (node (node (node (lf 1695919) (lf 125357748158536) (lf 1695919) (lf 1695919)) (lf 1369155862660481064) (lf 1080978823360118984) (lf 13429788191944442740780)) (node (lf 7969822190145161576584) (lf 270248416591036442) (lf 1117015867454455960) (lf 2072825)) (node (lf 123705863938201) (lf 6778593349) (lf 140202833862875) (lf 3178765)) (node (lf 128105521160357) (lf 120410416439491) (lf 130857454854342) (lf 3285391))) (node (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 3825623077) (lf 48384015106068) (lf 69826572574799)) (node (lf 120407194820755) (lf 8389107741) (lf 122060556427418) (lf 8389361724)) (node (lf 3020202019) (lf 12027736546106405347394) (lf 9371950412022486253726) (lf 3162395)) (node (lf 12550791339) (lf 15906480331) (lf 66528037642341) (lf 138548666662936))) (node (node (node (lf 47832446984211) (lf 138554572243056) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 999917878962077846) (lf 17114718439)) (node (lf 12684894365) (lf 11732412989545260630046) (lf 8389369933) (lf 69826371108926)) (node (lf 56628003282983) (lf 1035945575865450695) (lf 9445746397716005126304) (lf 3309873)) (node (lf 15906218155) (lf 7449731143) (lf 128108608430249) (lf 109963377180726))))))
set_option maxRecDepth 524288 in
private def p2313024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1401440078e6a001a399c733000d1cc639880068e5f1cbc00349f9892227e24bfc5d112fd288e1598a22940317345004a19856628624d7c5d3135d28860fd8a208edb12ac23c47278b0a162c2c6800702d61c9c3e2876c94af12544ca4a5583f2092a529c1070a32294601782ec949f0ddc2e44a4d87861882525c415080e1aca524c6ad08121ad2523c95b0b8129161e184da94870f0c3408620882f0f0c20b4a418036030251fc61d09c128f609582ca94771914323803094730764164474b8e9600e251bc53f0e1528d61ab8a0489fb13f4519c2df0dbd28c6110821f050128be17e8a2d8a521bea515c2df0dbe28a607882708e8f00a43d88746944f112c2364a258d6e166250dc24f00fa286a395c72b000d1d0611d80290e821df23c8c7c30f21288e30784bb0da9016602c80f700e528860a98176943f006c05b4a1d82aa0b2250dc29b0509286600d84bb017d285e33f870c942b101c23c4a13830a16342da4a118c1e12bc36a48a9885222a401c4a0f8a3e1bda506c1e10591282e2a7870c940b28142d94a098c5a1b72503c4e90db5281635b847094070b3c16480f9117d194632986508f2b1f143ca4a018b0a19642da49ff83320a324fec25705ea0af24fdc8a30ff90c4e0cf829486230c4c01d831093f30d5c23949f789fa1b7c075856893eb0bf429a86fa93e701f4249847093e30de420284130d5d144618188e88a1f143c2888030837b06fc0de83b093df12144c8497f8b0a25fa4f6c4450d7927ae33e83070e1127a624b84451325279e186870a93cb094412787fa93c70c342ac870a8e971f143a549e18e4a1c1a3dec7c50f79277e01c80830ea21efc3ad49dd84a209ba4edc07708e12766387870691a3093c46849d782f616da4eac5cd0b31274e127829d0505274617786f8939f0cfc1c549cd8cfe1c1a4e5c6570c45272619f8462938f01b405347b38e221eca4a2c5cd128926a624689a8938b0d5c4e1c4250715270624e845a84ff09fc2dc474f8e9e00e24dfc35708e126f6316859893770b5c36f49b98d1a18824dbc62b0db526d631686da9367109425185669363093c13749af82ce23aa4b0c9610c4126b6315859891e70d744798038935701b413949a9884a159a4d3c4a11305269604980be93470d3c23649a1888626124cfc2d10dbd26760b382729337122c4c349998912265e221846e932b01f42374993867e116a4c8c44308b5263e221845c931b067c2e2498b8a461bda463c447089222ba395c7c70e551cb6396833b118d22e645c80389313109434a406980d209c248cc06d12311cfe39f8028930f110c4c148b58bc625fa394c729116926161ab846c930701b422e498180da09c24bfc33f0b31199e01c86670ea61ec43e0479d8f8a1e72175c32b07b60d2a174c2eb00560ba24bec199039125ee0ce85c492f319e40ce85c092c70ddc4b1497787ce0d1a4b9c37512e616fc24086790cee25d604d804092e700341ba89718b7e171433c81a292df217c255884c92db0f9c1a5496b8cf21aca056c2a3002602b21cac47b072a1202462c50d118925a625b858092cf0db42df49658d6a08a435549638cee16fa4b0c6570ded257e0bd85c892bb0d3c2e4495b82f60a024acc17b0521255e33788e092ab196437b478980720bfc3a887bf0f11254e1ab85b28f6719d438343f587e60fd23d5c7c50f551d563d9873780721cdc3aa495185ae0af24a7c4250ad5240e28d8902929b038c16746518ca200c24a5c6630ded25261b7847c928f161435e49458cb2250e2c285b2928316142db493f8332170249ec55712771a24383493986de16fa49bc6650df124d614b828e926708c40204931869e16ca1fac3f50ded24be254847a925b14ec23d492b8a8a1c2a494c36f08fd249e12b82808ebf1f143af492582620c5a491c6fb08021be23a6c039019e1d343b0c7c70ec1248631685cd11d5247e17786fa923b11b41ff86f69237197c37b49198886117a48bc54d122b0f0c27149138a361bda488c6750e11243e0cc8294921b0664148490b8a3e1bea484c5510901241e1578290920b0f142714903869e1202480c6590df123fe2a7848091fb0d542d948fb8e521ddc0e748f98d76117a47bc35b08da10042d948f586de1712479c74f0f331f0c3cc48f1889614ac1ad846c91df094416b826e91db0cfc2ce48eb8b0a166a474c41311c5239e209804091cb078431448e3846a0102470c7150e0d237e1ef84e091bb06042da48db8cf62366388870691af020403f889a91ab0c242ac870c91a7038c26f48d180fa0a0a467c181050123361f5862091971c44464c66f0e11231e3958006915b001c0b488ac918b142c01848c3860e0b3a460c2e50c9922fe311862904160f7c01848bd8462055a45dc6870c4522e63a688b780521d063968740916b1c9c00348b3878a189a458c06f115f001c456c0290e4e1f1439f48ab8bbe166a454c74b0f8a1e8a326c64f0c9a00c2453c3c3114b154c26d48a385ea1be2450c36f08f1227e1df832e913b1b94385489b830a061c44cc00700721cac3e3874c912f1d3401c489586561882449c2ad017d22460cc85c4911f223c42584a31075223e24784911079223614e87fc90db21b443788770b9a21f2436c88d10d61754436488d8b9e177c43a48899112222e24c848910952226429848510c9) (ReplayFast.packedGroup 6 0x2d7c37c852d0a6614d44198b2716be0e0c330883516ba2baa5afc51b14ca20d43e682a50bd612dc5588a8d154220a2593c2a304a21b0c036827302ce20ba575c74f0e7a005c44b87570ec22ac4152825108862b1c244874d0d7a22dc575825104da019c0d780cf029a2c9a596c06d08bd2a362b0852d0a6609445638489165a2b5454648a1895222825aec5eb10652d6e24683570b661adc2364b598cc21be227dc4fb0c661b6a5abc9f7083e1cfa5aac2d90c6b18d436e4b538b1a05f42da4b5186560f6c1a44b4f888a13225a6c351089906c610981b0969709445864b13829e073a477c7470ef60b5c12888ee9347110c4d14b0d85462602477c8ef161a2c4a226c44d08d923ee33088fa8f731ee431d4b498d7e20da5a3c44308d9249e49387fc968b2b1c3a64b438c422d0637484da967f12bc4504b0b854601a45854b3d808e0b0259dcb3b09b52a2e2b48567021a04dc2118a8a9353123421289a901da15aa043c013015a02ac0308086967704ac2704b39826e1d143b54b378ad60f3c2b44b3583421722191c077015101e603c872b089a1af4191846c9667066c1464b318302249a514c25114512c4e58982be965f17c449c474d84a209c415e82bb00ce045c3a64b2d96462cb41e788b6951b0bdc17a82f916462a3419b874f0e8a22dc00287990f5e14dc22184710d7a116c2c6833d06bd28a616a8a28965b1bd4591869507ae22da034c25105aa01a2595c015071d2ca623d80930fb92c9e0e782c0964b0b6436e81eb05752c8e17c82f7112d2c8631c87a6952b095c54a4b1f87b210f258ec4ed1375044e089804b019d2c6e08e8521112d2c662c285d30b392c3608a8b0c962f08640e7441f89f6107a0f3c14903ce073a027c47308da013c0414b15808a113c2374b1382b6073a588c9dd1532056c4574b0f889e012c2374b0d84a22a641388735008e1d940674b0b953222da584c74b137613fc2808a990e7d2c1e16b86dd05761be431589cb839a272a582c06f04e909ae1358af910592c0e0bd8a00923b14cc48e4b018a66252a57fc6c1105d2bf6152825105ae26ec36e8ab113ba2b1c13883d702b6019c39f875f0ea2033c57dc1cf057d2be627b89ba95a3149c56843378e960cdc44b4af789321d2c44b8ab315d2117422d834106761cfc032872a95eb17dc49c43378e7e0cdc3954af386de1202578c36f0b911cb657786bd0b3a096c3964aef8b12161c395426b84d620b2575c98f07a6117a56dc401088614d435e85890b0e2b6a135c26b106d2ba622384490e552b5e0aa81e2951b0be45464a8982fa005c0d7426b84d62a2255ac44310ad2a263fc8a890d7e2212544c2a515122ad2135c6bf15ae2ba43fa8a810d862bac13586fa95db024c4a4426b8fde0a9c3e484990a36148c3f58093090211ec1a784b10fd2178c19f838b0ac6116c23186b704d623b2575c2a70f92126414b82ef051e01dc04987eb0a46265a574cad70d7e2b9e1528834929312c44a44ae586ee0102571c33f08bd2b8619f85e708b61adc4764adf842a087c0d64ad989322b6256ec3210d792b6e398872f0eca1d3c067821b05812b4e1688ad295b31d2c3a788970e7e2acc19b8ad50e5d2b5e35f87e7106a2b3c544c49904a2059c2f28aaf15112b56224806708b90cde223833708b52b4e06182bc8eb30a0c518875901092b461fa8566959f1b0c4174acd867e167a565c659106123ee47d873e9593075c3114ac784a20b540378270958b004c1c84ac388461a52560c16713b92afe0b3859e957b21fc32c88788e9b086c3a64abb8cae244a55cc36f0bee2ade33685be956b1b0c4394ab389f213d445b4ab1854a2a661288a98955f09cc22bc6b708ae1672556c15b02c6231a555c4e7088a2a9a554c44708921ca2553c49b13052a96229872e954718f401487ba9543024c23d4a9f88a21af254ec17f02fa226220fc41f0acd2a6e049828e95330b4c0b1826e952f1214243883c952b0bd41414a938bde16fa548c2f905ee22e21e4c3c90769032e06588ae951f161433f881c8f1f0c8c1f8845d08b6019c1c283cd0f1d1e5612886bc87ef16142c483f68f1f0d0c3c787950e5216341af4a8d85ee277a3acc7590e9d2a2e39a876a87ef0fdc1af80070f352a2612886bd04e627742c3858900de019c16987290e7e2a1e27a8a858682116a541c2a50fcd2a06152829d0fc529fe2ab8a7d8ab2010253dc40708220eba53cc1e1140529de211841d117129d6117823302ad29ce0ce85c894e328ec3104a6f807e103431481ff03c529b62fb85be94d710441c04a69813a11f2533ca631021299617a87fc94c7297c3fe4a618256039252fc2f50df5297640e880704ae0bd415d4a5b8076157252cc69d0d42188252ac12f013d1f1e04c828e8f8b07e431147c38c4207fc32a417382a605ca3dfc16711dd1ede40282b10fad1ec61e2832e83ff18840ff862882e707ec0b947a782ca23aa3cfc48713411e361118a5480531e3401440078f1a001a3aec78d0eb900e63d880388e671ec439947458f7e1d1239ac7bf0e691cc63df87308e5f1f0c39747818f861e023b7c7c30edd1d663e187588e7b1f0c39e47858f8e1eda3bcc7c70f4d1dde3e3879e8eaf1f1c3bc47538f8a1e123a8c7c50eed1d263e2875680731d4c01c47458ea200e2014c74900511d0e3a180288e6b)) (q (ReplayFast.packedGroup 6 0x22ba5f1c16104a609ca5f0c06d0bcd2d863418b6097bf19fc3844bdd8e221c225edc66d0c412676093809e8bcf179c4ce4bd98aa211ea5ebc07705292e3629f8b8c97ab026c14a4bd380da09da5e8c4f70db52e565ca81a4939301b44e44b9584662e524cec167133a1ae44764bcf89ee26d219ac3350b0e16725e6c41907551aa635481ca97971ce400a4bc98a5a1bea5e3c7110e152f16225851d08dd2f0e1e186710c412f0622186bc977f13dc36f4bbd812612b423e4bbb888611c25dcc58b176f16343974bb589b62ece20a862097631a142a9870c975f043c08886fa975b089c1254bab8e1a1a743854ba9812612b44964ba7860a1c325d2c2550d792e8e27686de97431114276845c973f109434c4b9d8b1a1af22e3c1970b8d2e6e33787249733077c1674b9787fa16ca5cac22b0c452e4e11a83169187077c4614b9181020a0a5c7c549171b1c6438343538a660d4c2364b8b8df6248c3aa4b8985da0b2a4e4c49f13912e1e255847a970b2ba444b4b8389ca1b7a5c0c2fd0506046c37d4b7f87a61b6a3c1c047019918d616e86348187147c37d84cd05de030c16542e185c21cd43c14b05867e2c125bec4ff0db51d36514874c96f702042374b7781c22ddc2714b7981c2137a5bbc61f059d28b617c8a2c96eb0a9c4c04b73888a11725b8c489131d2dbe389870696db0f341e7899096d703cc077898e96d3197c29386f696cf0584574491b8a66246a5b2c2d70db92d8e17d8a310df12d860ef86228b23164436d45958b2a117a2c8c6bd0b22116a2f2c5e502ce166a5afc5870b121ca24cac443091626524c3c485130d2d761a0833b115d2ca609384de964f04a418746498c9619240184b0d8302162c142807f0e5d27ce1ab89f2961318241d8489986b20d6c44c4b058886122c5964afd88760eba57dc32907012bae21d8582959f0b2c0fe82ce958b04940a04ac1860a0b2247dc4df09c6041c1ee8030915b0584456463985ba18e436e48ef8b12094c35e44278b0a173432c85b30cb21bdc1fe88fb0df223bc08e85cd0b0a18b434a874b0e6e1e8c3cd859907fa0c6c1e6835d0a46109a504c8b70ef923ee32c85cd0b0a18b434a83850b3123be10e8a008fe7049c04e477d87fa1dce08e8896875b181c00d83ac8e5b14bc4a5423d906a08f417b82f9163a2bf2249c2a51581115e33685c08727129c2498852847b2d2409c40ad893e02b209cc04f106a0a9409c8ac1159e20da09cc8370d1e0bd417b82d3159e0a9412881670bca09cc03384570e5a1af43b9877d0b12161409c418d888a133209cc18d047a06b2027c26b009e0a643f981390df60b5c12889bb16aa13fc28088b7057a2a344918117112d04e616b81390fe61b0450487ee82731fcc3fa8393027223ec15387c9095a23ba47dc2d704a22bac138853300da1fac25687c88273146c17a87e30fe604e415387c9154223be57d87ea8273158428d82f50fc60be44dd8b5515d613fc2808533116e1fac3b38aa108f604e43e480770942271a1c9cb050fe5052e0a5816a8533013c14c883305ae1b743168afe8533013c1358b5f164e23bc14c839305461f742568ac4872723bc1c988fa95f714cc575439385ae0944575853316b90a661c98b2711de0a6440582a30fba146c5508ac590a614d429982d713761b745aa86330a0222dc562439387262c9c47dc2d704a20af45468923022e2c221c9cb2711de23ec15187dd13762d5417a880b0a360e4c2998aa110a523ee59388ef11f51086210869491f72a6417a880b0a360b5c12889bb0dba28a43198a910a66214c5868b2891df0b5c12882a513761b745aa826f151a28a4319815b11de0aec47d86f891df28a412882d70e7e23bc3a884c515f52d7e0278b27160a1bea5aecb0d10a612b43ee4b2785ae21f41528ac1156226ec36e8a2907ae1ee63a387b8961713944dd4b058dee197c575c9bb16aa0e4e28084ff15210d261c9832906911dae3b588968eab1d5429b404f9692013a56dc32d08160de2027c04f0fcd01e60338aee809f09ac03c804f106d2b1644b8b2316b12a3617b8b58924f043409c47af867a0e2a3b5caef0d7901e6135883715ce249c41a8ae7106617ac55886fb0dee197c361882f15820b5403c8a9089d71ce400b41af884e00a43d2414d84a20b545824079868218bc55f404f95ce013c4198079106a146c12885610bd62a640a689230df2209c3e68661035e20a4256849d158e13ac08d828315421ff2275c745112e1ebc29b8445116e0cf4234c4eb08b506be12884910a6a14b444b8443158e22dc19e86c308be20bc0338ada829b146c53287cd151a20a4043c4ad154101e64198ae7106a158454c806900f2248c37c8661104e129c0d740798bd6209c00984a7029a021a027c561056e20cc41a882700f21f3437d8a5f0dee299c17782f905ee195c32c865f10621d143ad8469069e013c41484ad01260a540d0847b0a8e2b92027c491009d11a62df86c30c3101e641386fb14be1bdc17c82f70cbe2c8c3a2875b0ed601e20d7c06d015a04443a2876b027105361fa83fd071d021e37a8a9108421a541ea8ac480f317ac15282510026129c0348b0b027210840558087071e01e4234815b0d7a05340d7492790662c9c5af851b15d61be432b86590f9a20c441484b706de172423f817b0126249a575c833164e) (q (ReplayFast.packedGroup 6 0x67c0208689149d33f607f814099f71c943854cf98392071c100824a85531a1438640a98552004c0544405880a0de267bc30b051933d6344868b008133ce53f848080cb15040324b6d8ce6091435747af96da1eba678c9eb0e1233be33d804099db13b426846a78d4e1a841064ceb89be136c06d83bd006128e61718a3885431f3415087fc958b160c562857898d7139c6354ce98bd61a52673c65f19cb14bc37b4ce383ba0102670c5c90b8217c41bc4cdf8d161c22352c6a50af933762f8896699b70b94171803099b31be4491866699af10540204cd58ce2334e339804099a3334443886bf10dd334636186c11105333e22384491135333616482cb03b2036c0184ccb84de09cc2ce80ef07aa1d0a664c5cf02d223ac0fb826e8b8717dc33b836d0b85331e2c285cf0b31269615689a4998b112c28e8984937f12444df4cc3840e05da660c2ad153532fe2a98cbd8aaa010265dc70918760a521f1c57d0b020f8c21f4cb98a46110c24784f7131613f42b489a715a21bec5d78221167132de326862298830a442e28c410b8132d62078cb389c623fc26d8cb181f63282657c057013928f60988a3c88370d5420d838e995b08cc0d14cab891a26120f1c6270c4208bc0f14ca9845a078a653c40b065a0f1a062c50909bd01961de80310a12035426f4055916e1cac03280c500a923d62ff88f4994b026414a4ca38d161c32454ca0f09ce111432c88a89943049c6384c9f8bda17024e7c49d0bc6273a64ec0db0599326e0ec86229933150c6264c978262325609484de8f07134426481170f05324e33d87069923110c6434c8f812e003a646c12d00b9322e27b89b695f72bec0e0c1c1003924de17b893699130acc5204c8784ae1af2642c6ab1907100c58f40898112003a640c1f90491014602880cc98ff12bc0fd4c7d8342170263dc1310b8216fc208893298f30f141de80db01c600c445e800e98ef121c4c243fb8df61bdc264822107f6199a639c3c506f131be58483af065225b22e8c3570ba2250a636c609096a0e9a635c4850a3a159a633c82d179f20cc5e7882e98c704b418748e789c6136c07d80e4838b1b0435f847908f631bc3648c6d18be318c473840b03f60cb41d88c730e1a04b44998c3f008208b411381c5011a006c007815702f2082463541c588f20cb4205847b18de1b3436486c10d7e319c00e87f30012071426f817707ba31d6015851898e711e423d8c6f18da239c2058b490e06311409384df0c3e139416786db0d8226ec40f862d103531c602d80e498df1c2c620870698db2d2442c86c1138531ae3868623025a08b402049c38db620cc316882e8bc3178419f8497138531a6116862893ab16144ea485989ee13b442c4c678082003c04e8c3f1665239e23d86bf09c6136c093805b01f6146407283eb0c422fd44734c65888e05844584c6398c2138c26d80fb07c61462630c40307b2110262fc2eb09c6136c07d83e70a3131760ca828c81fb050c0a280fd003602f262dc1df1405316608182ec98af0abc167815503491136221844c98a30c2c6284c558aae314e342870698a31a1c3844c4f935e1fda626c36b08f1312e4f286bc98931c5c384870b188f15242a58c458d0e0102621c717125612ac2a2847b0e0e11e4620c12d11d130fe1868c3d8616010261dc2330081234604d847a8f1f1adc3c745158c5a26ba14cc1ab0531013e379804e85370a6c46845138a2600b428a41398de604e23a9c2df0ea508f60d5823c91f3128447c42998de60a6246ec5dd11b91e9e379826a8ba7174c3d343f7864a0fda537c41514dd2c862e98b2097cb19e45f24c198cfe1722589c1eb16252b5e1158ad683f7102c60c415382a607ea3f9c05b0fe5259e4b38040933b016c4ce4c3989ee2a9a030c06104e5305e1098c16986f0cac1a34c35860a0a32619c527129530c62478bc4926324c41d44c2f83c2188a616c19901260a42615c191051930a6559845a984f13641654c258c1e0ec2512ca2508b5308e00683789843199437c821d1839307e2918b4695f72c2457d83ae983b16142da4c1b8c621cfa60cc32d06f5305e3308698982b1bec08c846e9827195c4e84c118a021b7a607c4ff067a116a604c4c90db60ecc6044c0d8b220d0a605c66105f61be25e9c1f517a530263158620980f111427689a687e70fcc20086948b2b16544d54c05878a136a448c5f3112126062f188ec91f30a9c4c0806d11f106ee14a81bb051d300e07182cc980312444c24bff89da1b6a5fec0e309c12eee2448bba8143030405f805701412fee33285b9043a1be25fcc3af15f60ec20c4c0390eea06224c9c49d13252fde0f08626917b186c10488bd14052fd618386870e192d660ef82c9046a188a109c21316b10b6e36d86df0c660b6c39f4aa587d6041c018445188a22a925f9c25b0d7922a628f8499141e116c1a0833f031a1bec5688567022a08844544be58bf2065e0cb85c08ea70b5c16e82ff0ea61cfa226c24f128d108e21184f517c90c6e18d844c97e3110c5f7c24f0d792fb629686f697d70f6c1e34be781f203920fdc1fb03c526c614e89b08ee70fcc3b94be58a46159a456c341067622b21dbc3b7064d05762c28be502ba2b7c5f34be988e20ff4237415d91d61e9c0ae4be7953a225c0d681f1116d2b7e0bf8adf0b692f960b2815d82ba) (ReplayFast.packedGroup 6 0x376e2a685510081376629e8dd78a820102245c22b0519121e243848b0f9d375641f849f0fad1a96352857a87b70f6c1958dce9ba7127441e4dcf96762ed46cd80409a571c544f543db94c20d1c6958dcf058a0f6c6e64dd197ee13646e54dcf94c20d1c5068a61068e373c1ed8ccc9b9b0b1426c8dcb059e07640ef80310206003c6e68d5a984f309c6e04dcf97fa003a162c4e1058a189a6e6c12f00b92d462fb85f916a134ae26d83db1a5506760ed819d0081372e0f082ce9b9301040cd81da9b8f03842a084dc83b7076c0204dc58cde34926e1cbf7001d37063108d9b0d19296e01f8a5a9373366c5da89b8952f20b46dd89ef10a916a654b85a9107536fe43f84f710c536766ce8878946f1c5c51b4a618b4a29826decd41105136ee6db86de9b7335e4505841306f5271643c885510fe219c4e288449b6f0b5c4084cd78a76136a24acacb0ded0e4e66b8393092a20ea6dac04f103d36ce02d800e9b63208c27b88189b5f04bc09384dc9b33366437b4dad9a12188a5dac3c3176936ae6718da09b53338c0ab4bb387862eca565cacb1065369e01e8d930aa2137a6d2cda30a82364c26f4da3878614f426d4da18c4630ec6b24d618576045406742b5856a070a429c69903e21a523eecd6110a6122c3ee4b17857e2c5c15e4d9f902a295c4dd4d4f86ae16e24dec04101b226f2588ca8305ae1b7436f83d70fce209c5a68b1094c703640074a5789ee212a4cac45f01e2116a412c6f71049202e52b8853132a202a52bcd4f14c6215c40787e10886295a6a7cd4f0ff5015e02b800e94c325b41758a6109b526564ca87dc9b3b13dc4304d9b8c4208bc31349bd937a00c26cccd990cb2202452f881e9b33207452f88069b2f074c6cb800e94c325b41a582eb005a00bc5304d97831e055a6cac16d02ad364e01d868d17b536464dd881e937b1a1c0e9862290fb037c007487790de220c43b89bd10f9363e3168b64813f01040ca828d052a0ab404f4d8d85ae0afa6c5cce30c4536260eb862694c31384530800903c52f6e06a80df1b1200c25a8cb5117b61852249c2d709253626564800e9b0f215443c8985108936161ac846c99af1f4424887ce90cb068414a449b90ca126c3ee4a6f90460bd4406434794de335c1a34d83845a089c1064cd78656189c6a28895058e138c0988cd69b030a744024d7f83b2189a6a1c80f049e350a6bec54f1af223a43834d7b90aa203414d87de882f154c34284169af3153c23c4347868e35de2d2896c9aeb35140ec8d738c46189c1e1868c94df16945374d579aae35046a988569ae3134c31084150d19220600583c5110135be28480309adb110c42a4d6b84a22dd26b4c2350e0d359e444826b1a7a116a6b2c157001d358625084890fa129be1a38d6109a63574098896d001a29bc0204d6380ba003a4dec58513792cc6411880d10f22cc43fb4d61868e25b4175800b110322042714d5f90aa220c6a0c4430912116a440c0fb025203921a3c5a5068d145628a8880868f0d1c1758627058e13821a3c5a5068d29165228040868f0d1c6a04825904a09441384d4185d635046ae804114de136a6aec2350c41356e020840d17f93566240847909661fca61bc3db186d355e410804f11093556411804f110d354e02788149aa3211c24388569a9f34f440a8a570f95353601f830e9a770a744074d3586ae250a699c371001d027e02d809e8b53125c42543e1911a20d21cec39d07c20d321a3cd35001a34ec69985a91a92352c02080e1026213741de81e1068e188c2f886030d19352e11881db83b6055a6a4c3071a8f0c240204d339a6634ee2d28d3a9a8b08d411686229a871fe444282a50ff221ec467880e9a7700341a582eb005a34ec6a0c1310252137269dc0091a7534fe13588229087223c4218853091a21924a8c25112a134d62d28d3490a3110c4284d3d8886205269acd35007a0bac004800d069600b469dc0e509c11c7e124871f0d6134e644388550a46219a69bc8610a46213a28ac7f910e6145443d4d358b4a34ce1758bf69a6313dc42f4d2f9a5e121424587d49a5f212c24d87d09a5b1b6c27b882c9a5716941a54d2985ca00c2693c89b0501349601883bd14e1348e0968127059d348643c84ed10b5347e2e78c1c85e70bc417988968157046c0554c6591da2b542318c6508b5342635886ab044607e4302824892d310ec4b44cff88961474247846c8be716fc2e485f3034533ce04b8480994b02440204bd58e76005253ec62d140d29ce11586e30c45032e2f985c0818f031c065470585d60eaa380c30d0a961c32145c28b0aae3294382870114fa068414a8bd508ee29ca652c28b0aae156433f8c3d987a1c22145cca50516347a652cd07194a0c2c1868ae4994b341c38685bd19490a2e145870d1a120c4c688848085170c2c186870319fe2b940078cf30516172268fc93d187e1c2a68ec75f01992f7633e8bdc9a370c340204d19832a0a4a689c2ad1a25345e2a48b6e99e701041b88cf2812b0c3404a82949a2b066447a4d13861a023c1494d1186ea003a684c09b19e92f565ea8ca519ea34240074bd5861a2f52687c3771a1b0c0418180409a1730ec2e24d0986ea1722471c4150262238a683c099090134163418681008119e633b86790081340e35986ab040a09223b7c76f0e8534061e281e299ff)))) (q (q (ReplayFast.packedGroup 6 0x3c47383c31b550cde6028d3909ca26da13fc0130c2e06ac16285cb04fe27941908a6f05ea0bdc40488070ffe2d5432c82d716ca26ec24e8b750a021bdc1eb8a910e8628241fa873d16550c8637c8b07157909fe16289e50026185c0d585cb1046204c40e881f0ff6196414e86f70c6a284c37c8c0b1702127413f850109fe1d1c45b877f0ee608ec34c427f8c6a196456a86df0db60b7c31983370e8628241fa872f0b660c841c540d989220d5c13f8a348027004c41c408581b2137a009c2c50c8218140098085110503a639b87a507190216410825105ae1fd411e82bb13961be2009c2c50c822f0c30186050b9613040098811010a03a443c87f105ae26ec11e82a50df21bec491874c81d309e426083550fee1fa43f582d713760944580842b0cae188c0e680ab057e1bd459180e913f21d84089442b86ae1be44a985b905ee0be420fc58d03110d5620f86570cc6199431181cd047a1bec12882a5153202ac15d82c1108a215416a811706ae12443d788b8827305545ca40ab85ae094415d4085898210ac32b8623039a021443c82d714b902162158a810cc602143fb87e305ae0bd45a28a5e810b2a044f2823d05760b5c598401389821194042887910461fdc4228d3f02720a942b08b3117521f7c25380130df21bec49186650eaa2ebc0554085810a0d5440e82d704a209ac5d48b750fb10d56042835504d614ec5d48753083e195c31083c503f6341c240809b1b16003a3a9c7c905ae35aa20fc23d0df10d5613c881306aa195c33286230c420f140fd849d119e146c29d86fb103236c42b4841f0dbe043c3a948cf9a0e1204007809b19c50d563f282a510261bdc37c83550eb736c46dd4355823a1194260856117521f2c253801303621d541fa8355071d06c60bf81b0810b1d6c042881c8eb709ac29d842b0cae18840fd8479090212b43f987459616137a215c6f9114608f43f1408593ca2a0423287e50ff606044678b81050a0bec03b842b0cae198c3108745078a07ec3ad847d121212046c5853b001e12fc02180a3010910ae03b86f7120616e21c6c38d071e0f342154d438a6a1bfa2d1c5a303490b162d082c4984f356c4694a658aa6324a162c6c300e60b146a18d39001e309c5324d4397ee078463a83bd0786188c0b780310d1a036c6a28dca984f2ecc6138d4502620102613cbb31b820f1426983bd1b9a309a532c0e3152e234c2718d751a8a0ef41e1803114ca010269cc3c5065e18842098dc098eb2fdc0f081570786188c119868c98270f140074b7786ce0cba5a8cba90f992a5e07188d3159e0b2c2718877020e0f7428c471f81c2169656788fb05950e8e2bf83a30af90b16302860317860e84162804110f6211c2d2851b0a8215444348857156a32aa2d2cbc30742010407085a516ee137c1658acf020e34922d2c2ef0606350a162c5a50c06181428d8a9703b22d442a08551147a210c1628d6d1b0d0b1616883a117861b7c37b84e50cae0b141de843d0e3d2d465e183a100812a5e55d86228b4b169441a4a65825a041402e4a61888626fa2d2c3a11786180c30285cb0b4a2984447804101c2137c43b81d9159e304c3114a618082042c07084df09c613941de83c514c221e43fb884510aa357c1ab898f08862eec56a833300be361c1a98077153a017469c85b9001e019432b8ac894c3139407086df05a2333416682ef03b21bec41488770a4620b252dc87719d522761bd847890ef14146b745a58c060dc45e183a10082038427181fb08f20f6e2408091097d0e866a2834886e32f0c1b882ef1a8a1be40208657025a18841cfc1fb09010dc61a4804101c22ddc0628acf1a490d263398c5a868f00bc63a41e38932374a0eac20705d9074627180e303aa07440078371073901ce1ed83e7034a078c1a381a500e6285c1a4439d808203842714349834a0f6c1a483e70b4a0d342ff8507073a2984194850d00e60cac2718ca10016039448483a0873b0f6c1a488c50b4a2a5a1a4c1a500e60f6c1f384e50b4a0d2452d8a6100160cac27180fb194203944848b5106620d342ff8d56834b069435f839c834b0f6c039839d068e22742d282eb07b60f9c1a58073073a138c286800b10ee039401e8dc10b4a0f6c1f38073073a21dc2838349069a0e7c23c84e5069a18340d248778b4a0bac1ed839d1afe23121cec5a500e60d1c1ce8a65146e317a1cec5a507b60f9c1a5800b069a0e7c1ce82eb069201cc27283470662172c62f84e30a1229944058a5b01ca047c2c087191b7a21da54bc2eb1afd29961ed83e70b4a0d2c0398c5f0a120bac271800b069a0e7c1ce8a5b01ca00f408f858114b2370252dc3db07ce1694175807318be14246bf8030912b299441c480b925615cc6bc41e38bde17ec1a6407380e60f6c26981e31016153c2a688950bf6370244ac3db07ce16941a6480b80e61afc405834700e628dc1ed84d507ce13941988519020e0b2c54b480b83c601cc1ed83e70b4a202c52d834d0bf635c2405c3db09a6366c6ec41e380e60f6c1f386010c120d32039cd77001a002c1ed84d30a360f9c1a3889511662ecc6cd8dd91bb601042aa812f024a37740f1802b0a3201cc6e085a5069a17fc1d0c4e5034b0cc46b3407383c600ac33686c3069a01cc1cf83a10c1a02e40d28295101537760ec8031020e28f26bbcd7707b5) (q (ReplayFast.packedGroup 6 0x81c5ac4393872e11e21b8c6b1163e189212dc25d04b61ca2002c00510710d8e64e80db043708b41654147955e1af203cc73b0f45001641a807907da0014009821b105e20c430683630b96051c1b1853b0a7a150437d804114ce0dc4177819517ad0dc650289f910510d8e37b86fb0cae0bbc2808a390ad509b666d86f0843701e41f68005002620bc41885cb0c1a086c22c814783c61bec4a5858510222c8c0a38abd104d051e41e8363067e051a03cc0791069051e35e8b670b3901e600983ed000a20bc28d860d0b9601e40a385cb0c1a01e428d826d043634da136c51b0436172c306826c86c7094440c426d8b0a199441386f90b66307469a821d109626043be816914b9086e32185070e3618f43788bc309be03e401881fd117e1a7c339857f023f047c020414789060e4c42185070e3618f43528579027e04f434f8433006201040e98cb680f3146c44e8465028e210419f837110c2149c10d86b70b0e117c22d8563139e0d8c03c8796843714a4293833f0a3623cc40e86430d1e260445a81f504361be45918ab31411086e28d86570dea3364107821b04da301426f84db077a0f0c5ed804084db139422d84630d7609b415d41478a36161444e846509820dc441386650df216cc60e811d043a0ff43aa833f130222d40a381f5112e2ba46144665904e16142008665105a14a44c088b503ea297444b4abd8b0a260445a81f514bb2acc2c2833f130228265b3845a88b3190c2e988cf05c6091c22c43718c86141c38d8da30de2301426f837b01f212041b88ca0913b120c0f185071b46301444e4a058c1a209a31ec4390c79272e3158b64935b0cfc63248c788c6116c03788c688b3076422c47ed97861fb40204883801a34023f6c6731b151fae4dd88188f4b05b40eb820c8f4700541c8478b878a07fa30aca97191a01022e9c3c517860e841ce456b805a34922b2c0db09c511661068c0302da003a002c005106910de0718a97122e0b3c2a8842983be01021f6c0130d890596331835b0b6505761e28b76814f09ec35e40059062029c0098615000a20bc321807307da0e0c34785cb02ba05943f684990fda161437b894b0df61994177842909ea13e42b5826b03ca1f9401882e5199905960ae85cb07061bdc332816487db190c1de84370a160fb20b2c94b0b0a1a3c4168499085213d427c856b0ba605940fb8b1908b22a0c13b44298ad2159c5d7874b0f4610a41a083d10b3114066668a391a51057632185070e3610ec44186f10a8214f466986b10c46088c1018248800b004c41787e70026185405385cb157a16144a586fb106e00143c58828800b252c2e5838308ca0012053c0130c2a146c4d685011106029c479826b1039029e28d8883014e23cc13587e4814f0a942e58abd0b0a146c44183830f4a008c01381e50ba605940f88b1903660cec3f585270a5212640ae874b08921ce400b806308ba159435e804d014d1fae13588cf10311e962e585850a36220c32183830f4a09ac40c87eb119e195c64d47f194722312280c501106118f6322807314b914063f38a05135a004c30a85cb157a16141c1868f0a02219c29385290f4a009c2e981650b3a0cec31e4501964228242e58abd070613043d289cb124614023d2cabd0b0a148c29385290fe21e943a74a058026185450289ac957b05fc3328c1c953b0f5c2cc4a9996a21ff2537c1d90061297632283bd0a0a0fb2504c63716fe331a502c8370b9613042b08b211396248c2c287b518420e0c280c501000b16143da8b2102ce201c2ce88b70e7e1d0c19d8797000a2aa45d2872e939716143da8c210dea04742d983fd0a021d524d6c51b00261854362888311e6240e135881a91e7190c46781d905c622cc601800f141a2f0c1d082cd02520102467c8c519d5220e32185070e3610ec37883a30af203fc25b84df023e0502410c3bd07d9201e16f8c108f4b1e64002456b805222dc3d2889708522ebc2b541a58b960cc44d681a48f1726642448bc108860464026846d04fa00e444c878b04b60bfa280c5350912225c45b817d8a0205f23f8c52915ed05f65b586de800b00140be835d0b6d1ed61a086370b3118f6152874b0f6a18f40118cc904aa05723f5c167054a167419d8adf16a616cc2da86f70df20ff408e877d153a2ba45d247e9823e1f8e07a81408f9310ec25485788ea702641b3800e8e9b10e401840138d86004a235c54109bd004e0098838866f140427f873e8027004c41a432189c603ec32442c58116003a13fc58b0b65004e162801304fe181c6aa804f0b960e0c30383211b6a168c40e86590dee146c31a86f905de16842d383370732354c4c58489103210ac14a8077140a11ac1de83c31b7613942808da50082083c27f8a0888d737044dc84e3007a1424638442b972a04e40cd8d7287331d341aac481073211ea190cdb513ca2a04027881d0fca1fec32c88dd0302302c5c086f70b160a142dc846b07fa23ca13fc013058a168c30b827f06aa16842d38d390c2e172c19082ef03761d3456581ab04f210ac19082ef0dee146c4dd84e509b62ed426f83bd1b26027a3a6c0990136003c6d583c31766239a215c879108a21fc42a8659160210aa190c25106410e3607d84e286ab168c2e58813103a207c32c85a10b4e34e424e86f90dee0bbc28d81bb00ee28d440a80990136) (ReplayFast.packedGroup 6 0x135e4118855192220320f9c0f7000a1a141e181f30f860fb61f584da83e70f0c00286850c4105d64cd885481ef20d407b800502ea1b0c0f985530aaa135c02041f381ee05d4002866f0c822fd42e986231786078402081d386122a5c007417581ee1b0c00285010a7e03dc30181d30cde19040ba81f31b59074e002850101ee180c30286a10d3a14fc2a7888f0aaa154c28d86230c42362c1e2800f008601040e9882710520fb46e282b501ce2c42280c0f70d8600145d5800505aa001435087190d3a0bbc31181cd106e36ec0558db089af0e8451d80db11850e361e1842d071a229a269c6431a89119e38882d4888319f4384442d94762f0a214c30519e10fb640e8815102634f44c243a586161c221cdc54f025a04a4271837186aa0e7a07bc00501ee1a841b88a3b01b6230c3378cbf0e0d0e66183839394f2003a1b8c0f70c8618ac173c83703fb2d9440840e594c603920f9c2d50aa610f20bac02d005e371207bc0050cde07f407b860d02ea0b542a98555008209143588371087a074c0f942d58cde1c1a0bac0050cde07f40ba42b5934221e2120c3c51b9d07f600287110d8905d629f870681ef001433780f702ea1b1446288cb0c46325c3f68ca882eb03dc0028dc501b600140ba85550aa619bc214862283e700b46e24175800a2eac48a8d4881ef0014337802b01ee1c4453287070e1215540ba84d30de207f445f41759aba010207bc00503e619bc564817505d203dc53287070e1215546c1804081ef001407b834703e60ba43378ac902ea1a9c0e98cbf1756325452241f3800a19bc64d41dd8a9e1c1a0dac08d001d03de3378b8c818b18bc39f8be304e62aa42cb845e81432a2c4cb408b80ce22b2009c62f118d001641c8005002620ba02dc58511d622b42cc405788861e52002c8350b9603dc02b87d9000a21d41f6805b018a06d4430864d054e21d40368be30116028440e41b58c9a039c3ec862b0dae13042b082a700da12840da86b70d7216520dac8ab0b3205a40f940f78b96004c002861307da016c31581ab0c9a039c07b81b5000a0fb402b805b0b0a172c062864d03ba028646080a0836b0014009861107da015c02d862b0c9a039c1c185cb0ac2090432c88eb198e1a544a28169079a06d2120c5610dae172c26087db11d6331c0b484a103e70d0445680290ac62b520dac3f1035d031632788c480b7016c418408b854e09445168a8d00d22da45ba89ab03e62b6202dc013000a18441f6805700e6031402d81b5077a022c41041b584821c8c37882d11066336c32c87cd1ad6206440a85230369090612082d119b61f346b588108483161412088330cb2251437b88110f2a119c41442419a7236945da821196b201020eec7db10c6207c15384a100da094435e814704e2111c224816102d20b5439788ad0e8613d4231405b80260014308807302ba0fb4062805703ba1c8c3788833137219641de8da719b6244c02d41b58f9606d4036882480b7137c1aa805b17cd0776039815d0c7a14ec2548da509be1f8c1c940c580ae031427287cd133620a20dac2a70f9505660ec8c02818b015c00980050c22135c4198659018a0e94500817b122600141f6850100261844039815d0a1a2314309839904820ad2062c005018a15342698dc0818b00140098611018a0e6c23c40c58026001430883ed1066141c2858945018a0d3c50a844081f3038c007408b885a370202bc83507da015c3768005036a056402b808b00261844309801b07da2ed44dc83bd19b620c40ee8b0304220b9c07f80f9020623ec5208a1f025e12c42ae4211840e080c0e141dd8cb21a7a0dac05707da1bb400980050c2212dc0ac80570116184c00d83ed00e618f466d88310cb206d4173813f02061a7c06041b58cb2080c1038a0102f61bf20acc0051065015e04583ed000a015c39186f10c56193407388331062004c00286130356172c07bc5850cb2166c66386970d2a28040f68211079a1d02050c0db147e327202bc08b07da004c00286110c2620cc05080570c5620c400980050c2212dc309801b0cb2172c34a8419018b172c2c28659034a24c202bc0c5027e00b425b801b00e634e46d18da501ee015c15688310cb2199202bc0bf01820104038805703ba368207bc3630081031632680731a72368c4dc83bd00623694120820d03a60102050c013000a184c1f6808b0c2212dc00d85cb02b228840da81bf0efa00ac0bb80a10c5623ac41840a1827e030407b802b0c46189c062840f0d1a019429d88e3166602823bec1590c9a22cc4dc8bb5196e0ef432b868d00622d646a281e502da0a3400783e113ca010c4fd881d0ff616144758ccb0b3a0cec509872e81170fb400980050c22184c46284d701160b8c101877d055a2b2c332477d8036070c4198b031061022e26b800507da2314327850d00261844309801b0a022b2c12087a5041a022c37ec1c30d3f0ab4332408b800a0fb428088c50c9e01cc69c85070026184430985cb02f6003c11581a91ae20e6404581bb05de307469b86fc8483193c3c68241196e189c207868c8a032314327850b1aea140226bc00507da2314327850d0026184c51081b5037e081c65b86270cae103c26b868d059a3514146866593f6204231ec43510410e4e1c9857a8b0f109c431457f8f8e30ac007456b8052158e3d4850288b3))) (q (ReplayFast.packedGroup 6 0x1bb62a78cb287331a1c1cc46e784a2363234fc881180912362468cc48c7b10ec63641a183422b9230bc53f16dd0cae1958bea8c23082c55246018e7e2b6439485251b0913e603784f916e1060e32e81830b69169e4a3882e8b471d6c41145a18c822f0a0dcc6bf0371165623d8c7f0901161e1a78bcc8a0312bc23d875308f1135e35a8a49087906e636081b8892f1c1c3858a650cfa0dc2243c4bb1911109e25c82b30da91076072870c87b7040409943a38e3a10ec20e86d4837306e45a441f38fb2121c420833f123106e641781f307460bc438e809507b612ac23d81b90876107621385810af20404090814087b70bc41d1809507b60abc158849710361f943e582a3102612d420e449787460f6c16b82af04f2125c3db8b4b0fdd125e1d183db05620bc404a8497083a0e6a24bc3a307b60bc425a82b107350f6e418882f07b620a2213c71d087625a42bc80b518dd107638e843b0b0215e40808877028200f457d86470d690f6e4f2863c85470a8c5f043a385e2025438e86d5097212ac25a882f073720a43e68b05104d0e5e12b87fc86e312bc0208129025a0e7c2714355906220dc419882f084e20e2190c86710be21842c3886885e320b441b82e989ee36ea09cc4e502710ad641389c90f99093642a89870fbd04e66dd8836812b025435f80950d8204e2106cd8f106504e609c8837105e07ce4198d8f102106fe26f84db03f635620bac1750fbd06ee1f58654827320c409c80950c0221c42c28609104606ec0dc805710a906ee09c80951046255c305826a82730254300882f012a18240dd81b9027220420a8c151001d06ee0dd809512ae182c30485cb04d61f9440c8db110262c842c287b5092e26b20ddc0950c02255c3058902837312ac496847903f605320b6ccd70642053626d8cb109c5025604a8834811701bc045411f93561f3207bcbc11051039601e8d4c81bf0c2c3864095812a03dc06f86c30c25037e04a86c3012a03dc002861101be1c4c28383a316de1a14343811f09bd037e00280e50d0e1a1404a814d09be301426d83bd0c36187c0208c9701be1b9c38540df81aa037c018816d001d053604a80050d0e1a1407b85cb09ca231437281e5037e06e40a686571036207440f8819151e01043fd84990216347c0c281870b662bdc20e83fd0acd06e668d870a81cb025400287070e1a1b943718b4309be30144538c97077a26f46c580e482bb0f4c54e414d905e20c409cc8290b0a015a04bc413081e0cbc007409582ba02542d180f7000a172c0a68617037216842d381bb0d0e025c41b86870cae010403281e5049a0ba4106861f0272136c28084e309ca2204093829513ca20a46c886db0c661b7c540883105ae122415a41b98d0a0f0c0d3c1f310ee136a0a6c09502ba168c00285cb0356181c2d081a70376195c34381b910f2208c4228041093a019417881e506fe21543d8835712a614043d785b90b1a162c30f817b1b2a003c02187290e4e053439f41b9800a06ec34380950b42069c303815d0b46010403282f106fe1ec4280861f06aa137c06f81b886ab13946dd42f1873624ac17881fb09c6136c09383218ae624b2178c48110162ca20ddc005012a16840d3815d0e1a18846a283bd078a20dc002870d00820e6c5ed8065025a137c56484e5001e26ec02e881500be2dc20d3c6851499019643b806509b505761cb8657012a168c07b80050b961a1434381bb0c0e169c04b88890642069c42a88791046219c02087f70216057422182a513ca2034598818111ba0bc4142807f09ad069e44486870d0a195c6cf804102ba069c1aa84e509b6137c30f80df1ac90d5654089e51b221fac36f86db07b607dc31989bb056b1f943fd8b5317822dac15a415d861a33ea04bc15d06aa010409380970136003c27181a70c3e055a190cc05068e0c8215acb0d0e8506ee1cb80050d0e1a1432b809501ee172c30b81ab03c60dc42ca8855056a21e40208845101a28d418681ba8b2b0e5c00286850d0e03dc2ca804087b72be440e437187b601041a384db09be049c1b841bb80ee06ea2cac7251b761a7c38543db800a01041cd832106f60f6c6dc4321878a3014190888289af162c2c6872b11322c6c23642b5908a21e442a835710fe219c21284a31776020403e807f138a0e3c15a8333002a148444d87390b6e1634394439781ee278400241f3878607fa04ac005012a07cc43c88710b0a1c1c0df8685072e135a0f9c00501ee02540f98685037e0e5c2ca88308c7b110c4a341bf837e1c2a1cbc70b046a346a0f9c0950e0e00120ebc3c30f8506fe11a839b11d232d40204095906e20c4002863d03e603dc3088613072e1c0c32b86ed0b2a025441741a597d214e204ac6870cae172c2c28c1d034a16cc0bd834f0f62010414681bb012a06fc00781570c3e075c43b8dae8ddb172c2548d79069e1a764a1882e8b2b20bc2c28594872f001431e81f301ee1c341cb869c8d4f048c09680be8d3b1c3441785850d3a010418585959022363c2ca469d8d3a1a7e2728c94872f03dc308800509520e6c1aa8d7900820e5c185869f09ca270a34fc4df0af6328409f87f28d3b1b6c31688328c7b03dc39246058c62166c0f686968ba7363c698459590a2321c4044563877a23320dcc00f05d205b60b6815703721e92280c4e31b1221f2034c06914ed) (q (ReplayFast.packedGroup 6 0x21c2368c54103b91ad654b803f08d6003c0edc1db0d6705cc3fc81d48d1b26741674649849207e410182c882ef08240bb45d7844e1aca2cac1d90c92189a28ac87b10ae2ad46a88985108d0e7617781d70cae1be41ce449790ee05645068096840f234c26d8da319d6025c02086fd16b2081c63a446b878a301443b86111afd025e00783c5180a14141a687c30f62025c1bf439d90f6215c42385d110e50dc6158899c842335d40ec8611059907760e280e1152e372c00741c5807600f41ce410381c20c0c567887708d502ee08180bb0a9e06e435f81c508b21c5424b8d7d0e1507162a786bf038a145436581dd0e160c1c18288e904220dc228ac03d03a5116601e87de8423103c10843e580da09d20d4c2330c5102ee08181a90372146c35f83e50aa202ec22c8d2d1b7618ac6d888950156073466a862288b3299c44343e583520f940b8436381260ac41b143e58d7e040c0d481b90aa215341578041032a0a340208837056a3512122c245032a07221b1c8131535086e10d82cc86431f9402041bf86020d220ddc6b50d5608a412441a9820602ec0df84af0d7e06a42a68551064220da0d4c363189a06ea0c8c4af055e06a40c88151189a25d2108cd5909c506fe36080bb0d7e040c0df854d0aa20844418432180820e8415ac62b1a590846413882f0fc601020dfc363037d070e15a882e832306a4157890709021654147819109c60c0c49980e31a6506fe2b281bb8fbe01020d4c2af02a2376a05dc1a9017606e428d8d99107106a60d480bb02e106a635f8721020602ec0dc85510a9a0abc3608157008206541488093003e0a341168227046a351431481c3041213640dd417184d620420abc2af142105461808c5c81ff05c42d540bb81761b045a486d70642040c07f84af02a2055c00781bf0422054423d8c4d0352024402083e50fb6136c30e84de87cb31d45ac820702f106fe08184af08b21f6c1f2847b189a136c26f809b0d1903fe05d86c116921b5c1908103103e175c07f800f0da206fc108c54d0aa201046458210837f040c4108c750a2a05e41a381be90431f6c26f84db01c20f0c346c61d008114560f0842b17ee188c14683c3046a1a3207fc1030d822d242eb80bb0dae10dc071891706f6343428a80ff0a36125207fc10301c6245c0df8cf301fd207e3608b490dae0c840818157103e208a1f2c54d0aa237240dec20902f1063e23c81fb09b5055e3608b490bae040a05dcb490dae1c843608103017612bc5118a11055e175c0a8800f03c206a42a685510082063c6ca8157042219541f283e9037908466a28dd0835311ec62687df0139054621b80e3122e2084071891711a61f7c07fca530fb6084205dcb490d821b5c19081030176007c2eb81a901fe1b443678c8b03c2002463a8bf70c4605441e1868d0aff08a40e440ff8012040c07f87db0afe06fc2a6855106f629a22bfc1e1055e15fc0c88d0d1b2a153467541a9801e208c21b80e3122e1b443678d0d035228846618c028baf1b5c1e285d70fb630142708ddb01b6077c314823505920bb610582ec9047003c21b80e3122e0dec23c88218aa201040ef8d451806203610581ba81772d2436b86c10642040c25982b30176203440fcc8b01ff07845fb8623078607ec34682351ba211e205dc3c50bae1f6c60284e11676376c02c80ff017611dc3d883e906992036406800e88b3040c2eb881f03c231d45fb862302f20f0c22c868c903f003c2808ddb060210da40dc6eb19b60ef45fe481392660a42406c08d01c611f448b837a90170f0c27048098732074c02041bb8caa06ec46f45d7878a26e469c8d9b1ae2317a13fc5d7173d06ce1ac827e802f1ce439f801702c606ca3fcc0db059d1fde184870a82071b0408147ef8c662b0a081c6bf0205074e18481d287330e6407188c283a703846e5803b0aaa074c1cec3c507390e6634381df07320f143144103906e040c63347db868e06ea3ecc3070d0e316a02eca3d159e316402e46c7851e315c14a442d8df61bdc177865714f10936045826e820720a435f87d90206101c208840d0d8e1edc2168bc301b618ac27084e51a5a219c43c8cd1049a25fc42284bb0c120e9c19889ee8fb3040c36387b70acb0f0c2b2842c82071f6435f86c70f6e1fbc2ae8a3d025604bc0988a53059e2b3c27082ed020601743ed47ef8d8e1edc3f5c6bf0fbe01041b1c3a10c8e28ec6758a5306c51f8e3f1897e81ff050c07f83628fcb21cc43d87f9135e1f8e31583a08fbf00ec07084df09c60f745298519059a041430a87db878a078400747d98d8e1edc695871514ca32f44ab41a98396071c11281a88f8f0c2c22047b780ae20d23dac2ad1a31134e2698bdc80af015c418858515fd015e02b88108f5f12d4575405780ae20a23d4c71d0c1210ec4b244418e2a11023d3c45504e11e8e3208d448efb2b5402d475b950e129c45b8ab300df01bc22e44a78c6205a447542db96aa0b6a06cc5db01b102a625380a88ea715843d34723888a33b22acc67f03ba2f7c49e87070ab21c8a393c67f0e2e1c1c29f85490e1204c4391c9330b92010411686291a8a0f7c65347038506020403f8d26818b18c406240a1890a028202acae900a918560718614847b1bcc11e461d8c3a31e20e2cc4303891bf60f088bc8847121421141838b1a060a1c6c5530719) (ReplayFast.packedGroup 6 0xd261118622864319fc19083c506f23064499822b17be1a84311432181c629641168bde85db1c3410881fe855f0da41d342118d121072105c67511c108261858cde840f010461d857e832f1a0c0cb41d78d02075a0edc199055e31044ff41d182060cb40ba41a7878a239a071c6830c51017602e80e30aaa0c2438f40e380ba038c2a983990081038e02e8057037a038c0d380410d9224ea071c05700ba06f40718915008106f61838ca2834f069c020820700ad069e02e8057001e069c0dcc1ff194601020d3c68906e616fa04fc72700ad01964bc804080bb019402b805d0bea01cc04f89790372010204fc05700ca01742fa80730d7e19b40c78d2501b6027c2a081bc813f07fc0d3804080e7104420a85be80bb1afc02b8065013e01743608073037303840988dca80e70744020405d80ae027c03281b90bde076c0e8804101c2017400783c516761f6c31080730b761ec20edc057037217bc04f80651bae07465b0868303be18a426c880d043506e60dc809f00ca015c0e8855d02ea07fc21b8d1083a306e403280e1037b04c402e800f078a2cec52982ca80bb04bc098805c8373015c04f80650a8207fc6eb81a78d06077c314894d1825067611482250b810646115822f0b81027e35f8057040e015c0328411082a2a4c206853d007e00f452187c30fb60fa461381db001d01960328057013e0f0c34081a6813f019402b809f0cda296c0c7c1d90c8e188a04fc06500ae027c0c785fb0d7e064452d86c90d9e0f8c0918041033a08245b0419183ba06420c7c09f03c2019435f805714b600ac0c782ef03fe03840dc82cc831f07740e882090339027e02b81bd0bf617bc03286bf013e296c21f820b031e234c0ac80410c222d820c7c18f001e0f143e1420b94b600ac35f803b038a1b440078615024601d436484b90b0106f603286bf00ae027c52d81bd03fe2a5c0e8800f0c960f1402086830f8506f603286bf14b600ac0ec81c50da2003c1778159037322fc32b819f8df220e2032c057037a17d40dc821112f2082c01e8065033e0c5a14dc02d14a10906433848510a9084602b81bd0bea082c33b81030b7e138c1b980f884171fac0de42078786082a0dec6bf040e06f2105c68111c9081e02b86c114860f0c3ed84da837b015c10385ef0bfa082c35f80570fbe01040ce81bd16c1082e10380570bde1afc0dc820b01c60b1c0078c050fb622ca105c0570bde1afc0dc84e309be0f741e287db0a3235140828615001d081e35f81b900ae11640ffc175126623a42e041b980ae06e42fa820712c607fa103c1b90d7e2a5c02b85f503fe00f401f867700ca259c2df8373001e064c0aa8a1d059e036c2fa864905da27c20ffc0570bea07fc4bc871f008107fe35f8057152e074451d800f01b624120edc373113d07563408966837306e4360805703b606e40ea805683b7290c3f887da83ab234c3408c05072506e635f86c103721f6c0ea41b98d7e06e20eac05703a307740dfcb61008106e654b805703ba3014007819194f2063e341804082eb171461d85be8207103c20585be80cb170420985c480af015c05d853f0e2e1c1c0dc8a370d0a352202bc0bb00ca015c29d81b880cb02ec032853b095611ec360818f020618241d1410380ca02ec255853b031e313423d81bf0082064436086bf02062e4c04f8a5b02ea35d20dfc0e1025a16920c8c6bf0a02064404d8d0d1b9205cc35982c8831f02ec032853b0eda07ec27180e10956063c43b81d10a121f8c05d80650a761db40fd84e301c212ac0c78877037e23a40ff41bf8d7e040e29d810280cb02ec0ea85410a7a146c03286c1037e3764190891f069106fe0df80bb03aa150429e851b00ca025c020834905de1bec14d41bf8176075403281bf1bb1075603286bf0176159452d81d90c8e0e843118657107201044e881dc812f1c74305842680cb02ec03286c10a821afc29e804103b6077c04b82410fc22e4c0ea409785920b3c06d84d509b20bb410840658d821afc05d8097013e040c03287e1046a075632a817584161f0c30e821a8207027c2d28a9701b6333423582ed03aa31d4007409f805e14146754097817605d404b8d0d1b46139443b89b71ae9025e05d86bf0206025c2d280db00b2027c1038da30786141443b8ccd05da35fa103c04103be316c1648c3b0d6905d605d86bf0206025c25a86c1040e34342178da30786139428288770f8635d4474862b0dfa183c1d7801b02e9081e35f80bb0206025c36085a500b2027c37e862b08560a541b8828c813f12d430782af013e1b541478da30aee121c4ce4097812e146c24a851483b70c0462d81df1876253414a828d0562295204bc0bb0d7e1b0424b809706fa0dfc1ce8c04812f1f9404b824100ca1f841a681df0caa082410587b11a96300c0074097952e1b4404b8207141a29e41ce8c3b03b51f963f2824100ca1f841a681df0caa082410587b11806365a3f2ca970da2025c10381e114f221dc1ce8c3b1b29125e05d86bf0d82040c103850910ee07641ce8d0d092e2a5c17681d508d636821cec87703b21424282839d0786125c17686268fc7335451d86248baf2e4c2eb8316848314141de8dc7172631a418b421197fa09046e14065862e15040708b79042201923f0cd451aea0c5c43b854119d50a6e42b880f05361f8237ec879189e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff40058713101201540898077106e204412b812700821a1c50582ef111a0a0a093c00b0a7e049c3a24113801614fc49688ff095215cc602837a80ab20dc02a87fc81931eac3a8875f0d7a162c2c68729162e044c58780c90349015641488111062110c24482570d7a2d540a681db0b161634394807f177601545f48240839b002c3898809049a14fc50b82ef0cfe20440fe862b0c460734055424d80161c4c41b42418b620bcc143406980d2010211bc3050e1508463cf81d714c1076e3198b7c83af046c29c41d38a0e325a0e2c00b0a7e185c11a870a827335a449540698aaa279a021c67d0749002e03486c100d2010c02b867f0e0e285c105813900ba002c0e98b2718c6071426f847b03ae1b4c2e041c580d20174005804300ae285c33f81390416074c59381c50bf6170426f81d7868e1f6c56b862283a7039c1e18a4307da075a0e2c0690086015c33f870700ba285c34f81c506f21b242df41c580ba084402b41bd865a0de20dcc5fd03b504e635f806980d220d2042c6530d5d01a60428069008604e434285a113c1061e2f685be82731b14042c6c300d2021402188db078606e4376834f06d606f2034c0430016010403481d3038a04a409c84de8217128424c87d480d31b0c0218085001601040348241025a23fc1a7846710da042c32b82da8217010c005804105da01a636180851416195c021824108ce002c020886d00d2026c47f834f052a05ec2dc883080d30904021846710da0214505870b04b2195c005824d0082042c1908cf30dda242423c83c518c20bac03b8091024e003c25f82a109be27941a688c50dd607943d2882d1066204411b869910621ff4142818700d21f32190c2410086119c43680851416195c1a782db8d3a20c212cc61b16810906021800b010a010450b82410ab106f641681bd10650936467864f03b20b8c60188b31a8e2834007415f849a116a0acc0cf02920afa0a6cb55066e0b6a042c08502b20bc204ac15503450216042868500860f0c5a18706810b20a436180850016346c021846700160214073886d02b2057c04a870b06b60c841c08259105e195c23385d1183a05ec14a808f097a053463082eb074e209a1adc0430016039c41843218dca30120afc0430016346c38640e79a36285a042c6c30086119c0af867f10da22240ac86570ffa110c41680e71022095c4198831105e021450981b3183a061c46b8585150e225c302805482bf057c021800b02b20c3c176c70704831b9464b41dd860a2ec40ee804082b3056402182410d0a0e344f0424184820c2412cc00b008109060ac8043038b1c345cd870a83731a140dc870682b30904342800b1a8e010c005870b008207140708dcb001e233c40d81588483010c0058707072601040dcc3c3114a233c37481d90c49069e06782be810b0d6c04240cb8332032a042c521168d002e00580570086017401d868b19461c1c18586c905d9002e41a80430732021434380df0482002c4148a0b05de1c1c0dc8095044e00ec01f85a3106e34b431587ed1aba1abc0d38b1f072a01dc04682a1072e0a0c3fe41b983721a846a2424180861a1c4f0808580860e643438707010a00ec01f86e31b1502160d386870e1a1c1c11680851a89069e01d81a7001d06f641385e1105d002e00582f100860c1c0de867d0e1906f60058043060e33ea073c52516f5002e361804301ce20cc23288890016110c1cc87b70086039c436820f0d0e037c4188811105a20bc2c288f70ffa095c221888d0eb6225c1798b9082bf010c38640e78cfa236203dcc610e09002e2328889041e00ec01f80430de616b465181bd0d161ecc118822d0886002c670882f105a20d441985df150e30641a7837908da14942908039112e1f0433581b90c4632dc2ff862b01ce1f9c34b8239116d002e005807b0b91021665b86e9010901ee19688e6808732fc2a783990d0e010c02b807b17be1c3c0af85a9074609042fd81911396188a0afc54f1052057c28d86870086015c03d8441105a20cc27b89a31526066e4da882e82bf010c03d805717be1c3c41b415b8bfa065a03dc0570d0e15542a9854f046208b40ff8c190c5217ec63940438a9e22241cc820f0a360c843db8043106220dc41684f710520f344fb835b083a263a021c4d30642010c361886c80870e642a783210f6e2224107851b04b209e418583dd105a20a44188443168e26641ad8251069e01dc0cd8427008601ec44b89df1132269c4d5815f156501ee4cc807709f22d1c1ad879f0886083c086807b166e1f343da87e7156222dc300873b02b62a22213c2971a322a0a021c44300862c54007845f06621ec21eec3991021096628d83990a9e1edc107825907ba20a43fe88310886266412b807f01022e7444c42599a7a207440a87fb08da11bc03f80811132163412c8bc08643153c444842706420d3c1eec54f07b90c8634385550aa6153c55b8a6d0641109e2a788890a36109c392842b17bd109e2a788890a36109c215c23118320d3c1e644278a9e22245ef88290d0e146c5a3834f14e6306220ec9990ad204340528b3887bb146c1e6cb4710510e8e40c848510290e762ff85c6837300ec01f81b886931a8c1a4439386121c320cdc30b03360a521bec01b17f10dc61e983cd0acd0d36309801d0755035660284db09be0ef406a8a3b17b5) (ReplayFast.packedGroup 6 0xac42a580c50a9208bc2c341f38e4e1bcc2558139096a12e4241856103e620ec3e8806d15c61b044b741f383e61c5c1ad41f38d8212ac3798139096a12e40f9883f10d620144f987d683e712d425c81f309561bcc09c84bd07e5161e3468cba899b013c408448f8bfa24fa237cd470e150f9e27680028573151c468421f8b6e087c2d940eb805a10e41f38ac4809b147427486df03ee123c225846f01d60de435e84cd021a013439f82b91a3915fe2798a328aef112c35e45738e3227ac2b2c0c50e0d101e5f28040861b093c5b1420b8a86151c020414f8cee053a104c5f50e2a082433a820b12221aac1868407008115761568c2c8ab711f423c809102e902361ba837701190f3e29a8c1486731cfc0e981690b3d01e64a58663172d009e01383d7079e0ce455f80788aaf0cfc2f1849d0d6e167445a816702d2058455487390e7e0f5c1e88463072201b400a4555853a093c5c045538cda115c0348ad6881b046437d416d881a05b21adc35b18910fce2c28c4a842b058429088ee831b10944c4869b07e608543a54035888a1334264818d019a00d41da454f89fe35041ea86da8a7f010c062870b0e0e0c3467745398a522ebc2b4400380062e8207ec2ad096203f2292c25500ce09ca290c6b70d76051a28ac71306b63144062870a86732bbc2cd859902c20ce21c3c34308c10e161c2838708b51406387870884b7003412d4349801620e2114c4a3129d0376114834881af19fc310400f81ae003a068c0d1001d027606e800e81330264007407180e2003a004c009013913ae120882a89b3128459644d58036224a269c85d10ce147442a44c1888a20aa25fc05f00ee02f21adcc51061a0d6a25ec71718920c24183835a895f14b441444a7832e07521bdc47b090212a41bd42af84360102125c44309122472112c345055d07560ea804081e7126422e40eb81d603cc1bc4205986a0c1438b870b0e12152c2a48c3a839704c40ff407b8396071c3c68225049608140178627194e01ea24dc4b301222f6224bc08f1219121e20e893888ef0dd42df446d8a8a1c1a235c5571925119e4168aa70f9911663428c448883064c47a443f902e2aac3e54437845a2cd40de80e288571c240988706884f1f343f382a3104d08ce11982250d59107625785fb06de2cfc20a82d4828305042df441798aa31444f1804082db04c40b640c58a92152c0204061894201b4153863100c2117c47c86bb0189018603682a717c6165c030827701e62d72204c12302420a520c5c5850b12062a19cc72b067222da202c681149d0f7e311862907be0f1a1fcc30117310fb601e803f06290c5e2e684a684cf099c2304129859a0b24094831687bb3014469800e83af01640eb43cd83c20b321e5c58b153d081e67c803b040d0e9e1ba83a588f2150c16ac47d05aa11e2085c10b09350e8e2f8817580e605d21ccc48108f60dbc25f43978cda191435783d90c410e5632284390d55031607980c4864b06642fc845685772c8c6a18896829f0db453640c7857a0aec26486e1029e0c941e581eb018d0e4e33a8af4864312dc00d8320871b20e41c0c00b105503f600d8aa10126269409280fc84431bdc11086fa86f3123c2b4435b80821524629434d888a14b463b42e1867e1f3a14fc01b184903be139826f01de07dc170418186e2116a06cc1811296198c1fe85b880fb060414f85dd0b6a1ae414282810232162c2dc8b5301b201f403f88990e5213ac0d84205840a092a1a3c3d717a61cfa0e7c2c113fa07a40e7433789fa2b4459c8568864310ec30683ae861712d43048afc85e700ac0ec8cb685db192c64d42db895224a2083c1070a2d0236048808d00ca003a16ac477025e05d2150c4af03670dbc2fd847900e605d4097847c80d701ac22e4141995a1712024c5790b0204040a04003888a2e8c36d845b03ee03bc1ea873f00521e4c3dd82a1000609940d986bc8007000c0248c0c8543111422d83d5067e18ea0c6c003008e1c8c0c683f907690a1e2e1804084b70ca44b84139956a002c09c424d86f2101401f824c84b32254408424d8cee340a120c4ed106d08460ce896a83bb151c5c341d7959e316416541d38c5e306a0e6c85910ba139c43341c5849e27b20d9cb5f0c7506a656b81a8834b0da41a283aa82db156c005855c800b002c0024139888a110c42441278a3a049a030c2a704aa0182093c48913de33fc2b383310b0d044e20484150b01039e02480ef115d0326652847a813f043c086828280ab1224414400b8016027c41a800b0a7e032462980c900aa002c29f82d5106501a632387c50d590156064800b0a7e273408980e7024e01546288068824f002c29f892b027201040968129125a23fc27184a903f5044e40480e7801614fc0e2870b0082074c00540c980161c6441980c90786039c005811307de158437984c1049a20a44088489024e20c40a687ab0422209c2178417069e2eec0eb8b46824f272c5214113801614fc0b640e787861a14005853f11ca296c271878b01f1032600587191066049c089800b0a7e037c38981a501ce20dc4148811106201042ea87010cae05340d9825b0016158437984c105ae201c0644113801614fc06f80e712ea044a064cb5508861224064814c81bf1a1c06f40e7942e0c2c07341a5801614fc1cc81dc824f002c38c81cd1066)) (q (ReplayFast.packedGroup 6 0x126c048847b025604946b180bf00e206dc5388397194d052e41c85a91052307c416413b90661afc360813b00ba20440dd8836827704ec41b40bd9072195c3368681008202f4089413b89d6066a089c11300ba199205ec6bf0966024436a81dd0e41022615985fd00360da41b680890cda16f4103408980360acc25d85fd02b607543538a230d7e1b0403d85c10326022450c80bd027604f40eb872114e228ec1758623053e054c354407b82b617f400580c70cfe16fc2e0834f0326052c0a681590566069c36081cb00f628840bb86228397002c06381cd138616a442a84d3168d069e38a843e82b319fc24787fd02b217f433f815b0b82052c0bd8a1b1051056606385fd0cfe16fc1a7815b0296002c3e887d50fa614746978a26829b16fc21581ca829719fc53f85590d96107203dc01b00f5052627f8a84822b139c4f440f18cea10fa067c7190ae627ac33d830e801f003c01840ad80da02b2034c66d0c86188c356806904460922055c09b1a09014e68285c8808f084c11d4033873620e402381ab100e00ca023c0cf05ae1b7c541814d034d00ce5b282d70dbe0f5c02381f504a21cd40a587650d7a014c17c80f1006600040ac405385ae1b7c02380ab12a2052402940cf837620d2029c4c70067011c5b281f505ae1b7c1eb87470ef61cd43b28251162e014c0678033022a0d9a0d3ca2904a2011c16b86df16ca0f5c0a587a70d7905360238b6503ea0b5c36f83d7029a124c1528a290f7103c60238b6503ea0b5c36f83d705e207ca023c25105ae09d40a68b650dbe0f5c07881a70b1e1ee412882d704ea1b7c0788b6513ba0e6c0dd81eb164a0afc08a804709da0f9406787630f02086444282f5047a0aaa10cc25105ae09d436f80f116ca07ac15f8047164a045427680cf0ec20f9410c89dd07360a74541888d0f9a1b5c12d883909d62a641928b2310522c04418425b89ee0bbc36b8869064a2c8c6ce8cc11602295a0d3c25105ae09d436f845504a21af45b282d704ea1b7c07883d7043227740a6839b0376096c43788730f7236040f58b2515060c9415f886b008e16342c587310e661d943bd8ba3034d096e16b86df01e22d941eb82510c7223bc39a87470eca1dec58b84ed04b50866419814d83760bdc1cd868f029a1d443af8807110a2c7416b86df16ca094414c821904ea1154033825b0d7a069c15e42f7963a0bda10ccb650c5a0b5c36f83d70c6a094439a874702961d943b8877b0d7a05ac10c805306950bde17b8b650c5a0b5c36f83d70c6a0944403814d0e8e1d7c3a887710432096c13882a502d600041a5c1491ac1096e40382d70dbe2d94128845500ce1af4067811504b50bde16b839b0dbe2d941eb863504a2277413a829701e22a0c39a87470e861d943bd845500ce1af412d82ef034e34ec4ff8bb910f5069e17b82f91626069a12dc0ab12a2096c58942f185ae1b7c2798b6507ae0944178834a87370b5c36b800b09d61b7a1b3c1e70155086616b8251057a1b9c10c81e68697052c35e43298b0a213218fc6ab0d5a17042df84330876067461181a2861719bc31142f1898e11440a486e6841b002c106414b83ea1dbc0a5425b8066033a0ddc25b00ae0b5c36b8251056e0bc457f8d8f106617d438e830b0daa0a5c13887bf00da1f9c0dd87cc861712d425584b90735096e36b84eb1375083636b81cd137506ee04b820c8297164c0a541a9863e2b72017c02f0056145a0bcc1b51ac505562c48bf28027004c51241138dee12bc41540fb82aa188a075c09103b902d63118627081e0f1a058cd0d059102be304871d087602c4057802f07d206ea057c0b101d612d4304871d0daa10ec05787af0af202d409e813f14f60c2c02083290f5219441a540af816212d4304871d0daa03ac158843b0d7e031c360896d04b60ca402b830b020e02bc05a847d0b02129401f81131a0502c6304871d087602c4108866d1a0502c6304871d087612d436a80eb161202d42c183eb0d8218f42c08411015e02c415886bf018e015c65381070a2e00ac07d8179094a0d9c2a38d630082175c6e581a91b51129628d855f007628f468188390cae12921f5c02f07d606ea252c2590dfd03ae21d871d0c1212d400e830b07620ca407586c10695072e4ec81cb0a0110fe3848c7b0e0d10ae20889d8883b16fc1bb847b0e1a04b40ff4415905613a441b417180ba05c205dc8590176139420a80d58bfa2f944b18ddb008219b406a44158dae216402e88111b7e1b042e943a38bfe25f21c9c51d0a460e321bcc5ff127d0d6e1ab882682ab064464086ae814b129428e8bc5014a0de2039c631115500261b78b2f0be210742e2814102aa0d6c03988a109021fcc004812d07460e4c3618cfa874709ac167881080e70d6c2f8814112f629fc03983a31bb6072c2a3812b04d6372c21f881886b725242588b2f0be2024423c84151a150c3e062846e818f1b0406341f389e61d0a063c0c7188e07ca102c6dd05a20b5c164881083e712f40638205046a07cc38b835b061e2d240918db7170615f2102c7170e15031e38b8307102220bc00586f30e4e081435f8c4316921c24383813905ae0bbc28d842b0b0a216c69080c688571bcc09c86bc840b1c5c183820513c90c1e3848707060e0312102c20504a220421f9cd17085630f2102c717060a081411b87091256) (q (ReplayFast.packedGroup 6 0x4b43018109034602d40cd86410cde002c36188110e1a07343d18153137616ac0958854825b19bc3208621016a320c0d183b303361a3c68487110007222c005882b039a04b400184d2821319bc32086210766146c361812c816b19bc32086210766066c05d8711016a0424116870d0a3604b6005882b039a2d3a084c66f0c82066c310810902e6002c53f81530e1a051419580410b5604b42f6839e828b19bc386864103361884084840b01ca024c240410991aa30bc0ef804114fe068205ac6410cde02ec38886210336002c0da870d0f4606cc1828309058e0b0c02081450782102c1dc84810a2602d46578108836719bc32080bb0e22002c0d941b58c8219bc05d87110336002c53f81df036720440e689bb106d068e00f883482e7180c00584b103460f642018ca706560eb40b985aa834712c4357822303f2092400d83af07620dac19541a18782102c0da84808337190418541778e3214fa0b0c01f1111055e00f86c4801f003c31140eb803e2f7c0758a1682570cc46a0401f8d7e007c41b40d589ce20b203fc07f15dd02ce5ac86270c4604a420780b0813b024c550848106ea343c54d8295062602cc0bb809d03410006491825701aa00043ac40498e220122092c2550e5d028627c80a08247256c20240618b6a16e42c5835c80270cfc25185850b9e10944c08cc702ce05a40b08013072201845598bd4824308743c44119808a1caa089cac1174e077c53f4107893a0cfc2ab84d908be270403380270ad5031e08c80c6820b196448d835712a6107c2dc40e98e962f2c07441038d5a15bc35740b594de02d2038c43b0c061aaa007c62103be0764038804107720f0400741018416021a075c0c50e49034e5e388db187d02060408283018f04744cc40c1923a153c45c40bf8cf2327a054c5f106de026c04c834503a20cba04bc66d0d5d023629c8ad10f11017629c80d280af214c45b40498256190c337816d0e0d00be49380a8805b00e43bf4021820606f200fc02d003e012425c809700ba1c7404680210bea1b541588057063e1704017862b046208ac1024057803e031c046804900ba1c7425c80210bea1b5415888390cae044a017c5c10b7e068c006824c8043007c01686c10092025c010805d011a1c7425c86d7018e015c41581dd05621b54057802f19aa00fc21980b9147604fc06081050b0502e63118c810d6100be057855f008200bc09f8673147635142458622805f03043528581005e04143a640af827a023c05f408d80921b040468057105602bc04981dc815f023402b882b003e012407584b90d8211ec2a1836303b9023600f804901d6017438e802d012e008425c86d70bea258c33c83a503fe01042e0808d042208cc23d85710c5602e40eb81fc80bb20cc04b801f0d82031c41c805d0999025e36081cb105613b4024801f012e270a024c6c1005a01240e5882b088a13b405787d71baa260a057c0490202072c41584ed088a00b4057833f104d02be05788268203040402481cb105613b4222802d05c21182080c06d0f9901260248afe815f127c22d4049884e00b6360802d003e1b5c05780491066017602e882b09da066a024c05d096a048421d871d020e15e42c08049005e1fa408081231711041e25a81210e3a182436a815700ba031c2af8a3d024a0a6c08387ae82af10ec01e80491496070453d40af80ba20ac0d9801f0542077438e8157015d06ce00f84b503661b5c00f80c706a904ae4f5846b14fe11ba078c485168e2b541fb8170803f1b0409580f1003e20c400581d5105503c600f80f1105a1b045e7412b905a13dc00f812b03c2002c415883314fa2bfa0f0c6db0c5608220b8c485168e1e3c635412b8d8205c400f812b003e08344084171803e002c415882d106629f4417412b8e2a04ac11b401f803e20ac41c882d0a3e1bdc32b844509ee302200fc057003e05c20eec83103ab20bc2228585039f2fbc3fe41cb803e015a04ac22b012903c638a85f501e1071e03388b083770f2c38141b9806620420dbc1c704020722097c65f112d04ae18287c7085204bc09586c682db1c240b68620834f0ed43bb889682ef0a246b1416392c619e463e804082b70b040f482bc82b319641098696829b058c16e89b082970ca4427413b905a0e4c4144121812e02ba079c5ff094d035612b88a314be0bd454a8b63170210043ac803900961dec0e740d384420cda068c44509ce03ca05ec5ff06de12c42ad40bb8e121c1c6a28a7e8113266403f824b0df6088413e876a80f70fb418a8235086d01d6244849d107501c60f081d9013a034c1dd8030805b06ec408401f8bfa007c55b85bf0d0200b416a84ab00e900b62fe801f0b7e195c0dc807b022620e200fc6bf00f606e4038801f005a01743e6882909d6266a016c81104b206ec6bd401f80e2056c2fe837506ee121c020801f005a01d42a384ab03ba323c090819307c61b3467c40758d7e20cc3608075039a066c41b407580ba20dc6db80bb0dbd00b60ad804103721afc03d85fd0cda115c0c98c8f03ba00b402e855101aa21f4188856307b61462016c6bf191e07743368487039a20dc044847b0d9600b40688a7114763212016cd6300ea00b421e82b50d55022635f8c7b0256358c0eb8dba80e30d3c0dc807b02b617f41598089017a17040c9813b012e052c23b8ae50966) (ReplayFast.packedGroup 6 0x1f34003834f177a03da003c0111062039c541800b054e1f341a78bbd007620a42218359096e0a5c00d80af07060954128825304be0984003881108ba117c3c9833107a60d0c1d48921086a10bc41b8cdb0082077c05840a18a3a0282023c047047d014635d8050801f30bc007402b805616520a9c4e11055054626f882a81f303e44154145877e20aa0a1c50d1055036e06d882a81c3038441541418a1620aa09bc551105504d62a0882a826314f441541278a7620aa08bc5091055043e283882a81fb141441540f5878620aa076c54d1055034e1e2882a816f0ef4415400d801a0dd40a040a189ce05c2013c3d3004d00d6276803480f7057c138405d853a0c3202cc5f1044901562f881a480a712a464c40438e260fca01dc055034500160738a83054e1f3400581231052065400d8011052e33dc41c828d05de089c0e48005179220aa008c2a70f9a002c54180e7052e004401d88268023006c25b80af002100ee14b80e715060a9c3e6849701ce2a0c0058297054e1f34616838300760664021881113fe054448680530082144456d837311ca0b12021c2b700f627fa01dc199186a20440198515106d00460cc801b02d9002e54180e7052e0a9c41687cd001620c40088023104e128c616813b185a20a40cc890d00ee023c682895d08e5008e00d85ff028900460738a8300160c94418400b8022002c02188288017008c416803b104e176c2468b5b001620ac331834880870a9c3e6882d1506039c660811705de054a005c023105a00ec41385db054e039c13c835713f21234655882b0d6e113c005821f107210344ef40118046004401d85ad054e1f3454180e7052e07ec02c841106fe010c0a881311981010e4088033106e017441c8711008629fa02cc0230022039c02c883701a620e402ec64312c101660118011105a00ec41384a3054e1b5c0198811000620e402e84e5082a10b41ee4023905a00ec41384a30bb616b415387cd01ce0a5c28d813b012612041a781fb00b2008c41b86df04d2117414886b713ad008e01d85ad0a3604ec07382a70f9a024c541848103f6004441680d31072147c4158643000a136c462850b048e1b9426b4011905a00ec41384a30bb616b415387cd150606ac0738833084a028404980110a3612041a781fb0bc20e2c1c7833d002a1ce439d873d0f0a1da402c856d022204dc0c68023100e18fa02cc4e501aa015e26d882a8023039c15387cd0076209c41980a1012620b421284a30bb616b45418297045226cc09a84e500ae0d3c0fd838f0022269405b847500b2035426e882a80af00ec413882d1066128c2ed8229150606ac15389b301da015c08780a10f9a039c0a9811680af109409b87670ed21cf400a841b07222ce41b8865d00ad028641685db105204ec4fc8b5b135208a432e865b021a2ce201dc5ad054e1f3454180e701fa20a409d803b000a1834303882b106620bc18b882d01aa028201dca8301ce0a9c3e680fd02e62a0c07382a70f9a03f409d8829003620b401d819b1072002c41580d5024d00ee01d8a8301ce10c415387cd01fa20a400d813b11160a5c01e8443105a2d1c1a783ab066227bc22f84e501aa017c41580b7028603d4405403b82ee2a0c073819500820a9c3e680fd027616b414b803b030a0a3a0cdc955106506160738c3f092a20e201dca8301ce0a9c3e680fd105200ec41b8033030a0c0c4084185926a039a0bbc2a70f9a0a5c0738a83052203f40b9c88b00ee04ec4cb882882db17fc0a28245050d04c609884110081054e54180e7032a024c2408a7f1bb620e4485882a809b138c415403b9506039c14b82a70f9a023c01d890d106100ee02680e7054e1f34047882d00760a5c41c84430d8620bc2c288a910561e54408864317860104181828e8293296c415414583320e8c0db8bad13fd048e043820b032a045e04982ad0521044e2ea85b4803f007c1cc410b803e042a002c01f0009039e00f83e081cb007c3ee40cf803e2b9a066c01f0fe902ee00f8724816b007c30c409f803e21b2028c4c909a2045c0284021804216fa001c01f009a000c41a404d8c861c4405a866f11b202ec0b640038006002c415868f01ca039c4178837082a027c41885850b9e03340898829019e1b7c131804d11d5044e337899f0225033600f85cf0b0a002c41586f30ffa0f8412786df0db60b7c16e86370e7e1d0c35e87bd08a20614509894107fe28c4334409f803e02d4072866f013e146c09d8ba7142e1ff41f082ef1a92093c091409f803e002c0738415106e039415b866f1056051435d844b08a620a455c882709461b7c16882df05ba281c0898b570c5615a43fe83e10ebe035c04f80cd0766133a0a2c00b01ce105441581450c56035c1d984c8828b281c41b404d8c6e0132073c0b51059039600180b5001620b441788371022105426081550932116c5df845d0292164419d82d901cd033e2bb8828816b19bc38c8709019e02d438c81770cde039441880e38016273409880c5126608b460c80e3065a0f7a05ac0b51a922044337871908da20a4005882b0896000c0bb87fd04ae169a096c60d06f904ae306801b096e2fe2084c44b128d02d63378b8e809316b412781bb02961af2001c0030e3219bc02487a30ac9012600187191191000e33786410c420ecc34781a3016a042402480028213)))) (q (q (ReplayFast.packedGroup 6 0x482031c83308860adc565865f0cc2031c2968bc9079e018c3c4411b888a1af4092833b064e1674261826682330dbc1ce81118416228204cc36f0952228422085ff0a8e082c1d3847d073a36cc04c822f17260b3a083c06d0645011602281a281f3043c0d281b7024e05440b880d305c60764070804101f20b2411a8d8a818f043c0634045808a20e2063c1d505e607440bb813502620b9406d82ae808b209c3618833093a17a42b086d7105e0cfc02280c704b2204454682f902221bdc08c81070392111429789950e9606cc54841079052041c4084119951a0cfc24e85e90886246c4c88bed057626543a587790a06074c210411185f220cc546833f093a17a432f86f5025e1d2c08c88290222041e19f85e90ac21b5c09380870f9a001447c8ac705a6041a08cc49d08862d344cb8ae302aa0462063c82f008a0bbc419833f056e046c13c8a39018e1bdc0da851b023a056c3c48829043a06dc5008445106213640cf40c784f20adc17788330cae2b2c32f86610f1206ec50180c7088a077c41484d90416067e04e87cc82370114419833f093a17a43fe82fb05fa046c37b851b02b6067c0e484450a5e26543a5873f0367074c34b81ed1599067e28d85610eaa07440cf883082b72fb42e881d11061046e3fe82fd05f620cc32b865f0dea1d2c1798063105206dc088c1c9088a0702031c44301110116419833f093a17a40d986f912461bec33080451022018c08881c9088a14c44ca874b0671044637d851b105215845c58087023604443e68005138d018e37d8923067e12743fe825700c607242228531132626543a584c502b61cfa031c7fd0ac215545c5404590661bec28d86f90cc22b2c49181b310520cfc24e804503a2027422285310f9a2b8c4ca88970e96018c0de40458ffa06cc4148833093a195c32f866105e606dc2228555038a274c5718897008a2bba0d9c33f106612742f4844312362f2457189950df21bec1e78acb0cc204bc28d874b0eae07440e981b3102107563418681039a04d402041bd83a606f20d7c1af0d31074608781cd05e604fa0e6c6830d02072e02080e102a10726222834108d107064ca8338837b2bbc45a41778c9a05da0ddc2f3027e04d4098818b8082077c1808a02816b0a0435e8a47031606ac05a41b7824e04fe087813f016e034c66d8031020a036c1e641b58dee0fd41fe89ce81030204518866683672b3445a81e70d722cf4577406b888a14bc54884ef00d50696093813e8343102c2f9412584a604920a9c0b7001e054a011c2ad004505161818132808f0514023419f8b0a196c47e419b81a618820cbc44507960e1a0cac1df117506462568b610191063625680c882db302c37b87730df100ae07a802b02d9062601b8536825f19840974187981628bc37b865f1671058e340816282ef05dc31041858c42063c0bbc0b70061032610580c8801f038466a800e82e7092c4fa889682e303d402b416d81da03d4023c13100ad00b629485270dea1a644298213005a011a00ac6590baa16cc35e8955088e110c22483fd0a5200520b1c0f50c41057e06d8152819b17642ea80cc827f043c02b412989ca2dcc087410581f2054207ec087057233f42be403f88761ac435582030c1a092201ec03f007a19dc2f68cdd030e032c3578373049208044bb85aa81db03f408b803081d3038409a815081c707e41218128819f2b4c0a84065808201940c880ce801b00344b9813702c5033e07c82ce817f02740498865016304dc0768040815f065c07540838cfe1c4c68b80e317bd010e03b8091050a33d44af401b87e2112c1af87970f361ddc3ae8083161e0f24265401586ba1e5c3cd872b03061cda008c933017d001e34b83d10d31001600580e715060a9c3e680150016039c541801110620a9c3e6800508ca010c413860d003612dc21d8bf90f9a0c84205841308ca00ec2218006809704fc08b857a800f1f3425b800708e201dc26a813f14e1010e00582a70f9a001407380cf002220c454180070922176c3478561000620e402186b700f2087c0748535081a27e2021c4910bb626144df835302362fec0744007869e2ef4190835b1051001615387cd002220c4073800b000a209c003834f06ae2ef44144007854e1f3454180e70016001c00ac1231051001e14b800b01ce0a7454180cf054e00444188005104e005410788330baa001c60089bf0a36046c06f81051071005641985d50f9a04044148491000e30044df80af0082005429988f10719005608d87cd00961ce400a838f0086254c2dc858d02f60624689821d033d02be03b811b07de012c39c8015071e010c4ac85b88087146c32b86590d2620e45d3804305cd012e03b87490e96020c32e8255009616e40bd8217043a0a4c16086f910220c1441c40078d6e112c2d983810cb220e2002c2a70f9a2a0c073801100160a5c0038005015e040441440af896e006c057804108ca02c4198815f00762eec25f845e82bf119435b815e81631194217883107520ec4209836514d6181c41785850162057e35d80f6816320c44178585016220e45d38795102102c6418882f128a20ca003c0111062039c541800b054e1f341a78bbd10520d6425b801b1066175401d8443000e16142d7858d105e181c1d683af0662106422d845f0d2a214c1eb81c6800f20cc073800b054e) (q (ReplayFast.packedGroup 6 0x111400183810016018c00d882d01aa1ff441788331556034408a846715aa116c12781c911de177c413833b00f6071c39480bd03de005c3f3401b839e006c41680d5027620a408a80f10991006e42f80a1109900660008515003200041c0801b13ca27b441785851061006e38987d9060e03143fb84588033020c0004015821a139c22d845d0a3a33fc6188c6b014a0c6c1c2801a8027139c28f84450a720fec00a845b09920884396831d034d00063618001002600640d188390d1e009c012882f105a111445484e70a720fea013c51f1059000636181a3002600640008031107220b44178811007220c45168937001609440134039864a09aa018c643001e00c40a0815280630fe466d82cb059a0c0c0ec8041006203d40a1815e803f12644014001907200640058001003e09644f2882d105e1ff440888310b0a0a043ca8a2d1866333a00fc0010032002c009882d105e1ff4418824f003e0bec17e80278b0a173c6198215170a1af200fc6430df21bec32b851b033630bc08281430309000600c800b00261a3c2d6801f04b2199453380450a36119441687fd102214a4000401f8026190c3368621016e066c0078b61185e061466d82cb124a050c082401589ea0602000ca95000201dc051801e8027068c3618027003220e44168833105e2b2c41886f7002628042c285290a4e1be400a827b043a09443c440278d8620e402786f7003220e40138833105e013c5078039001600fc28d852700b62044024809d0d061a044ba801e80b7177c546805a809f00e413c8027003220cc41785df093220e432b865f0cc2013c005805b10220124273808d1215016e516875304a22b1c10a855d15b205a408f404f9066006441c86610cbe195c01c8027105e177c24c813b1052110c5a38423069e17240bd81990fce002c27c8167035a0f3c11c88b88073009c00c88390072283c4fd8811007e01243418681008202c407081cd009a050430d861f19b602ca01fc13b0ded00e63fe8027003220cc41784991072195c01f804f001600e2027ca5f1022012427380631556061c2b4404985e605dc0a182e501b6054410d80b08073093c330865f0cae177c28d85290dea04bc01c821513a61dd45748077016a252400f403f803220e4013882f027620a42218a2f0111009e00c882c804b1264416401983460064361864300921c6c0128483093a009c01f882f1062204401d858500fe043c09380fd0de100fe00c8643007e143c37781d9016500fe32183a109061c6c04040278032012438d832500d217dc413402580320124361871b004a009c4178831102200142e7858504a2051c10a879502d2059c563844508862aa439f87e7021e20a40ae8123024e1f240e140278d86190c38d868f0dae01e41d08445105e20c400285cf0b0a23bc35e81c900c6013c12a86f100b60b4466d8aa303e207d421c88ed0b3a09dc413833b00da00fc39487cd002e19c403584b7025a1f9a012c01900921b0c38d868f0dae009419280691506172c2fb8811105e1f9c4138ac702ce2ac41518acd15c214940138aa281031bc466d82e508722b142c18579027a082c66a803f00e901be092874280c71114277806e809f1394287812908b6079419d81c68093068c36180190092018c0ee804e80d712a432183a100a60322031c0190c86012438d866d004a2ae431186c30aa6172c2fc80950b920d3c40880e7105e209c3f3833f02ce148447785e7066a2afc55889cf07a2071a027c71b021e049c0d281510f9207ec07c8481095a1fca024c6c300c6013c41c801901ce279412c89230df6146c0358bc91002213c222804880d7190c38d810f0de2033c408404f80c601ac4398857009e203a03cc6430e36043c0a9826c80d7006432183a10e36018c03582ef106228e428786f119b6054c03c803f0cae2fb4414407980f2093c4178109105101e63ff834d100101ae00c80630df61be428d8657031e04fc5e4880102960712031c0190d1e16b40128259107201164f280e70cca248c41480810ff9009633686430e362d840c7850f0de2336c21c83950bf202e200cc6c3034600144198045003203dc25484650ac220e4417809904f202ac4188acb0b0a25145008317069e018c4088a8d092a1be403c851b05f211fc3aa80c7012600943e684a100d5018e15b806319ce1be437b811d024102664178839008a006407b88330ffa0444451881100c6339c2228c0b0df21bdc08e88970e9e02644188585014e280204cc79900c611941c185ad01320d843f38167020e046a088c7fd105e20e402280191066195c565811915e21f9c04a86230c5615540b385e5025e041e2928aee81f3049c23c40ab81f202ac341820a815703e405582da81f30dbc59a811081ef12a42e5809f06de0e9203fc4450f29018e0db864f01f1006600c8838809f113443d40198346018c022807f106620bc414803b1022110c2ef824b02aa1be43328a8d079e0bbc3a58019106216144a1889904ba03da00cc7390076001402783830356008c4878019020e1f3203fc82f0cae018c0228833105200ec4088acb08860f3c097815b0ffa001403f415b86f2013a03fc82904ae2a5403f80f6800f001c0d740c7912e1d2c45b81d306822752031c1a3056e20cc41788290076177c0318bed018e20c42c28d1f02ca110c37c83cf17e2) (ReplayFast.packedGroup 6 0x1c1998351076d004612a825300060944408824f0ffa201c419863503b61d0c39783190d7600441328013134e11743e6803d0049004e12888110d72093c3fe825504a6000c40388330c6a076c3a1872f0632004435d800f0db234b400f803d104e010c3e64011805a1b7c27284f7002e20b2007c1a30026039c016858f00220e040018049106220cc3fe824f00c628ac31a87430f2201bc0078027093a019c0cb4013834600441c08003009220c441980630c6a15fc3a18013105201bc01d8ba316e2099400740138022000c024803310220c141c0841700d6151460382a901be06343e64011834620e400980110ac2000c024805710621ff4565801d00fa153c4038018803b20c43fe8033009a00da009c0131071005e0938055002e0414176816f14e9004e024800504f2004c02b80110ac220c448085d5006600b42c78829007600740be80388027015c008883104f2158432c86f70a36021c48085d50c6a00cc3e688070056301c0104011834601240018839002220cc31a8495105a13f4294804518161ff2008c839002601240d58073056e20c413c8057002220b2009c839009201cc15b883100ae20b431a84fd0025015e001883280ab049c0a4403583520ed429580348083093c515863518161554020405380562ffc60585550d22339444b404d99ce00ac6058555112d00be036802f0159012e5978abb06de17c44c680a90901011e31a84fd008b2da444b84fb116d010667380631171002e31a802b03b604bc005403d824e021a00ec57f0baa018c31a86591202339c37b811d116e1cfc3a387430f0e225c3af879d0ee2302c0ac8183043a0074228811302d61ae42c5826f04e60ed436c8782807318d401580218cb21bdc08e878700420bfc10e8d4f000d006631a8018806f24042ea86590dee047431a81db100e00dc17d875501b2006201bc021005718d40ed8807116d008608e87870f5a062417f401d8baa196448086f70a620bfc60b817f000e06c41c485b88033175432c8c0b0015004e2ea86591202004c3f782fb0015004632c898b019a196448086f70a52149c31a84fd0fde00443c4401396d2175432c89550fde262c2948019116e1e243cb821d00c100460148213043a1e6c01b400f89da2b54013400b916e1d040b686988007000c005400d927e2244156851113fd002e0d1800d00160124347803b07cd00360078013001a002c2a3806f088a269c3e68091125d0036006800f8016012434783e7093a209a006c02d0026180c21d864119aa01c4357805301ba0102005c02d001617b4009805f001a003c09a80e1009600b421d80e9022e03b432880450bda091c04b400f805617b433c800f0022045c0768651007a01640204011801e19e402b800d0bda04c4010400f8cf217b421d800f01da021412182470c92053c008400f887600e400e8055001d00e620385c30262011c0c98104805700342f6802b026a038401c804b809a2b6c55b4039827a038409a85ed087612dc025857b0ca203b456783030072025a015c5ed0cf200ac01e804100ae045c076865100b3090c35685750d5d015e33c85ed00820034010805b0bda19440ce8102807b00342f684330262008408b80ed0ca2021401e80398406038a010c02100ad00ae21d84b700b2003e0a7802a801b17b44b1800f001a00ac07481170cda19040c2402b8bda0044032400f8bda258c093801f17ca010407080e9009a045c0768c370ca203fa005c1a31072004c016805f00f2012403d880700ea190401583a1008204d4007800b02a201fc07681e5007101ee320802b0742003c03d8081001700ac02081350015020603f8807105200ec3f387fd029a00c203fc3f9008204d409e808f028901ee301843b0c8200ac5b68041026a01ec005c8290f9a266c272800a80f710ec09540798c8200ac007812702a2013408b80ed01a606140ec8cd51a460dea02fc1b90091004e0d18839105a01cc24c8049005a163c5e884f70dbe0b440fb8807197220a434780130f72003c1e883d5079a159c231851b00be01b402687cd01a605e2039c82d05d20122000c00101d501be000824080d7000405d4069800217fc0798309015d013e0cc804f080a34140c540638c6613c436d405d82c606fa02dc02102bd013e070809b026e0c0c20481328093000441b40458cda10ec2fb80fa804f1114013403784fe0182003c0370426001a007c0db1476003a021c2a7093a201c60789a709b21af4199825304aa0494394874305ba0d1c36e403f879e030201cc8290063110c2a7824b079e22dc44b805d0ff900b60008156803f049c450401b81c203a456780ec802b00542ff836f026e05d200cc4250059005e058800a802b110457980f30fe6323c069804c801705c40e540018d86068c00c80250032002c00083810dae00542228063105a03544178831150e2b5422d80170b0a173c3be88ad067620cc3ca807300de03ba00bc003000100564178001002e006400d85ad04f20e0441680d508ce04544138aed027620a42b480151861006e379828b0271005e00c800b00020e0436b80170906042c0b081e3003e093c222849910be1af42c2886106de010c23e40178006002c1c08017003620ba013c3cb176e1af200dc063088a027c0e4882d01aa1ff441880d108b6093c2c2877d01161e5407740178702))) (q (ReplayFast.packedGroup 4 0xc41980010bd2209c2f587e7000e032c4488d1500460d3c414803b0f9a110c2388b7500ee36dc288890e8003000c419800f000a00b40198811001a1ff4004806f00821b6c41c862b01ae065433f8001185e06846a44009801a1ff40028003106600ac3b380331022001c515802d001e0e0441c8c0b0aaa05cc005812f008e225c41481ab02da20b41f7800919d2209c315802f03221f32006c007000a000c51588330c6a076c39a876500521e840198811001a01bc6038ba3088a1b6c3e682d10c5600444148b711a8200d43c14011801e2d84145883901860404416400d800a000c0198811106600ac31a80071456003c1c08839001a20a401d8cb908860f3c416803f025e084c37c869705de18ac00d805c801b0e0441c8005000600cc408883300561d9c0ed80071456003c006882700221f3408f80130fce2ab461c802e8027013c0074011813a02fc18080b0801b003c025802c800f000c419800f005a1aec128824f10221ff400385cb0bd617a43f3882701960664448800d1a2a144414a834f01ca276c414400784a2095412986bb000620cc31a81db100e1d0c39a872f0eca001c0378ba300a2099418e8460800f000c35c8807106618d40ed80290f42095412987430e5e00ac35d838110720044414803b1972246c1e7803f025e) (q (ReplayFast.packedGroup 1 0xcc408805300d220e2003c005000620cc40383811072001c414803b0c6a00c2003c005001e000c41980010bd2209c2f587e7017a0052002c02d001e) (ReplayFast.packedGroup 0 0x34601240078003106600042f585e90fce209c00287fd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313024 : (runProg 6 (evenMask 217) (s2313024,get4 s2313024 0) p2313024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h42 h53 h58 h59 h61 h64 h96 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313024 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4067,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),(R u7 Z1978 7),Z2684⟩,⟨⟨Z493,Z4164,Z493,Z493⟩,(R (R Z1344 u59 59) u155 155),(R (R Z2222 u105 105) u123 123),(R u117 Z2844 117)⟩,⟨(R u70 Z674 70),Z1571,(R u42 Z2348 42),Z3245⟩,⟨Z907,(R Z1798 u67 67),Z2486,Z3583⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4087,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),Z2023,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨(R Z526 u67 67),Z1385,(R u42 Z2239 42),Z2896⟩,⟨(R u71 Z717 71),(R u1 Z1650 1),Z2387,(R Z3314 u96 96)⟩,⟨Z942,Z1841,(R u122 Z2578 122),Z3670⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4107,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1190,(R Z2061 u72 72),(R u117 Z2780 117)⟩,⟨Z579,(R (R Z1454 u61 61) u157 157),Z2276,(R u122 (R u121 Z2974 121) 122)⟩,⟨(R (R Z786 u72 72) u96 96),(R u42 Z1710 42),Z2412,Z3373⟩,⟨Z994,(R u117 Z1890 117),(R (R Z2642 u113 113) u123 123),Z3824⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4141,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u26 Z1272 26),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2815⟩,⟨Z622,(R Z1505 u32 32),(R (R Z2327 u105 105) u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u26 Z854 26),(R Z1771 u3 3),Z2435,Z3443⟩,⟨(R u117 Z1048 117),(R u70 Z1944 70),Z2659,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R u71 Z1994 71),Z2690⟩,⟨Z501,Z1356,(R u42 Z2226 42),Z2849⟩,⟨Z682,Z1576,Z2359,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z919 u3 3),Z1806,(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4092 u32 32) u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),(R Z2034 u8 8),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨(R Z551 u140 140),Z1395,Z2254,Z2905⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),Z2392,Z3318⟩,⟨(R Z950 u67 67),Z1847,Z2583,Z3749⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4123,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1210 u72 72) u96 96),(R u57 (R u42 Z2074 42) 57),(R u117 Z2785 117)⟩,⟨Z592,(R (R Z1476 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),(R u122 Z3089 122)⟩,⟨(R u1 Z798 1),(R Z1742 u66 66),Z2416,Z3380⟩,⟨Z1002,(R u6 Z1909 6),(R (R Z2646 u113 113) u123 123),Z4015⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4146,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1281 26),Z2185,(R Z2830 u53 53)⟩,⟨(R u6 Z642 6),(R (R Z1529 u90 90) u96 96),Z2332,Z3198⟩,⟨(R u26 Z863 26),Z1775,(R (R Z2458 u64 64) u176 176),Z3471⟩,⟨(R u6 Z1065 6),(R u70 Z1950 70),Z2664,Z4036⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4077 u32 32) u96 96),Z141,Z141⟩,(R u7 Z1116 7),(R u71 Z2002 71),Z2694⟩,⟨Z507,(R (R Z1372 u89 89) u123 123),Z2231,Z2860⟩,⟨(R u7 Z695 7),(R Z1582 u96 96),Z2371,Z3292⟩,⟨Z926,(R Z1825 u164 164),Z2547,Z3635⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4096 u32 32) u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1153 71),Z2043,Z2766⟩,⟨Z567,Z1411,Z2258,Z2909⟩,⟨(R u71 Z732 71),Z1693,Z2398,Z3323⟩,⟨(R Z976 u148 148),Z1851,Z2610,Z3756⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4128,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u26 Z1223 26) 57),(R u57 Z2081 57),Z2791⟩,⟨Z607,Z1481,(R (R Z2301 u61 61) u173 173),(R u122 Z3094 122)⟩,⟨(R u65 Z821 65),Z1748,Z2421,Z3386⟩,⟨Z1032,(R u6 Z1921 6),Z2650,Z4022⟩⟩,⟨⟨⟨Z448,Z4151,Z448,Z448⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R Z2194 u59 59) u171 171),(R u117 Z2835 117)⟩,⟨(R u6 Z651 6),Z1545,Z2337,(R Z3208 u125 125)⟩,⟨Z884,Z1783,Z2470,Z3495⟩,⟨(R u6 Z1073 6),(R u7 Z1965 7),Z2676,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4082,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1124 7),Z2011,Z2699⟩,⟨Z516,(R u26 Z1377 26),(R u42 Z2235 42),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z703 7),Z1640,(R Z2381 u106 106),Z3298⟩,⟨Z933,Z1833,(R (R Z2562 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4101 u32 32) u96 96),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1176,Z2051,Z2771⟩,⟨Z575,Z1434,Z2268,(R u57 Z2927 57)⟩,⟨(R (R Z763 u8 8) u32 32),Z1699,Z2406,Z3351⟩,⟨Z984,(R u117 Z1881 117),(R (R Z2619 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4132,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),(R u42 Z2135 42),Z2811⟩,⟨Z613,Z1490,Z2317,Z3178⟩,⟨Z845,Z1760,Z2427,Z3425⟩,⟨(R u117 Z1039 117),(R u70 Z1935 70),Z2654,Z4026⟩⟩,⟨⟨⟨Z478,Z4156,Z478,Z478⟩,Z1322,(R (R Z2217 u105 105) u123 123),Z2839⟩,⟨(R u70 Z667 70),Z1550,(R u42 Z2342 42),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z897 u66 66) u90 90),(R Z1794 u67 67),Z2482,Z3519⟩,⟨(R u70 Z1086 70),(R u7 Z1973 7),Z2680,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4069,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),(R u71 Z1988 71),Z2685⟩,⟨⟨(R Z495 u3 3),Z4165,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1345 u59 59) u155 155),Z2223,(R u117 Z2845 117)⟩,⟨(R u70 Z676 70),Z1572,Z2353,Z3246⟩,⟨Z911,Z1799,Z2487,Z3602⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4088,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),Z2025,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨Z527,(R u26 Z1389 26),Z2240,Z2900⟩,⟨(R u71 Z720 71),(R u1 Z1656 1),Z2388,(R Z3315 u96 96)⟩,⟨(R Z945 u67 67),Z1842,Z2579,Z3689⟩⟩,⟨⟨⟨Z368,Z4110,Z368,Z368⟩,Z1193,(R u57 (R u42 Z2067 42) 57),(R u117 Z2781 117)⟩,⟨Z580,Z1456,Z2278,(R u122 (R u121 Z2977 121) 122)⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1716 u2 2),Z2413,Z3375⟩,⟨Z998,(R u117 Z1892 117),(R Z2643 u113 113),Z3854⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4143,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u26 Z1274 26),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2823⟩,⟨Z625,Z1516,(R (R Z2328 u105 105) u125 125),(R u122 Z3195 122)⟩,⟨(R u26 Z856 26),(R Z1772 u3 3),Z2437,Z3445⟩,⟨(R Z1051 u69 69),(R u70 Z1946 70),Z2661,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),(R u71 Z1997 71),Z2691⟩,⟨Z503,Z1365,(R u42 Z2227 42),Z2850⟩,⟨Z686,Z1578,Z2363,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z921 u3 3),(R Z1820 u164 164),(R u57 Z2502 57),Z3611⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4093 u32 32) u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R Z2035 u8 8),Z2753⟩,⟨(R Z552 u140 140),(R Z1400 u32 32),Z2255,Z2906⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),Z2393,Z3319⟩,⟨Z951,Z1848,(R Z2590 u113 113),Z3750⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4124,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1213 u72 72) u96 96),(R u57 Z2076 57),(R u117 Z2786 117)⟩,⟨Z599,(R (R Z1477 u89 89) u125 125),(R Z2298 u173 173),(R u122 Z3090 122)⟩,⟨(R u1 Z802 1),(R (R Z1744 u66 66) u106 106),Z2418,Z3382⟩,⟨Z1003,(R u6 Z1915 6),Z2647,Z4018⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4147,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u26 Z1283 26),Z2188,(R Z2832 u53 53)⟩,⟨(R u6 Z647 6),(R (R Z1530 u90 90) u96 96),(R u42 Z2334 42),Z3200⟩,⟨(R Z868 u2 2),Z1777,(R (R Z2460 u64 64) u176 176),Z3472⟩,⟨(R u6 Z1067 6),(R u70 Z1951 70),Z2665,Z4038⟩⟩⟩,⟨⟨⟨⟨Z161,Z4078,Z161,Z161⟩,(R u7 Z1118 7),(R u71 Z2003 71),Z2695⟩,⟨Z510,(R Z1373 u123 123),Z2232,Z2862⟩,⟨(R u7 Z697 7),(R Z1583 u96 96),(R Z2376 u106 106),Z3293⟩,⟨Z928,Z1828,Z2548,Z3641⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4098 u32 32) u96 96),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),Z2045,Z2767⟩,⟨Z569,Z1421,Z2259,Z2910⟩,⟨Z735,(R u42 Z1695 42),Z2399,Z3325⟩,⟨(R Z977 u148 148),Z1852,(R (R Z2615 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4129,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u26 Z1225 26) 57),(R u57 Z2083 57),Z2792⟩,⟨Z609,(R u26 Z1486 26),Z2304,Z3095⟩,⟨(R u65 Z824 65),Z1751,Z2422,Z3388⟩,⟨(R u117 Z1034 117),(R u6 Z1923 6),Z2651,Z4023⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4152,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R Z2195 u59 59) u171 171),(R u117 Z2836 117)⟩,⟨(R u6 Z653 6),Z1546,Z2339,Z3211⟩,⟨(R (R Z892 u66 66) u90 90),Z1784,Z2473,Z3500⟩,⟨(R u6 Z1074 6),(R u7 Z1967 7),Z2677,Z4044⟩⟩⟩,⟨⟨⟨⟨Z187,Z4083,Z187,Z187⟩,(R u7 Z1126 7),Z2016,(R u117 Z2729 117)⟩,⟨Z519,(R u26 Z1378 26),(R u42 Z2236 42),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z704 7),(R u1 Z1644 1),Z2382,Z3304⟩,⟨Z935,Z1835,(R (R Z2563 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4103,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1184 u8 8) u32 32),Z2054,(R Z2776 u53 53)⟩,⟨Z576,(R (R Z1450 u61 61) u157 157),Z2269,(R u57 Z2928 57)⟩,⟨Z766,(R u42 Z1701 42),Z2409,Z3352⟩,⟨Z986,(R u117 Z1884 117),Z2626,Z3817⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4134,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2812⟩,⟨Z616,Z1491,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u26 Z847 26),Z1763,Z2430,Z3427⟩,⟨Z1041,(R u70 Z1938 70),Z2655,Z4028⟩⟩,⟨⟨⟨Z481,Z4157,Z481,Z481⟩,Z1333,(R (R Z2219 u105 105) u123 123),Z2840⟩,⟨(R u70 Z668 70),Z1552,Z2343,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z898,(R Z1795 u67 67),Z2483,Z3524⟩,⟨(R u70 Z1089 70),(R u7 Z1974 7),Z2681,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4070,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1099 70),(R u71 Z1991 71),Z2686⟩,⟨⟨(R Z496 u3 3),Z4166,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1346 u59 59) u155 155),(R u42 Z2224 42),(R u117 Z2846 117)⟩,⟨(R u70 Z677 70),Z1573,Z2357,Z3247⟩,⟨Z913,Z1800,(R u57 Z2490 57),Z3606⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4089,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),Z2028,(R (R u117 Z2750 117) u125 125)⟩,⟨Z528,(R u26 Z1390 26),Z2242,Z2902⟩,⟨(R u71 Z721 71),(R u1 Z1659 1),Z2389,(R Z3316 u96 96)⟩,⟨(R Z947 u67 67),Z1845,(R u122 Z2581 122),Z3696⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4111,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,(R u57 (R u42 Z2070 42) 57),(R u117 Z2782 117)⟩,⟨Z586,Z1462,Z2280,(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨(R (R Z790 u72 72) u96 96),Z1722,Z2414,Z3376⟩,⟨Z999,(R u117 Z1895 117),(R (R Z2644 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4144,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u26 Z1275 26),Z2170,Z2824⟩,⟨(R Z627 u69 69),Z1517,Z2329,(R u122 Z3196 122)⟩,⟨Z858,Z1773,Z2439,Z3446⟩,⟨Z1057,(R u70 Z1947 70),Z2662,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4075,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R u71 Z1999 71),Z2692⟩,⟨Z504,(R (R Z1370 u89 89) u123 123),Z2228,Z2857⟩,⟨(R u7 Z691 7),Z1579,Z2365,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z924 u3 3),(R Z1823 u164 164),(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4094 u32 32) u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z2038,Z2764⟩,⟨(R Z553 u140 140),Z1409,Z2256,Z2907⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),Z2394,Z3320⟩,⟨(R Z973 u148 148),Z1849,Z2594,Z3752⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4125,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1214 u72 72) u96 96),(R u57 Z2078 57),(R u117 Z2787 117)⟩,⟨(R Z601 u5 5),(R (R Z1479 u89 89) u125 125),(R (R Z2299 u61 61) u173 173),(R u122 Z3091 122)⟩,⟨(R u1 Z808 1),(R (R Z1745 u66 66) u106 106),Z2419,Z3384⟩,⟨Z1004,(R u6 Z1918 6),Z2648,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u42 (R u26 Z437 26) 42),Z4149,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u26 Z1286 26),(R (R Z2191 u59 59) u171 171),(R u117 Z2833 117)⟩,⟨(R u6 Z648 6),(R (R Z1533 u90 90) u96 96),(R u42 Z2335 42),(R u122 Z3202 122)⟩,⟨Z872,Z1778,(R (R Z2461 u64 64) u176 176),Z3488⟩,⟨(R u6 Z1069 6),Z1952,Z2674,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4080,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),(R u71 Z2004 71),Z2697⟩,⟨Z512,(R (R Z1374 u89 89) u123 123),Z2233,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u7 Z700 7),(R Z1584 u96 96),(R Z2378 u106 106),Z3295⟩,⟨Z929,Z1830,Z2551,Z3642⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z4099 u32 32) u96 96),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),Z2048,Z2768⟩,⟨Z570,(R (R Z1424 u90 90) u96 96),Z2266,Z2911⟩,⟨Z739,Z1696,Z2401,Z3327⟩,⟨Z981,(R (R Z1875 u5 5) u53 53),(R (R Z2616 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4130,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u57 (R u26 Z1226 26) 57),(R u42 Z2124 42),Z2805⟩,⟨Z610,(R u26 Z1487 26),Z2306,(R Z3103 u123 123)⟩,⟨(R u65 Z830 65),Z1752,Z2424,Z3390⟩,⟨Z1035,(R u6 Z1924 6),Z2652,Z4024⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4154,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2201,Z2837⟩,⟨(R u70 Z661 70),Z1547,(R u42 Z2340 42),Z3231⟩,⟨(R (R Z895 u66 66) u90 90),Z1786,Z2475,Z3505⟩,⟨(R u6 Z1076 6),(R u7 Z1968 7),Z2678,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4084,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z2019,(R u117 Z2736 117)⟩,⟨(R Z521 u67 67),(R u26 Z1379 26),(R u42 Z2237 42),Z2890⟩,⟨(R u7 Z706 7),(R u1 Z1647 1),Z2383,Z3307⟩,⟨Z937,Z1837,(R (R Z2565 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4105,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1187 u8 8) u32 32),(R Z2059 u72 72),(R Z2777 u53 53)⟩,⟨Z577,(R (R Z1451 u61 61) u157 157),(R Z2272 u106 106),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z772,(R u42 Z1704 42),Z2410,Z3353⟩,⟨Z991,(R u117 Z1886 117),Z2639,Z3818⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4138,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1235 57),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2813⟩,⟨Z618,(R u26 Z1499 26),(R Z2324 u105 105),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z849,(R Z1768 u3 3),Z2433,Z3430⟩,⟨(R u117 Z1043 117),(R u70 Z1940 70),Z2656,Z4029⟩⟩,⟨⟨⟨Z484,Z4162,Z484,Z484⟩,Z1334,(R (R Z2220 u105 105) u123 123),Z2841⟩,⟨(R u70 Z670 70),Z1553,Z2345,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z902,(R Z1796 u67 67),Z2484,Z3546⟩,⟨(R u70 Z1091 70),(R u7 Z1976 7),Z2682,(R (R Z4064 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4071,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1100 70),(R u71 Z1993 71),Z2689⟩,⟨⟨(R Z500 u3 3),Z4167,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R Z1348 u59 59) u155 155),(R u42 Z2225 42),(R u117 Z2847 117)⟩,⟨(R u70 Z679 70),Z1575,Z2358,(R (R Z3258 u123 123) u125 125)⟩,⟨Z916,Z1804,(R u57 Z2496 57),Z3608⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z4090 u32 32) u96 96),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),(R Z2033 u8 8),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨(R Z550 u140 140),(R u26 Z1391 26),Z2243,Z2903⟩,⟨(R u71 Z723 71),(R Z1661 u161 161),Z2390,Z3317⟩,⟨(R Z949 u67 67),Z1846,(R u122 Z2582 122),Z3743⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4112,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1202,(R u57 (R u42 Z2072 42) 57),(R u117 Z2783 117)⟩,⟨Z590,Z1468,Z2283,Z3052⟩,⟨(R u1 Z795 1),(R (R Z1741 u66 66) u106 106),Z2415,Z3378⟩,⟨Z1001,(R Z1900 u69 69),(R Z2645 u123 123),Z3868⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),Z4145,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u26 Z1277 26),Z2181,(R Z2829 u53 53)⟩,⟨Z633,(R (R Z1528 u90 90) u96 96),(R u42 Z2330 42),(R u122 Z3197 122)⟩,⟨(R u26 Z860 26),Z1774,(R (R Z2456 u64 64) u176 176),Z3470⟩,⟨(R u6 Z1063 6),(R u70 Z1949 70),Z2663,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4076,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1110,(R u71 Z2000 71),Z2693⟩,⟨Z506,(R (R Z1371 u89 89) u123 123),Z2229,Z2859⟩,⟨(R u7 Z694 7),(R Z1581 u96 96),Z2369,Z3291⟩,⟨Z925,(R Z1824 u164 164),Z2541,Z3632⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4095 u32 32) u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2042,Z2765⟩,⟨Z561,Z1410,Z2257,Z2908⟩,⟨(R u71 Z730 71),(R (R Z1687 u105 105) u113 113),Z2396,Z3321⟩,⟨(R Z975 u148 148),Z1850,Z2606,Z3754⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4126,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u26 Z1220 26) 57),(R u57 Z2080 57),(R u117 Z2788 117)⟩,⟨(R Z602 u5 5),(R (R Z1480 u89 89) u125 125),(R (R Z2300 u61 61) u173 173),(R u122 Z3092 122)⟩,⟨(R u1 Z811 1),Z1746,Z2420,Z3385⟩,⟨(R (R Z1027 u5 5) u53 53),(R u6 Z1920 6),Z2649,Z4020⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),Z4150,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R Z2193 u59 59) u171 171),(R u117 Z2834 117)⟩,⟨(R u6 Z650 6),Z1534,(R u42 Z2336 42),(R u122 Z3203 122)⟩,⟨Z878,Z1780,Z2469,Z3491⟩,⟨(R u6 Z1071 6),Z1958,Z2675,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4081,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1122 7),Z2005,Z2698⟩,⟨Z513,Z1375,(R u42 Z2234 42),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z701 7),(R Z1585 u96 96),(R Z2380 u106 106),Z3296⟩,⟨Z931,Z1831,Z2560,Z3644⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4100 u32 32) u96 96),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,Z2049,Z2770⟩,⟨Z574,Z1428,Z2267,(R u57 Z2926 57)⟩,⟨(R (R Z760 u8 8) u32 32),(R u42 Z1698 42),Z2404,Z3328⟩,⟨Z983,(R (R Z1876 u5 5) u53 53),(R (R Z2618 u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4131,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1229 57),(R u42 Z2126 42),Z2806⟩,⟨Z612,(R u26 Z1488 26),Z2311,Z3158⟩,⟨(R (R Z840 u89 89) u113 113),Z1754,Z2425,Z3422⟩,⟨(R u117 Z1037 117),(R u6 Z1925 6),Z2653,Z4025⟩⟩,⟨⟨⟨Z474,Z4155,Z474,Z474⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2214,Z2838⟩,⟨(R u70 Z664 70),Z1549,(R u42 Z2341 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z896 u66 66) u90 90),Z1789,Z2477,Z3517⟩,⟨(R u6 Z1077 6),(R u7 Z1971 7),Z2679,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4086,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),Z2022,(R u117 Z2742 117)⟩,⟨(R Z522 u67 67),Z1384,(R u42 Z2238 42),Z2891⟩,⟨(R u71 Z714 71),(R u1 Z1649 1),Z2385,(R Z3313 u96 96)⟩,⟨Z939,Z1839,(R (R Z2567 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4106,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1189 u8 8) u32 32),(R Z2060 u72 72),(R Z2778 u53 53)⟩,⟨Z578,(R (R Z1453 u61 61) u157 157),(R Z2275 u106 106),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z778,(R u42 Z1707 42),Z2411,Z3372⟩,⟨Z992,Z1889,(R (R Z2641 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨Z421,Z4140,Z421,Z421⟩,(R u26 Z1271 26),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2814⟩,⟨Z619,(R u26 Z1500 26),(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u26 Z850 26),(R Z1769 u3 3),Z2434,Z3441⟩,⟨(R u117 Z1045 117),(R u70 Z1941 70),Z2658,Z4030⟩⟩,⟨⟨⟨Z490,Z4163,Z490,Z490⟩,Z1339,(R Z2221 u123 123),(R u117 Z2843 117)⟩,⟨(R u70 Z673 70),(R Z1555 u32 32),(R u42 Z2346 42),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z905,(R Z1797 u67 67),Z2485,Z3550⟩,⟨(R u70 Z1093 70),(R u7 Z1977 7),Z2683,Z4065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313024 ok2313024)
