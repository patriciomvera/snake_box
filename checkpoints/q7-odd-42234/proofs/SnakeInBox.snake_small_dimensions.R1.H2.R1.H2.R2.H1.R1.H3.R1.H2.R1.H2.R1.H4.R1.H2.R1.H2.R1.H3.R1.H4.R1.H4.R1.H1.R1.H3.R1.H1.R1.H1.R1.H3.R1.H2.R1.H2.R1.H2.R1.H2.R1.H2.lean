import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130857723297968) (lf 155653) (lf 155653)) (node (lf 93469629776035) (lf 123156577386536) (lf 93469629776035) (lf 93469629776035)) (lf 35738356260897) (lf 122060489179290)) (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 136354877866086) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 10671562903) (lf 3342687) (lf 10671562903) (lf 10671562903)) (lf 12953460905) (lf 1679437) (lf 468430992672604198)) (node (node (lf 10805813397) (lf 14362001415) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 5839151123) (lf 129758144315562))) (node (node (node (lf 1597587) (lf 16711884985) (lf 1597587) (lf 1597587)) (node (lf 1026915284316102788) (lf 138550948364346) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 7121298999747529801888) (lf 8389369885)) (node (node (lf 1695903) (lf 3244321) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 8486466154191170060422) (lf 123710025212065)) (node (node (lf 119307817394327) (lf 1089543) (lf 119307817394327) (lf 119307817394327)) (lf 30789681315860) (lf 15906513101) (lf 57731273498665)) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 51682885648406) (lf 130307900350669))) (node (node (node (lf 581639) (lf 8523726942) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 126457259802696) (lf 1384489) (lf 1384489)) (lf 3615931174303144902723) (lf 53332690034719)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 119311039013063) (lf 6778806339)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 14027448523) (lf 136904835915977)) (node (node (lf 53328528777241) (lf 15033171985) (lf 53328528777241) (lf 53328528777241)) (lf 864795044787617948) (lf 119311441666201) (lf 69826438291535))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 128657491050586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 1946361877) (lf 3162443) (lf 1946361877) (lf 1946361877)) (lf 16040452263) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 981871590655615122) (lf 17046683653) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184537) (lf 12396644407632502292496) (lf 61030211084331)) (node (node (lf 8265006124671624773776) (lf 105563317338136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405471) (lf 51133398278171) (lf 140203773485263)))) (node (node (node (node (lf 548871) (lf 129757943038128) (lf 548871) (lf 548871)) (node (lf 6778298403) (lf 136350717116456) (lf 6778298403) (lf 6778298403)) (lf 292768064666533920) (lf 68725987057755)) (node (node (lf 647175) (lf 3326223) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 113812943986883) (lf 9371950412022486253726)) (node (node (lf 14429642899) (lf 3342697) (lf 14429642899) (lf 14429642899)) (lf 417811) (lf 5436448837) (lf 131407277777063)) (node (node (lf 14832345237) (lf 15033171975) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 6241804309) (lf 59930565189709))) (node (node (node (lf 73733) (lf 8389492828) (lf 73733) (lf 73733)) (node (lf 10846892702916925472774) (lf 119859653066816) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 869299194036617376) (lf 123709890977949)) (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (lf 11879686315) (lf 44535120453701) (lf 123709890961617)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (lf 12819308695) (lf 8707854109071898132676) (lf 66527500738633)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 68723839311917) (lf 122610110881991) (lf 16980484325))) (node (node (node (lf 1630343) (lf 69826371108926) (lf 1630343) (lf 1630343)) (node (lf 3837174995301750325284) (lf 139651399532616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 111063963566275) (lf 69825498701903)) (node (node (lf 5570256915) (lf 3162431) (lf 5570256915) (lf 5570256915)) (lf 7449468971) (lf 128107668906181) (lf 6913024035)) (node (node (lf 10404369013426501156891) (lf 15033171973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524816023593) (lf 13893198023) (lf 15638241481)) (node (node (lf 87046200935750735069642768) (lf 15435874321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1135012671898615964) (lf 136904298930329) (lf 16040943847))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 125359358771296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 918844288368394372) (lf 140202833862871)) (node (node (lf 85771907383428) (lf 3342667) (lf 85771907383428) (lf 85771907383428)) (lf 35737416622121) (lf 113813212455107) (lf 15638241445)) (node (node (lf 4093878299) (lf 1105937) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 15101206735) (lf 61030076801099)) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (lf 17114341567) (lf 423388948615217178) (lf 9372022478413690945710)))) (node (node (node (node (lf 9518817198302440767492) (lf 6577340466) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778363941) (lf 109963645616186) (lf 6778363941) (lf 6778363941)) (lf 106115691421881) (lf 68725718605901)) (node (node (lf 9961593105864873607174) (lf 3277079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486189767) (lf 53332622934096)) (node (node (lf 18143619768341) (lf 3342701) (lf 18143619768341) (lf 18143619768341)) (lf 4094058533) (lf 7315497029) (lf 130857454854310)) (node (node (lf 4228128799) (lf 15435874311) (lf 4228128799) (lf 4228128799)) (lf 4362575931) (lf 6174687252) (lf 68726792429645))) (node (node (node (lf 1122437) (lf 68726725247036) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 128655746220096) (lf 11745435815) (lf 11745435815)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 1187977) (lf 3309863) (lf 1187977) (lf 1187977)) (lf 11879686309) (lf 468418346611163204) (lf 1013431976714764496)) (node (node (lf 7969714099905612644488) (lf 11274616837) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12752191638) (lf 6376005711) (lf 13282196222757367775272)) (node (node (lf 14966579351) (lf 12885426193) (lf 14966579351) (lf 14966579351)) (lf 95509714830349899919622172) (lf 122060287959190) (lf 16980484269))) (node (node (node (lf 79791760533807327459983364) (lf 17114579134) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750308872) (lf 126458199326806) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5167947843) (lf 52232909938719)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 7969930299079227113608) (lf 1876069)) (node (node (lf 102814874558611) (lf 15435874309) (lf 102814874558611) (lf 102814874558611)) (lf 12953526441) (lf 16040714439) (lf 16712016073)) (node (node (lf 123705863954585) (lf 16643981329) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956091) (lf 1117015867454570648) (lf 17114718439))) (node (node (node (lf 1286277) (lf 3227913) (lf 1286277) (lf 1286277)) (node (lf 58827026571307) (lf 138553498501216) (lf 58827026571307) (lf 58827026571307)) (lf 1026932878649892996) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3342673) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 6241394717) (lf 11274616839) (lf 6241394717) (lf 6241394717)) (lf 34638576115739) (lf 15101206729) (lf 495455339820105770)) (node (node (lf 2886000675) (lf 136349643374616) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 122610379350171) (lf 16040927441)))) (node (node (node (node (lf 1204359) (lf 16913465572) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 106115691323553) (lf 6510321693)) (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (lf 7315234859) (lf 127008023044291) (lf 53332622835744)) (node (node (lf 252215324504653832) (lf 3252619) (lf 252215324504653832) (lf 252215324504653832)) (lf 3825508373) (lf 14832738507) (lf 130857387475110)) (node (node (lf 6375596059) (lf 16643981319) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 1761367) (lf 15906726117))) (node (node (node (lf 1105927) (lf 139104127525053) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 117661166649416) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 1826911)) (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 114912455614661) (lf 1013431976446263456)) (node (node (lf 7969822190145161560200) (lf 12885426181) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 7449731147) (lf 128108608659625)) (node (node (lf 35736342749209) (lf 14362001425) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 123709622509769) (lf 61030076833871))) (node (node (node (lf 7379382255801213173892) (lf 3162371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 139652339056726) (lf 128105521160359) (lf 128105521160359)) (lf 55530505183301) (lf 69825364418591)) (node (node (lf 1677893651) (lf 3162439) (lf 1677893651) (lf 1677893651)) (lf 11745452199) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 16643981317) (lf 120407194820755) (lf 120407194820755)) (lf 16711622825) (lf 44535523156041) (lf 9150634525732254580904)) (node (node (lf 123708011454621) (lf 17046683665) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705567) (lf 1794139) (lf 17114718383))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 136354743648356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 10256777031044749778950) (lf 3244383) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12953460911) (lf 129207314800843) (lf 61029808365639)) (node (node (lf 10805813403) (lf 12885426183) (lf 10805813403) (lf 10805813403)) (lf 279256166205571098) (lf 680003) (lf 131407411765419)) (node (node (lf 3615787041520735256611) (lf 105564391079976) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 17114325167) (lf 999920078253801626) (lf 15906709681))))) (node (node (node (node (node (lf 548869) (lf 1071986469257216176) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 125355600674856) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 1810525)) (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 138553901154406) (lf 102815948431523) (lf 102815948431523)) (lf 98530627489893313900199942) (lf 9371954918371161194654)) (node (node (lf 118208171548823) (lf 3228003) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 5436448843) (lf 495453140528185382)) (node (node (lf 12684894365) (lf 14362402902) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 6107586627) (lf 130857655943338))) (node (node (node (lf 1597603) (lf 136904768684216) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 869299194305118384) (lf 105181121531399715726917660)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 8486466157489772093574) (lf 123710025179345)) (node (node (lf 119307280507017) (lf 1106053) (lf 119307280507017) (lf 119307280507017)) (lf 32988704571412) (lf 14832738501) (lf 66527500755017)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 4362575917) (lf 47834259308566) (lf 130307900350637))) (node (node (node (lf 1122439) (lf 8523726910) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 128656283091016) (lf 57727649128487) (lf 57727649128487)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 1812127763) (lf 3227961) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 114912455614601) (lf 6778806307)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 8120639529) (lf 14027448519) (lf 136904835915945)) (node (node (lf 53330676293661) (lf 15033573472) (lf 53330676293661) (lf 53330676293661)) (lf 1135012671898730668) (lf 136903762043033) (lf 69826438291503))) (node (node (node (lf 630789) (lf 3252619) (lf 630789) (lf 630789)) (node (lf 8560118009301034123428) (lf 136354072559706) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907571876035) (lf 140202833862875)) (node (node (lf 204821) (lf 3195211) (lf 204821) (lf 204821)) (lf 16040583343) (lf 12175256455500821782594) (lf 486445941139210276)) (node (node (lf 1286173) (lf 17046741118) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 114912858317001) (lf 59930565173323)) (node (node (lf 8265006124671624741008) (lf 109961363914776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117051) (lf 52232909905947) (lf 140203773485231)))) (node (node (node (node (lf 286739) (lf 811091) (lf 286739) (lf 286739)) (node (lf 3020234789) (lf 138549740404776) (lf 3020234789) (lf 3020234789)) (lf 292768064666468384) (lf 6241869901)) (node (node (lf 385055) (lf 3162391) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 118210990497987) (lf 1843297)) (node (node (lf 14429708439) (lf 3178861) (lf 14429708439) (lf 14429708439)) (lf 3959840803) (lf 6241787981) (lf 128108608413863)) (node (node (lf 14832607389) (lf 15033491552) (lf 14832607389) (lf 14832607389)) (lf 103366643761306) (lf 5570600981) (lf 59930565189677))) (node (node (node (lf 172037) (lf 8389492796) (lf 172037) (lf 172037)) (node (lf 10847144907794593103878) (lf 123158187999296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 869298094524989600) (lf 139103053766861)) (node (node (lf 270353) (lf 3162407) (lf 270353) (lf 270353)) (lf 11611234469) (lf 57729796874311) (lf 123709890961569)) (node (node (lf 101715631349897) (lf 1187973) (lf 101715631349897) (lf 101715631349897)) (lf 12416508055) (lf 1695823) (lf 66527500738601)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 68723839311901) (lf 122610110881943) (lf 15906676941))) (node (node (node (lf 1122313) (lf 140203773386943) (lf 1122313) (lf 1122313)) (node (lf 3837138962656239321096) (lf 119861129461846) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1613893) (lf 69825498701855)) (node (node (lf 3025491222364862709779) (lf 3244351) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 128106595131529) (lf 7181459523)) (node (node (lf 87421711769747) (lf 15033475168) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 14966972619) (lf 15638241449)) (node (node (lf 87046201075363972919820304) (lf 15436226662) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 136903761928345) (lf 17114718443))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 126458870415456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 123710025162911)) (node (node (lf 85772108734596) (lf 3178833) (lf 85772108734596) (lf 85772108734596)) (lf 35737416605737) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 6241361947) (lf 1187975) (lf 6241361947) (lf 6241361947)) (lf 34638710399003) (lf 123709085556937) (lf 61030076801067)) (node (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (lf 140200686117039) (lf 414381199000682522) (lf 16040960233)))) (node (node (node (node (lf 1204357) (lf 2072825) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 117660227125306) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691421873) (lf 68725718605853)) (node (node (lf 1302673) (lf 3326231) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 127008023060679) (lf 436900847076114464)) (node (node (lf 18143619768329) (lf 3162479) (lf 18143619768329) (lf 18143619768329)) (lf 4094058517) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 15436144742) (lf 6375612447) (lf 6375612447)) (lf 35738222026797) (lf 5503483924) (lf 68726792429613))) (node (node (node (lf 1220741) (lf 16980484317) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 136352327729216) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 1008927827197264028)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (lf 12685025453) (lf 468414498119122952) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 11275378728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12349390998) (lf 7449747535) (lf 13282196222757233557544)) (node (node (lf 14966841503) (lf 12886089792) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 118761685827734) (lf 9298226494919463764140))) (node (node (node (lf 79791760605864921497911300) (lf 140203706269886) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 128657222615126) (lf 101716705222823) (lf 101716705222823)) (lf 55530505150531) (lf 69825364451407)) (node (node (lf 84672462880915) (lf 3178821) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 8560226109437932765320) (lf 59930162520133)) (node (node (lf 120407060603027) (lf 15436128358) (lf 120407060603027) (lf 120407060603027)) (lf 12953526425) (lf 16040845519) (lf 16712016041)) (node (node (lf 123708011454623) (lf 16644186232) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 1117012018962432152) (lf 16040911055))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3277149) (lf 47830836387863) (lf 47830836387863)) (lf 11879702701) (lf 129207314784459) (lf 15369543845)) (node (node (lf 4093878293) (lf 11275395112) (lf 4093878293) (lf 4093878293)) (lf 34638576050203) (lf 8265082710607389065360) (lf 495455339819909162)) (node (node (lf 3422871587) (lf 138548666662936) (lf 3422871587) (lf 3422871587)) (lf 17114325179) (lf 121510733373595) (lf 16040927409)))) (node (node (node (node (lf 1335431) (lf 2039929) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 126456320278586) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557171377) (lf 68725987057741)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (lf 3288703013) (lf 127008023109831) (lf 53332488618016)) (node (node (lf 252219172996694024) (lf 3187075) (lf 252219172996694024) (lf 252219172996694024)) (lf 4093943829) (lf 15906480331) (lf 1908841)) (node (node (lf 4228112407) (lf 16644104312) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 52232641470535) (lf 16980484331))) (node (node (node (lf 73735) (lf 139104060407996) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 119860189937736) (lf 15503515811) (lf 15503515811)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 119310502125765) (lf 1013430876934635680)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 4362543145) (lf 6375989319) (lf 16712016103)) (node (node (lf 53328528793625) (lf 14362484822) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 136904298930391) (lf 61030076833839))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 123159932829786) (lf 128105521160357) (lf 128105521160357)) (lf 6778593349) (lf 105784551419033653416149022)) (node (node (lf 1946329107) (lf 3211591) (lf 1946329107) (lf 1946329107)) (lf 12819226795) (lf 1663051) (lf 486445941139456068)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 16711622809) (lf 53331750412361) (lf 1925227)) (node (node (lf 123708011454617) (lf 17046839422) (lf 123708011454617) (lf 123708011454617)) (lf 11732417495893935505438) (lf 52233044189267) (lf 140203773485287))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 138553766936676) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 10256777031044682629126) (lf 3277151) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751766697) (lf 129207314768067) (lf 61029808136231)) (node (node (lf 10537361557) (lf 12886007872) (lf 10537361557) (lf 10537361557)) (lf 270248416591036442) (lf 679955) (lf 130857723322570)) (node (node (lf 11208532131) (lf 109962437656616) (lf 11208532131) (lf 11208532131)) (lf 17114325151) (lf 122060556427418) (lf 15906513073))))) (node (node (node (node (node (lf 155655) (lf 130857723101360) (lf 155655) (lf 155655)) (node (lf 2751766563) (lf 126455112319016) (lf 2751766563) (lf 2751766563)) (lf 35738221944865) (lf 6510321755)) (node (node (lf 253959) (lf 3260687) (lf 253959) (lf 253959)) (node (lf 129204227498147) (lf 139653412798566) (lf 129204227498147) (lf 129204227498147)) (lf 98531217785703672605851654) (lf 9371954918371161129118)) (node (node (lf 14429659287) (lf 3309923) (lf 14429659287) (lf 14429659287)) (lf 483379) (lf 5167996997) (lf 495452590436827174)) (node (node (lf 14832378013) (lf 14630469639) (lf 14832378013) (lf 14832378013)) (lf 104466222637226) (lf 6107586579) (lf 1941613))) (node (node (node (lf 873787397950718084) (lf 2072701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 109964048269376) (lf 56627600613411) (lf 56627600613411)) (lf 869299194305118368) (lf 123709890977997)) (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315365933) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 119309428007063) (lf 139269) (lf 119309428007063) (lf 119309428007063)) (lf 32989107224596) (lf 15906480325) (lf 66527500754985)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 4362575901) (lf 51682885550102) (lf 139104127639757))) (node (node (node (lf 1237127) (lf 8523595838) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 136352864600136) (lf 26940786647049) (lf 26940786647049)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 3422740499) (lf 3277113) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 128107668906183) (lf 7181492323)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639513) (lf 14966989007) (lf 128108608430249)) (node (node (lf 53330676293657) (lf 15301640209) (lf 53330676293657) (lf 53330676293657)) (lf 1135012671898730652) (lf 136904298930377) (lf 13503516619794991923246))) (node (node (node (lf 368669) (lf 3260675) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 138553095848026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 123710025195679)) (node (node (lf 237589) (lf 3244363) (lf 237589) (lf 237589)) (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 15906709733)) (node (node (lf 2214830107) (lf 139271) (lf 2214830107) (lf 2214830107)) (lf 1116998273120665752) (lf 123709085573321) (lf 59930565173291)) (node (node (lf 8265006124671490523280) (lf 117657945423896) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953575599) (lf 423388948615282762) (lf 140203773452495)))) (node (node (node (node (lf 548883) (lf 811059) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 139649252048936) (lf 55528357437477) (lf 55528357437477)) (lf 292768064398032928) (lf 8389369947)) (node (node (lf 647199) (lf 3211543) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 127007083520195) (lf 53332690051153)) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840787) (lf 7315529805) (lf 131407143297191)) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 6241689621) (lf 68726792478797))) (node (node (node (lf 303109) (lf 8389361724) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 125357211287616) (lf 11342766243) (lf 11342766243)) (lf 1597507) (lf 139103053766813)) (node (node (lf 401425) (lf 3211559) (lf 401425) (lf 401425)) (lf 12684992683) (lf 44535120453641) (lf 123709890896033)) (node (node (lf 119309428072601) (lf 10200743941) (lf 119309428072601) (lf 119309428072601)) (lf 12819161239) (lf 5436465227) (lf 57731139051561)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 122609976533143) (lf 15906676909))) (node (node (node (lf 40134926082057) (lf 17114710238) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174991453258285064) (lf 123159664394326) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4899512387) (lf 52232909938767)) (node (node (lf 10134659219) (lf 3277119) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 128107668971721) (lf 7181459491)) (node (node (lf 102815008792731) (lf 15301640197) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 16040714443) (lf 136904835899561)) (node (node (lf 123705863954589) (lf 15704342545) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244527) (lf 1117015867454570696) (lf 16040943823))) (node (node (node (lf 1417361) (lf 3178761) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 128657893703776) (lf 1400875) (lf 1400875)) (lf 1026930679425286276) (lf 140202833862863)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (lf 11215841098488869093392) (lf 129206509478091) (lf 15906676933)) (node (node (lf 2214830101) (lf 10200743943) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 14027432137) (lf 58830516477995)) (node (node (lf 3422855203) (lf 126454038577176) (lf 3422855203) (lf 3422855203)) (lf 140200686117023) (lf 423388398255423514) (lf 16040960209)))) (node (node (node (node (lf 1335429) (lf 2040037) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 119859250413626) (lf 95119098552483) (lf 95119098552483)) (lf 106115691421857) (lf 6510321741)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 118211393151171) (lf 53332622934048)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (lf 3422855189) (lf 14027432139) (lf 127558852591782)) (node (node (lf 2080595991) (lf 15704342535) (lf 2080595991) (lf 2080595991)) (lf 35738222026781) (lf 50583038361620) (lf 13429720636300764741676))) (node (node (node (lf 1351813) (lf 16980484285) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 138551351017536) (lf 15503532199) (lf 15503532199)) (lf 6644342851) (lf 1135028616763637916)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (lf 15906250925) (lf 468418346611163144) (lf 1013431976714764448)) (node (node (lf 7969822186296669536392) (lf 12482723845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954029718) (lf 5302214727) (lf 15638257893)) (node (node (lf 8191210140627843104918) (lf 13422362641) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 999917878962077846) (lf 1957999))) (node (node (node (lf 110512261243017) (lf 140203706269886) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 136353804124246) (lf 97318121824393) (lf 97318121824393)) (lf 6778560579) (lf 69825364451359)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 8560262138234951729288) (lf 59930162520101)) (node (node (lf 120409073885339) (lf 15704342533) (lf 120409073885339) (lf 120409073885339)) (lf 16711688377) (lf 8781650092566125297862) (lf 15638012073)) (node (node (lf 106113677893785) (lf 16912449553) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 9150593986187843141784) (lf 16040911023))) (node (node (node (lf 1679493) (lf 3195149) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 126459138850916) (lf 58827831894059) (lf 58827831894059)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 47830836371475) (lf 3342685) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 12482723847) (lf 6241361941) (lf 6241361941)) (lf 279256166205636650) (lf 712787) (lf 486447590205374506)) (node (node (lf 6644097059) (lf 139648178307096) (lf 6644097059) (lf 6644097059)) (lf 140200551866543) (lf 122610245001371) (lf 16040730801)))) (node (node (node (node (lf 1597575) (lf 16712016089) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 128655343566906) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115557171361) (lf 68725987057693)) (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (lf 4094042157) (lf 7896134315035445444742) (lf 123710025212121)) (node (node (lf 252219172996677640) (lf 3219847) (lf 252219172996677640) (lf 252219172996677640)) (lf 32989107339300) (lf 14027432133) (lf 66527500755045)) (node (node (lf 6375596055) (lf 16912449543) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 52232641372183) (lf 15906726093))) (node (node (node (lf 188423) (lf 2089087) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 123158724870216) (lf 15503581351) (lf 15503581351)) (lf 5570650179) (lf 53332690034767)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 128106595147973) (lf 6913040483)) (node (node (lf 32437539397651) (lf 13422362629) (lf 32437539397651) (lf 32437539397651)) (lf 4362543129) (lf 7449731143) (lf 15638257865)) (node (node (lf 53330676293663) (lf 14630469649) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472877) (lf 123709622509721) (lf 69826438324303))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 101716705222793) (lf 125358956118106) (lf 101716705222793) (lf 101716705222793)) (lf 6778626117) (lf 105785658228184424664121374)) (node (node (lf 172051) (lf 3227975) (lf 172051) (lf 172051)) (lf 16040452267) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 120409073868947) (lf 16912449541) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 53331750395977) (lf 61030211084387)) (node (node (lf 7084274890716363292816) (lf 92369177608216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953575611) (lf 52233044189259) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 139653278580836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 10268893331) (lf 3293535) (lf 10268893331) (lf 10268893331)) (lf 11879686313) (lf 981897982156300482) (lf 495453140528414790)) (node (node (lf 12684861595) (lf 13422362631) (lf 12684861595) (lf 12684861595)) (lf 279255615845777434) (lf 6107619411) (lf 130857723322538)) (node (node (lf 11476967587) (lf 117659019165736) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751483038) (lf 999920078253801626) (lf 15638077617))))) (node (node (node (node (node (lf 286727) (lf 130857454665904) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 128654135607336) (lf 55528088969251) (lf 55528088969251)) (lf 292768064666533936) (lf 53332555817037)) (node (node (lf 385031) (lf 3293455) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 136355146301546) (lf 129205167038635) (lf 129205167038635)) (lf 98531217821735768159698950) (lf 9371954918370892693662)) (node (node (lf 118208171532435) (lf 3260777) (lf 118208171532435) (lf 118208171532435)) (lf 417827) (lf 7315497035) (lf 131407277777095)) (node (node (lf 12684861589) (lf 14630838362) (lf 12684861589) (lf 12684861589)) (lf 104466222637210) (lf 6241804357) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 68726792364093) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 117660629778496) (lf 56628003282983) (lf 56628003282983)) (lf 869299194305052832) (lf 139103322218715)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (lf 3984766962290204688420) (lf 1646665) (lf 123710025113761)) (node (node (lf 101715094446217) (lf 1187845) (lf 101715094446217) (lf 101715094446217)) (lf 12819308711) (lf 15906611405) (lf 57731273269289)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 8389140541) (lf 423386199232135190) (lf 139104127639725))) (node (node (node (lf 1368199) (lf 69826371108926) (lf 1368199) (lf 1368199)) (node (lf 2066251531580122365960) (lf 138551887888456) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 5570224147) (lf 3277117) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 128107132035269) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953443865) (lf 16040730831) (lf 16712016101)) (node (node (lf 87045020344130017658339344) (lf 15302008932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1135011022429847708) (lf 123709622395033) (lf 13503584176538449985582))) (node (node (node (lf 630829) (lf 3293443) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 139652607492186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 123710025162959)) (node (node (lf 86321931657363) (lf 3260747) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 12175328519692063703115) (lf 15638241477)) (node (node (lf 1946378261) (lf 1187847) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 14027448521) (lf 59930564976683)) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (lf 12953575583) (lf 423388948615282714) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 679987) (lf 548899) (lf 548899)) (node (lf 6778331173) (lf 105565599039546) (lf 6778331173) (lf 6778331173)) (lf 292766964886405152) (lf 6241869853)) (node (node (lf 647215) (lf 3227927) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 139654620758136) (lf 129205167022243) (lf 129205167022243)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 3825623061) (lf 6241755205) (lf 130857454854342)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 6174687300) (lf 68726792478765))) (node (node (node (lf 565253) (lf 68726725247036) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 126456722931776) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 663569) (lf 3227943) (lf 663569) (lf 663569)) (lf 15906218155) (lf 44535120437257) (lf 123709622460577)) (node (node (lf 6789122479188201341064) (lf 10201636888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12752191654) (lf 5436465223) (lf 66527500509225)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 122060287959238) (lf 16980484301))) (node (node (node (lf 79790579942186610048679940) (lf 17114710206) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174995301750325256) (lf 125358687682646) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 10403094675) (lf 3309887) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 8560262142083443769540) (lf 106993846205060452603936802)) (node (node (lf 120407194837147) (lf 15301910628) (lf 120407194837147) (lf 120407194837147)) (lf 11511308769138242289688) (lf 14966972615) (lf 128108474212521)) (node (node (lf 106113677910169) (lf 15704662122) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244511) (lf 1008925627905540248) (lf 16040943791))) (node (node (node (lf 1679505) (lf 3211529) (lf 1679505) (lf 1679505)) (node (lf 25841543503907) (lf 136354475212896) (lf 25841543503907) (lf 25841543503907)) (lf 1026932878448541828) (lf 140202833862815)) (node (node (lf 17044108140563) (lf 3293521) (lf 17044108140563) (lf 17044108140563)) (lf 11215908654132681342992) (lf 120410282221763) (lf 15906676901)) (node (node (lf 4093911069) (lf 10201653272) (lf 4093911069) (lf 4093911069)) (lf 34638576115755) (lf 15101206733) (lf 495455339820105802)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 122610379350219) (lf 16040960177)))) (node (node (node (node (lf 1597573) (lf 2072805) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 123157785346106) (lf 125905424130211) (lf 125905424130211)) (lf 106115691389105) (lf 8389402717)) (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (lf 3020251173) (lf 127007486173379) (lf 436900847076114464)) (node (node (lf 252219172996694036) (lf 3309935) (lf 252219172996694036) (lf 252219172996694036)) (lf 4094107669) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 4228112411) (lf 15704580202) (lf 4228112411) (lf 4228112411)) (lf 68723839311931) (lf 6174572564) (lf 13429788191944845393964))) (node (node (node (lf 1613957) (lf 16980353213) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 139650862661696) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 1135030266232406172)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (lf 12684992677) (lf 468418346611146760) (lf 1013431976714698912)) (node (node (lf 7969822190145161576584) (lf 12483338298) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12752044182) (lf 6375989323) (lf 128108608659657)) (node (node (lf 1318945) (lf 13422960712) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 122060220711062) (lf 69826438324327))) (node (node (node (lf 6198790635083801870468) (lf 140203706269886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 138552827412566) (lf 128104984289447) (lf 128104984289447)) (lf 5167980613) (lf 69825364418639)) (node (node (lf 1677893651) (lf 3342661) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 8560262142083443769480) (lf 55531981545509)) (node (node (lf 102815008776339) (lf 15704563818) (lf 102815008776339) (lf 102815008776339)) (lf 12416524441) (lf 1712209) (lf 136904835670185)) (node (node (lf 123705863938201) (lf 16912621692) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 1117015867454455960) (lf 17114718415))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 128658162139236) (lf 58827831861283) (lf 58827831861283)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 10256524826167014998022) (lf 3162463) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11879702697) (lf 129206509461699) (lf 1892455)) (node (node (lf 6241624093) (lf 12483354682) (lf 6241624093) (lf 6241624093)) (lf 279256166205636634) (lf 745555) (lf 495454789460115498)) (node (node (lf 6644129827) (lf 102265856147496) (lf 6644129827) (lf 6644129827)) (lf 140200551866527) (lf 122060556427466) (lf 15906709713)))) (node (node (node (node (lf 1335443) (lf 16712016057) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 136351925076026) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115557105825) (lf 8389369933)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 8486430125394151096454) (lf 123710025212113)) (node (node (lf 101715631349911) (lf 1105925) (lf 101715631349911) (lf 101715631349911)) (lf 32989107339284) (lf 14832771277) (lf 57731273498697)) (node (node (lf 6375858207) (lf 16912539772) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 51682885648454) (lf 15906726061))) (node (node (node (lf 319495) (lf 69826438225983) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 125357748158536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 110514274869385) (lf 7181475939)) (node (node (lf 50031738724379) (lf 13422862408) (lf 50031738724379) (lf 50031738724379)) (lf 8120705081) (lf 7449862223) (lf 15638257833)) (node (node (lf 35736342732825) (lf 14630920282) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 136903762043081) (lf 69826438324271))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 128105521225897) (lf 126458467762266) (lf 128105521225897) (lf 128105521225897)) (lf 97926681079912863791333380) (lf 123710025195735)) (node (node (lf 1946361877) (lf 3342663) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 58829979639883) (lf 468429893160960036)) (node (node (lf 837756402579759250) (lf 16912523388) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 12396576851988690042896) (lf 61030211084363)) (node (node (lf 8264866511433774596240) (lf 102264782405656) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405487) (lf 52233044189211) (lf 131407411994799))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 128658296356966) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 9371954918371161194702)) (node (node (lf 118207768879251) (lf 3318163) (lf 118207768879251) (lf 118207768879251)) (lf 12953460909) (lf 1053955576194228418) (lf 495453140528414758)) (node (node (lf 14832345243) (lf 13422878792) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 5839151171) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 119858042454056) (lf 11476983971) (lf 11476983971)) (lf 1581121) (lf 120960977551514) (lf 130857723298000))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18e44e789d7016a01bc0368be30c1a26fc33189db10821ed440288070dca1eca5f1c63917c626ec32f85bd137e269c601c57717e92f8e05b80b50aea2fdc4d385c7136e2f8c4e388290f0a202439a8c0193962ffe23e859e97fb1e1c4144bfb93ae01bc03586030c6e1a745f489b70b72171c4dd8bf9934e2fde2ba8bf581c616425f8c9d7016e02d45f84bf38f0a20225f4c0b7016a2fa45f8c71b10122fbe3c2882897d32fa44144bed87d210a25f4c0b7016a1e145f4880897d70e9c4164be9939e02dc05a8097012a20744e98be3138e1cd4372874b139620144d586c50f6a1fa41a188510dfa11f44dd83e907e616f44d989af134e0e5c5f3c30517cb038c18f4be38d7e2f863c38bdf88b61b6a5eec0910f8a221c47f891697b709cc13b85e70bca04fc0a184e109ba2ac2470c91b11c10f16222851708dd0f0e1e2807707852f6635e86bf15021f245434b798ade2de25ebc35117ab08d41344b13877e2c4a5e9c7d504721c425e8c351065d2f3e0ec86310d692e9624d8ba4979b149c03e86310f652f2e29184689793126438785b70faa1f4c08580a4978f148c2374bc58faa201a5e1c0b3016e26ec4e185bb0d712f06036806f016e1ecc4044bbf86822ef6026811c97772eec520872d14092eee38f872113f52ee630085f70b6e0344316815e898316c426085b6976f068c0d78426958b18b45624bb58a9a15044034b6187d61f6442a4b2187d2214254dcb61153624c41a18b20975f171c35c4ba989221c3a594c7d10ffd2b8639e871095372e7454d893d16c22cc44968b290b7a25245d78b21067e24e4570802f005a00ac597859312ba202c36f881712992ca607685b3175e11cc5b08a9b127a03b45d48b2897630c042114a9b95362e725c1cb0312692a6e598892d00aa03b4493891f0b822ebc09b85b30b62123c0d380a517062a6c49c4b83924e247c0768b31125a170402a8baf026e04d40c085b3091e16c40d380a5092625440db8b6107fe0cfc0f086a70cd225845d88b8317670f2c1984bb18e360bdc40382e104d12ebe598835712592eb640482d70ffd2eae116833295c32d840768927123e1c6c3918951046a1c4419a83e715c12ea6391802f005212ca5d3c667091e16d254dc3e515360cd25d2c7d30e1d2e8e4aa878712992e86161840c973f088c1994b6192b22d845cecb3d12812e6e3e5884c96c32cc449680ed0b862d84598835b12592e66016802b06492e5e1d38b0c972b2544588894c972702441ed8885122a23325c8c47d0df92cc65988959068a2c86016802b0642203c5904b5b8a622d6a47bc91b11ed2cbe017802b165d2226480886b812221ac4444b89873a0dda598cb3d16612d5e2be863b0bcd2cc64a080ed16ae2cc419c8b6096af25045988b5696ff203c2c94b318b762cc44a44b57928203b45ab8b7f12712d5e076894117122d5c4a44b8f8886127a5c6c7c110812e2e23985b6971300ac01481c502392e1e0ae838c8f571eac03e4b858c7221125c1c57110862c4420687b50f6e253417389550e922e063cc880296ff0d545b04b7d892616ca5bdc7af10112de63d5880896a71ebc5a94b778d7a1bf25bac6bd0e012dce1ee833096e308d43884b6f87e60e1a5b6c64510892dae3f2884c96d3124c3874b678f86210a5b2c33906612d8e1268223066d2d86493891f0b6216cc19983310366153c5afc2df01492d76324869916b714cc4204b598b7216c25abcaf1128a2d5632f85b096a71ec403e4b5185ba0e325a7c38f070d1c163db8704912b246c44a4b4d8b7616c25a5c8450a7e210a5a4c66910a12d1e048814711022d1648e88969687167c29e88409683193c4224b3f860210a22fec66109f217f259ec02f00562ce259dc56910092ce62ba8592966f0e5c4164b358ce213e43004b33876e0e1a598c02f0056204c4ae8b2f8c2e165a596c7d1109d2cae182832096532544593c23506652c9631f8844964719d42db4b21805e00ac2c94b1f860210aa58ec39106e92c6e1ac8332963313ec3004b1786be0c041344b158fa22132589c3bd00f92c4635e802f005a1b7a587c6730b6d2c36304882c961711ec37e4b0987960cda583c919115d2c161f4833696070c14580c02d00560c8257fc4810b3e14fc37e4afd88e6167a57dc4930e292be6016802904a12bde48c88dc95eb1b144084af38afa1934240859e95e300bc01585770b252bbe3e888069173245445c4aed860a0e7418e4aeb88b61b7a574c6bd0db92b9e2bb881095cb10c428284e308be238448d88d295bb154456e4ae3851e1e0a570c2e30fa6029256fc78715512b7617180a495b71afc3bb4ad984fe0e2256bc7d710992b5607189e895432a840084ad3829a0e1a568c15d0bf52b3e1f08386959b116c2c74acb90960e1a564c7cb109d2b1e42e8010955f00441088aae958b18ac03e4ac387ea0e3228dc77d0f060aec28d807c9583080c1004abf80d2072443a891d113d2af64408abb80d2217c43a4ab990b6037455bc85900212ad627d878095670394558c011155f01a442c891b10e51e9e43f891b11d51e963d387a500f92ab627c8aab8cee17da554c3a710552a9e24985ae954b1224551c4f508912a86048885d123a220254fc88101212a76222877a953708c405280b10166269c54cc357026d2a5e08285b2952b124c549c2350e29) (q (ReplayFast.packedGroup 6 0x3b42d9440188021a5242dc20f15d11a76037806b18c61a7433486730c651a76636863913b61a744e18c9510b5325e10786de992b02d405b879b10e7301c402485b939e276c3018967124e029c42088450f6a0b3c3de87b7139632444e986950322024443f885b10e6324c38d87350e7a271c4db86bf1856116c5758c090b2e0a8c0b68068992702dc05a8806992302dc05a8c8f8e76201a646c7850db5322e05b80b109261d042df84d69907038c1904839841e0c7234ec9db18c6197c4df85770d3a20e464189b299131af4643c817138d32163cd87e89907180c6408bf5134d320605980b118ff04141a981369073318c32f89bf0aee31b431c8603016e02d42f38841108a04ec3da83cb07a226bc1c38839100931f6082813698db318c037806b0c6e197c31a4c63812e024c6368c630d0d31ee1c389ae98db01bc0358c6d0c6e198c31a4c6d98da31e662e886298ef15d45ff4c639376180c05980b10d3a318c6288c7581aa04c4639c0e3134d31c605980b106720d2c09b89a698df201c40487d10f52272c38e89c698db26ec6318c6b8c062fe405980b1026203546284c69838a1a52633c20f064931960768c6098c718e407689bb18c315d42d04c5f81da168262ec0b7016a1f2c3cd880498b71ed44014c598aea163a62bc7b50df9315605a80b106b22f52629c7b5109931462ba8590989f08ec38c4c4d84761c52625c4ff0c0131261e88b24988f13fc2ff4c458f6e1bf2621c6451081310605a80b106b209aa61fc47d0e0130f605a80b1046a098261dc7b70dfd30e622c86da986f15fc55b4c358f0e20ba619c709066d30c63c3882a985f1864616c5790af62ac2615c6bf0f12117436d4c29848a04725f9c0b7016a2fca613c967124e029c06c80e1156130860df80df022d2b1e48e885c90bf217c22a8ac6957b2af40484c1985420a6c2074c138eee1dc428384e297db02d4059833f17da26ca5fdc0df063d2ce60718b3897c7071434c4863939e2f8c409881713a6271c5fd89b3184230644e5886313b6309c60989aa984f1c7435f80b7016a024c035820f15d21e14402883b0f6a1bfc1118c25135e0fcc1c38851066e03442f88160984b0cfc18283910639304e5f1881313a6205c4e389cf0d7e02dc05a8c250f6a201440387850eaa304a612cc2710c6276c5f1881313a62fec4d98817138e308460c89cb0e3a273c35f80b501621bfc37e822308e630a4101826504c20ca46168c25185530b605a82230162273c5f18817138e2fec4d98c211832272c40989d30e3a11cc614820304ca16dc4dd847d18571d544db4c298d7e02dc05886df15d6112c4db875509a5309e43189db17c6204c4e98bfb1366205c4e38c211832272c38e89cf0d7e02dc05a80b1184e1bfc37e82231852099440482030f0a2ba2614c755136e30944284c278f6a213a457c7eb1075218e5f1881313a62fec4d98817138e308460c89cb0e3a273c35f8967014e025403687b70dfe1bf4420884304460b2c29d819f07960f4404889af11060cdc197838510c6049414988af06ca079c12082289833273c60c871b15de276c40b89c70d7e02dc05a8809100e1e143da8771108609b41e583d1184d2bbe05b80b515dd306640b89c7139e02d40588c190406083c4d582350e7e0992613c385135d306635f80b7016a1b743c28c1898432f8c4e78817138e1afc05b80b5106a308460ccc19101130865f18835184202dc05a8097012a1fa44024c2197f601b403583c107e630844e58be31026274c40b89c717f626cc19f838f106a308c4e786bf016e02d4428884f0f6a1bfc37e8809044630944db87551356083c19280e3065e0cdc09289a6984b116c23e89bb0ce619a44df89c30aee18142c74c2197f601b403583c118230fcc5964bfb97c6205c4e3881313a6273c4b38927016e02d40538097012a2fec1c78837106a0edc4d7830518463044610834313562024402873f0fd1308635f8811063e0c742bd85790b160394104821100221b6c42c878910b6307e439806898231afc60f8c11109d307e18280b50166307c1e58c20984702dc05a871b1011307e18286bf016a02cc1bb813b183e30862148339063e0c74071820f134e0d744d54c1f909617ec57389be97f7273c5fd8be2983b18e435b4c198e361cf439f89b7135630561078aea97f7305440b89c71026274c5fd87b50d7e02dc05a8c1113b61edc4e58805100e1e1439e8c13981226da608c3e3109a26bc1828ae7102226fc2ba867313752fee1e5884307d2276a5f1cbe313862fec4e789d70c2e304460989b717d626cc60c89db016e02d404b809500de01b4414882d0f0a0e3c1ce89af0e92200c3da884310820f2c31c863f070a26fc14985f7004613fa60cc9d717c6270c30b8c19182a306e1c7882c98330f8c4d78c17873a20b260ac0b50166109a609c815016a02cc25385d7105220b45f58785071e0e744d989af1826276c1f18426982702dc05a8c130f6a1edc40187351395304e05a80b310860f2c1a984209823275c4e789c70f0e2f8c607c9c3181b185c4144c098e522f7a5f8c309156d2f8e5f18bfb016e02cc35b863917e230244ed4c0b8896134a604c71b016e02d44038c078f6a21025f8cbe317f602dc05986b713ae198c4df860d17e12ade42d8ab6980b0f2c1c7842697c72fec05b80b30d6e) (ReplayFast.packedGroup 6 0x23fc43d4d438c9e35062be859e8d5f1abc4044521900214844034d3f834e10a269ec1d9084d2b1e563801091ab246446a4d3b851a0e12697c2031a5d1d5e1c7838482f71d5c2e58822819f033c0bd80e89a7307f410f4d3783fe0e1269ac4730e1d34ce30186949a63015426c4d2f8f0a1bd2696c7570b7e208a695c7b7108134a62af87a78f4e0242693c63f1081349614783849a4718e44204d21836e046a68fc1a102f2077a68ec179070d344e68986fc9a370e3c4154d198eae208a68bc7990f36206268ac6091051344e40585a29a2315c44034d0f871a0e140be851a8f571eb43d548d992362362686c235065d342e11a8bd09a1308ec19b4d0788fa1692611c61d184620b2682c6591089340e24e85430aa2200a680c3f115b933fe16e829299fb18bc318807c878301e403d83c099f71c743804cf987ce04041984cf7943a0e5c5184cf58a4215ca679c6bd17bd33c622d8a3a96bf011c5af4cef8fb20fd44274ced85ee1f644034ceb94222854674c5771599339e1fd885099cb0fec33e885099c7266c0524ce1835e16da66ac6bd0d7e29fa43fc91b10fd302e22284fe9227272c13789d7138e1c1c30185750b1e116c4db882911bb1cf4664485d9236244a137c9c704de302c1b8862713961c1c2ba8599016e02c4301858f10ba112c22d85d1136e1cf426c485d93961c1c1b885750c4e270c301858f0896117422d84550b2221743228cd513b5217606a89b7021e272c4b380b7016602c405389270b3e1684348869508e603b405d852f031e05b4269812f090a1d1419c88db11ba26ac48e891910ea217445080690022071c10583a3060e0c7266ac69d162909be38383710aea166460586271386274c4e3869d12ce029c301871d0d7a33542e8810f04de164437e8aff0e02168c2cf82cd0176191c66fc09101ee221448a889084df1c1c23983711816166431386030d3a274c4e18cd50b9a271c2ba80b70162337c4d9858f08961174269859104de31e44ed426f938e11fc24086450b421a4434a80bb037a070c25386bd12ce029c49387550abe26ac47588ed1236247442c887f10ea00440488069044a0824183826f03f1337e1b88c0b0e0e166431386030d3a274c4e18cd50ba215d405980b118f2276c32285a101da164406a8353025d3376182831c99ab271c66a89db0d7a1c7437b85750b3202dc058809300d625ac04b858f0896116c64489b709a21c042d184a5044603b401084470c02057c66dc3f3066d33562ba86450b1e112c644859e9967088c3804c89816e02c4239847d1965302e383869d00d601bc30188130c6e02dc05986b90b922fe25c0c0b7016a1f245c04bc38fb62132383c70713a6204c38389d30d3a33543458bc297d31af43908c968e0f26ec3838be913b6275c05b80b50166180c414882d0f0a0e3c40287b510860f2c2138c0a990b02dc05a8785100a20243e48735139e1e1c4e34c2382de1a52605cbeb13651c1e4dd869d0e0e16dc2d88c0b016e02d441988630f922012605c47317d2276c4e58ccb190a1c6c64486fc8e0f26ec5f489db181611cc38389cb102e20cc66589c718462dda383c0b7016a20cc40287071011302e4dd810506e2189c40d869d0b5e175c605873d1926328e3e48862981726ec5f48c0b0e363212605c9bb1396328c082881b06e2189c34e85af0bae180c6058cda99472fa466589da981702dc058880b1946302c2c74cdb93762fa44ed8cd913961bfc111810510360dc4313869d0b5e175c5f480b501660cbc41b8c85084e1d541b24cd98796210a5f4c69d17d231746378b15109a272c3da8ca50dfa11cc43185ae99af11cc07685b697d3275c66a869d016e02cc30186b9109a16e43e58be9136d3356035806f0c6d334e08289a699a3038c2cb4ccf8f6a1df21b8c69d016e02cc035806f06e21ae43194ccd841e0c82665c0b7016a1ed43db88050f36273a642c0b7016a025404b8c93190a2022664c0b7016a1e143c388030f92273a661c7b5108531ee1e583d118f532fe2be8bfe99771d1c4044371937e01ac037860319760dc44dd85b90c6a26dc2bb8cbe8c9b0f44421437186e2274c037806b102618d21b8c9bf19761a74035806f0c060dc4327864d0ca2276c6618634998f1d244044cc58d7e1b72661ccc310992fb619c8bec9987330c2e38c01136d220e441809099871ed440d857d0b32259c05b80b1014e249c4d385d318de1f4465289cb18a2163c57386fd0dfe0364225842f08e607cc00884d310c21d5448c89ab1106089c0484cc188fa168a600c7b50fa232944e588978e462e421b8c9bf0afa259c05386031802276c2f285e7108221142cf85a1059e14f40cd843701860244440891d112e238c628858f02ce14140a284e506e21da44084cbf8b1e116c6434c7381da04ba600ccbb137e15f434e860318a231cc2e38c01136d32f6366881090ab0fa442a4cbb80d601bc3194c01909a1f446004c6f816e02d438d8c6e99731d2c4d54cb78e361c8c57789ca996b00840ae8c4a996713444db4cb181da1692657c355085132b64d58bd7139532ae1f9884e9953273c3e58804994f07fc1494ca58fa21f2c4e586c5139d328e39e874913961af44e34ca18f0a201264fc38f084132761e5884499370f744d74c99816602c4082835b026d325636286fc98db11cc62b4c638232))) (q (q (ReplayFast.packedGroup 6 0x37466e08605041e21141ec83d71ba20d040b2c5770c0a1a4434a8b5b10f2228c0e381650bcd374634a81b7084a373e1c78cdc8a07140c296ca1712ea26b450a8a130c0a15dc69385910bce17942d088450d221a540b680bd032a051429682cf1b9b2d1454f45038a060d0c5008a0313fa27fc182857d12e224c44d4884507b20f5c6e5c605102216442f385e50d821b0c34880bd0a5a2a82281c36b108a21041ec83d7060a2c0c2818a01140626a44b889fd13fe15f42cf86050bca1684408853d0b1e164421880bb1b931b0c5504503908a0f5c1ec8841060a37244c689c514d2293c52e857d0b3e181440885e50a7a1a4421f87690a062a7c45a84e49b932c0c182884507ae0f64395820f063a0e3c1cd8399084a108c0db82e704920944111803f01520cd40768dc514b629346e3c5770b41371634a8b5d0c2a2af21b5c36b1b870cfc1a189f886d721141e889f9145628b45138a290aea0c141078605063a0dac2f34dc18722261a6decdbd1b7e296c3278a4c9b7f18fc3228a4a9b7b29cc52c863b14cd36ee33d867d003936e62a2854f09ad36de1478d0e9b6b06b40b04db3869a01341284db194fa1cac5064daf834e077a6d6c2dd05c2080211cc2390e3136ae1478d5f0ef936a66af877a9b4f028c2a5878313060a426d2c73d0e1d368e02480450b6536862a784a498771b1461d4d9f94da18245304d999b323676545878714f9366e0d6815e9b332a2c6c98a7c9b2f33543c386da9b2b247c48a8d938d7e1b6a6c8c09f0d091a0e04f86868cff1a0c050867e9a7306c40864b338162016a4d1c01f05b20a440368018933f0424198499b85521df24cbc07902bd264e02480470e3125fe0fe897e931f083c576498b86b627aa4c3c305067620e24c1c77b055e1e0a4bfc2ab043525ee1068ae892ef1c745884025928600924b9c93b12ed25be4af897292d7252c4b7496992b625aa4a3c96312d1247e4ab891e923b24fc48e491b925e246a48cc953123124564a78914921b24cc4864907926e241a482c947120924ae1ee8b32814b24ac05249039256240a47fc92911fd010e01880428073248401c48d1804e2342491c0351a71016e018805a80af00c402b405980620162028c0a900a1013e054804e80a702a4029405180760142027c03b009d014e01d8052814b248c052401d803a029200dc01b0149006600c80a4804b260c012497792f600924b9c99f004925be4c5802492d7266c01249699346009248fc997004924764bf8024923725bc01249199326009248ac98f004924364b98024920f25dc0124905930e0092481c96b004923fe4b480248137026c012409981320092024c0490049011e02380248087010c012403980720092468c91f0049027604e8024808b0114012406991a201a2008c8d10021224e4688892812323fc048486791fe219a477c8ff11dd23f647f88fc90f3245443c4869922a21a2432c91510c9239e48a890691c7245447346cf92321b3a430c91910c1230e48c88c2914f2464453488f9232223a438c91910e1232648e890c916b247447148b3923a22d2455c91b1191222e48d88b2910f246c45548859236222a367c9030d9d21f648286ce8123221c0484879910a0242034c87d00d121de43b806890d321e4034401190d20042433c86700212196432801090c321840084cf38e3e33ca5e4c01d1791340e0248d0290b300b442c4cfb8d7a33ea610c33d18412f0605a8bc08e0b1b14382417b86c605ea680c0491a01363e1a98cf890b71c8442d42ef815a0bba176c0ad05d9071e05581c6839702ac0e541c981560722109c02d042503ee01e80fa81ef00f407b40f9807a03e2114c03f045108ae01f822a8907010424144878082121a242c0410909117e017845e95cb00bc572405180520142027c029009d158605785608abf02bc2af40538052014a69cc2ab1a7133d605b8cf49933170c64c4b818e6a2e025c7c049171d2f2e01b8bca98ab1d0c62a4bc7806e2f1a252c04909491276024849c8943012425044a38092128a24fc049093d11b601b846c80b7010c02d4573816e15ca074c03301d10c0e05a830283bb02cc0ee41e38166078a02bc04300ad079605981e480b3010c02c41df8166077a56ec04915b90436022810c88d300dc23440eb806603aa110c0350441078605981e0847f011c11f446f806e11ba235c03708d511c601b8470843f00d410f421d806a087210dc0350435347e0598d1e819f00cc0674c0b8a2e302a1e2c037078922962dd85ae90b31af436386c90022084c42c891b114936360e2833d0811362e0c586371b1301ec1e44d8780aa04da6c2c49b0e31360e35b86b103b6174a6c0c47d1a8535fe0ec842a9afb13e43bd4d7b83aa10aa6bcc5530a8a201a6bbc8010a8e20226bac4f90fba1dea6b9c05509ad35c624985b69adf16e42d74d6d80aa04e26b5c21904d535a647084e29acf056c1c34d4b871209b43b8488182f2109243acd4f0f7a0244440891d10ea352c3c7878d00d1359623184489ac706b41c34d618ade1ada6afc79d0f3e01f26aec287070921fe43f80909ab713b43bd4d59855e0a4a6abc66310a1355631c88509a2711f46894d5388fa32526a8c1b70d35353e30e8d4d875e20b26a5c82b10520ebc1d6861b00d1352632588449a8f037c1d7831e9a8b05d418f487b80d2) (ReplayFast.packedGroup 6 0x397c1828e7b1cfe0c6c73c4e7f8b22165c714845d183d39ce41d85fb071e39ca730c9a9126225c47118817140608247388e5f07fe0c1442283cb07b20f5c6e28e77036e071c071831f071e109c73f883b1d021ef47304e8190fe2a7c60f8e3b08ba165a73fc93313560bfc5624e719cbe2104421864b0c920f5c737c87f11062a7c60f8e3b08a239ec4304e6d902639bc7368a33136225e449c8e711cfb0c14107872b11c6375273dc57b01ba1642228c57908a2163a739c13b06ed39b61c88cdd0bb239bc1e88843072239cc324864b060a083c40b898d138a39b273cc377168e0dd2739c305108a0f641eb83d1136225e449c8e5f1bf2371473b8e73038d39de44e889f10fe38ec73acb5b0d2139ce0718321041e39c640b8a2c9cdf0c142ec89a912e227e41e883911086211432586491cdb397c18f837706ea03745a34c99934e32644dd4e6b88b61b8a734c6bf14a5399e22d85969ccb0a143be4e63837a1022730c79b140d388e1088e229cbf0c141cd8e5d81ca0c7a72dc1a7084d396600e8019008d395e026824e9cab1dc428387769ca71574728c04d096d386610786bd10b61f0c70c4ded8d7e1efc6f64e4f90662b143bd877d0be613e427d82a905020a144c98019176e034a726c20f19b9392e10786e2968f0b245a34e458a96302a6f0c8eb0abd00260048a711bc239145374e498f6a348a722ca0114b63914723c81714d139161a18577138225244c48305041e204471c83210d821b0c07280dd156e307c721c60b16053906249873d1c7f1f243874de180123782717c44b0b2500260048961134227645068a9114ce15dc4098a8f06860dac6f7c81714f9372e284869a86d7083c6ea400986d6372c71780090c7e37ba71ec81714b938ee30c8615157538e61a18df9860a37e2004cdcb001237be6f78a5d1c6f205c5324def8686206c182820f0e5637bc471c32102cb202c2c586de801321141e883d707b2140c42083050aee18147158165102217942c785910d2a002404487690a0a03944714e2f9c5e2994546863f108a0f2c1e88e2b146a27cc1aa8dfa9c6b205453d4e2f9c5e18fc7184e33840a082c6164e2f9c5e38c64098a629c5f21141e883cb102628cc7158e2d9bfa27c2715c605180538a62bc857b156d389e30a8e009c4b1cb45754dcb860a282c4ff8dcb1c47205c5014dcb8c7e21141eb83d90aee25c449889a91b95388608281329c3f038c4ee4e1d8b0a218270dc3d11089386636f8a9f0a222aea70bc883111e03ea70ac79700d22442709c9c913222af2708c54f1b1e1a12707c72f147d38360268e0b838a046a704c1050b61381e3658e058b062042701c227044a2a82303c6071c0315743484dff8f521ffa6fec3531bf704141984df9873237de105831c9beb094412781e90455234e46c88d286d736f41b5881714ca29c44ce89d514ae2a442ba8605108a0f641eb83d10b22038c0b24bdb97b60dd26f9c55109390dae33f836706d537b636e8a9f0f122aea6f1c3d907ae2af2153c6bf102109ce106839305d609cc1534ddd81da0cc26ebc1431561374e29e8bdc99d7245c3e24503815e02ac34c436b86d60f2c6758503142e24d44ba8a19142a284c30285770c76163c22d84550b22039406e852d8bce37b42f245038a5a37646eb850314b6292c2ba8dee8a0715dc281863b14aa27f44a089b91302374a6ecca69149e18ec52e4dd79bb2378431d8dd6937f26fc00e801900362412296c52d1bba25344c68a69149e297418285750c0a20442cf8de30d2137766ee8a5513fa25044dc8981149629341a1820f0aee37526eec5750a0615d46ee8def928a26144de89ff14c6374e10783431ba9140e18288110a062132296cdd314d2293c52e8605060a15d440885e50a5a167a6f3c45f0022235a296c6050b1e14142c880dd087e26344a685351bce1b24362852c9bcf2c5453a4de3887614bc2c8858f01ba12a42848de69ba737646f18dd68a071af435f850299d736f46f78ceb108a374a6f8c305102137be6de8845144533ae6de8dd91bae33ac4228a7c99d721146ee8a7286d70dac4288cea9bcb2f6c3b84ceb9b7a379450b893512ea286450a8a130c0a15dc675858f18a2179c2f284a708aa039406e8dec9b9b37340a24ded8b3e16846f48195102205141838861113137ae22a8484854f1e2c1534de98d7a1b0c6ed4de59bca204c53d4de788be234c46c8ab70d9212126f2cdd71b7a37646f1cddd1bc3204c5384ddf838e21a44514ddd8c0a15dc182881115e2163c62885e50d7a1b04361845b01ba376c2cf48e3838e139447188a29bb7010429a84850022237a6ecc81314ad375e4098a649bab0c14408832119ba1b0436180e501ba0e6455b8c1f1ba31854581c45d0b1d14b6272886111c90dae428836a8a0729ac3ed8a6c86d736f46e9836b14de282453c8a63143e37045198305041e27444cc8dd106720d4c64189f086d7374c6de852d1ba636f41b583ff0a060ce41a9884507b20f5c1828b031baa280450189a912e227f44ff857d1b9537566ea80e30642083c5348a4f14ba18146284dd592da26944f4816513cd374e6de8a8f14fa29cc4b089a113b228345118a5914ce083c2be860506860c142c7881108ba11542c8831d0bce1b0c05e816707322ac2281c50314de28244cc89d114f2298c50f8dc11466)) (q (ReplayFast.packedGroup 6 0x3ad61028ab09d67160406185a09d630c146fc831f10d202f444d81469d5f37e455d4e9380123a4c756ce8914e53aae0c886949d53205453e4e9380123a4c7448305073a20ac1ba88430f0a1d8413687b50efa29b2753c0e506453a862e18e089d2700241e583d907ae0f447498e89138628045158ea1068227a46f7839d102a29a460b86030c3e18844f48a2b06aa270c4a589c1129226244158c310f2629b460f887f0a560cc41978d8f01fa1a1c2fb84fb008a08dc00d4ea5902a29a2751c75110453a865008815131e29a25a1c65716853a7e29e859e9d3b195c5c64e9b902a280a74cc81514593a5e40a89ea9d273a4c7448a009d2b37ec4fe4e9387ae0f642ec8e89131225244e08a6f1d230d0c182839d182e20ac71c8cdd1cbe0c7c289820501ba162460f887710c2204444a888b0d96051c13d837a9d13185c60b4e758c9239d2742c0e10239398643f8a9f1c76393c2c8858f08ba115460f8e4781b62b1a6e4c73d16d1217e45a8a9e863307d440886df0616217a0fac6c30d822b1a004c00903ea0c645384b2b8f6e29b218cca7314020c6451583910676393472343199026205c534820f138225244c483050bb229bc1a18e4d071e0e6c19080dd01c627a418c8845108618e46e48b2b1499372629f85750cb2204436186c11cc12cae6c783531386252c08285b706620ccc23983e504463a1c67d8a6a863329bc39589c1129226241e583d907ae0d4c21182e70492088c19a80ed020a29342ba85a10b46204432b843b1b9107d6004831914162a440fa8b2b13e539f61e88d8c9ce338ec5fa8e4f8af215ec5634b2b9ce22a3472780e306822caa738c0e3068225744ea899d060a17641b38e7d1cbe37e418f832114f60e3c1c882051d0a28d473883cb07b20f5c3da883f1cde37145c687bd036e2a0c544842705fe0be43cc87350efa1c4473bc1ff052138d643081951132051a0faca0b03ea0d0c546833b146a0ce44eb8def14ae0dae5b685750c8a0f2c62f833083eb282c2ec81f5151a0dac51a8dc11c69393e1078e3486d7176450581f5151a25744ea899d102a29ec727836a9bdf0d846f74e4f8bb2282c0fa8a8d06c2275c2ba8a571bdf170c4118d8f020a16c42d98331066619c438583e5003608fa0fac9d5133a07d451a83d11d0a30920fac10f12ba27544ce83ff1d1233744ae89d51bf20ffc4ce810f1d12393c1eb83d91cbe39dc3248a9f1c7621fc60f886d1cde0d4c1e58305071e37bc408842303ea0b9c123858f08ae0142744cdf91cbe08147428e7107b20f5c41f8e769bdf15d452b880b07fe37e472f810f12ba27544ce83051c9e0f2c1ec83d706d239dc3248353020a39bc19a822303f10c6618c80088b17039406e8c1f10ee2adc438822500a2093218cc3190b1536361c88d8c90fb15d452c458b941a162c4098a8e8b170d0c4ec89a112c239f46f743199026162c43e8a09102e3a2418c88449d1704145be431994060d144ee86390c8a27f408285b70b6211cc2e089fb0e52116c258868d0b1e165c405831915d53a261a289dd06720f2c19880ed020a27f4716c64518c121f62c5833910260d0c19d8341146638b44f8887d10893a1e736823b0b6e19c472c4b7d8b822df243ec9d312b618e4322887d14aa0f941f381050b6e2b7442183331cda2a0411f87b7003607fc54384f90f0539b611d849b1cb138b64f883cb10fa0cc4076810518c229526eac45b0b2521f63228dfb14a9162e40983050bb239b41ff8dd510fa162c5808e5f1bf20c8406e80e31c5a3a1c7448e4f07b20f5c73b86490c8a39bc43f8a9f001e21b444e88bd183e38ec0e3869b0aba0144177824704a2088c701871b102e293c53a8afb147d39de73b81c71b89393e182832101c603746fc8e5f1602210c422864b0c92393c737887f153e21b444e88bd183e2d1471d81c7028e1a6c1be855d03e2014417782469c9f0b0c16482cd048e0df412481470e5e226443880509c5b0c14580872b1c4639f401d803f0499388e05480ad04a1162e2c583cb07b20f5c4e9895b10fa3a4442087b51c462e343de8a81150e1e6c3bd84f3162620ec3168ac51c9e0bfc07583530845388e43e8e91108227444cc887f1c4627444ac8e5f1bf23a2c7168c1f14aa117462c4e918c8a2954716c3050642038c716458b90fa210c5b6858a9d1f116c396858f10162baa2c5ca550f6a0c142c583209d1b0b0c16682488b17388c4e8899912b20dac405858b0dbe1c6c3968721148a2da45404e8b8c0627444cc89591bf2337471d838f153e20ec3df879b150d21f61ff83050bb200b410782050416397c7438e891ce23a1441f83d907ae371473b81c701c639bc5ad8b8d0f7a1a4430a8e3310f620442c9843510f93a2640b898c9d0b2114324864b1086397c102802d060a3a141058205041e00b418286151c7638cc43d8a9f10221efc3e182c910fa10d41ba831b0b253a1e40b89c49d0b39ec73085791d07163c73cc4351021398643288611136220c0a38e829c47205c53c4dd5860a26a44d58931126625c450488171406388c1908dd501c6202c2ba858b13ba27f436f871b0e3a1ca450289fb0b82124c6d287150b5e2e943ea867500363962711c817140625c449889a9060a176471182091ce2398431c864b0c9220fc73c86031c7617ec54f813b1d070b241be4e798412) (ReplayFast.packedGroup 6 0x3e5e3e487109f2715f440846ed8d3a15c43a484d90dda119c40482ff00fa07647b986ba9f1b3d6c4f84f039eb6278a456c3d1060a002418c8813146a22b41c78f030b923c6c4f94f0386aa208c40a873b0ea229ec5418a4718cb083c22d8ecc915b204c1e88a3506aa0f2c7c68425036e038c45685c51f2522b6071835510461d447c9488588362de218cc3d1060a00244568319071e22144ce89d512ba28d45468343063a0c7c10280d517ca03744f985c70b7a076c1a98b33148e295c097857501da31842d1865708ea3c0a442c38f07a20f2c182888512b6274c5198b130c5e15bc78d89f10b8e16f41a98a551b060cc431c8c64910b0e3c1e883d9060a0d0c71c8e4d16020c7418f82051dc6038c06e8817145a26344a789c5138e27ac1de8b130b8e16f40ed8cfd0a0215bc51f8a4f0d6e307c31c88849f2b02bc05484b713693d06329884086330f441eb83d907960c143458f95133a27544ae8a8d1f1a0d0c71c8bfb01c62f9418c832106d229ec10182051f2e3e747d18f9b0cae295c2dc8a470e5e3d027d1c7850f323e8c5444fa585de37d27cac3d107960c147d28f9514653e961e883d707b20f2c182868b068638e45808ee30632205c4c689c512be038c5f2832106d208147cb86031f3a20ec3c2879b14ee3e8e3de88410a6e1dca7d0c64f149d22b61e883cb060a0024456895b13a62a345198f95071e2c4c317856f0d76076c78d89f09f2b3d6c4f8834101c6205c6668a78915b0f441e5830506ce0d0c456838f17ca3e544eb8a3513e6016e0ed835308520acc1e3818b030e1aec09c857100b53e561828343071e2f9472683d1102e1a74516894f13d60ef47ca81db19fa3e7e2b786ba9f2b2c4c0188033125e3e1e0ed8353027122b61a183d107960c144568e4d17ca3e3440b895f945a3d6c4f548ad86860f441eb83d907960c14345839b07320c647c3899d13aa257c4ae89d7146a29ec7c680e30642080c1028f970c0622b47ce8f951f3721045c687b51f362a0a7cecde31dbe143c72785929f371cd438787ff0dea15c42b78f99888611a27cbc0e31cf62fdc2c88e4f1f053e5631c86b10d6a15c40db8f93977e291a456c8ad0f553e1e1eb83d107320c641e5869d102e28b44a78f870c06189c67e8a5d05fe15dc21183531f132fd44f54f878d3a20ec5a988ad83b23e2218cc343060a1b44107872b16020c847b080dd02ca0c6440888ad117e1b0c35e8f869f230bfc2134f8f8aee179a7c6ca351eb627ca7c5c2ff10093e2621387fb0d752f3e32f8bce9f0f08ac7c2c2ef04913e0e446889f01f6072c08b4f8186ea3dfe0f5829704f53df60f782129ef7038c08c4f7981ba21827bbc39d182e20ac30f86211bf221ec4878f77131e1e527bbc3051eeb0dd43b088429c43076c7104f738c06305a710c3531c413dc619e8be49edf12f4221846a9edb038c6ea48899112196a7b5c4470a9212727b4c6cd10c13d9e44f81ca9ecb03740fa4f638f0a392a7b0c03b007e2634107824c9e8301347a04f5f816602dc38386b69ebb388c10789c49eb7076c7acc35308493d5e31386b69eab063c0e54f5188ae12c234ecf51016602dc34e86ba9e9b076c2de8c7e979f2f3c3138f4d0bf6074c0af80d116a93d4e2bb830501ba050c0654f51816602dc35c4f4f808200f42d14f4d8c4e197c35a4f4b80d223c27a4c5ed0bca050c09f860b15613a9e182839b1d4d3d1e1828df91cbe0c8455ccab9183d3d1643c8a9f11f6196c2bb8abb1e87115c305858e9e832d6c29d84b49e7f0d0c19d8a32954f16e45534f3d8c2e2cda79dc47d1e731bf4405859e9e6f18741d0c3a110593cd66118e01183d3cce16182cd049d3cc6151882a9e5f1e3c4154f2d8b823822795c6c9044a1bfa794c4450a2e11aa793c47d09613c9636588609e4711d478c4f21838605d434a4885910a2adc23a80c69e3f0b041274f1d873a3aee1828f1a83ef07dc75d4ecb90f622ec1ce83051d952bf62ba8afc9e370d045f24f158c2e3b92765caed1d963c5278cc57f0b3d3c5e015802d06453c561bd820504f53c4e1ce8c171a9e20ac30d8793183d3c4609a813703020782787c5750b3d3c363a08b689e17393c46d84829e1316fc5534eaf86822fec7574f078a9213fa77ecefd0bed3c167448a6e9e072b1c76f4f01950e1afc53c4eff809a12ca779c7bd1de53bf60d685fe838f071c43c88a29df71a6428586949db71cbc0268eda9df308f438c4ef781da046277ac237065d35161828d449de7083c3958dec9de31cdc5b44eef8d861b042898ab0968f0c1418f837706ea03740cc8b469a8b0e6c6a24eed8a262aea775c39106ed3ba6102832097f70c141cd8bfa9dcf09b43be4ee5815e02ac34d4ee38686397a770c39f10560a641ba4edf87b20f5c54f4edb96b614f425a4ed78f2625ea749c5150ae5002674980091dae3b6a76ec3770bbe211276dca5b1db3183460b4ed79d12002276ac81513193b4e40a8a5c9da3182460b40c3832a030c0a34ecf8336064408d4ecd8d7a1c8436f4ecb832e3ac2764cb45028d3b1e00d890c9d8b006c4b44e018c363802063c5a50b3e031c07b4ec3817616042d04ddf9576377c54f4ec185fe202275fc7b715013af62ad86989bbf192473a8b5b0c36377c34c4ebb8eca09ea014c02b00522cc408c4eb9820a04d275bccdd1bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x201419b84170665432e00b8013002a205c4b78037006a0e9c86286f520961d24486893f15522fac28986210c2e18344a589052192246c0718f1b0dda0c94407907b089a164a864c1050b7a2d52863c3f310ad43160098015002e205c4b790c38f0a2aa2860c017002a004c40b896f006e00d439a86f50f0a4304554893aa18300540098017102e25bc01a80370e6a1bd43c290c107ba402c49b50c1802a004c00b881712de00d401b87350dea1e643c2807321821f5485f50c18026005400b881712de00d401b86f50f0a01cc388823d217f0a4c4158013002a005c40b896f071e0e741c28906a17b0b7c11f50bb838a41b285cc2e1047d42de1a981db08412d8e1c78017002a004c7ad8427123606dc026811d02360c6c0768b62a16b0c2440850b3847e0cda858c32f066e42be0828364a15b24fc01980311286174c2e6857508fa076c63985a2a1570d443a58feca1530fa442750a78a5e1582298c69b0a62157a852c45b1812202c2c950a388fa157a850c617105930760db8c1ca13f17d43bf509d8c061ac284dc60d105942665aa8904a12f15dc3068590a12b1bec2cf4df7874637da849c3a3063a424614d8406a11f08cc38b40cb81ba032a846c3a503861022845c28d0719422629d86fca10f25bc842c61717d540363f2900ca1070b643be4ac3851a2b0a840c60d17d541fe1d38406a0fb205c4b7507b925224840138eb584163ad272ec3a51cb941e6336884ca0ef195c23c859ea0eb1b044304eef925224840138c590dc63bbc36f5073908a2d2c444507187920e1a837c0e3023941b60718116a0d7045c0db86b4a0d30e9c5f250398b9240e2833c3610b963a8a832c0e31999418e3a98feca0c3393c54f505f929e005c00a801312ae36563c38d94a0bb0e3c82dc603105941663de887ea0af21b40718050a0ab1e4472590538a1e20a2828c0bd0289413e0ad85faa09b00dc01885710b721362825c037006a1d2c37a5049823a12bc2af504781c601c403a901b0c65411631f88450bce0f2c09d8386a087038c494802717ea164c0bb850f20830ec443488c6a00315dc800503f8dae204281ec5130dc540ee409896ea0730d847d45037802e005400985bb0b9217144a1891b127e40d622d8b38a06735145a34fa9806600c47d450318b923ea2817c539205b10c42714411806600c420a8411025d40ae3238eaaa04f056c8138600a05319e442850278ef20e32812c0530231408e1c7883aa043038c78b501f87da214280ec3b707093fae07681051fd535261ec8d48a037005c00a80130c06189c48290198aee164280bc5090a1631622acc92f129624a449080330062009c0db81c90262227444f85c710fe2aec2ac893ea02b404c204817102da3142809c17702e63142808c2091c9d403e3be891ea01b1f9c052500b873a20aa804c23107ca0cd2803c21107460c72802c28d0ef9400e3698828a003204436b85929fff16341904ffd8e563312369c8110da6163a7fdc3210db2165a7fcc55f03821a6a7fbc3e9165933161078cc49fdb00c401a8fec9feb1cac7f9c20f0db93fc63368ad69fdf06dc0974fed860209aa7f5cc6112853fa636086c3156d3f9e2bd8579155d3f9631c8b2112c53f8e00b801500261cec3a98fe192322fa44864fdf909e19f433d83eb01493ae601980311d713f763c986c10d862ac27edc79b0ef53f661f188509faf0b3c55e4fd58e0203cc7014fd39cf608441048fd181ca3f3e22e845515613f360198031039e1a96080812e83cb07940ee86a5034a21427e5c21119891e8e3d187a100f93f2603c80770f653f1e3a884d89f8b11fc2408aa09f8718145fa4fc18f321ffa7dfc0e30b253ef62b884d69f77110c2524fb98ae21aea7dbc387055a0e32162c2c503e209e27dac6dd1f67203418e4fb1834e07727d7c3f307093eb64e1801b003225aa7d5c5fb0c02062c28c807c955f08245574fa7875a1e4c4154f9d8d860c1c4084f8d80822aec7814f17873a0c7a781c53b033e2a7a765c57f08ea168a456c23506b2099a376c0d706120c7a02dc8ad00123b2c376805a9d230d044c746ed86ce20941e183cb0dda3c744f885c70b7a076c1a98b3308520acc1e3818b030e04bc0768e909d63006c00e80449d2329542ba8a450b42168c31c847308fa360c54087fd0fea1c3a376c39d07ae0f641828c171e2e1bb47c6860d0b8e3ac44da897d1d211bb61ce830506862f9202dc6ed00120d9c45688251d960f0c34e839d07963e9c02d8f9c8ddb00241b388ad104a3b2c1e1869d07963e9c376805b13e11bb67d3800906ce22b44128ecb07860f2c3768b331d623c0c4f146ed86ce209437683c29f53076c09c4f0386a6076c21481390566061c1e34ee38ca62e32765c8ad073a0c140048ee31e360f441e58f0307a20f5c1ec83cb1f1a171c7654f8d982e1834182839d1e2e25b44d28e909dc722b41ce83d1079600247718f1d12be3e6c7814ee387a20f2c0048fa71dc63c0e7c68a329dc722b41e883cb00123ea4765ceb11e062892758c343073a0f5c1ec83050e5e38e47718c1710563c5c18f860d0c3e16242c688111f2a3ac4765876506f53ea645683d107ae0f647d48ed9127225e44d88e909f5322b4376c0090d3a15c460b86030d76076c49780570dd93e9e78e88ac9f4711a437a4f9d93e227ac7cdc3431c99) (ReplayFast.packedGroup 6 0x1c4423982230962092487ec55721df0b9c40150bb889e1b0436f50379242009c1848b9f860e2ada228c55709a5102e85d893712760054009801707220c142ac894f0bfa102c48e8b9f08a20cc41978dc1063e24cc071823121de24ba228c9371276005400980170722114481b89690ab2253c2fe8031006a0f2c7cd893304d643661738406973f114400b8015002640dc4b480370062159c2698473091e12444a189190aea2e7a85dc451006e00c400b801500264364012840b123a41344a590bb21aa159c24784d2a17724ec2fe90bb066143561f883ef0149102e2288017002a004c81b8969127617f42ac894f006200d4394845b21c224cc133823504d6246417386bd18122bac104821121d6038c18d892f0816435286cc0150026005c01a8451206e25a42ac894f127617f4018857521b224fc39490e11266099c11a891908fa2e7a86cc017002a004c81b89690aea114486c84730b462e7c076895306620ccc11e849107e2029286cc599006e00cc01884d309aa15c42b385d121b2252c09780ed02023fac71680a50c72258c3ec83ef10ad2e7e2ac894f0b4633ec0768b9ea1f7193c2d050f98ad21ffa87bce2d128542ee00b8015002603b408290bb123543d60e28116a1e72d6c2b050ef82020292874c61f106111462fe8017002a004c38d8559129e24ec490802721d224cc3aa873f127e246422d86bd0db62bac151820921d6037407180e521de14342898451096e2adc878c86d009d43be4948921004e2aec60f886f21db2adc0278477096543ae4948921004e164c2cb880f1c52144c72e8c1ea1d31c6c2ac894f1252248400b8015004e004c10790e1123a1cf448c885b1d9a117422a90e706120c1c55b88610b160c941d183a510ed162e2ac894f08aa117410789291242009c07190570b160a7c12850e78ab2253c10789291242009c1908df701c6162a870c559129e083c4948921004e116c5758e8f1c96202c40686c30d82144c2c98e5d1bee2ae281bd0e11296005c00a8013206e2474872c5c51d4540de870894b0ab2253c81b8559129e116c7f18822a1c703b408b50dfa076185c86f50e1802a004c00b903b210a24ea86fd069101e2fd25d9c0ed176543761ea8abca1b715f431d85a0a1b301c409081e1034a0cc286bc5c31d7143161ee89371296431400450d5866203b40828943217315d4660500d802a403485c50cd8aa60292865c45b2157185c62c45fd867242ac4ad8071006600c401a90cb0bfa24ec19d833d126624bc3a98267065a04bc09a81a50b9207822fed0cb002a004c00b90ab12b615644a7807107ba0f941f3893702be0294409896f073a305c61886030c2e183448f894b0bfa2412865c0150026005c855895b0ab2253c865890d06760d041078973125e40ec81c894b0ab2253c83386171d1e24fa865d0ab12b60ce419783310ea608c400a8013002e0ce42ac894f1fda24ec19e892f102604044b780a515522fac3c287870c1a247c48290ad89f21f343bd48ad8e8622b2855d0ab067e24ea855d0ab12960d1449790ad06720d0c4998bb1218b3f340388017002a004c1e583e907ba0f944b1815f014a21145b688430c7e00944828105166a0ccc4ab82350f6e2462860c3e91a1942b61a2892f0672005c00a8013068624cc856896f076e24dc1828411a18200c401a841308220cb413050c18ab2253c00b8015002634341988919020a1af44a190bf8aea2042856c38f214142ae40d8339002e005400990ab12320cfc4b98fa9068a246a7f7c1050b7a16ca205c03300620f2c1968fef081542ae19c8031006a42ac49d834912661cfc11a8266a1570ce41a189330e7e3fb2843c5750b453ea60188f4d1f52171c856507b8b8e3ea2825c5f7201f154c3bd4b638322064c4224559802e00540098815102e25bc4948037004e00d48608919219641ec4a1857516c624ec1d390c50dea412c38d8749121a24fc23e8bff0b4606740769087201e0cdc19983cb06ca101c2049015021e0bac1748559039212c444f84571575403e00b8013002a2464111823f05c21c0416c86c5201d421e00b801500262d8c49d8817210d3dde1f9885096c7005c00a801320f6250c8608575102e25bc8558f7716c6252c30b8bf5125e0d4c198832f1fd608fc31c864516c2258a7bbc017002a004c855890d2196205c4b78929004e0f2c1f483dd12c63ddc49b4b63802e004c00a90c1123220544b490ab121a1c9483d8943219615d485f893f08fa168c0768331066e0d4c111823f05a6246c3808b63101a3c6a85fc017002a004c83d90c1102e25bc0398037006200d42b8874909a61bd425287850f32028c85f507ba0f6432e00b8015002620544b4833f068625cc8558932a0f7005c00a8013102e25bc01890cb12e641ec4a58f4d219a246c48290d381c6425a83dc017002a004c86589732156243440b896f006e00d47448d4f0c2e241c4148e7b0f0a1bd43a4893f20f624bc868c353219f04145b9507b8026005400b881712de185c0718bf50b2e203c2bc845720f60c82866c017002a004c86589732156243440b896f006e00c403a80351e9a197c48d80e3219a1bd482687850f3224fc4148bbf0c0606dc2fb86b70ad213fa866c0150026005c0188f4d1236038c855890d21821b943a4893f009a046407685b7093e15440518569047e)) (q (ReplayFast.packedGroup 6 0xd444b4891b121a1c747fa8411004a24dc75c890500e6241c1ee8fcd02c224ac1c3896f1fc70e3c84d4fcd802a027c08590b280e7258c7718017002a004c486805b00e63bbe32a88449d730ffc00b8015002600cc1aa896906a6246c2ac894f06a2243410786bd0bfa3fd475c8eef01c60c84192880f060a410a777c013002e005420880250bfa00cc1a8890d0ab2253c1aa89690d7a3fd43c286f7131e1e1c483891f07ba3bbc14687cf1f9a427c1c64eef8026005c00a803306a224342ac894f0bfa263c48383dd0822009437b823f1dde3f7e08583369f9b0f741a883550ab20a343e782f905ca2004402832b09821d62777c013002e00540198351121a15644a7835512d21af47fa8787123e1e1485680a4926f0fa449b867310a124de1f48559129e083c7668511002e0054009893712de1e1c564891e926f15644a7820f1d9a1af4494892100e2009c0098b211fbe36d43da892b0dfa3cac49b842f1e8d104600b8015002600cc1a883531236166420889631f9a3bbc4824fcd87d240a41f48013021a0cdc806884e9ddf0fa42ac894f0d7a15f47ce881106123ea42d080f31ddd3ea61f48d549ddf1bdc4948921002a009c2d0859f01da3f1419b82bf047d104600b8015002600cc1aa83ff06a6246c1a885fd1d3a3bbc20880f318c13bbe00b8015002600cc1aa85fd06a20d4c48d83ff0cae1964208c559129e005c00a801312d21af44868ff5041e1c74494892100e63ae420886ff1086089c5c94eb9854a24fe0718324882324a449087c3153e23243db8559129e083c7668511004e38643cb840b875e037c1924073907a005c00a801312d215644a7871d121a24a4490802700b62fec71c8e19108500ce20580330822258a019c033081601cc3aa8fec80e7005c00a8013121a01cc019840b07fe17f42ac894f127e1d4439e896912321af44c78ff5120e1e141ee832f044608fc75c82e105a6252c2b88804993f417c11f493f80e600cc20583ff0bfa005c00a8013193e419c4b4893f120e0f7419782231d7241ec4a54c9f80e600cc20583ff0bfa15644a78017002a004c49f890707ba2dcc19780ed0446327c4b4872b041e3ae4124894b05ce413408681d308513ae62ac894f0e5624a4013820f20aa3e9c6a7824910f6230417782c30582210a64fcea30b8a16fc87b894a966b185c5fb493f80e615644a785fd131d01ce20585fd0ab2253c00b8015002625bc59a8073123624fc49b83051fda4194486493f881610444b1807307ba2dcc49583b7035224fc68f8424966b102c2088963006617f40398b3512963ae464f83dd126e1d540044c9f80e2077c20880170026005448d832f1dde327c49b4eef876e109264fc30500122f9412b8c9e9d73102c208896307ce0cc4076810b21ed10461f48b21082206c41984b35881617f40398559129e00540098017127e0f9c0e9832f084a10a41c783b704ae24dc726890c927f005c0098015123615644a7840b006617f449f85b9128604342ba80e316e6164c49b8305207e0c8249fc40b002e004c00a891b006617f449f8b35066203b4071901b20d52cd61f280a50aca1ac43139046927f18e464e80370062004c198832f021a16b433384d1014a1a9c169842880e700cc2058fcd082241ec039441187d22c84197884f05c24332039c94b0816258c862833101da041487b4033881600cc0188017002a004c49f90390e363f8c4b48b35128601cc4a585cd1fce24bc09a80ed1fd638b47f240738ab2253c49f845b002e00540098fe30bfa40e459a894318b2180c205803300623ae47d481db12a604bc0768feb0c7201cc4b78b2112c643ec4828eef071e0edc49b83051c9a10444994eef9f9a01c40098eef1f07057c2fd4073881615644a7893f0bfa1c6c2ba80731dde24dc1828aed20161b544084eef87ba3d6a039c8250ab2253c22d85750b260054009801701ba31640ba840b00e601c41c783c710560f746868793121a083c7774eb98ab2253c49f845b002e005400990d7166b24fc81c871b002e00540098fe312d2102c1ff8b351d72246c88189631fce252c2cc8559129e116c00b80150026038c7c1859301da15dc84c4fe78ab2253c22d89291242009c07190a50b2e164c289861910163f9c575510380e20fa4198832f0216420c0ef884f0852095c80650ff81c6399a841c3e916912cd649f90390e36005c00a80131fc625a459a833101da041448d85d70d16420c5a48962a107166420583ff1f05417e17090829f0715644a7845b0bfa24a401380e3214a165c2c981170a26202c2bd8b6302e22bac7c1821115752cd62ac894f127e116c00b80150026102c03883cb07ba0f941f383e902be02944b188450c722cd44b7905f120a17ec31390c50bad417e2bb863f0b26252c07185bd125d2cd62ac8017002a004c82f8b35120a15dc306858ea1f715f487d4fe3a07224fc2ac894f08b63f8a831c20f199a20345755039927e102c2ac894f002e005400990ff12b6208c22d9063129640e42dd90d792362ce44a150638ab2253c205845b0026005400b881312de418c48685fd0c2e163c2ac894f002a004c00b880f0aea419401290d7125d43fe20590ff1fda24ca87fc93f0bfa15644a7872908b643fa880c7b7108543fe2ac894f041e005c00a80131c961b7c76687850d7e254c48f87c91c7e) (ReplayFast.packedGroup 6 0x65c1678d289b9b17b42f2819702d63732119c73f04661c4261cc791187140de1ce83ad11570f6c4558c1ea04b380434886950ab605bc55e50058cfa407a800c7e71fd70fac4274fd3860220227d5c84316962d8c1618a9e9e3301a448887949d731b547d9491b934e006c00e801912353ac60e186190d293a1e2178f189ce30e3c207401380263eaa736c0131d611e8e00987a29cb3004c7364db7802639626dac0131d0d36ae0098daa9b53004c6db409b8026026a6d1c0131b5102660098098808b004c022409d80260272023c013008d357e0098da28093004c02449938026264a3d5c0130f5533f60098cfc9a1f004c6874c118026357a5e6c01317992d4e0098b529627004c5894ac580262b1203ec01300f9146e009851a8f4b004c3d24ab981c607140389029023a39c44378052955f3f4c62849638c9e21024abc17d02bd254e1558290929f0604213494b830a077a4a1c3a7106124be22e8455155d162e57f847f09ce11022acc6bd0b161564494892e927715c439e84d28ab32ba44bd8558925f380c54f8249053e2aea494c2271d1a1bfa490c0f30b42064c08b45fd8b42307408b458b841a15661038ab0814b15d42c9820f00e211541908325101a0c2480986dd10c20a9443b407586a20f7468640738026011c022830519b6241a038c209060e0c82019c3e900630d4419a402781c61c5a00bc10b066100563a98822802715644a78017002a004c2fe8033006224bc1ad835706a625a4486893b041e1cac01389570d7e3fd43c58559129e1b7c2c5816501ca3ae440840278026005c00a8559129e00cc018892f06ae2434107835312760d6c4b48c25120e01cc4a98027064e43543ee87190a924002013c013002e00542ac894f006600c44978357121a083c1a9893b06b625a42fe8c25120e01cc4a98db500e201d43c28d750dc6009c05246e38fbe4012013c07312a600c44978017002600542fe803306a624ec1ad89690ab2253c1ab890d0e56438448e8e8b128630444b1820f184a241c4948921004e0634080815b066e0e1c0da8223071e06dc0e88eff04920c944a582e901ca19146e240758ab2253c395820f1252248401386dd0dc6203436186c11bee0c7419083a508ba2ae2038c013002e00542ac894f006600c44978357121a083c1a9893b06b625a4612890700e6254c03880751fd60e1c0b080a109fa1f248004feb8026005c00a8905006600c4497835b12d230444b185fd0ab2253c1ab890d0e56083c1a9893b071e0c9418e880d1fea1b7c7f5864f004a42c407290371d713fae2ac894f002e00540098033006224bc1ad89691822258c1ab890d0bfa083c18e880d1fea1e144078325017e24141a9893b184a24a44908075108a21041ea83d30f6a1dec26d84fd0bca17b429581751b9936d60098017002a15644a78033006224bc1ab890d041e0d4c49d835b12d217f461289071822258c03880750c723fac6da838710820e3c3da831d101a3fd43c2877b0a9613f27f5c639002e00540098033006224bc1ad89690ab2253c1ab890d041e0d4c49d85fd0e563094483807312a640941c78325063a20347fa86df1fd6039475c8337206f088c77f5025802e00540098385070e0a340d685f5014a1f74800c77b0f0a2aa43cd896e9823004c00b80150ab2253c0198031125e0d5c486820f06a624ec1ad8969184a241c0398c1112a539fe30b869a926f1e4c1d4882a926706a408640378fda1ada01ac73f16e100c62ac894f006617f400b80150026038c018897306aa0d444b4890d0e56083c1908325101a203c18286dd0b220a9441390428063038c2ac894f0bfa40a42fe80e3006a00dc01885928e2f1cb483140378ab2253c107880f064100c601a83ff0066043c1208365104215644a785fd006a01cc4a983ff0066043c1208365002e004c00a845b123a1d0401b803109b215c486f894a8b1715644a78929004e0c84192880f074a164c22e8936806b01cc4a980330bfa005c00a801312660d644b4893301c615644a78929006e00c400b8015004e004c81b83211cba082401a845d08b6115455d891d204a21bc3a2802500a6124c08e84d5038a16e44a54035846a15644a780370062005c00a8013006a164c875880b0aea1b6c60480250e362474249826509a61fd438b4073806617f42ac894f002e005400980731276162c12083571236038c81490370642004c00b80150066162c039893b06b225a41ab891b0ab2253c2fe824101c640a481b8e5d20d21c7435e89291242009c1048e7f200243ac36d50018ab2253c494802708ba116c55d886910de23cc029811d038a4004311503781c615644a78929004e203c2c9845d08b6115481b886d183e014c0df811ca04b24a44908027183e2aec55b886f01e24092814c3a304220c9280dc47d201b15f431d859e9fdb127c2db4fe781da0cda7f2c66310993bfe175820d0491256e390847d08b63bfa2c5c017002a004c4868073127600cc2fe858b12b60d6c7f3458b8ab2253c00b801500262434107872100e624ec35e85fd1fea3b348708fe50a2211542c5903721cd3f9e48d80e31fcb15644a7820f10b63b341928321054a0e9475c4fcd8756184c4164eb98ab2253c49480270a2224de22a9037183d104616c838c80e715644a786bd0dee00cc2fe8071002e0054009835506a6))) (q (q (ReplayFast.packedGroup 6 0x1c7439489ab13962a544db4903819e270c6218841019e270c42183d1135e444c4e983cb13761c1c04a8093012e18e431f89bf0bf617dc0ae890301da04144d381c5069641b288ac6bd0dfd240e2db833708e6111c1118703120634244e55113819e270c409910fa10a275a664c73b199144166618804a1e71d4c4034d1b816a02c413581fb04d1334e223849e9803204c4eb4b8182e210224adc967014e2e4a34ec01f02bd033e067895b016e02cc04a8093012e15d42bb89bb0e0e26fc2de865f0d65033e5c08603019d0dc6422819b0b41033e1b889d7019e26cc4ad869d0b92171c4db8c0113b616f44dd80b7016a02cc6c18639108a2ffc1e589cb084e321468d4b819802276c06789b306e2275c05b80b5016620a44168785071e201421387b519b1033e1b889d712b6033c2de85c7137626dc2ba8cb918f62e0265cc3ab18d718844164b8192b6033c2de89bb0aea30044ed837113ae334c4e98b431972043c3458967014e249c8798b8110d22aec43f88a3220e44140e4884313960b0c206834918d626aa5c0c3a912ce029c5a1882b10fe1e4c3c783d3138e273c4218b810f86272a879c95b019e171c4db85bd137630044ed8cd313a632e41b889d7021e1a2c053892710da22744758c1f039240ac1a489ab009e43cc4e58c6b8e7e31aa879c72308fa43cc25a502b875220ac14f840e98f7187c22b858e819f30044ed8cd313a60dc41ff895b016e02cc058806d00d6244c4dd87070d6618e4422810502620f240678c7a997330044ed83d519a6274c65c884499a7334c4ad40cd816602c40358139026e03340744cd38b921a7265ccc0113b6256c04a8093012e196432a89bb0e0e26fc2de8cd2991302cc0588c8918a2168c06a80ed026130068158cb912b61a742e389b71802443c4e58735138e444622d8c58a21f30044ad869d0b8e26dc8879110a0570dc44eb80b70166180c81586b6a22302d405b88050f0a33cc37289c6a21f256c34e85c7136e32e423e8c010e361ed465286fc980332e44ad869d0b92274c2e389b7016e02d46008806991f02dc05a87d1191d3f5e801845e92b73f5c4d380b70166256c35b8bf98c062fda4adc95b13b6269c7eb837113ae40ac5fb495b8d3a3f5c2cc80b7016a02cc5fc86b70c7221043da8805100e1e144ad85d30e7a1d543a489cb1356216c4e3495b9fae269c2e287470ea61cec4db89c71356256c4e54bf99fae180c5fc510d83fe0e32480c86b12021972885c2a3127d442607986590b413a7e29f8e9ea20f259c05383d307aa2a7a882c967014e3a7454f910387a62d9a613c80b0d821b0c61385929faf269c38389bb06e2275c4b380b70166029c04a8093124e025c34e86b7197216e431c865f13b626dc4df860d0aee1644070858f213620a47c785e51082211422b82a5032e14e47eb50f7872e20aa875c3a9080d31e627d85f686e30dc434e879b10c52a4e39c8a9286e30dc463c869c86e3276c1b880b701661adc31c80b510e5334e05b80b319a61aca1b8c62706e1439e5b889aa99a7197c48989ba98e331c41a58cd2a1c31ca457550df868a435e5f280e316fd43560dd8694a19b0a7c2034259866e096419850c582ba0e2a85ec7870db941ee49380a710ee259c83d822510c141ee4b380a7124e21dc60f886111160c1c13e81f8a0d705b47a5cf4b0abd40ae04a8093012e185c30689c30cc626fa7afc6390c7641aa774c15d0bfd32a605b80b50f0a1e1c6544cb9937619a47af4c9b860a326a635c0b5016208d41ab8268922732e44e58c6b0e6a244a63ac3071dd1244e4e3902b136e244c076845b18e931ae65c89cb18d641ec69ac8410f6a15d469a859e98d7244c0768c6a98eb02cc058857518ea164a489d0c50aea42f481589b71972272c4b380b50162029c04a8093124e025c42086570c9e191483d85a3137e270c30189130c4e163c4eb844b08ae20a441688430f0a0e3c152901307963e3437a8de307a626bc4d9838517ae25fa862d0bd19721ed42ba89cb1a6a168a85eccb913961cd465c891320f63182666c343199940ae65c89cb0e7a40ac05b80b100de135c26c909f888611ba83dc0b7016618e432286b3138540ae65c89cb016e02c439b84d709b211cc2258575016e02cc2cf86390c8a270c35986030b1d32e62cc80b7016242f484f902b197226dc2ba859f08e61d2426b4cb992ce02dc05a80a7124e11f45ff85a51e72202c2c0857f0f6a1edc3e088450e02273c0cd87991c0632e4401502b938e41ec34e860304de270c81589d6a13f166484f90bd8dee02dc05880970e361c8c83189b6a13f19144e18093012a025c32789bf016618e405b86b30aea189c4eb86030cae19644b380a7124e163c2258c890b2220a441681730a220a9455d8a9f21331f0c38182cb108541ee34e89c30c8a1a7441e85990126025c4e18687012a024c04b85750b3e322422583c50b1e1814835c5f7137d40ae3228967014e249c611882918863a745b687930f221f0c8158abca0c7135c7dd84d8a0bf024445882288f431e84232877b0aa21122826c3011001411e19990bd0661410e14787809ba70b3c3228e2d0aea066c6e9859e9fab3ce42cf85a50f82202c2bf85811fa93876293818b00f9160e2c18e1ca07f1f4c3338554a0730c2c4084d298c7e349c2c7845d08b63e3c4228e750d22) (ReplayFast.packedGroup 6 0x276c3948c8f13a522ae36181e90db9100e03589db0fa2100c4e982230e761c42201c403136601ac7fb89da8f4f0c14832440380d6276c20180cf1386088c0e287a7066e03b483647a7819e270c1e583f31b1a26ba201c339069a0d2c4d590c1136501b63e88ae080d72a543d389d312b6269c1a2806b1356083c036880f190501b603689cb00d626ac10787a713a6033c4e18967014e249c20189d71a9e3e9c82a8f9d10ee22ac40683091fea218485d88dd136d22ae49380a70f4e274c06789c312b6269c1a2840313ae3e9c6a7806b1356415443b8f9d041e259c190881101ae41d2201c7a713a601ac4d5820f12b6269c1a28c83080626cc067883d00d600244d783b7016a02cc64d842680db033c41e806b001226bc4d5840313661b4442d878500da275c13784af876e20ea036c06d00d626ac42d820f1d9a144435e895b134e033c4e18967014e249c6a78fa71f3a204460f806906122adc478842f21761bf43e08e190abe06ec325869880db01ac4d5885b041e1e9c4e98ecd0a22256c4d383450d7a24a4067883d0012203c219831d06420e3c15280df01ae41ec481878713ad01ae06789c3080626cc3688967014e249c25783671a922f5c455806b13ae3c4c648887e80d70d4437b80b5016601ac42283cb085101ae13780cf138602d40588095012601b403580970c72191431f89bb137e17ec2fb815f003e042410f85b10b6e09ac2628cd29157272c20189b3016a02c44554bd7819e270c05a80b10c922e344e588ab8e7e2f5a257c0cf1386100c0538927135e32044eb8d4f1f4e12bc046808f169639d430d88aa987b233c1ed44af8f4e274c06789c312b6269c1a28c8113ae3e9c6a78241080626cc4b380a7124e322c3c8806910f62aec47888b106a20f7461e8d0d071e272c75c8c91153e06ec3258699108a157c76784af095a1b7c3808209045132463e1884305964452645c82b071e30f2640c40313660edc61e4c418406320a61ec0b501660d441ee842092b7256c4dd80cf1386100c4d9883d0da202cc058806d00d60d4c6408105025e17045b980d501d226dc4d7801f08b6002410f83310b2e30f41e586171396210c66589d692b7033c4e184030c8a15d46308b6d10822d0c620819b059e0c144ad4c418aea033c4e1864512ce029c5b6884110221af435f8dd2952b1e9c4e98403136602d4058871b0e561c7465649038da209bc3c2883a8f4f033c4e187a71396204c4eb8cc918191e9e3d3840313660d5405a80b319b210a23d3c6bd016e02d43da8805100e1e1438d875117be26da201c0b7016a240c3da840321e626ac3d389bb08061b4405b80b100de2a544db85bf0ea23f1c84f84d6952b240c62089cb0d7a1e9c4dd8a950f6a02dc05a8ca117bd310620187a7193226ec54a89030f6a3c344db804d08b612cc2398c298e761c3a3d3c0cf13861e9c4d3840317ee185c6004913821a411a3d3c90308061ed43d38c9113951e9e20180cf138619142cc80b70162025c37b8c77136e172c3a885d59f8e3eec26b4403819e270c4e984031396240c3da8c930f861f044b380a70f4e26ec32289131852310434c8c8b021e1754253855f11d6328c43f4c8b819e270c3d389bb0c8a274c20189cb12061f043e187b5192630a462086991916328e1ea8b6c9917259c053888310d6223c47890a3018d310638e80cf1386259c0538927038607140de888310fe223c60f80c70df611f44db875513560d2477f4c29819e270c2ba8dd08f4f033c4e189d30806272c38e86bd1882269c0e28ca30db61e9c2878dca8f4f033c4e189d30806272c38e8c41134e0d2c0e28ca315d2306448187c30f82259c05389270f4e192c41f809110fe103420488c1183e0bb40b98c288f4f033c4e189d30806272c38e8c41134e0d2c0e28ca315d2306448187c30f82259c05389270f4e322c60f47a78806272c35e80cf1386274c38e8ca30db631044d3834b12061f0c3e08967014e439c3d381c50d323c848244ca392061ed405b80b51941322e873887e98e30a7c152840e98ab144c286869a9883240c20189cb0f6e274c0828c5518e2310262ac105019e270c4e9840313961c7448187c30f821af405389270b8226dc8708c091d020a8c41f91071d62389c55d4c418d7a02cc05880a7124e04c409b80d506ae40a44d5820f1fea3b341928511074a0e9c70a4ba1853a0bb2201cc551376033c4e189d312061ed46208967014e249c64589b71742269c0828ca31d020f2c41f83d51d620cc419b833906ae088c4d58eff041e371420182489d03116c06789c312ce029c4938ebd214a165c2c98619101621145a58aeb0c960a8c7404ebd88b6033c4e18967016602c4053892701aa04bc1ab89ab041e037436f90bb0d8621145a588610c96220a651c9d312061ed46208c930e7e26ac1a4820f1d192e864e98c551376322c4db80cf1386240c3da81c50696324c39f89ab009a047408d80bb21ce3af465183d317413af63248ebca1cf033c4e18e178c96346e1ea88449947259c0538e169917240c3da8dc898ab274c48980cf0b32240c3da8c930e7a1732620c71b0e56439a481c9030e362a544dd911313a61cac38e89131356272c6518b70952b1c6c368806d152a274c62a89cb0e4226ac1ac8c411a36087a62aca9513a6315464589ab0e5a26da54ac71b0e56)) (q (ReplayFast.packedGroup 6 0x15a5b3c3d716cd3f2e2a08e929f8f20743584fc586aa3eee0d881b306613d7e15483029e9301ac35381d91822201278bc23117a13c4e2df89669e1b1e1c6064f03847a1c4276bc1b30e221c3c75ec54f019d3a0615b83848b4f1964422819b0b4d39de30688289cdb211442085e5059e14e45ee4e5388fa2dda719c06b0ea215c42e28ea30d620d841af80571c273f1c26b8443178d380e23e8df78e3e2dda6f4c7510b8a133a6edc51909fd374e31d86909b97286410789f69b8b18042fb817f02bd36ee03b86369b6f03440af4db380d6214464c884c9b4f01ac00c8e6c9b2f185c3068a5a9a1f15e41048ab299a70f1430085f702fe32de291863683c708c4197418181c60cf487a413583c2078c0c0805502693296035828d1a1d32860c383c897b7204c6528a711506205453d86bd13aa26745ed884f10a2154c3ec8639196e328c52b81b1034e19e40d6857514ca181463b8a4719a632845fa8c5118b239ec4f980d501ca24bc2e5831d067204ca650c813194606b40d88305144232841988d3986b20e340ff823e99a715d41c78387199737c45104bdb90262f6c5384cc98d7a42fa5edc3cb102627544ce895d07f60fa41fc83f3194628d451087d70722326c182884d14ae18e433b854b0aea29943028bdb06ea2a241368782998b0fe43f14cbb8cf61f863f0884c996f204c4288c930cfa328a3f1c7e3109d32a624785ae994b204c6528ca9109a0b8c1fd8cad8fae328a654c8130cda06cc1fc8ca2994b204c42788510cda19bc3ec8ca380d6006c00e801912dd328603586391026295c2ba8a83102a0cbc19b83591042207c1ad80571a722ffc0108a47094a135626a84d70a3a11ba64dc67b15ad32660d78adc992719ec4284c8f80aa09aa645c05504d1322617080b6990f042c2d840b780d602da642c06b0cfa36ec00d8019008e011419b4c27874e309a640c34120c931be1a28be498c71d6c6cb4c5d8f163f2a296c57d0a5931162bb8f48863320f418c4c27875e40da02dc24100b524be016892e980301047e24bed860a3c5a5ebc02d1c652ea641e80088f4300fc70144e989d21e825afc30520412a561a59068838f02ac0e349db92a2384a4ebc33d20d1274e19d8df692f71c844bd49cf886e376a21fc43f1bd1272e2a98da6938f1cbc6d949c38d8a31124ddc7211dad08ce3ea8232936f010478149b38fb61c624d5c351201107de14c81f6934f0b6473b49678a92334a4a9c1fd12a5256e035801b0032007448c493380d6006c00c801d12e5249e5d488dc9207034449948dd80d6006400e801b13251c1e0d883368b9b282411a8a80819f01ac5af40b7803636da05aca911c5a295a059c61717e9029e101806f88961bd2035ca9500d6271c0378749136d025e4648a9e80df033c4e1806f136601ac4e38817221d01be46e806f00d6271c05b80b5197502564168695054a2d8c81240938c7e1824348406f80de256c4eb406f93a6033c4e1806b138e259c05b80b50166029c49389030f0a01bc65b8bed100a202464287b5194a1f2c3a589cb139e26ac3c7878d1e561bf46a7847708fa307c55b89bb07d237f42138bd7134d01be4ed806f12061e142e6806b138e02dc05a86e7100501be06789c30b9a129c04a8093012e01bc3da8c431082349c3838639137e17dc5f9c44508d12bbe3c7878d157917362e68a9580d6271c40b89d717e6240a2e6c06b138e17343a389d28b9b01ac4e387350b9926be1f9832e8b9b26bc4e584a7103626ec03589c7019e270c40b89d70b9a185c2ba8bf71912269a4d7c06b138e1d1c3a589d313560d0c03589c70e8e1cd44e580cf13861d2c4d5871b12ce029c493881713ae185c7448beb1cf626bc4d983dd1bfa269c54a80e3009a2fd4239811d101615e438084b50376156c7014a95819e129c4d385d701c60134631495b80d6321a46ec06b138e1e143d4890313ad1746010815e89a319245c640b189621a345ff406b89a202c403589db0ba2323c54a875311ba272a431c245096d174640980b089a302c46138c0088070a3c3be40b193a601ac4ed80b10e3631bc54a40b18162256a137c22d065d033600f80e8816301ac4ed80b7016a31744e780b113962bbc3e8873f100a26ac3c28cc4816303344db86f700d6276c62e89cf0d7e1b4413780b7016a02c40378863080611cc2e8848b0dfa11bc3da84d9100a1d543c288dc880702dc05884d709a21d542258c971355033603589db18ba273c35f8403134e218c0668aeb041e0d5c4d54c2780d632a44ed4c0f8bea0e1a5ebc38f0dd92f06204840f05820bb25b4c7cb15c30f8c42744038da2256c137806b13b6256c20189cb0d7a204c4e983450e3a317405b80b115c226dc5b486db10c6112c26c875511b92da63c28bf310761d541c789ab041e24fa570c95b0806272c35e881313a60d14604845b0f0a20ec1c790d692b7256c4eb4a9580d6276c36880b7016a201c3e58bc092b701ac4ed8ca91207033c60748dd90b626aa2e8c9bb0aea11cc06789c3012a024c04b89bb094a167c2238f5e8807100c4db873d11ba100c4db806b13b6043c36887d1019e02dc058806f0e1e2da424685d108de136246ec06b191e276a201c06b13b6323c4e987d111ba033c4e18403016e02d440388050e7e1e144d5834d009a09341068c0908b6394c61348dd80d6) (ReplayFast.packedGroup 6 0x48c60af85fea45f0f142ff522d95162a446318a7ca4574824912522994ee293c53a8a3f244f11f44e152258dbe318c1078a06a44748846e192231512440454152239086487490d802d18c627344ca8eed1461488654391011501487e6cc8a90a43b482442186df24353afe75f8a86a43729dc3db8a74a4331d443a3846c992f1b9c64b52059522481453951a7951e2a4451b8dc3234d325e011844b0e360f14236873d0eaa325a908d2111505483e9078a90992f410c90483cb0bfe17dc1c186390cee325c1008203108a1b7c53e4c97a4120f2c1119215242e325c61d8a76992f211c3db8c97140d485e5028c9714e948565068c9714f9484e1818804a42326445358a5108031004899520f951e283453e8d9d1fe948365488a570c8a29c2900d201149d482e535864514a1482666a8a770d8a29d2903ca59215629ca902c6170b1d480e52a864514dd48063228a68a3ff185c53451fd8d7e1b7a8fdcaa91052185c51551f9878a17da8fbc3bb00f947d628e8468a3e701f48f8c4f31b4547be0d781a9071947b6541860d14bd47ae03c807b078d47a6107833b0499479e38e9114a3cb06ec34a91e3833a046a3ddc2270f761bfa7c2c2251f09463e00d918ea3c30bd48efc3e508514776180873f04d1476e41d807b10262a3c524881714fa1ca414a8603134225844ec85730a8e15043bd8a8b0d7e476622d8c2b1a1f2bac73d85971a1e163a8ebcac5077a18b4313892b07ba056c211842706a6077a8eac7cd0f9e369a8e9c8050ffe0b44154874b0605474662c858f0aee292a5d7c571175d473e1868810a39b1ce43884dd7827e375a8b9c49322e5472e33e867b016d472607e8364a38f0fec3378856a38b06b41c68d63055a0a4a8b6c23d066e45b42d68238a3872c5433d867d0fa2213c1fc88dca3830cb438c51bf82b6256a8dec895028946ee08291b986a60cd28dbc7d9109d46d64608bc0a36708c419b51b187f20fec00e51af84620cd28a2c7e522892bee11a8afaa35b16b419b51ab82020cd28d4c4fb0ef5467624c8048a2db46a419b911b22da467402251a987f63f7a8d3c3a70811469624d8d0107de0fc446e51a399121c528d0c10b07ce0cda8c1c49b07ce0f948c1519f836e1a628cec4990e31466e1a88b26a3330f741c35195846a0d4439f9194a32f2c4c41d51959932342a8c9c2d5100946463c28c08a31f006400e8946a31b154c0d982e300353a160df8e84a31704242db51899b4e0cca8c1c01b2305461e40387ff056a0c0a8c2c8a710ed460e24c849b003201228c0c18303b945fe00e8019003600928bec23d1cb216da8bdc86d00a5429e25990a7096d45e61a6804d023145de1a6804d049945d6388823d124d45ce3a28712a2e3150c24e516f8606340a8b6c7e50fce369a8b5cb33026d4476332911ca0b31efc82c4f51a02e3d428b4c35316e5459e39f8fd2a2cb33bc42787d71b4d10063228617105a10045b651638bf617dc0aa84f300f93bb61d3907f08122aa45f5829f1f5605c4776516186b60d6402b4d5d877235727d8c6bb1f621ac26e9c6051ba537ce3888df30e293b761ce83051dba305a8afc61315790a2e145801aa2bb1f9c427515b876a0ecc03e51598e6e249a8abc3bb077201f28aac3dd065d454e23e864f14752f764218b4b17b9433615290cca1230a8484851518f9a1f3c00c514f8ef61e0416e87cd1d8d387670e8a030e4a29d270ec71d0e562812035c06b1c39004e03580128f4701ac3d14def80d637ba72cc06b1cb136d60358db49b5701ac6d54da980d636a26d1c06b1b45006e035801a803301ac00c401d80d600723d5c06b0f5534060358d0099fb01ac67e4c1180d630425e4c06b17912f360358bcc96a701ac5a94b1380d62c4a562c06b1589015e035805680b301ac02c4add80d62b7203ec06b00f9146e035851a8f4b01ac3d2514da29a29ec4098a78a29b205c40a8a8ca29701ac1c28387050e055403e51498e3a084457482a50639451e39e87d3228b1244389514380d602dc00c801d00360124389406d8fa201b43878491019d450635e871d0db531f61ab8c7ca17b1afc85e513f856e087a89ec3571bf544ee19e86ec9d8b01ac00e8ec499c701ac33b867919c544e65638abb060e274a89bc78719e544d64278c89066d44ce32285750c2e310c6a7869517ea39d44228b63059e071a898c06b0f4a1df2897c06b00fa2b1427785f69d8f01ac00e8ec6993301ac199871519321c42896c17f1b6d358e0d98d62a2571e043bd82dd052144a6035801b00320074483512785b60a42892c35f0029448e2a4844709f9448631485faa23f008c27b8292a23b01ac279807d0c52053c2fd4afb8e8a2bea88dc109066d446610b8dac9a5318142bb8d289b6f06a46db503f893615a481f51178d7a3022889c7350e21443e394845b0961441e1e58b84a1eb05541c550f387962db2873c2870ef9435e16a8802a183199c6544c8b8eaa322a852c1b3035617ea851c1db0d7141464458c1e8bd717ac2f2819920a1427e3aa880898bf317c19b507b84da0af283ac2f3100941b63508426a0d30bfc21550658446445282ac6bf1811412603588331f1633f281bc06b10021ffc17f856f19fa2c4c41d4107820e0262810c1af01a540263c285570ffd2b4e04f807706060f8420d8ad28bab175412ec06b04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x13e433085f6a5cf17ec2ff867718154b960cb8146a5c72e4451e4eb78d8e3ada13dc37b06ee0b1c13d52e194264b5c60b52df874e283a96ed139153d22060be8880a5b708dc19b494f830e253a96cc50313814b5e30b8a4ca5ab108c213835d1a3d4b4e2c981750b1d08e646e823913254b4630b8a6aa59f1dec16e8780a59b295c59c89f282b3056404c52cba54a4b26118832f066e0d5c92b52c590ae4b142fb52c79082487a962c54d181511b63aa846ca587074c7dc51f9801247e2960c39d06f54af6145877c88d72f1c2355251850a1e02235c46b05be49441e28efc90e73bf4279809f257217ec0d880d310e6484a95cc14f02b221cc03e5251a4a21f3464491d5066d472619b832f2392011295ac39d1f3549461e2877aa3f328644fb8dcb1d9a286a439ce650131174652b8a8317fe291a235c2df08d62f1c8fc846d0992131c23783c500f217fc6db81ad10e61aec41d85d1083a0cc2439c46d24a21d54225871b0012498a235d2510e364ad495c846b098e1cf42258bc70cca198490f8c0b08de17fc03c863925521bac17c88728dd71bac95792b318c636566ca884088d74ad495c8bc705be11ac03c92bca57f1f5495552bd8cc2302c33292bd0eb217fc6db91b325514af62ff8db725524aee11e8336a573494438d846d0eaa49ea95bc4c9098e1ac295acbc723f1498e50c926314394ace50c83d114593ca6794846b0a4617da958ca2107a228d2957ca1d07a228c2928c2df178e21448db83c50cf219dc92852ad8fb24aae17c8804a55300640af52a5816e4a8e6d38336a53f293c8ff8c58a533428453652818e7a11b2925c20f23f90ca6940882d17fa33da16fc6e706520b7c291922f8ea211c22aac6610aa90ca63738328a43b0b6c16a82bc932f3164527491387ea19dc00e4329a53211144cb82df245e2b1419484cb850e1e02194d22f132e0b7c56283b90c5a189c29184710eaa1cf426584c915824a6422184450046112c925832907be3e2c00e8553043a18041c192a486530ee4951871b243a4a7c011802107e20784074832906ca244a90ec3cb05b60b5490e82bca45f0b7c29184710e7a265c94c844508862b0495183cb08961c6c9178cd30c0218a40ad838306fe01f455a92a5243b080c90e52a798b2295a952c2bd23261fcc2aa801ca45f265c94c844508862b04951844b036648bc9218a9d0f9a0072951c3f507ee007433b87d70aa94a863a5875508d5492e0d9924a9cd339a4527529f87e216bc338929d8036499294dc67325362b74426529b8ce616ba94cc2df252f1b9c5e3529587061802949c1af1b4d265e3738996a523305c50f528f941a3c6c4fa528d97ea27d2945c62900f94a262ba8a56a50f316452c5283860a31ba4e5c0092466163a4cbc99705be4a0c2f7927d03662f1c01189cb00394a160d781ab01a60262940ca19166e28b293dc009143a28645108dcb2179492e05081ab181618024cbc2df078a2b045e38021132e492c300927b03662b148c9801d07fa154c7c5519385c6464a925c2df178e2b041e283cb08961c6c940924b250548be31c83cb245d4a0e16f83c5178e00844cb8600a50300844cb860124f706cc4258677232600724cbc17f0356057a16fc6e705be265c1e28781070617fa16fc6e705bd48f600c927a85bf265c16f923ca4ff0c1418f523d878a48f493e927f139617da93fc3c524a149f6171877a932f1b9c4cb527b970a251a933cad124ce17da93cc0190a963ba2012c025123a31dc48c5277a202286c182839d1eea402a93aca57150649ce63b8a4697e7145c5f95271943e0c141bb526f805224b2775c3051dd50ca60988329027149b60048a22a4d728c48808a2ea4d3288c51b89f5151e0c1454a52679816111404e52658ce2007400c8d5ea4c7372c8fe52619b4e042492fc495009149763db8a2ea4b71a8c40252598886127292bc0d1021949565448d958f6e2a0a28ec4c70a3a15ca4cbc997078a48fc6ca525398ee2952926ca7d15161afc90a523fa47e20ea6cac2df249a36541e5844b0e36492c8fc4d95878a48f4225871b1556007400c8ca3123e365448a524d932e0f141e583f50bfe17dc1bf883b089618e4917c71b0dd5265e1e2923d1582493492a925307fa48bc4cb85f70aa62014209883aa4a70f1491e9252a4ab0f1491e83cb08961c6c92a924b0bed49561e29253955649462ff8997803a00644cb846ea49f0c1485f45d190760f040be85d108dd493616a82e315822012925c6390dd549265248a85246331dc52c4d9994fa29245488a851b3a33ca64bca21146a37045054ac1898e147423844bd897a110c23646eb8dd6211454846eb908a366216fcc97004648c456086eb05be006c0ad81b30bf2302c279874908d10b7e16f9247851208028c6c3f507ee006a560d231192e008c22583c508da12f42fb81b3231a006c11c81b300360fd414480cf158148fe1bf85fe95830f2c8218ac1247d48c63739230a48b287c63789dea4870b8c16d877ca463008c23783c500f248c290ed209243949069108a8ea47f482438d921d8dbe487453e5231a46248f60d981ab0bf148c600f9230a4770fec1fc801aa47300245104c3f94b22a1461f8a48a46f2a445448c3b15052e261828b88992f1b9c64b52358d8a1bfa919c5751425325e64b80a1078a007c011846f00f2) (q (ReplayFast.packedGroup 6 0xb7c4e5451d812e1bac3138ac5088a19dc33c851d003a1f6483a49cb88961b9c23887551f6e272a375c0970a4642cc31b818b030a11ac22285f10c720b7c225871b19ee19cc33a86e708e2487c39e838723f21baa67bc0970a4642cc31b818b08d611142f886390c060b7c225871b215619dc33c851d003a4ab437384710e7a4a9c94f838719ed42ae22592fd258e11c439e90aaa58f112c39a933ca167025c291862900fa1a7c222930b08d6112c38d82f3100a1ed437386630c724b1a235c4450046025c2f7852305be112c54e8ab5201e4b3c3da930b264a00740d8846b225601dc8598636a52f112c4e550b38f92205c2388755216511ae33c8639050e2b1442092fc888b4a5c04bc46b088a025c2fb53258ce219d400e530b8cc2199400e5303941629ec64089f2a5eb0b6419752e78e822cca94cc61714d949ee6c98e4b140d48b61c282d1084548965218a07004e27ba6cdd15b25ea01f26ccc2f9084d025e23584451b32025c3a88747004211c403c8d9b0bfd366604b8813012e1cec3a8874708d611142368efd245a1d4c225871b1b3218e4912522d8cee33bc00e522198ee295a607d0bf149d025e23584450bee11ac2228021012e303c2ff8efd12ae20ea6d6ca1f2442016c5044c0f981e198c33b851d08d6111477e801d0ce611b404b80210bfe366c0b18079085a112c38d92ad0dce11c439e875524124c9494f802d19ee28844ce89d5141629c452b92a7041a081c30a8c1f156e0c3485f4cf798c633dc94c4c0f88960b7c2358097088a3bf423685ff0042255c6cd81790dce47e403b8443245a1cfc93d8c0f01461f5428e8daca4f7198400e87d51df148b631c844b0e3646cc91651f9a60649ec39e875523f149ee38d92e70e7e49ea981c661084e0be400e52e78eb24b261808351084146ce9818840812f11ac2228efd05be025c33b91b7003921ce6038718812f11ac8d9807b088a21cc3738ac11dfa110c04b873f10764b243ea8daca5930edc60751b38dce11c439e809788d611142ff88730dce20942368efd0c720b7c225871b26761404230875904824d241c783b7012e0074964868725ce18e48d9913d01da4d1c86f89f49ef33de418f52c98cbe4b2204bc6390a5619c4330809726162a0204bc09714922a140588a72a69320ec43952e7950e4b9c5475347a68e21043db8a6b145e06044f65347946229b40c089eea67711ac22286e708da18e4225871b08e21d5499d534585a60af297ac27f25e94d0e3e2885d1e694d0653a92a1947e4a0663b8a4ea4331edc54183a7145d412e5218a7f18ee294a722c20f141136b640282d30e31303e00e8303098d21ce37388188ef309fc1c244c78a8a154c402446d9dfa412c967801c88d74864235846d181e131c950851724cd131e60782df08d611b46d688730dce4a043ac84c70ef121ce82185f526651de622592670a2e499c2fa838d050e0a343bc807d076a061c722887324f1303e236846b05be34946d6846d08d60b7c9a087cb181e1dea9a0c6392682145c8a553419dd21dec6038946a4cf17fc1c087809fc319e40ae8ac324f136b62fb851725421b9c236846b22c60a1c2fd815b0bee13e494082df08960e1456882b71c8a36a46d6801a9c8b3f8448a446d8dce11b47224097a41221147ca92290dbe1b6c1518841059e499c3db899514621e5c1ea8096a4cf26445358a2f067e0f5443f89db117a070c5e04e459c8a18e494092670dce112c38d933ba42e4932973cd2b1501488e9118a04a42f4824420932d0dbe485c10792238f6e281a794c20326513916940926708d63914373920905be112c38d8f2926761d54141838507720adc1d9920f244a488c111924aa44b48249969225266e1b7a911d209241e488c41f86ff242d4b162ba8af484b708b4197825b0401499e23592e702b6391416f92670cee46dc00d526785be4b12722d28108d6499c31c8e451dd2246448f93411a56251a9a0c46b05be499c7228ee9013a011477e9134a67f437c4f7533da1564bf299dc5f70bf6145c0aa807ca6730114023833906694a063739280a4970a0c100490d922a2434925891ea66f083c5055335838a27b2999c28f07194cc6516878714614cbe5488a8314ae2a249138a46a65b486c420532b8f6e310a994c01b248e36b41698804a64f006c11b9246a64b1b7c94fd29f14f54c8e0ad86650bf1491e923801aa643198c358531f8f9647ca98ece2d14a11a0e0518682a63708f4197446ba43211aa98cca75140a37045175317a5ae295a968d2d1150511ae373846aa62b28f45268a6b1aa629b2989c82d073a4c465f58a0ea5bf0e7496f530f8202369a058ca5910fa316423e80b091f7197c2fb48cd8f6e1b144e18c3b10820104165853b033e21e447d88cd0cb60f6c5c8805b13f54c3650883d114494c2e9298a44a157210498487b7150629448558a6aa6132a2452990ab14d94a6694c8a88804b00640125303908a4c0c9575307860a2bd2982c0b71b4e0cd2981c7b725f54c0650e8c3b143503460688044987f2a2c54286c5187d4bfe5108617142d4bf643e9204a5f7286c1e88a2ea5ef06c497b52f9a4062a3a97bc1a90bf1412e27c904aa5eb0bc415e52f385160802018c045008e00c2807c4f9201d4bc650b864514254bbe19f8a36a5db24cc8948e1b231d4bae15983c6a5d3) (ReplayFast.packedGroup 6 0x3fb204ac0950e9229243a58a8b1b32036a755c3dd23713666542863924622a1438d8a0d0d8a1eec54889a112c2276431c865f0ce219d4539918f0c2e20b44148695071e1e3c0db9025037a06ec51b89f507be3d62373c3df1b31025604a80db0c721d240928841108a412c5418a4114a20b3c3de857518c231ec0cd86e70c42276c61fc3ad1e5d1b9e628882d01ca0eb44ed4125a16e210204ac74901b618e432f8841108a4b6416780950f6e26444a88a8314d621d49688eaa812b211442082cf25b226544aa8a89148629b430b80951819036e3a4874b0e36036c09286e7265e42c45428a73187e292452c887d0c2e0f74111847d0b462fd407691b913e942c690890b114a629b4322904aa1631edc4e18c3b262a42c4420853b262e26e44a089fd1472192c73d84770f411b9e09280db0e921d2c37389d912c226845428a8b14e628345248a910d8a185c73d8d4f105a20a41c782a50f1a21dc60f83dd070a09b478588611c5211349024f0b840a23ee183822503f11b9e09280db0e921c6c47d83dd150e2a043738c3b1b2b11cc11185af2376175a47dc12501b61d243a580970e36365447d4dbb89ea00726cac60315de36ec416838f1b2936ee4ae89d514e22a0c5448a0b148e39d43db89c3187639ec42084770c961e826cac3dd070e0e140ae85f31b7634dc6fe83370bae03b46ca85ae9b770a4c16c809b066e46ec22480ed1b2b11cc78589c31b292bbe03d8dba824b1c6c3a5874901b604949978aef234f11ac5394aef95de4cbc9088cd3216220fc85bc7b7209542c6621931499a74c5c855412581b61d2409288fb8bee259c2db85af020a175a374ca73152211ae8428a36824b036c3a58603024a0e0e94b8a90824b180c09283cb07062a345f58a328707370c37441259b160e1c1c2817f0c6e01ec28f91d305ba0a4c69b90b081b7036c3a4874b024a0e0c6c1856f0bf60554235807c8707049406d87490e961c6c7a288fb12ce136c2cc83ff0d160d9c2ec85b701da0e0c6698a8e87070e0c5048a4513e20d040268f7a919b233488043839e16365488087b7119a1b14420807f13aa0e0c3b74f458b7a076c35a48fd9f1601f21c1c6c51876270c3bb878f0a760b1432d88fd1175049606d87490e960e0c38d8aef07960492577d2411b861ba44ec896113422a145458a0d187e29245488a5910fa28dc8d38cb90d8a2bfc1138aa918f62ffc0c9887f219a307a092c1251e8a25644cc89d115022a345438a33248229541ea83d31d3a32e45778aa8824b1c6c61f822302493d1638d8dc30dd204941118f45150629fc5178a5115521e3c3c68cb90aea0f541e98b4313b53d1661d8a53209620fc83a4125865e0cdc1b28125023e1ad2374d26b0dd244044e4899112a23bb454146e9939a26544aa8eed15110e0e06d85fb02b61d2447d896715a21d2c38d85b70b5e03b42de83650dd23d14111832f07060fbc1008da709ea01127a2cf4515022a3c61d8a869e8b3d14669ca0d1492334c4fa4f459b2a30ec785ca43140e334c4f74d95940a29044f68cd381c645e2250c2b70791036e312862900fa1d2c06d84a108d70f7417f915b084e42dc0e98fb7070a495c14182ab08d60cda250c6250c5201f43a484a10b5e259c90b86e90dd51286312915b07ba4a7a06dc6250c5201f414a86030d161d243a5871b094225744ce89d515062a245058a91148e28d436287b71b2a4cbc2cc89c30f763cac880847708f626dc1ea8ac71c9e3d1406d85908943025c3a587490c4a18a403e86031e1642ac90c84730942128c01180a3105a42cc11f8cd3066e4b1e0769086a433180c41690b3071e334c7db83850be60aac2248385050611ac8e44f0b8e921894314807d0c063c2c4b3882d21664864669c3cb19a64a5e5f58a36a433485c3abc7571059485e300815d050609fc024849509913c2e312862900fa1d2c04b85af0b6e1aa42de8f0b035e464c6d38109065a1ba49258aa300893dbe15b83889e170d943018fb702ba17cc1978449008a306c69b4cd3a432210a373ca8113862a1a264c01d02b6180204bc09705be148c373873d08e111163c8882885bf334c409844505be21442644ac198b22942264c6e7012e148c2228cd31582189c7b78471099216bc30184710eaa4a5a560c6e7078a025c291846f088a334c300815b158a132c1dc8627085a11c426484a715823dbc30182df08961c6c3aa85af070a0aa413f8805003a1ed4295924d1e162a045048be914f13c2e90492172402482c36f91e712ee1bf401f81e918b23c2c2c74cd3812e148c373846f088a334c31483c50c02008423884c915824b1c0af81a10d714b1e96380970a461b9c1e2844519a618a403e84cb08e2180c225871b0eaa4a9c9158996a5fb0e9c51952c7812e148c373844508e213247b785ae88d711ac11f529f8c521aac7c8807ca45f316452951f98d5a109a859cbeb146142ae5f58a26a0eb48d4381847d148533de02480450b69272e8ad82871a4a0874375c2ff22b60af228ed15b0711111622280970a461d1c917446b85b24d12222c46b0a3a0b7c04b86eb158a11144e5932505e6189c31684430a46180c38d86e708e2132439e875519ee18e422592170c7229cc51b8c69152e27d267bcb13084e108c6d7811f0b652b661dc8ad89397147404b86eb0c4e2b142f885230c06))) (q (q (ReplayFast.packedGroup 6 0x574562827f05062a944ad5353940a0d0c53a820f2632286c5178951132227249ae87bd26a621141ea8ded26c703941d28324a6a71ef43df8951132227242ec883f26c637b480a9352a6c72d8c325840914d60e3c313883aa6bb28bc42088430c720f2c0cf83d326ba482c31385710d621adc85593618b8e4d7e0d0817903b94d7631c85d90b324d4c3248a6b0c4e4d662b885b90d614d4e4a88991139222244ed8e61060e3972980c09524121c6c9a983ff26b2176498089a912e224c43db8c3b04464d7c9ae8840a6bf0ce466c832ea6bb270c29d8c3b18ba30ac880819f05963e340488e5f18794c063db83431082479c4e1930122014d663db89c5131a280c42089c30f764d629a9c0950eb21c6c61d91010f6e21044e18dc3241217649a98b110596067c29d803f18ba4c044d4887f012230ac60f88b101ca01c4114530198ba0b2c29d8f5d00b63fd41079300a6b70b143bb5353a2020f2c4e184731876088c3db88410c7248249a985af065e17041b25359a20214ec0cf805b172523ee30b8d4f1cf621ec43b88bb10c209f447d53578ae216e432f8f8b23721ac270cc7c11c314d561ee8384a6a71edc4a689c51406293c85f857510820c245a186591876270c23f87a0a6a3083c85e5301936e1b7c3c488b3116a10bc16284e315b549de04a8818a3c7163419251338212122c024505f8ade01f2819c68b0bad3c7e50d87b714393ade85280ce999f19942fd4095902e0252262c0fd0089030e36386fc818316dc26285b0812b02540608a9114461d24524874b141a2a3c54289a112c227640048305073a0d0c18f8e5f251e0374864887d102231ec75b40c1812a03043cc874b0186333c54648cd90d623c44664ccf943e0c141ce8a0900b60c661ba884304da333a061c09501821e6485687490e961c6c061428b833a4c02061c5d905160c6406189c913222a0c502839d182e016c1a18843108a2d2c81940c38bb23c7c4b889a9141627ec4fe839d182e0c1474e905f0f6a1df41368d1306f620fc76f816b1a0e2d14061505f88fa210c5c8870307ae0f64364905e9e3f3c7c3da87c10f861df4136805b108a0c141a18df91a262c041ba837d133a27545238a570736066423e8f511579344e1ce830506e90c6649a8975135a28845088a1b13ee284c1a1847d1d3a0c643da87c30ef613ec91990870b4e167c4358879107e23c44488eed141e344c89992769a2703dc4ef80b91b1e4af4483431986863a7423e8b911a26210c4208703101a1b1c0ce82270f42024405d88cf063e0e9c1ed428b8bb21664145899d13aa2a0c5108a0b148e48e418c83430d1643244f9804d108621145a587c311122d8c8f1428b8516286c1ce8305001243248c5cc6f13d90a2e14580090cbe43249a88f1f0f6a1dec27d8967231616dc08592bd00894d464ee934f873a4a0a78fc05b10850a2e49a89ad14223c7c3da87c30efa1dec27d8967051618e432f8845142e4bfc34a8e01105a0644613428ba31616dc483810b05153c7e4fb8343142226b44ba884110860f2c9a78a171e3e277c97f8dfd26253c7e324819f0686013478f8091119e42141ed534f833e26b44ba85990bb21a2c86489df009a3c7c4448b5b08f612d278fc2271e3d4c060c9811aa4ef0134466c4b3096a14242b046e584460cba060c71b012a1d2c3a480c1150a2a3c5118a9115162834182839d06860c7c57a8589182d03062ec80c113aa2a0c5108a8924721edc34588cc818336b42ec80c10012305c34586e524ee26a450387b7119b19344665277873a016c1a19101108621145a58d45139a26545a340c1926a26b45088a1b13ee287498087b724ee270c4208d5308e614ec23b8639033e284c3d083090b6e2bd40768105018245e44ef46e5940a29fc02d9276812b1b9404a534da2b646629a5c3b3055f0abc1c253498c2e29ca9a3d33d148d4d166698a56a67b185c51e533b8cee2b5a997c3870be2214298ac6631eed4a7e523847d14ad025640b8094a5170fc41f7801aa4af43244f0524b8bf617dc0aa84ef00f9490619c832ea47b05745688fb7070e18048dc818b0a3218da90cc15b21573edc8555213a372133285bc3b31a6e492a855c013070d133635b84cd0d692a96552809c812b1d2404a90ad216242ac8c78a85149242dc31c8675246142de85690b1231e056c1f890270bf60e1c7db818b23e53dbe4bf8f6f043542ae85580950e921d2c31c90b1216e0a1c147823f2432199433a8d6324ea0e3c85890ad105a210430187b524ce47cc27983b50ae6484a90cd0ad216242dc147801d1b4e2c2491e50b79c921df2762c0191d8942ae04a90b1215a1d243a5871b216e48640c6815b0bf6180430184f309f642ac4ae89d51506282c5238a57254e11f46288575210e39ec22680d50ba241dc07687a101a64834381896f223a1ed473250ab8c06056c416838f22960e2c1e583e1050e21145f590ab23721914515521992b602dc00d801d1b4e00648bf891d0aea2ffc3228fad240a1ed43be8287242346e48b152059612210a8e9d2431a7546e6312928aa24316f485150b78e923cbc85690b101b6056c30089670b5e16dc08185d6a163490c6cc4fed9d02086a797d0ad1e5e0f2c921884301b61ed40d7877b1eb3259c2db4f2f9b32036c0ad902722423edc8f94d998f9e329206dc01d1b4e) (ReplayFast.packedGroup 6 0x32445c687931919044e35e811313f215c408a89a912e224c442087b50f821f0c9c888450cbe4dcc4fe4113935225c449888410f821f0c49b8113108934ce06c901325b237b480986bd01b202545528759094e1c6c42087b50f821f0c588938d108a4dcc84a8d33237e21141e584a70e3642d452b86710cea328c91c915b1a7534ce06c88410f6a2a9469991bf80f247c2699c71b012a1d6425380d9202637b484a86bd16224e3442087c30f8221149b983cb154a1d6c85a8a7124724cdc42d8ecd0f0a144422a89cb26ba458c0c88d32a16b1af49c690b4a12b1af4588938d10821f0c3e0884526e642d451a4deda0260364552871b25b237b2809c343154a02543ac80d9094e1c6c809865f212a37b48df48fd982223f28dfd3950d7a4e345888b8d108a4dcc85a8a56a12b02a405689b9049e15d484a88409bdb1af49c68b110eb646fc6f65013812a2a943ac80d923a6404c38d93950d7a4e345888571022a21045c688450f6a4e4451a921326e6289a909cb8d0e361af49c684a70b3242d28e9c71b270d404e38d86bd271a2c443ad9013237f26ec9a950138e3637b69ca86bd271a2c443ad8b8d108a4d4c089d05326e1036604a8aa50eb218e49c1811326fa03646ef8deb8012286a6efc79b26fe0a1c1dc90ad23a646fc1c542078796081c97d40d98c724df406c8ddf001227da6efc79b26fe0a1c1dc90c5215a474c1c5815b1d8d03661a180d8840f35749bf40d98e364e1c38d93950d7a4e34588863926fa129c103806500ce0a544bd820d053e3b3412884551bbe1924325855910fe15ec436805101b216443478811018a045a6efc00926fe285a103c71b0d7a4e34588863926fa1e6c253936d0012285c6f6937f0f6a439a089d3830c7202545528759094e1c6c6ef89c9132225445028a83022629ac968920b181a1924325882d0f221e4c6f5820704920d3479689ec84933a3442182c105960922103c2070db2165c2c78173185937ae4c889c910fe4e744ed41138c722b04517834902252b062b8811527221ed43f987cd0f9e210c4ad83cb03a6109c82e86b6822b1e7404b938e82271a2c31c84a70e3633dc49b8cb912a226444e48a510cae19642ba8ac11576404c44f88db05d20f4c206884303920b3412781150226164c6f590869583117430f8ac09bbf4e0c04a8aa50eb2129c38d9357126225c44d48a0b24262804324864b0c2e414c6068c910f262a7c43f939b1bbe2aec7fcc8eb1ff1484e2b8868b13521af431c871b0bb20b7c9c792130e363244829868b135225c449886390bb224dc9c28cf71696404c4fe521393f24e4490987b5052a4e144214cf78ae216e45aa810b23aa4dd467b5357a6ae4e0c04a8aa526ee1d626efc6490c96185c43f8ddf105a4e76475816f2713157c34d53778e364e5435e938d16221d6c253937713aa29c4324864b26da019c4bd820d0dbe11549ae53779cfe26ec829871b272a1af49c68b11094e17649b6938516964e2267bc5af0b62123c2458109257a33da9b6d3950d7a4e3458886450c92192c9b69377110539fe05780ab1cfe27029cdc6490c962a7c55d93998c3a4e5e1d5882ca6af02543ac938326ae2a929cac2270f8644529c9c5130db54e462b892130f3e3e2a909c07d03b2484a9c7c79d09e64e2e312852897030eac5c0882ca0a71e448299140a6af1c6c35e938d162218e43ad938727164cdc1a18ded26a63fd449486df0f6a1f0451a851108aa4d5c9ae865914ad4e2e38d86bd27164e36020803f0e014e2e2ec868b13764e145a586bd26d2324458884a72713404c85ac6bd26d226ec588820f18d61b7c55d8c1f10ee115446d936b1c5242d443053858d7a4da46488b11107e067c88a86fd007e14ec9c2538786863d729c2d01311114e0e31c8095154a1d6440c937d156a4e060048a18956b1e6c9bf828707722ad486289151a4a42b4858838b0356006a9bfcac522c54df63cd86270ae220ec26686b10306171c2fd85f7034213cc58981dca6f713cc29450eb85d643aa9bcc61f18b214444144c6b875e31aa9bbcaf726d54d5e2b885b926ae4dd6358879f237132360348abb11e22a7c2af8b630d310b7e38d844b191a0b7a9b9cc61217e15d40cd80c50b3e024460088cf06160f6a9b8ccb921b94dbe866897aa027196454f901315754db63258e60a0271884809882ca6d7003c11284830e014da622e87910db54d9e3db91e71386440429d83d3033e024444188b115ee08a421c81f31021166e72a84370906138c45a88da887314ec2cd843909054d960ed8bae954b0254904871b24ee209455289cd132a255453b8a7f140e3fd410787850dbe144422a935314622fc414a8e39158a12bc50e4bf186861e5c485890f10f6039463a8bf106414d4e10783430dbe11547fa8511125237b43e0935d07aa4d4a9aec34310fe242c3cb806522920c242ac5353a19a1e5c485890f10fe21ec5b19301874a10226f6c20f06861b7c22a89291e561bf437f8841108614ec0cf89b70f42393c85a4aa5812a49dc90487590e364c045028a751fea1e143c58789012e4d4c9ae8ded108a0f2c02d8a1b076e20ec55283869bdb1ed44a88991139218e46f68a6b0c4e15c4402883b083e1ada6f6c7bd0f7e0d0c107864b1bda39840728c74a6bb210442186390796016c50d83b7215620ec552c38502b6)) (q (ReplayFast.packedGroup 6 0x18e43ad87b5107e2f7415f82c927aa31e42fd85f709e613e495c895aa7ab180c2c78597101e0c6c1ba53cd8c721af49c68b110b32176479793c503324f3c42186fd222a067c165853b279a116c8708c091f2a07a41518a9f1c9e38ec2c753cf8c7217dc27984f90ae61e6c2fd8c79278a1af49c68b110f6a14fc3e192b9279e192c22d90e118123e5415193d1153d4f4e58886bd21c2302415193d19c764f2a9e7cfad20c30bdc4024199a78a18e435e8dad271a2c44301819910861bf488a819f059614ec22d90e11f2a163c0f49060a79b27044444199958a0bf430186bd271a1e6c2ec883f0a7e1f0c0cc864b1dca180c35e938d153e4f2e35e938d1622116c870907ba022163a0ccca171382222422d90e10332163c101880f06ee0df41c7907aa78b18e435e8dad271a1e6c3ad89b5147a2844324864b278a0c1440893c9107e0f5c37e886b11be10e29e4c3051ce54f16508862b158a4f1442183cb261a4f1e589835117614f1614a864b0c9226d435e938d162220943e1886b153e237c4888305102210e47278b7503d222ac36f85110f2d36b63cd936d26fe0ee417e82871b593cbe3cd862725d220ec63c85fb093e05f42db8f2f1b6d4f0e2c08810a78334ac52153bf97fa29fa9ded25510814eee519879f108221143da83cb1cca0d444cf896909f6368a47ec841108a386c3da83cb11fa28ca9dcc0af015226e423e84b4a76f1d5442088450f6a0f2c98688fd86a20c043aa81150852108c0ec81d303b601f447e8059056e15a41308231016d4ed622d86bd15d64da47d38c6b0412307c43b88e11c52139c408830910c214f623b84408a6714f4299910ea36b02440b891b4a76731ac1048c1f1c5220449d8c3150b2504562b78114a75f116c63144458c361112687c45b1a1d4eb62cb858f01ca30b210ac287218a08544b453ab9876270c88082cb0a7626dc23b819f110622d45838c13275307c411453a7873a28729d2c82920164bfa9d1c6b7274305e42fd539da15a4e7400d539f83ae174a9cec7cf25794e4653d91ff182d31b627d844918da368a142cc17142d085610a828505794e3e02784b6a70f0d749c2c1db08554e0e50d9377966e28ba9baca11166e28929b9ca7b1506445c523537189e6410a4b5c61712d5408691e902100314db627d90ad216213229aec07923e5484e0aa86009b5b0af48628203042a438448e49cb82aa17ea06cc0d9012a272c3c28a791412216c54049cb81b2272c6d680d91502272c54387b7242621029abceb10d222aec297935391da1a5a909d27724264a561db883b23af2b1417f91d6a42718e404a80d924ee1d645198ac114de4be406080ed020a06044f84ac18c4e15c435b883b0d62060c2e385fb02b607724e5c0950eb249dc04b90b501b22b04589883b215a2b143138ba913952b0606c8095141229e45198ac11b82287a560c0950eb2036493b8097216a2b048fbcded03660fbc8568ec49583036493b80950eb2025c85a8ac11bd9272e4e58a1ea3e34dfc1dc8287218a25a45608d24a35336a48d4896895830fc41f78ec509f21f3494a877e93972b044e551e39dda452e1e993709a771f0424086fc991b157c3484ac187be0f847624aa587e20fbc7624697953e157c0de869691933fd44fb4113a2b6452a06ccaa5012a1d6406c8113140a29d4464879b012e42d45608845079600246f68a1a95831e6c313937d10761994330838f1f36256c8588a1a919325444c889c9094e2a0c46485010f3a13cc2b680970a5204543018a6b1846303442088451cea3232464ca8312a226444e484a70e3623245178ac114d64b446118c0d1082211473a8791191b1e4c1678c8c95832b0469d87850ff21fac422882b1e92301269dc57115821994330884112b61ed495548c98692386c50d88450796452c1c7882b105a083675c820f23c61b7a089c0d9012a2a943ac81130f36025c85a820d119234ea8a8d15720271e6c41d4d3b908a0f2c69d8b1322964e0269dc3cb1bda4aca464c79b012e42d4313857126fa20ec3328661162623243e791512616006c48a420d8f36025c85a84a70e3634ec1069012a3a700647635013940226a44b889310d7a21045c688450f860f2c8e986150c323234004829513ee01f41dd914a841b34ec3cd80970e3608324e9c6bd1fea0d2418e89d31d9a0e942888e14841b42d4253901325b21af442087c3271a0832809c6bd16224e3496c9012a16b1e6c279856d0c5614a2106c84507962e3458886bd0f3642d48e986030c2a1864646897b041a0a94766858d232e370c19251d38d2a1a445b1887f11d6157c22e850d0db542d65158b13229642560048a16a0271af4412875b26a537b68a58d5d23ed34ee3cd86270ae24df441d81150cca198458988c90f6a1f3c64488472616006c1e591c8919320143be82d105660c0a089c0d9012a2a943ac84a7022625344e2898d14f6232453491ff184630344168841171a1a4415287c30a1a3232464ca030d1615c408a88c9145a15c408a898d138a25344208b8d108a1ed43e193910cbe293c2ba93730df2167a464c98d138a1d6c1a48e1b108228643e087c3197221141e583d5153e21fc464889d22960e3c415882d0c3e1e541058c71064a34ce07181c88227036404a8aa50eb2129c38d8d33126225c44d48a0b022628046119053181a) (ReplayFast.packedGroup 6 0xc141048d0f185e20424abc785143620ec1c7830521be3dd44f683cb25f624661ae81db167d04960cc871b012a03643aa92090482246409285d90f6e4e347748d2a824b24640cc82070e36025406c875524ee23f4904845b18121e146ca8125108a46cc1e5830106a210a44cf85fb107606844ab4d958f0a28744aa8995139a0c147398e47107e0f5c4db86fc92330664103871b01b21d545218c3b2202088c1e58bd12619081e38d809501b21d5493b819911fa48241208207148229fc6ca89511322272487082031856302442088450f0a1e2c3da87bf0f7a24645358d0f1b5b18644ed8b6307aa1a64517855725713656520871b12a226444e4845b21c2080c6158c090f0a1e2c1048d0f123229ac30c868d1c76307c25b886f1c523efc027491995a220ec1dc801322ae17dc925815b0ade13ac9948918840f49dc38d809501b21d540cc88fd040e4f046959209104a27344ca895508b64384604904b0f0a0a8c2fb89671b2a1e5e5368e270f2e343c487861910f5365641d85af071e16f499f4207a4ee1c6c04a80d90eaa066447e92090eaa090438d85d91b2a36b49c682070f6e3ba69d58daf88b63e52103cb11104a273453690e118120a8c10386190c2a38526d6c9cb16a617ec41d815b076e455c1bf856f0d6e1ac40ee812104b1365652189b512fa272c5a9883b076e4d9c51248fda41209042ec8603158a189c14a898311fa29d490d8a772452210c91a86fd0796365495948fd8482176447e938d040e4b646958845171a290c86e8a1c930748241b38983138a29d490d8a3f14ee29a442192350dfa34ac32482cb08ee26dc4d1c8b3116a0b14609498391fa2c449c6820725b234ac5218a6d1c4e343a47ec9c91322254452091d914fd081e588938d040e4e34588845b1f2a163c40788fd0f6e4eaa47ec45b0b2e29b468780e31c8e15762ae821590de4e3a103c9b5148628f488089c318761914324864b18560b2c435887f183e237c241843908aa4b4a0ccd27701b21d540cc82071502291410a89a3143e260c4d18a1f0f36386c42288fd14660f2c18083511f7620ec26384290d0e37ec1df8dae93471e6c04b8dad134613cc9bd8ee90fe248fc8d449a38f3647da10ac0d90eaa081c5228a81033249dc10a8a1f130631e450f879b1c3621044228a330f6a0f2c180835104de10a419790ad0efa17ec4b481a11345260e562862d18ee295470d93ba842b08549bf4207833249dc06c8755012a081c4c18a75147e403c50c8e1b108a31dc51683cb149e0d4433886751e2e4c12807c79b012e36b48a8807900f64dec3f891f29b5b2b142f784ca9307260c8078dad14361e6c9e3500f8eaa36b438d901110821ed48df879b201e21043e187b525b22e3442286bd271a2c448308573031a2a7c8f893d3261a4ae61808804a02336b44c1879b022a197c330866510762c4c42292ed20220f2c1188fe6a0234edc6838a131bbf386c5134dad908221143da83cb1bda35749ae4ab5a2ae20ea4c1cac50bde21043da8982840f066493b879b01b21d5404a8207156a286470d8841145a1ed418090111076201495c85f6840f1e6c3aa871b040e36b46ef8a1b278f386c4208a2f0f6a0c0441d88050ef64ae628a8b129b5b1c6c3aa86bd1eca081c42087b51b5a31e43cd85fb0bee13cc27c92b920c315cc42283cb10821ed45c692d90d7a4e3458890611c363b7c8f893d3278e28928f8ca3d278a41ee22d8e46a0c341848944dad8d7a36b2103c79b0c062b14313907b14d61a4442088450aae1ed47c58206a0f71af4588938d1b5a189c96c8ac5052a180c4208845171a1ed43e19011261a41ec86ed3cb1dbd41ee96c8a17141e389c75890dc833349dc3cd8639033241ec9018627022a31e441d838f162628cc8f88a1f060a0f4418c507b812a066453c8a8124ee18e406c875520f617dc4b385fb18f21e6c41d817d0b6e47c46db507b8c7218ac5628215143e41ec42193c987960f449e38a32a0f718e4562862714de192c32486bd13a226643e18a9f042a287c3aa8a4508b626644ac871b060a391a808c627158a18ac3cd907a9c8f204480886de842b0bf43cd936d077208520ccc09524ee18e43cd809701b21d5438d81991c8e48043138115107645445898a190bf628b49598f2f82763baa723ca3f14ea26344e2894d0c722ad450c8f2f14d219249e48603158a4f5c14a880b0d8e1b242c8858f08ae4f3c4218edf1c8e378a9e4c639156a28643cd8c7927aa4f229ebc639156a28643168c6d279e210c9eac3cb25664f461a8826f133e00c29e7cac5052a18ac534864b0c9226344e2879b04821ed441f87c30122230417682c9145a41ee7c590ad0ae50b261c8833f080d066638d87550f360b2431c81992416189c08a8f65107620341c78b131bbe081c18c8a1a833318e435e8f650e361d540cc907aa79b0c1450953c5860a285a83dcb110d7a4f3c9e288430dfa44549dc8e530596293487089b704224f420ccc6390d7a3d943aa871b0c06066488893c49ecb1e6c3aa8627022a20ec8568dad0bf605f403e82ad0a361fc43e786b703424aa2164c6390b324f344c889511482116c7978a6b0c920b2440586c10b26163c346910f090e3d9446d42c98c96192422d86391bbe286c4a8899113921e6c8708c0905460b244218edf1c7641ea164c9911392)))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c38d85d90b161d54524845b11f63d1452c89571b0523ee5118305073a31bc4fa458b94fa2a1435e89a112c2276438d8759141a13342b881db0d6227d42dc8a5910fa20449b489bb0616162c9438c5108aa038447d8c1e8b171af4408830b061a4da43108c1f11c22b0455b8c630b15251e06c853d14463dcc54848fb9c52473c55b455d94fa2a1442d8a0c8a7b03641d4809514fa2a1435e853d0aba2b448628c7922b6251c3ce93708abb2a4453e871b1b3a43d4907453d8c0603645488c1b0c0603641b38a910752025453e8a850d7a1c6c29e8a7305be2ff4545855d07ba4664692817f02ba31b499c455d94fa1c6c5fe86bd26d226844b089d91f4e343c5248755141a48541078455125223ea29ec6031522260c80843a981b2025453e8a850d7a0ea4723853d14460e3c54792ef060a3e6c18f8a0d2292288c51b871b184a1d5452489a112c227647948f6514e6157430a8c2e9e53288c18289a112c2276454588110b124762560c4550b0e2044186830b156d14f672383a901b2025454291570f5e0eec1dc912f158a2b444a39371012e2a3c9778a3714fa1af429e8a7307760ee48978ac515a2251c8ab87af0ade2b0400985291492056c2758f2921c1391e1d480d9146e02545478a851e9229cc8198e4725de404c29e4e4781b2025453e8a850d7a2a3c3018ac5052a1572476cc1f157621fc47681bd27111576539871b144628dc4d0896113b24bbc9368391060a39ec6e08c251cbe1d54637892f04122924723855d275940ce1d48f4901b229cc51b8a8f150a0254418903325de14f638d8a7d15162a3c62e86bd134225844ec8c2b0d2e186460f8877209e1d54524845b21c20824714859301ba17dc55b84db0a79413e53e89a112c22834926820f08aa163463a83210612218234bca8b0e3629f46158c5d0d7a26844b089d90d2d40ce06c8a8b146e025453e8a850d7a2a3c4d0896113b21c6c3018ac50c4e0a545398c2b25de1a5e73d91d914921d54506924d041e1eec22a8cf726c61af460f8abb0ab2236455b88ed0d2e191c9b54cf78f721bf429d935690631e6c862936d158a413c81943a981b2025453e83a9106233da827c5f302ba49444a3483195220e3c6188a8b20ba413c3c282bb106248449a4504f95220e3c6188a8b18f22b444a3904f2739417682e8a9087530ea467bc09501b229f45488a37144643dc3c987911b3a0e5c6188b37150a1af454789a112c2276465c8617183e29cc67b8a4908b64ecc8704cf791c21af44d089610e36176467b8a5910fa42fc57f830d0616139c55b845508fe11021d4c0d920c2431404a80d920f62a446ce882b02ee28dc1d48a8520f62a441b38a7d0d7a25844ec871b0bb2187c60f888b11c245445458a7d0d7a28343dd90dca2a32a446ce8a7d0e3643d63aa8bdf14914376548861f1516367453e86bd243e11542c38af50dba07b413c87710eea1ee427150c595a231e44a3828f1a4a0e2c0d5815518224e72830d061146d41ee8088a90a0c3180c5f58a90a0670a1c1c549838c5246e46088983050e1f343e7918f02b60e2a808cd9d1051260e143936d1cca43144a345f58c4e455c41a856f012e464c29485f5071a0b741688804822b260c08a4e5b8366396a807c7b70edd272e41d89cb16a53d26313883b0fee3d245a94fad9be2287a7cad0f502aa0b6e16d83869e93189c9d14ee98766456c8dc8d609ce742fc52a4dad85f21f3c7a44d9589b61dba616d2551aa52b663cd90ad15b220ec2ff8efd24ce4b3c1df92a8962315d462f4ad98f3613cc8cb49698f620ef441d4115822a1e6c03e89691075260e3d8883b077201dc2fd8db7055a31e49be90ad0efa127c3f887cf0b6e1adc35892a903a2174a471cc5d11c525a60be85fa92af155c79348e38d7a0c140718345102230ac72f807118591e5e00e8fac84b7456c1ef84268333083c1a1812591c6204206cc199024a2a1c54080d9040f18e469540d981b21d5493b8199024a081c5438a8104b6287c3db864d220228cc1e593c900f20d442fd8db70661096e06c875524ee0664092820704b50e0644582c484b749dc568812501b2272c5a985fb10760e041bf83b92496096c4b44207950e2914540862b158a189c88083cb0f2e4f2450f82070be219c433a8ad91d891e5e9019252840f18ac8ab8ac50c4e0f2c89e8fb7070a175c2f992170b5d049604a819924ee03640928639265a1d5438d82070c72482447e884510823c7c16783d9060a1e5c4e4899112a229fc3de845b1c8e2a7a3cbc305108a34ac588938d171a273483d8ede840f1d5438d92090482081c31c88fd0f2e27244c8895114fe30ac604884510821e143c587b50f7e1ef468789571b5a29aa4abc6610cca20ec4ad915705ee15bc40247978c7223f44128d2b16224e344e6904b21c2302432f82a30f2d23f69e08a40840f17643018ac50c4e0a544c14125833249dc06c8755012a1c6c47e8125040e29dc51f921b14ea26344e292090bb230ec4e19229172234ac8808223059611cc29d83cb033e4acc2d791bb20662222103c71b06ce29dc51f921b14ea271490485d91876270c6959101059614ec23b89b7116622d42fb8c1309b60b1414c876e824b1c6c04a80d90eaa49dc0cc88fd040e049450d8a7f148225444c889c92412116c8708c2b18121e2c4ab8a6b185f) (ReplayFast.packedGroup 6 0x318454d9191007a0f2c41d838f060a0dd41bb881104ee03240b58e34955f312c96c8c53127a25f45128a3918b22abc6124c5398964b6434b8c61007a2a6c62e91d88d2f4b6452689411302389c34b4c4b9436284c508923317fd30be56287b1185d2b0e3da87d912b6006c00c801d22fe1fae48e8e531229174604a81e5022a09cc99d884d10a21f64316862b07f64aa400e8c4a84e74cec42688510fd61f6441d83c10bee42946dd84fe843b19cc6f6933b10a21f6410e80da83cb045404a82730cc617440f286030652133699d8ac283cb15c433184cd2642171c9d081e48ba3025413985d10cc61c6c7308a8314f6291c52b8c531ca5398604a82730cc6045419486030bf6025408a82730ba20ca430186632676213442887f10fb206ac99086b700324e7c0af4ae382764cec42688510fb20f2c0d58b89225117463318b491bda087494d933b0fb216e406d4273822a482404a871b12e625744ce89d5150629ec51a8a2114e22a245718c6d0ba215d43aa881115fe282c18587bb04e64cec730818d194639963ec8d6f87f2213a571c6731bda214499d87d9043a328a561c84d155b21443ec83fb1945087633981af035608743004647863e081460f88111d8630da2e8ca830aea2bfc53d8c2b13aa26744ae8a4726e6174423e8b9108b61e2c3238701059a4b4c55e497386524bfc8ff92990f0e43dc7868a2a88b30a2c02682ec843b03047ac4115812a1f2c08a879b043a2da422c491383b21ada22cc0951ade1e1442686771fd61164651458b86ba10a222cd00b2251087608a879f012a087422c86632421116604a8115043a30440aa8ac30f961e6c3c2884d0cee19e422c8fe1003a24cc651801b12d6250a22cc6790cee180c6c585ef070e2b8c1fa891312e508762c581151822058c04a87cb1bda1e6c3c2871b155a213431c86790cc611643aa88c920160872464ca1914361af44644459a5b22ee44ae899d150629ec51a8a21148e174452b86bd0dba450419f8305229215fc2c0820908b22ac25dcd00b1552283a2c5c0950f9604543cd86032676213433c9313043b33146514115812a1f2c10e8755022a0c04402858b17722e6c33b85728b1701e403d931e822b3a4c10e8755012a1f2c2c58115267621344278679273a30bc41d877d055a449a617cac50c560bf42b98804822b025433186270229162e04a87cb1bda3a4c10e87551e8a31b47238b9b0c7219dc33c8f29273a4c4c301846d185e006417b88050b1615cc1408e649e8b2ee404a4f2998ee2a0a236c4fb08d93a4e10e8755012a2b243e583f507ee4e740124973803225bc5f58972843b0254749821c9d5b1a441424e938f9642a210ec0950f9608747498819158a2b243be90a5273a449a749c0950f9632aa732c079263d146e7bb8094843b02543e580771cca3a4c10e933b109a213c33c8ead0bde20ec156851a9d5b49f400e8933003244a48a78dc11229087604a8bb91d261f2c732821d07864cec426884f0cf2487400e8019185d3a4e04a87cb21cd37e600c801d1bf1391e523934726e900961fb8ded109a4cec31c8913004937e68bf895b18ee24726f6c673109935be1f6867910a531b652b8c5fa62e289c59b8a12985f25bc483897312d62cda60dc0ff00892ee63e58fe495832adc8bd49cb871e0edc18f8957860a288a4a3c0dd125d23ee4078e5c91eb1af4574892f0db5238e32f8d6e90630d144ef45f582ba02721d4c80f0b210c6619f8a2e85bf0f441c883050631036603488f50c4502c6312856b0d61025604a871b01b22a145478a7d0d7a02c431c927705be1d541d483012492197c3388675231e17d45118a73149226844b089d918121e1434b8501185615cc54587cf10091a5e5758211185d17d61db83df25aa0e1a1d4c0d9146e0b7c3aa8a49048202c431c809514fa2a1435e8a8f134225844ec871b08b60ea453990e118123ac471382a3183e21dc43882091c52164c06e80e321d90ea631c83a885bf49dc412809501b229f454286bd151e26844b089d90e36283447d809501b202c493b87590bea49b406c8a37012a2a3c05892770eb217d45398a0d06921c6c31c8eb114fa2a1435e82df104a26844b089d9242a083c7fa851108aa1a5c3ad883117e20f2c9b74697951e29f450686bd1fea1c6c90a8511069225844ec8a8b0d2e31748278876906342d46f645f5941a18e453e8a850cbe1984332857114b2463c2fa885b146e1e1417c8805232621f46448c5e8beb1984332918f0c4e216c6e08785144617d441d458b900a3a4c3bf453d94e6421454843a98cbe48c2058c09501b229f45428a8f134225844ec871b075214f42c58a73128e1d541808a4908b620c451189570bee17ec56c89671516238c4fa835d13060efc6db85b70161260e41d842b03aa2d4a4abc3010c062b1441b883319a2476c4fa8f8b06ba2ec42159193039e463c56e854d17724a1a418c71b076e20c454589cb0d7a26844b089d90c062b1414a91d8928f0364547853d0752209404a8a7d150a1af44d0896113b21c6c50688fb841e0d0c42d86df0f0a117422a9295144637e47a38bf104ee3c2a2c5c0d90a7a0ea404a8a7d150a2a3c4d0896113b21c6c3138f49022a0edc5898a8b144615bc35b81db11c627d229ec0d90a7a288c5488ead128e036429e8a2315220ea404a8a7d150a)) (q (ReplayFast.packedGroup 6 0x2e6c4c38a7d0d7a288c3a88a9b1e9221f46f84a9b804a1d1c0608b9b130e29f43a88a4908b62a445118753141a29cc30b8305190231644fa8ea114b1261e0128747130e29ec35e80250e8e1d4451087531be20c142ba930314ae170c7a34987804a2a6c3a38753130e25344c689c51432280c182839d1e3627ac6878a2d25660cec7764987804a1d440608a9b1e921d4c7488987126a26b450989f7246625d45088a0f08b626ec19d858f1d3a187c8f149878ea60e746f689fd130e289a817c6bd1be13a4601287511e921d6c38d85d91d2224d44d68a1312ea284474e93b49d2300943a88f490ea6343c6f689fd1d222792809c3411071343e1aa87510ea62ccc0ed85c9026e04e435a80fd0c5203a254dcd0f15354046512933d166d3dce7b98a269fd7284c5088f73142d3f962ba89fc9e8f3d1c2d84d0f804a03045cd87530ea21c6c0048935135a27dc4ba92ff142226ec35e93691a1d2a6e012874701822e6c3a9938081832a6c012874701823f8653a8a6b14fe3c3454140c1804a2a6c06087531fc248e4012874712e53f8654d80c1004a1d1c3a987511fc228845238fe5241a48827f2cdef060a4c0a7f0c0250e8e2a6c0608753270200943a980c115361d447f0800914213f8638d80250ea6030454d93af001228727b2cf6514fa293c9008c769ecb116c9038f6514a629b47b9c64518ed3d963c387b71ca64c5c4144be19bba168a54dc0250ea23d243a3871b153628e452b8a53275e293a54dc0250e361d443a3920917c21c6c012875101822a6a7a4c5bb16aa3d1e2d789671d5930b652c87b714a52a6e54d8a91151230b45234a9b804a1d1c90487510e363d1c2cc8b91153628427a3c0250e8e1d4c3a8871b0fd63ca47a2c45b24553ca652187b714911fae90d8a7c8183009442687d90f6a4cec06088510e8e1d4438d83fb247646c44ad917f00321faa5f0ca7f17c22a0a766c2b1056e109a5f0ca7517c22902763c56f0c4a360a756c5f7225a180215ec2190579251e07289469d27320c4f04e61942e283c0c089de9c8f153427f415f8142008427a815f0c0138d64998c25225137e628793929bdb1af49274cf78aa21534224809c98c746e42fb4c53834a06bc09b4c0f85f61082571c5270bed23b65fb8a5683330fe44284025812a009447681988a37006c6fc41998a3600960128817012a066433180250e9219cc33c86770c7249d46078c53268e2b8c98b4c53905a20a475681150f0a155c9564c2fa5a24e0a607ce4718da4c4c571cc7725a106660128817012a06644284ac3834205e495444cd8c2e4c4a0ccc09503321332457c3fb07f222ba0ccc19901292abe28c8600915f4cec426917f0032256c00d801d0f6a247c6a9891c83334cec42687d90f962b8c2fd86010c06146427f931307da36ea08ac39d2251009601280950332009408a80948c8f3044856421d8c721a420ccc851236e338a08ac3fb07f24cec7624025812a045490480250182066453a8a4f14ee15d44578a7b043a191a457cdf114320f8c4574199812a00940cc821d8cc62c820ccc095004a06641f1821d115f0edc99788af109d0876012809503320f8c38d80c1022a48242ec821d10a218e433b867925b2232434b8ca2843b1c6c9048a7f139a25545298a8914da1744984821d26d215d42c8845b0eaa2bfc50389bb164218e434a906b0d21066638d8095004a030408a920926762abc3aa8199164219e434b924f225106660cc8a12955f4cec060871b155e19e456190a8955f1c6c428884d07da2b0a323ca4f14d2191c50c89d3964223b633b867903c9191e38d898d138a253479b88ed147e1d545018b210c720d0c805839d060a38e4576878d0c8d24361e5885291db354c3da90a88d2f1f647f5468d93924ee44da41e587e6459489a4025812a03040f2811524121c6c34686390cee19e433192d9004a129c3aa869711da29d45018a2d14d2293c3dd857518c22bfc2cf847f121a180c6779279132f006c00e8914921b3ac44c6894d132e39ec34a8691031e142496e48eda412198c31c86971b8619e433b88ed0c0633bc93c801b003a3b1c10780731ffe2432476d2d911da2cf44e98991145e29ac4ad8c5d185615d415f93570b3d274e59e92d9271a30ac2ba8c5118b23b0c22a8f9d18ba2aca476ca51149a25044c08a2713fa30ac75887bb12f633dc47646979b864b649048a7714fe26544aa8a3114da281c5298697041e3ac42ba882513a63b344948aff1ba20c2422a80a5227216349a940258e36025434686790cee03040f28ac319de213c00d80248d1b146c0f2421d94ee29fc5368a4314a6412c23e845b221e1a3491740c18ce6030410e497b8f1625ea464cbfd18c630c43c390bd005e143c1c7817705420e1460f826d11c21dc481787748d2f2a245188beb0ba34a645444273948e116c95341e5822a02540f285d10cc6189c13945d1812a045434b84a70eaa174431c86730e3648245578dc325b2482450c893512ea286c50e8a0f142e284c91988c913ee498c7588c2b15fe1e2c3dd80a50b1a23b2557c305181e0c1485f8199860a06644fe40c19bda030499d88510fb24a4a34bc09503ca1c6c08a92090bb21d6410e85d10c7219dc33c904b158630bc6258a9b155e1a5c4274aafa50229d234bcc4b15361a5c5574a9ba49e28e234bc6971e46) (ReplayFast.packedGroup 6 0x2ace0608feb15651f8e1f587e29fd7204c8fb923325fe480c5118bf513be419c7f552038cee19e434b9128a3ef204c92792e114ad47162c4831e923b006400e801b12392ace55991c523e3204c51051db8f32490a8e2c0c1156618e48e28813146a386c54851c595662f6a8d4c2b310093b1e73d88f49567209455992ff2065317e40a8a18956720946f8857518bd0b7e4128972818305ec0608a81238a0b7c8d486bd14f21b145438b9b151e1e6450f8817151a0e7436486c7060a29542ba899913a225648ed89f126ca29147638c7b1d3a2acc63c85fb08d204ec37a8203064603745638edf17112ace30191b90b2239ec14a8ab2a3c30bec10c8c8ea3b7038c59c80a7064547662e381d10d690b7e0bd8a8123521b1454386bd14f2287c519879917360b7c5474d738b8e15c46b951cf983e21dc55b88a701ba0c7c191833b04250f3e1e78eeaa38b05ec50f8a81235246fe35e8a79102e29bc7448a8ca35305ec5bdce73143d15b62b68b7aa323039430c8590a2f703942c84e198e42386243ac7bf10e945de33a92648fcf0fe43f3516d8e5e45da8a7c68b17512cf60d9914e81970c2406545598e42156255cc33d1571029659e80a4968f14fc5a350258a064092810c15d20413eae0568faa80b720f402d515187be48b23f3c7e722d9453e04f91c4990b19ec6424c918e3a3242899c72127291bae03d86ea8f771b143dd406d8e7a01b2897c33f2119032e2bd80ca9b6b08f46da512d8cde407a785c6c91e15447e3d88f8aa1ef0c1496050f586a24782710c5bd1c4137a62b88de898eb0d0c63a4e59847a3962876c0a3223d40b6282902c80d70aec0354c8f86ba323a731c3cf1cc5439e05580ad081d43760de8694908f0f4c3e18846a18b0fec8944e73860a39ca85ac799215939f651e8a251cfa278a830d20910213c4e2d88f130b6d11462398450a02716fc2d891330b5d3d264048d770ae505ee409881502f537b6426885126761f646f64f2784ee304a61bc581186d394e9688c16931717241b1495388fe1c121b1c3631045175696789530f0105ee060817b0baa16ec4c58e1386aa208a4c5c5bb0b6203047a488af8ae2262c41145d5915e29ec541817b0182295c7098e330ba9384e457817b0182384c52b8a7b150604ac2eaccc9148d04ae2e2882302561752709c8af17b52f962e48361104522be72983551ca605ec06088af0b7616c47a48571131704ac35c86b1030a068c0ee48af82f6394c060835906b622bc50c89f713be009c50885c51e4e1752457ce53073a0d64457898b1d76280a457ce5306b605ec19c80c1115e3c9c2ea8be4915f394c1ac817b0b8a0d6c19c8be51776355c5cd88ae825715c45d786b10256384a2eac5710d721ac40c291b903ba028404f85d51012201c3cf87e89ca705ec0608e531432208c2e28a1108b616ec50985c91672277a804ce9d23c53e0e4f68a41140a009e1a080269ca705ec06088230b76394c2e485c500b21abc7c18a7513da294481a8a409f070e741828f8313d63c6c5014f83873a0c1435e8f83249e3d6680989fc8d5f0c04134826b03f644fc10f842b05721aba729c17b0182208c2e485bb0b8a3c9c7ac900912a226444e48a2f13da2a1497d8e529eb325344c689c5145a27ac7ac8a7ca0132f947c1833d144e33245124f8393c633244f24be5860a0e745808be51e7b289c4f0903514492f961828be513ea25b44d28f3c9eb30cf479ec3d11dd93c9e6ab8b9b109a4cec1fc83fb050937b62df80db035606bc7ac86009b8b0fec8bf417b82f621343ec8b9b267621445ed828507da25ca142c019003a371472380790a323e0a0bdc28502f629c44a489891382285c5398a2b07a237b47298ea113d1394e19e8eec9bdb05ec6f64c2f985e2a0a0bdc28502f6394c5108a91146a4ac479785fa9ca70a1426647b3944a44dc518428586aa05ec3d982851bdb29a450b8a6b1bda2932664c6bd08b61c7c7298f270db61ed4804428582f61ecc1428a1b150629d49688a51060a15d480147b38182208c2df85fb0bee259c2db810b1b6e01e403b888107ca369c27c854d0a821ecc3ff4285818205ec40d85fb050a4bfc18293170c2e33248a6428590460a144768d1f1d22305c5098645108a34ac42083cb143a1ed4214888105fe47ca142c5cb216a3dcc60b8fea82f741840bd80c11046180c8198359001105ee30190c50c0605ec2e182851e7a40ce9898a209e7b4c4c8198a909903289487f89e082f7180c640817b050b0a14538417b9e7a284c5118feb02f6404279ecf3d02f64c4c4764f3d9ee63cf485aca57241a49ca830c0c106aa208c85a83011bd6320630190610b7e170c64050618c0600245098a231fd6172c808cbf713bd3dce8308a7c9e7b404479e8f72a18b286c9bb8a82a16b429485a8636a14b149c85250b58316061421550a58a3e2022640c0091902286283dd23317ea277a835c7271405030601288130181320600489f71422277c22d8c81101e163a830ca4910fa2b3282eca531c5a29b2576c20f06762bb2827ca21152229c4819c9f3146a3d1e9588d8c91db23b44f94e9194b22fdc4fa499788b629224c3c019132d03064c3802501822e6c50d87530ea23a447a480089d23286c012874714ea1d44520845b0ea629440048b3913da343c54dd3191435261e01287470182))) (q (q (ReplayFast.packedGroup 6 0xcbc08990ab1a3e10941c7922097fb16fc8098ca91dea006a089c11300f613cc8b185272086327a5bdc68309aa0d545b9810b07ba267c19791bf03c609bc05b803109ea18042fb8155102618dc28f852706021d4c40444d5902613545bd92392426421484a47b3820a0d6c3d94b7b9026205434184d502f619d4338835917fa08c41978b7b066604144b9904e96f72ff45bd904f226e490a5fec3fd26092f8e17b823104d12dee08287b39d5237ea26ac813102a1ecc3a886830b7e3c4c786805716f63a0431c918d07de45dc26a848b09ae155c5f1922123f60e9c4138bfc97c729c451a8be313e5135626a8d5f0b5a4b6a740c815102616fc8098ca915664a2c99389231d0208825bdd22f231a2dea16dc2db07151ece40988151e261a0c7868f651fc248c43d98a2ea46320544098f65074e48827f0c8130d063f843388675245e4634992801b003220844e9522f87de3662916c8090ffe0b5c1814f6593e629ec5058027148d2ff65168bfd14613c4e3418f131ec92dee5bd8ca90b622acc6d34f138b7e0d648df8f1303c632a4915c10b1b4d4886416882b242b17443c391fea26f1e148fd4fe196f64882640cc8114593d9640a868306b2078c40991bf24423f843418f1301da0d640f18813237e48847b28815242a44da789d1bf06b22c6c2db8f13066208b430083f1019e057492f51bf86b2078c8df918ca443334c55980daa43b29ec523871f15d544de5348a71147a44dc53651bf86b2078c8df5215a42a28d43d9c7b314594856842818113e53d961ac8bab1ec9484e0048a0e9bb718046ed85faa4070d6469651bf8ce219d42d580b71635463633886752539078e1f781e2a2ef0574786810907de034c1c3818701d543ce15b8220a18716bc4b385f6a04f0fbc1f880b7066540861c28feb85760f225d5c10517553d962e18ea11bf60fbc8bb4f0d9d4204141ad8dfb0ce24a2c8234ea9819e0cca4e9c045008e0cca341c81b01821a0c75489d2994f10a4211818303bd274e3418a4d1026295c40a8a4f1fd63c3452946e988721c12341c6e9103603044e9881510263fac7f0881b01821ba47f58683102620548108a6914e23d9451e468387ba0d54198832f20ce240c855838d1f6e1a0c65350219036030437483dd06aa0cc40768feb102a40848138e2d1b3a33cc5249067166a27d2813ca77265629f2810c6e9103603041ee8355066203b440980b49fd71ba440d80c107ba0d541978331022601e403d879d26e247cc64f91d50ea6480c8134f9589f217fa754ccef267639cc8bf4cdb816e369c66d42519f6e0a4a061c47f018501464368c1f00a2082c1284e738cf236a61fb88508dd320543744d3989f61322650cd631f6e328406949d7866234e419b496b908a21041e587b51b511ba64099345102625ac37489d70a8a153c7f5854b0c72206c0608e730c8e42b40aa87850bfe180c8fd8a83229a23b46798f95148d39ce9de8ea91ce642146958a6c9fd718e45428a5914e621f4548861718ee4a345248f958b961d442678adf88963162374c813268a204c4b589d71036030466986e91f2a204c56f4ea994ea4b449df4e739d5228aa669c4f92426191a4ebc96b1026206c0608cd30d0e1a0c6b181ad036206cc6c5838d1f6e17fc1e48079030e034c4eb4cd3902625ac40d80c115661ba47398b7b19a63e5692a920d1081334e6698adfa43a2b7c7ca4f658e3e3d927cad2011eb334ac53b4adf9eb228ac56f8a6c9eb34214754d32b146139ce05b8da70f2e45fc879833696f742c43cf8c1122c6362c7ca4ab3813e056c2fd86010a32362c57786370716062481089d793ae13fc011829293af13ec147809892d7204c40d80c119de2f6c99d896b0c7219e400c895b003a006c8bf804300e6275c6d08c77123a1d442e584d492d733bc4288b9b231a0fdc00c801d122a247c4b58bfc818303043a38a81143e2acc33286610cc63b1404a8b7b1ce61af43628a79150e2f8617c87990f9e20025bdc74701822acc3318a1f0c722a3c70d8a3295671d1c50f8a81237e2dec3a3c0c115661d1c33086650c722f84754895b05f20d5440a83e5241236b42144ea98d7a3d6440a92a09a330d7c68c4be18cc618e45f08a8525f621125f0c6390cc61af47548815256621123a3c7471fd50d8e3a983628e8f030455986610cca18e43a38a132252430c894923314263d64508847d06aa0f945f050c39026430c63b8a10a187283c51090c317591d1e40987469bbf17147dc474781822acc33186610cca18e46ef874714ae31dc5238f5981d21d4491047478cca198433186391bbe03a47ac922b18ee48543a38751147d48569109214a457205452752218b8a15c4892894f80ae418a074cbe503b60d842e490670ea62ccc09c813701fa369c07482f907ca253a7acc39d060a48843a9924f1eb22792910c6d1073a0c14927917f13ca488402c86af1eb148862e28bad224a1e1442d89fc8d5f0d7c35791249bbf493c6ef8a589ca72054729521f87223dc2907ca371ee227d25d6c7510ae22eb2729ca2d1ee227aa559cab31026483c50d8e53150548769688beb145d483e35e881318be1af49075215902a4d02907c8152721480e1af83011af21a1c0d98d3e99eb201c67a8800a3ef006400e801b102a24524ebc9331236275c6514ab395663fae528924f1435) (ReplayFast.packedGroup 6 0x39cc58c4b1b87ee2b8a58cc2af01b61cec677933b0fbf1f448a145a98fca125c38742af855e16a47e287de95c7027c12848fd97a6006a2d4c7df01b61cec1578ab302f623f434385a91c2523f65598ae3003623f2571c7d505f22f1429086a704b52abe6288a5688e3148c2384aa385520a4a3efc2af01b61cec4098ab30fbe008c5e9801b0cca056c0d98d632666362c4528c468fbf036c157873b1566204c55187c91c7e22bc8f981550fbe199455747df87121f7c8a14aa381b60abc571809f15452b8e39d8ab310260e24571804700320ad45c34ae38e762acc1c4801d0faa0ad426488151f922002559c54f0aa61c3a557c1b3155e011c27d8efd1b160e1a557c1b103663282551c15b03660946128838c8fbf1f7c1468783170e13ec02448fd8cca4c2c00c804689930b5c1698710856b0b6416e8710855f0abc06d84c90e761f4c2b4812b100e1ffc15a8c628eff2f942e284d71a32015a264c2af01b61cec47e84c900462f4c00d85f582b6376a264c2af01b61cec47e85f5008e410c3bf8aaf0992111c5514aaf8e76027c13f838907092a8e3bf80db0e7605ec0ad899387e20e1a3bfc0db0e760abc47e85f50efe011c82182b300d620043ea801d02b60fc485548fd8f924844457c2870f3e1df22fac15d115e2b42157c0db0e7617d4157823b0225229603c8d888beb036c39d82af0fa604ac3878601092e17d2157c813055e036c39d88a4915f2abc65a48a587120f84559438982f6033c56e8710855f036c39d8389174a0aba1c4c813247a036c39d83890142028c3e981130256249c38784970a86027411781ff1a6e0e340aa88a522b62b8c3ff48a58e7644dc7f58d028713036c39d82af87122294409923d01b61cec15780470efe2bbc5bd817b003a123417c87d519e90e2606d873b071222965e9921900350e26409923d01b61cec15780470efe0e2422384c90c021f540aa87110c6e0b4c293851f1005011e02380490e291dfe2fb85fb02b605ec2238048855f48f415787c91822264c0aa8b188713204c57780db0e761c5438787d519120a4c0ad8d8b07111d1e24b8aa28a37007426ac01b1d01129605180a11b7617da1fac4a514910abe91e86830dc6007400d80490473468c11c4273949e29f49008f0e82f71c54644870e825715342a4870e82271c442a8871481b7044c06d86631aae05ec99d83f707ea336a06dc1131036036c3a3865f02f5036e40a81130256197c2dd88a501b638cc32f90c312ce18948dc915b242e4d5206dc1130256197c2dd85b1102a036c3a888ae81b7044c095865f114a259c300815b0b76430c8dc92170c52180c23985b1102a204c75081dd0efe1ae4904856901b609cc1f78bbb070a0e3c41682ae894b29f4506802713e90abe5418a9124aa1bf2095c12b02260f741aa8b73065e129415786610cca4c12252c2d905a60e3421481db12050abe1aa83dd022634e46878be48257044c0958661055e17143a885711046458483142af822604ac330866504e618e428d922f07de4924409881524ea23f442082af06720d6c7c1918c855f0cc40768f4484e7458c669412b8226205409584a5163613542b482af079609cc6f4860319ee3dca6f4c569014617dc7e3854d230d33de4218beb24ba42ca40fcf29148109ce40a881310363d9413985c921390abe08988150256135458d80a3226e0abc198881b102612942b48ded0c0609cc67b90aa855f207c41082ae99ef2eec076890306b60cbc111902084e709cc8a6412b8ea204aa26ac813102a044c26a8b1b19ee0fbc91e90ab094637a469c935f1206208435c86b5066e15bc2f9823708e211240234de99636204c252811309aa33dc1f7835b1dea411c19780ed044620545dd8813103637a4810d0751e8b2eec7a28a4f217229d26f4d209229a2a0c99b921c99ef00746518da71266006c8c780b70032474c468803911fe0cdc19d83cb1dd92c6e08984d5102a1d4c8b1898b0256334c2b48de902ba4d7c48186b7163618948dc822d08e20bf467b88069bd317ec30091b905fa2ed269cd0ab12060cc2669cda71a7112960898cd3204212924c5c7531315129640a8113245e135400e8da7016e12942378d39066637a41ad9176a2c70d640f1502180f618948b1477fa3aa30443bf494f8b8a34645f2894e9f933f24810506b8d8a1dc25ddcbbb20d628fa7c1d21b0f6e3e0a8c6d22514ed462669e87aa8d5f1d4c357898b00b141ae8358a74a0eb290451c8f2920e937b66f685c90d61146e31c86610cca146a8bbc91b23a6261c013891ca26f0c0c15482b307090abe2b48d770d6246e403582aea09f0ae410f5043a372492a809c799216137b635b935f0bf50bc6178825a8f470a1c3d187809a730d6458d80cf0661333e5b184088d071a0c0ad923d26660262341c09f014234e226ac15b07e23edc8dc8cce82271a0c089867302f63f6440984d51bda4a6c42844d581422aca089c68309aa044c0bd86710cea0d543d98ca71fc302dc8c44f13841e0492786c0e30645329e17c83e5194d3aa64aa8995139a2af2751c94d131a271455e4e81809201142db4bfd8b7e3a8a5bdc0a1013e056c04c84c90526146428e411389aa0f74341835516e6042c1978dfb022619c498282d305b20e3468f842882272dec26a83dd102620541aa86831bf62dcc0858bfd1eca)) (q (ReplayFast.packedGroup 6 0x3f841ac92a91236038c499833d0092010c11c917f2076036c8fb8fbd0b7e1a142d751f7a3a6247438b91f6a077006c00e8019009202dc39d87148473006c00e80192552246c024903b0e7608e281dc01b003a006406d89bf17ee183481d4fbd8b8a3ef295cc9332552246c19e801d003600643ef81e5120e2d7c5ed52a9803a006c00c835b13a53ef63a88fbc9abf006400d8d5ea54f01dc1439130a54315fc36588109d03007400d8019108a2db431c8e8122fd4a760c58634a4ef185c54840ff99ea49dc8c34045820603fc47e8044a53716b40d8817aa53316fc24987410b5e2acc0bd81b10b65446e0708590a233203c1a2831e84030c9c1e58c2507220c141018375063e09b406a82012509011e5498499046a1ce408991cd2236011c684911924554a5683180a11b72077635886b9030a0772945c55109ad4a1e26f87b90edd34662e28d18a5031514252527d937a0a144ec4fd78aee426c414858f054a05cc2888c1f00d2235c48892811fae0c4c93e922510213f5e00680bf1fad4a062bb858f089a49f62c785111cf649e665e8ab6a4ef15cc03d8302872b3674142925e87270e541c95275952218fc5325273a566116c9865267949a295c3048a4aa4cb15d4526487d90fa0a148bb524d893a45c4051924ca4c728645108c31143936766ce8a90a4bf2974532878714c1497684b859324a7291c22d8a7aa4a315bc916524d8fa6461a925c60d14692f162648bc4969b19ac5a6524988ee11ec550523f885e120a91ecd9714ca1814538523b9c120ccc198866b0cce033a918c8111f3a0c94184922f956e0e9460f52259fd21b2c3ca4cbd9f3a0c1c65e8794a37f04ac27f51b183621a0266fc86b11be15d4630859f19be0034242426784d2099c17d821e8d0f2dc454983e715b9158e246846309a51186230801d0912158a340c681050a1a1a8bbc5770aea292a2b1c56309a5114631d84508843365c41642f58146027c17a8269019e10822c2c5851021035e1a2830901ae0c82228cc59201a1a4422584508a8f151c2a986b89ed302fc0b98ab09ce70c0c16882d5070937162bb8a669a7316c4081851a9a630d644114d0390262a425cdc92f0b25266e1ff9312932f18345fb479fa0162852331c99714f90f363cf899b10010a161e6866317360a12636c5651a6119e60a3827a850b4cec6818c6d079a198c33c82851099340e98a83cc99cf1e343c78876923f007400c801b123d31b61e686630331162e0e7858a8cf319e467345a9944e28c451685750d7e47521e6c5a9079a2c5406d4b7b888e12723a1c74316f530be3d68802961f1cd438745a99ce616a2582c44b0b2d16a61e68b9b079a2c142d4851b10a206bc0d58ddb161d146e00c851a970f051c0f5837a8b5316a41e68b9a8b5316a41e68b20955721dc3658f688cef051c1bd45a98cee45dc33b8dc50b5231b24b9c0f70b45174651886c523a916a62ba8dc50b5219dc61745a99b8a19dc63686771b8a2c141e68b8712e61f4442b83cb07f6450c2d493130c06174430b92ff155628ac5008397069220ac3c2878714d2101c8ac82e71a061c3a4b9c73512e52e1e33b8dc5160a0f343e891b110ae0f2c1fd8ca3170e04ec6874aab90ae0fec69c8aaaa36328842ba87351e5237c26e2cb05079a431c1f987d72432336a33bcb05079a46c433b885115ae37128d8c85115ae0fec91d91b10032247a739c3cd15ad19de1e6867715ae39cc36283cd160a15d47bb885107f637c48944e73960a0f3473991be85570aac14951bf8aea46fa739ce7315ae256a321c4810c8548763ae90bea39b08d48e646438c863c3a80bc041007a398e843898099c71e2c84886dc986f291422d8a78960b0f340cc4677879a2c521c9c39315750f3633b86791cca0f343ef80da8ce71f2c7e043cd9cca19dc33c921d12b6338c00d8c37003223fc46880390f2e369c05b867322fe18e466d9129079a2c1449943cd860a3ac419f83911cc631bc18f8c611e1e03742408cdf01ee0f344469093202d487673286790cee485e3e888dca42700f466f4ccb8c2e15d46118c511e1e31847a786910d2a14bc66552119456283c7448a34a35f0ce48d78dc28577108c214915b0576060c1e34ccb831e04440e34c2f985e332c5368a1d1d122a22665c6c51996133485551d59be2283a8dfca1b060a205c830517794de28cc8b1d0851519232638e88c8a2c329ac3918a3ca28b37a452090c38e5229d2855d3c51021427635f90bea11f28446e586bf21c1405e71d8abb202e1a4283ac6bf1be1410e3a2908ea0430bfc4004feb823626924a5c94b084d3f2611a91449bb7376c3004fc786ae01545f14f5d9eba26a27c1c05520c53dce10c82629bb715242238dda9b0f0d746c34bd38d7e2f4c6f84f45888e3682284c50f0a121a42794ca890d7e29ea750c05709a537b6972837a912f29d451f8897149d35ae17d8d6a98b7155c62d4de98e3a1c8c51f4d8985fa09ac15c88029aaf109497584289a73215c1fc8235228615243894c978652325c53d4d0f94423bac51a47478e8e007267bca8714f21e1c5464cd38e521cac4fd4cb5891a133a650cead09fe376c03c8db698c707144f54c4787f2457261bc6770cf200725e9c209186d1f7e39d87de970f2acc095860096f708d41ac8b19993234320afc6010bee05fc0af42af855e) (ReplayFast.packedGroup 6 0x1aec35b85bd0cda152c2a98fe5141a441c2128da7076e1ebc4fb90370ef60c145038af51022281435f8735140541a61de9068a67b20ec20984c6a677076c1f38da70c5e15bc7dd86b6a3bf0be48ef531f964244b498f532fa1521f5c8d88330a653076c992c5c70d754c86364881103e61c02917c071205248bc192531f8cda0062672ccbb198a339400c4b05960a134a98cc1b30d0147d61588302897312e48fa53158cda4c5298bc5530d014c563378018a617153c0d8801884031cfc802823504020cdc07687150e2211cc789810b035206c452c85a30afa4c52100d30b16320d4451b8359151e08d439f87150e22044c1c48d010402288a98acddb14cd080619c8200963308d439f8b18a6171cfc11a871509321c447898233004640149858a7ca3570d5c8d5530b95161afc9858a23261b21f46f8530b9a020cdc0d482509be7008c6f95309917a2f02982c7f10d76069c358511d8f9a1f3c00c4efda23a3bf2981d029064201c41928309074a3f3a918c33b041e1c8435e885b0dbe40a4190851108aa203c91852ed834a068c19b52eb955228a2229cac708a62aea972c60d105d36163be854d0f011f763ee8d84927f0e9c49f52e186a22dca845c3ef21154b7605080a307f94b6e3028a66a5ab0c542ca52c18cfa006295cc387269605fc03e4ad198f22b4404c515fa0a620ac4168c910f26457a952c28f071538163638e04920f0fb41f58906a54710548c0529b8b5e199c2d9929b0b5d485e0d186b2a40f2acc0bd51d390522a428bfc3e10031338603e863305f64e1a04ec5b70b62124c2eb409b8366338204cc099013a026c00c510b8cc6481a86cc7c90f3a200c28a877aa0fb035484b50418f3a15bc3ff503ba2b60f842134d8783b6171c6c35005846a1cfc7cb4fe186c2170c4114e118b8604142d98e110b613f263068a629e271f543e980189d031adc35a85710ba533661a98cd9066138d63278a649b4f2c4c2124c7d8922369259fc841151d25be212842911024baa4adc5c700aa40ea499ca37050a28a248ecac71c9e10bc2c9491b87f20fec7e48018826b0154704810518fa069c09a47638ec61792482c841059e211247fc35d167d1f8600c866d0fc12376327859e91a30fec00c4797945227fc6e08a5c89ab116c4f14239a00a08e200cc033231e006490b895a812b1cac9a840738c3e01263c6882880870c8418e8173054a4102019c0332216210a019c7b5006500e600c895b0f9200ce46e8019816e00641e592a2803b14242c7401980e6463c422884309aa00cc8bf801900371be485f40198dee01cc11c8019003600748c7884510862d2c74084d5006645fc5a08905012a1f0c47f80390cb22a7c3cb804311a2012448e857120c6171c85f908712361b2436380f1158d0126039918f04723b1402491d3120e24cc39288430f862d2c00e801b003200e447f88451d0200cc8bf865910f2228c43f88d1122a0d2480a8f510392307c175840c89ab01cc8c788450c723f8400d801d003208e4762804923a6241c3928073231e210c26a86fb1d021e5c3e187b51696211437b88ff00722d0432c9087120a21e40628095112203dc48a891d0ae2461a48ac04d1199135611c8ec5101a01248e9872500e6463c380801d0032006c5a5884511fe234401c84d522fe11fc32c8cda89ab01cc26a918e920f006c00e8019122a369c483491584723b1402491d30e4a006400e801b1c6a25bc1a18305102e245435e8f129dbb1e643be4e3580e6463c08a8da79b4e02dc4d9411584723b14635804923a60d0c00e801b003223fc01c8907022a016c76e8843168e211266dc80d060e0c2443087a111061f0c37f49b387ba0cda039c01d003600644d989150d7a08e4762804923a61c941a180731e2526ce00e801b003241f414289bf0c1a336c00e80190036305c48340498092463c14289bf0aee08e4762910b006224cc120801d0036006401c8cdb120e0cfc0398391102238d418f90931366037486c51f78aee2bd2885c3cb2549436642c895a8093369c05b8b090091357e289910b183d328e2be864f1b9a167c21b84e48093007400d80190072234447f82391d8a00c449980491946247e19f8eec8093369c05b8b09198647dc3cb82391d8a00c4499883d0092256c880891f0f360cfc86c89bf1682357a86cc627012a20ec400838f21b1012600d801d0032012405b873f19861c4a8fbd1f71b4e02dc584884491bb23744ad4ad98c562b628fbc6390c8a3f8628d917e9abf45fc26ac845006718e428d403189aa1e5c019918f003a006c00c803107963a024c3cd4f1cea071c34a46f38376409226ac01d130e1bcc8bf801909a9261e1808d5f130e1d2c7f04d5f8de645fc32f89bf23ee24746af85bd1236116c954c5771f7d357e379917f003a357a8fbc01b003a006402480430b7240ee2b8875509ad26ce00d801d0032012405b89b30e2a247c39c86bf12291bce292918f0067369c05b80328a4b007400d8019008602dc18082690a4a247411c86f312b600946c089be8de7006c00e8019009202dc39f87148a4b006c00e80190092010c05b83010ae21d5413284d310121bcc2924d1186021d5468845258a4a11ba7f0c01d0036006402180b704d30d441344b178ea62c5a4e9c73b1c7d08e600e801b003208e41aa89d28473006c00e80192572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277c0718c830b2e14445eb53c9850a288c1a98d8f020a336419987b51b6a411c78f81ff0ef949e630b8e7b0b22163c606851124f14b761a9828507d228546fd83310506284a93cc6170b1e464449a89ad12ea20b460683ad0626307c43d8811121e10d493c4039942e288440b88131432287c01c89f71b961cac1a187e11ba2464414ec3430e56331449a89ad12ea0dac22d845101c63adc36e86c3053a3eca75bc45508b633143f08935135a25d475b8f9d1f9d3ade152829f063a2e7c0284451868631d419083251f9e20341528ff486d70d0c3958e4b0dbe47f470a82a51d7100e65108a17102e286401c8a23050a28542bb860506d6164407189df19d228449e7875500aa1144509436b9cca42a41a883e916421f5c19881b1006100e65108a171026287c40b8a19135a25d41b58831067e283c1809195143634a450a802500723adc89e8a1286d728844098a17102e28644d6897506d60d441809195143634a450a80250072284c75b913d0662108c214810b077e077a75bc3cb07ca0f9c8808019143a1e6c6bb4039902e28644d68975232a286c6948a1506a238b499580ed143a26ac198879b07ce42b401c436b9442204c50b8241102e286449a89ad12ea283c9e48eb714260dac1ab89df206a2ae275bca17107a205c50c93cf08b6163c7df86030c0a277c50a8357020a44f419992dd1d6d4f3e5078241142e24d44d6897514222ae44ef93cb86ae170409a53c9943e202c40792331cba4f243f090e119061c7450889df1d16286a9e4d2330af6203c1208935135a25d41088209125e393c71488bf183e18542cb831b248a2f0489e83cb1f56101a662c30901ba0c823f0c80b101e0492229c7e1198a475a14ecfe91f9e0a7402841f583ea1b7436d820908a54f1e2dc929aa6ff16f470444a98952163a912c02b26fd2d1e72f8b468007000c9124f6980563da29e0c81b00b54a1e40993c8927f0cf449f4ae38d8a4a1a3edc15715c505863e48da282a31f6c3bd409982a202620a5c14b0131055e0ab80988213042404c40e781ce02620aec15d013102e605c8098804300840b0401f803e0582086c01f02194efe4f3909b13e5492e9258a28a77b085c13082630e9e016286ec60521b93d0e2bb8f429533015454c53bb8aee28a29dbc14d26651f8666283fb0fc14ed693b8a729dfb46e477e415382a602629d9c5b10b6e16e424f53af9e1e295a9d5c57516854e8e30f83a723c621fc638889d1abe07229d0c345155234bc49f4cb588c632d29cfc1db0b8e1aca5d3c5b9174d332e4828ccaa72b05bc0bb8694a477041491d53938d7a2b9a9c8c36107d20cbc428884f1b1e154c644538f82822af2336c9af07e62144427866f0cda32229bfc5e70bca059c2188ab09be738a4408499f86b6170c7048a9726fe267c6f9537f8b862a5c24d8e0903661eca8ced18307ce1c54903832d22f937ce8ce85ad1a110e260d98388965729ac5958a7284cf37cc133537d9e261c4a10fd04f043e01ec7a4537b82022c9a9bbc74301b54dd624c870e87ef0fdc00c53739b2e2faa9b8c9df142227dc0138a18855b0bfc1568e5aa6df2fd44f9536d97ea27829b5c14d07194da631f8d2aa6cf28549b1ce2b13bd4d767b689dc8d571aac83453578c5e2c4a9a9c121066933e667c8018a6973ddc1ad83f3066245960d89164a69315dc52f53478aee29729a2c57713fd18ce03d80770c6625a299fc2ff1e914cee050809f0fd13fc67f8928111a339944685339860a27da997ca2907a2285298fca0116da27f295cca0713f6489c4fe40d381a60262940d1b723af4c544285105909e06cc426419980321a040cc4fe382fe0e1a7d0c9e113f2009c5124e959f422972653c2e105a62002464c9ad12ea02421f6c85107da00623a3c09f194d0f1e732931e81fb0f1c1a289dd1b860ce407e89f700120fa474a83e90b324cbc59040fd878e28046e183dd06720d144ee8dfb13fa03f44ff9169050703b486d40fd878e0d144ee8dc306720a1400489f707ba0a0c07e833085070f1c5008285141a370c00489f707ba0ce41a289dd1bf627f432285d9220a475c8cc838502aa056c4648fe3140e4cec98d92b905fe0a0c00c8f1326721d1c04b928110054cee1428a0d1a562812464c3dd13522d4c9a58c110f56282c5038a030d7e4ae44648a04a5734c6c197823b0525475e1e38a01050a370c00489f7071e0edc8508a0aa2d7281c3c38a02a20b370c1e38285001227dc1ee91d714160ce41a289dd1bf627f45068a0112e21002293c52700d64ae27f1cd2508da4ce2283d317109d0f1e1a28dc3067227740ed850720d2477c8b580190ad20f1c08289fd1fc601ec03b82ff0c6a10ac214828500d60f2c5068cc31f153f8e8348a0b237227fc8828fe3084944161e583e916822832834d06919f90f1e4ee81db0a0e180c50583c7084a0f7460b89f6878f27740ed91df22d600642b4850700d60f1c1e583e90826441450643c7831627740ed83c7085145ae4ee850703b60f9c080933b084a10a40c583c785660f1a283c1db23be4cfc283801907ce04042128429056645ac2e38b33025e061c1e3d169078d45ae0ed8fb922d5141e50581db126226a42b486bb0d6e16f431c86610cda27f47f289ff141a18342f385e5105a20a45a089050a0e065c613533f83b6477c99d80190ad2) (q (ReplayFast.packedGroup 6 0xe44108a23104a1a2c4718bcf141e48cc74e8571126a26b44ba86390c9e196450a88c910fe233c9b289df17ea4de41ed8603183e44044218913052a28743da91f2979f057c50f833f1b75238e3e18013108508de01c85b902be287c11b8339246220c211bc5b918be286c0af8a1f135a25d411b86ef13be238c50c86bd0e3a32845108bcf142a038c2bb8bf51022180c307830911ea2e6c3c2902306493286471815f16ab209440c48e38b7208dc37789df102e28840719097142a238c32f8b55091e122c0858ca117c244a2377c353247508de2b88c5f1b66288c50782370c7219ac8d9911d02be12fe68b87fe846f16e462f8a1b1b66288c0af8a1f195216bc2d88e0908e6122c08589df021244a411b86ef0e3a1c9450c89f7102e085c17b8a2104ca12fc9d046ef93862874979911d04064af43c286ef15d228626d9cfff007219a42d78db30b613ffe1428a150b7217049b18a1698bf317c01c8493278d1b5e36b8ffe9fa331442c78e7b1fa144e68009138a3e318347eb4c5f8072284c62f8a21102e0a748f88d8f219543161f2931a98bf284c14e8039104a284c62f90c5144615c4865801303a6211431c86b8a4e7066c42250cb8ae22f14789892698bf00e450985c724660a7462f89f7219628844ef91f101c616443068a15050a288c3018013108621143da86391e061c4438791590bf608ec2468158a3e3284c9198c5f13ee432c0af8818a197277c0af8a1f135a25d440b8831143241ee39580e30b222ce428780a498bf08d468583511931266e1e58046903b152c98c415f82be266c507415f903a057c39d8e12903b207462f85cb0b7e41ea62fca1123e217242e18a1318be285c40990cb144147c64ef8a1101c620747338c5e9337204c510881d133542ee0d7810c9e6b07ec10d49bb8212042c47e440b8e421af461c90bb1376102c3768ab0926f24dc3228f351a0a21fa0afc0db142a057c4ef857723e22fd20afc15f0b860d6c918d23b0071057e0af8a12a3e318348f851b584121f847ce519d83b60d4c2145139a62a2dac8969128a18b311c98a8b6b218a214281ed0c913bd40465088f6d13bd3de611a8336958714fc161887e92df0fa4488c351084500c618085710eaa3444404879b0f521ec45a98bcd122607642a98e5b084e0b8c01847738c42446a08ac60317e9004e9d5811514420a741ff89ad12ea2e4c6358012822b066c32c8c6080270f2c0af8a1f053a00e448282c7059e18e43278a15022a0ce441881db084a10a44b782b3002504560af89050c9e285431c82bf10321b440af8a2126f215d414e8599007224d44d689751a5e21dc03489112022180c2fb85fb09b63de43b98a1d216a04545618d8f1d013de64138cbd0f2a1ddc40686cb1ef140469bc8575105a16444148e7b062632f43ca92a110c134be14a8c3f143a42d477e8114853b057c50f80390d1624d44d68975141e2084511833f053a205c51083a710562fac31093ab1a5e247a7abccb900e6307c8a5905910850a7650c90111436057c50f8a0f1042288c19f859900720a7411a90050e7e08cc01a8715143a044c89487b508e61afc9768f572466206478790bf0c72193c18a8a150b26210c313927323b23a027abca231432287435f8a19143e3c3c87088190c72193c5088a150ae23d5a14eca19141e166449a89ad12ea27dc6e5872b22724b7c1d183a5246633147ce829d1f9e40f42c751398e560c947d98ff50dbe1444072858d17d60a72808c15f143e283c4108a23067e00e434590111b761c9450c86bd1a7634148994dbb902e36ea899c725048224d44d689751432372c35e913310b61b7c54f85112462331422a80e5227144d68da8abca0a705c4984501182be287c507882114460cfc01c868b0aea36ec40b8a190d7a1c7457f86bd1a0a3e74408830922063f1649a89ad11923004458822919f536ee5118935135a25d45108beb123e2aa465c8e9d1a5f34141e993a2957b414c6488abc9a0b0f546824c9387a6210a410c0391cca4c54428884d07f61f5c894415f82be20764098a210c1a285406d87430c0600e439d881d06b61724411481d8e76205402b93711f7a17142b88ddf09221ac45e281a72251057e8088813144216649198815262228648338acd142100e601c88251a5e287c97f815f103a208459083e9109e3f1498b4821904a4bfc988481d903a0fa4988481d9926207419888210b6219f489a481d82163994894415f807220946978a1f25fe285c511927914264f248428a0f06aa2074198832f26ce042c06d823d047644a408486711b76057a40ec3cb108a18e431f8a1501b646748c1881d0b5d4f261ad899f0b8604146fd80db0b6638242a781b30d0949e65118b6d07962fdc4ef835b066221ce0768e2c8b5b18e42d68872a1ab192c5b186949afb192c86a4d2f8072285c93c8d7d2792043c30b881b104a206441880e30b22203c9b385971052320c012844b1a5d4f266be86171036209440c80e30e7216449d292df223135f630b881b104a20644cd8a0f1afa4b7639c93a49afb277c30b899b141e4b745118d8f10521e144ba8401142644f408283cb07ca336459281150f6a3c7c6be8a14a74b1a1c685527993ee0d0c93c80389faf3f5c84b5279942e20944fb8617135a25d44cd8a0f24f2203c2bb9233274a353c50a87852792) (ReplayFast.packedGroup 6 0x20024ddc499093626ea6d3c3571b4d37be2d985af0206481a6ddc51f0ae536ce1198018808b126424d80449b4f041459344ab99b232f496c8c231c02369c73a84aa997b32f45344da7904a4852255c841120a21146978d4916c634140cd86990b4a341c25684ab1b4e29dc4a68a2d14ea28643c78ce7157601d458388bf1f4a45aa6d3c7870f2625549a14d2f9a2e29dc3c98ea89a2f1e3c3c38ea28aab15a42aa86611f1613ac68b4cd98b32191466c4d1ba7163e2c68bc07d2372244a66cd201197b1e1c5364c798b8e3ee2625c7870f26273455e8a7e86e319641b84b9f94a61e1c5274ac1989645ac5cf8ac10f0a0d0c67b8c790e76363c78987ff1e061c3c2a1801898f3312c5608b9f22d60d0c67b906719422ccc63c80db24be45dc3068acd149e29d423e88dd27223672650ca430f0e28fa64ccdd9268131e67a68def27223842625cb9f15823ca453d8a0b266e0d0c67b90671c4a291a5e7c3e507ce00625cfcb9f14160cec51a4b9fa2d62e7c19d8a2c973f45ac3c3833b14612b0656089df068245aa560ca0b068227ca4efc9ef0f0e27aa377c2ff00f91b3e98a88528b4f1cf42b387fe8a171f445704021804206a400f402181a206a40104475a2260ca211bd0a3042b4ab498a41f585fa427a0bbcb8d0f824222083cc912269010e771915e80733264197401382be287c49a89ad12ea004c50881770072205c50c872908b603d42c78fbf0b260374033810712ea26b449a80131422057c50f81770072205c50c872908b603d42c78fbf0b2603740338825042231748708a1d0d7a286c1b58042820f307c7f486df062a2042033c0670a26142c0fa8e4b042903d622d872910161b7c604820f04220824714886d183e144c2868597096e038c027403981ea057c40c8a2102ee287c0098a11126a26b44ba8e7b10521e1401c89df1062038c2c88597212e203c2bc844b08ae285464182031d6a2e7a01cc039144203d45f58a0f020e284c2de86ee820f004c5088a2101ea2fac50783531b1e20a43c2882d075a39ec01c8177126a26b44ba857518a2316463d8313089a21dc60f90bf10c2225447086c90d9a286c50e913914464eac27285eb142a35d411b931b225103d60af8819144205dc0098a11126a26b44ba860325fe183430f8a15050a288c07a80d501c603742c489df2192284c2d3882b075a4b7c1898877020e076c1a990bf111e2ccc23a812f10c203b40f386cd18c2131450e863918f1169e0af88190c064bfc510860d142a03d407189df2192284c2c480dd050a288c30f81770026284449a89ad12ea1b3c43b887b111e243c23a8cbd10c111d623a8ecb0b4e03da367c785050a288c14a8c3f143a34bc974846d0f9e3bf48ed877d257a0b64262833681eb2b04510860d142a0a14511861f0c2e4bfc301815f10321b440bb8a1f0026284449a89ad12ea2aa44158a0f075a21dc60f8869112a228c62f810713ee31d45df8e2913be164c8648bcf089a284c37b8861061220443678c4b01da03d482c8cd89897318406586590291041e1428a23002628440af8a1f06a22d549d28a1b0e46312c197833104de088c11880ed1876287485c879925d211b450981072251317e5b181ca98970a1451183cb046e44049748a1c979f286c510860d142a0a1451192ff002628444d689752192284c62593ab19821964076887f0f863362560ca210c1a28540af8819143e1e144138ac10af60c242c98323063e112c1018343173f1bd44fb8b558e720092560ca21104e1e1497f815f103205dc0098a11126a26b44ba8ac1143a339c5aa831f101e0c1c2c9844d10c12d560af8a1f06860cfc41889f7141e1d2c18081db1b1e35dc87a912895831e14510860d142a180c23688270c3e4bfc0bb8013142224d44d68975158211342c38b55173e21dc4308307102207bc1914b9f8f0a0a541518efd064a44749ce83390efa1314893833096ab05dc0af8a1f126a26b44ba89df106249145cf8d5e9583057c50f90df0b26277c864923282ef05dc50c881718d628820bbc03902be004c508845b01ca287c2c985970aee48cc0bb8a15223240f2471c7c11615233e3e5884f109a1dec2a5890691930d4c9c245258f9211767cb83cd134d0a7639f904c846f0f941f39128808740144fb40138026010c39e8a1a8087004c021875513ed010e0af80130dee009450a8a1f06861d244108a231dc6010c89980a58caa346a021c0130e36057c50f83430e92286442d86bd0482372c36f85110dee009450a882114463b8c4948935135a25d40528043101e0c1c184845510c2336c47286551a5621142728dcc814b057c009874916a900c641a8030802708dc5098c5f1436057c50f89ad12ea004c5108817143248cc35e871d0a4a0a7483d885b041e1b7c22e80a501ca3ada14ec15f143e317c50d88211446004c5108817143208dc5098525192248cc35e881106120c1c14e8e9d0072129c4fb88cf1f8a232488485c713bd233e49a8975036e076c4ef80e31f7e047422a8ac091930d4487a88c922523eec1f386b90ad6369a464c5471a2114960098a2102be287c11b8a1318be286c40b8a1900721af4919829d10222084511883106860c3c2e38d8f03b627dc2c990f5089631b4292401382be209440c8c6b046e20845098a23104a232400988449193317c50d82371426))) (q (q (ReplayFast.packedGroup 6 0xf141748475104e101a0d5c09b2306209424d85b300320fec6ce81ab0366042c1e5849904ce049c2538607046a08ec8b580b901a6035407f865b821606342cc88250d164dfc5a689df19ee45e407d888f212e2d2c42288f90cb5181e13387108b67026c8c183cb04ce209415f823d07f20fbc6ce8711078b1cfc4128ac12662099c5c084751696209c2898ccf1a5d026e3c28267078a47042d98cbd0b6e026c1e588250e323be46da91cb0cf916ce04d85b70b66199c92d82d500310f161338607197a0f142db8ef9080b199c3358018878b099c591916b024e20943038cbd158230a467b8c4f1fde277c39783c526620134076810b0212046c38c8ef904460064127903f080a13d484d925e8c0f0f14998882504ce2c8c560916b024e2c146ce86070b6e3be46424b238e7e08d43894b05824e0f149988267104a45ac56086070b6e3be431c907b18462414700884524be0f543048e751a5d181e07681051c1a277a1e2c267189e049c41283c501da041408489df26ea00d438c871b22d62b04111832b065a0134127811b05ce06dc21443c58f0a20942db85b3078a32f430383cb179e0fa4338867d9b3a2c9492f46078f0a099c2db85b3078a32f431c88251df241ec92f8b05003219f46ce818d024e20948cd8d8f23420cc48b589df04460d5467b916d1082083c6118edb14ee24143034b058f0a099c2db85b3078a32f44128ef920f6497c3048639024e14ac33d8d9d23360cc419b916b15820d541a9822319ee277c026916d041e308c53b890523ca181e3038d16878b19ac33386a3257e0062133cf1304ce2e7c0858b05197a19ac2db88250fa236747898267173e042c3da83c4960b20943e88d9d1e26099c5cf810b0f6a349c92f8b23078b1c34902426784ce20943e88d9d0f6a449a133c267104a1f446ce85991e261ed40938743094e2ccc1e281010b920d6c0e8813692771cec4128b290d5e2f943c38ac12319099e41287d11b3a166478987b5024e129c67b90c30f0e310c4218963108232f41e5925f0c7243d450e893b255e1cfc11a91ab06a20164133493b80b645aa1e2d16b094e277c0138fe926e20abc74a8840824f328409381bb8fa631f2093cca1024e2094246873d0e1e1f446ce87b502f62c145cf81bb13be310c65e85710b8e0f14267844b18163164301860d2646497a1e2c48d0e7a2c145cf85710b8e133c2258c59078a180c96141bb904a123439e870f0fa236745828b9f0f6a43e40878057188624ec65e412799421cf47d2817b21f2049c02b89df160a2e7c64b81bb127724ec2258b3883772c1441290f9158245ac39e81bb0f0e263c50e41bb997a2e7c4128dd90375325e39e8c4d07e21f6a1e2c18d160a2e7c41290f9158245ac1e28d9d0fa236921e2c3290a26209c998882524c6386c1e8865717020b7e20382e91a5d049e1e290270e7a313487c90d706620cdc1a9823d00320b7c2b885c703a2135c0938825192e180c35981ad01a5435e5828b9f0e7a20941e58bcf21ae32f489983fb16da3672899cf13019e1c4a813d133204e0cc2899c73d189a44cc19b823d0fb60062899c32707e24df2894cf9b1439435e2e385710e7a1e1486b83f12251435e78990d7003144a60e881b30d66180c9894fa588e632845828b9f104a3e9465e900d24be0a146ce8cd91e1d3e962b8873d0f0a1ffc1e288250f6a1f4438692051b390f165828b9f078a11cc96343c5960a43e439e8fa50202015c38787b50fa220946ce80ed173e44a449d83c50896316487d860325ee497a894c8251b3a449e66c88409f4b3c4c6d24b058e7a124c6268b0502163e92582d0f90e7a124c745805713be16dc2d986390b7232f430b86910aae038c58250f9a1f22bec5cf50f9806a1f444128d9d0f6a1e14893818d21f20d44998835713be2fac289884310820f2c1e986571ef234bc0768c20a24f08d48a3873d00323c4c17b8800a1f308d48a3873d1a1a2c9c0d780191e260b545f190430986200a861c4a7108621041e586391d2a480487a92b32186074c50188ff06a208d402c91dca1eb056c7db91b90bf5430e40d805b143140f6412925f1a4e32f42de89df0c1a15dc2c7845b207942266f490c2a0f719d433880189faf20046bb87e8988f29d43c38a7e8fbf1cec62387d1162a2cb43ff83fb0a8a1f7a594cb2913be0d847eb4b299d6e2ca48ff8bf496532ca49a34eb78f0a41ec39d8eb71c2141ee41280db24be18349a38c9917ea277a81ed34717e93f5e64c903d0b9247fc4e2894d131a20945948fd724bd40f639d88229933326406d903d104a36743f588410c72382474a4c998b92170c2e580db193140f606d934714ea29dc9a5930702bd2ca61428395855e4ddc004815e8377271453b878d129a1e3c4128cbd1846307c3c28395095606ec6ce8557165137663228dd9050a36721caca770f1a1e3c4e2894d104a308c0348c1f11e206ec2af852f16b640341ca41bb938a263453b88250d221a6430481bb24be0a146ce90591885384678990f91c213ffe16388429d6f3adc3c28be513be3ffc6508d191c6643942b88fe91012057c20d8d629fff2e7c41284a70d5e3fa40af82af132f265c92f4fe99e3a45aa75bc7851d6e126c70889bb1f8b20945a688189d6f1e1475b85b7021631347d2cf1326ea042275bc6670cd63846789801905f2) (ReplayFast.packedGroup 6 0x10e3c2804301be15c410a8785012e037c2b88825008618e440d80ff1b39037e0218ca10742037c18080430c72328441283a11b3a21141e588410f6a037c3c288050d4e16ca1d0c6390c0e2094142866924be32fc5cf4043904a010c142925f08f20a2a058c3010bd1010e40d83ff0c0e025c9048785104a3674021916b1c3a4e340bb80df194215c405882ff1f1620243da80251082210c37f925f0b9e089c070805d0c260e845c940b18086037c6508571012e387441292091b3a181c0bb916b08f2277c40d8785016203842e780ff908203fc2c245cf90361e140cf86551086161692f87b50aab00943ff41e98f1e34ac8808f8d1385038604b92090c0e4e345d184751a5e312c3dd8a76816320940b1807d01c21dcc2ba9097173e497c2dc80b081bf025c70e8825158248246ce860702ee4e348b5847913be1a2c40d83ff174611d43c284a7009a1d6406f82e705fe0be44e3824f03d2089c2aa87ff0f6a21044218b910dfa067c697805d249222245c9830d0b09155615185570ade15a4728807d00321b640b1818d1d45037e23c89df012e48244128d9d0c0e05dc23a878510023f5c3da82bf1082210c0cf80df1a5d010e3038785060215540e985cf0bd237a402145e98ae2427a021c3cb060220946ce881b0c0e025c9048ba30f0a4e34421884522021ed490d89cd209a2014012856924be006432a83df274e010a2e7c55503b2074c18088251b3a11e43458607012e48245d184750bd215bc2b8856900fa328402c8019052a422415f938d02ee196c4e68a770b9e025c90488251b3a181c0bb938d10362e8c3f3802524be457c33e8eee8fcf0c043c28ca704d119f64128d9d0c0e2e8c8af83d901360d440f1465b8f0e34ac3db9101138627145c8819f1f1a2224328c6131a99181e04b8c468bd30c044128d9d1036025c3c2880510121ed4012875524be32844b18b9f207a1ac4301882d0b9f0e3c4884555860215542d9c351085115561e58301104a36743c288430f6a2014255c569179d11e623c84ab087903fe2bb860d08ea210442289051f1e17940cb853901fe34ba255c6391036025c3c28825050a009433286611b3a006417c8c07100111e60ed881b012e1e149b2843d050a009423c82ff1fae2004171919c88f310f414288251b3a328404b9089174646e435b86b50ade16f403e8b9f202e48a40b1857527560dc4625443d904a0f6e04b920924be426c2bb9097062620421e2c45b20ce0d842bb898b166640c406a859484731a5c64d823885830abc0af428ba1a6277a133d315109906ae6a78d2e82e3074c3fa856f207505a61f08d668127155c04941278ace006207fc05d0c2620b40b485e90bce10f429c875f09ca265442f409b943a1e1c50c40978f0a2094093826701362e7c07f8d9d035600d4560817119ee12ac04b818d0cb221141b8819b0afa169492f84730aaa3be400c417183560d5486282c0812f025c412812704ce026c0d5803522d60ffc5cf80ff1b3a11d40b8828b18d634ba145c81b08f2195c5a580c700b60f6c44788ca82e31cbc23a804d01be34bc23c8b5b0969037e1d780df105a05c45df4097904a1e140938267013606ac01a8ac122d62e7c07f8d9d057e0b0467b828b0956241431c864f24be0f144ef8d8f003238442aa85690a92025c68d43c58aea1dca160c1ab0136099c09384a70f0a1cec1aa87ff10461c3c2a180191276363c2e7428b811e021c04083ff173e11d4412872f0956241431c864f24be092401682a3041e307c53b905910860f2c6f182c105962864127804d13be257c0ed8ee88357026c5cf882501fe36740938475266206ac8b58ac1051633dc39784ab0d1634141e2808105d20f4c2068b81108643ac16687bf049e25540268abe878b4eac6828475078a4e5c69744758f221e3453b43c59a0a144c9d582df997234ba145c82503562b0407f8d9d2662099c3c2873b0516057c1e8880105ce41fa145c28b0e76099c0d58f0300321e141f8873b1e0644dc400428b8e76099c387873b0356026c09384a7092e49320d5c267006903fe04d8b9f04ce2094142925f165a0f2c1f483fb07f20fcc00c852b01fe2c8c2a7884c81ff4cc42be882522d62b0416f86510b420ca40c78827081102e65cb8cbc8137099c41281ab0136367442b87e71909026e04d849903560a2c0858337046a45ac3858d090662027c05c849b08e6099c09384a701fe042c19b822306620ce43c2882519ee0f144ef8d8f26620e9c02d87db24c50f16397804d049e43f425a428b817206ac04d849b08e6049c4128e5900320cdc19782bf01da26ec08283390e361cec39f89df19ee45ac0269179096a046c767850d16b60f1205cc1ab0136126c2398127104a02e472c8019066e0cbc15f80ed1376041419c871b0e761cfc4ef8cf722d601348bc84b51696211408d850d05160f160b68d2e8173026c0d5810b066e1c2c11a8331013e126c1338127094e02e407fc355169a03fa05cc09b093206ac0858337046a45ac68480b90936049c41288450c720f142fa815724be034c31f80d50cb632f21e2c82519ee06ac0858337046a45ac093833106722d2c111818d107a0b7c6c789df22da372c7e2800885bf4cc41948b81104e144c16f41ab8136126c13388250796460c99885b300320fec1f88d9d03561cfc385916b1582)) (q (ReplayFast.packedGroup 6 0x6fc41682a5075634bc03f83d503d221140cc86392736277c9bf8cbc837f209441381bf0d1648820dfc825012633dc30384a7012e422490480432662041c471821524be209c881938d0b3232f486489df069606fc873888904730f546674107894e025c412809319ee422402193310c0e48245d18b9f08fa15f42bf858124be0a149dc938d17221c046ce82cd0fd6238c6828793126e1e8455e8883119a0eac438882d009e0d2c08341b99b3a0a140dc421580864cc423a86130bb6241442283d51a5d06fe412809319ee010c9988827094e025c84490e72412181c9c68ba311c621043db921b108a1e4c1ea8199020e06fc0ba8bbc837315dc92f41998c0e129c04b8825012633dc844920900864cc41a588e3271a2e8c23a89cd14ee2aec55e8c91117e0f540dc884508b21032049c093033105be03c856f0a463ec2049c16f01262e7c02193310b764dca0ccc093173e129c0cc83631c120d6c0828a97166604dc2a781a70f650666412816f0516497a0b7c09701b5024e3038097104a024c0b7871f1932277c9bb899682df024c303847d104a06640b78cbd042a367466c93771a82497a10ace8902be181c23e8825050a0fcc92f8d551a8105be3c389cd132a1e4c04983590c0e010c9988ba308ea20944c589df067a40245af816e8333024c1ac860708fa16640219331012e209464c89df067a085465e80db22ee038c92f8bed11ba05be0af866d1b39024e30384a7012e4824412916b15822eec049803f044a05bc4ef819914ee085465e92271b3a0a1492f857d10220c140af821d99de4c547bb42158c0e025c90488252036497c14287eb172106660219331074e181c5d18787041e2734205416f812e166464c8097104a036c8bb8acd0c1a497a049c097094e2eec303847d24121c02021c825008633dc04b80db24be18340498d9d02de32f40cc81ab982e057a0ccccef262a3f620b7c825008633dc0498d9d012e1a2c744815f15c233bc1f18fd90fae08e40cc91b1013706b44eb4093904a010c67b809701b6497c2bb860d0136181c41e816f197a024c3a88ca1159a3d62049c825008633dc04b80db24be026c3c288410f6a024c3ff416f904a010c67b81ab02de346435741ab904a010c67b8eb7012e036c92f860d20ce0f14650416fa2d620940218cf71d6e025c3c289df00ae009c65087510ae22eb42e28e330ffe36e43f4409b904a010c67b80970c720db46ce80db24be18fc3068cbd1d6e38cc65086af078a45ac01389de8087181c04b9209174611d44128043197a026c31c81ab0f6a05bc142925f10a6037c4838c9b173d05be04d81ab0a7e181c0b78825008632f4650809708ea36743f58c910c9634bc30e882d02e705cc73341ab8136025c904860702de37a44128043197a328423a86fd08f607046ce821d1922192c0d5409b81360706142843c8137181c0b78de9104a328404b92091b3a238c303816f1bd220940218cbd1942308c6ce821d012e48249c68ba31896026c4ef860702de328442283cb0336341c1a98dfb173d026e04b92090c0e05bc6f48825008632f4650938d10362e8c3c2809b0f0e0e8410a8d9d0382210461187b518962d8c6be86991b3e155c2aa41c18c0e05bc6f48825008632f4650809b042a367464887870742273404b9209271a206c1ff8ba30f0a18fc325925f1896009430e81c11e6e20b434d81730aae16143da8803060245ac5608bbc8b0b4e345c98842842b026c3c3821506db18e41b6855b8fae215210ac043197a0a146cf882d0d22155c10a8fd9274d0e8665e8607012e482441288e308f6156c6ce86fd050a14fc6cf86908137025c904860702de37a44128043197a32849c68ba314ee1e3c10e8d9d050a497c304882d0742026c046863d20490e8653b860702de37a44128043197a328410e8d9d050a497c304882d071e1eec8b5830112dd026e53b860702de37a44128043197a328410e8d9d050a497c304882d0f1e025c904938d1746026c3798694813720940218cbd02de32843038de9043a367423a828524be18e43208fd91a5e3cdc04d421d94ee1e3c4e28607012e48245d1847511c6486c61d89c31a56440469382cb08ee3e344db8f37134505be0218cbd0c0e025c9048825094e08746ce83a102de1c7453b898d138a1fac2688d2b220218fc325858513be168416582c70e0a166c3bb45a188ea34bc43f861d1ff116160b780971c3a1c6c1d08b9f08f3170402a8fc718fe073c7048db9003105be10e88251b3a010c65e83ff0c0e025c9048ba308ea4e34268816f14ee27143c78d2b187644044e1864b05963e3479b8b9282df010c65e8825043a367430384d1094e2e8c23a87870f26273423c8b63157a18740b7882c88f3324426884790c962af443f861d11d64e2223ccc2308f10e8610e88251b3a129c0218cbd0c0e025c9048ba308ea33641d08c231a76241462185031a5e486c5b1879308f33d2c34c43a18086209410e8d9d19b2181c38e8f58843b010c65e809724122e8c23a8825050a497c10e8b9f01bf18ec30480de843b087464d836d8c0e241c428421d808632f4412828524be182410a85570439085631c8043197a2094142925f0c12025c9048ba308ea1e1495680ff173e037e41682a501bd03fe33d92c081bf15f42d093950d2a3b9440885e7031e031460f836d2379) (ReplayFast.packedGroup 6 0x1b4404983ff073a0c147448f7121361e5c2d080da8f2f0e74412879714b6262c9df499797d60f445c4816b1552144c1828ee10f5a265c580887b121e1e543ad88150125265e1ff839d060a3a244cb8e5313163a924cbc33b1d351f8e896911d0fc6099a4afc343068a26a44d2830107d246723d6c7ad182d234e041808100fe018402e805f225a38444ed88cf15ea3aa23d6c6170c1a27044de87ad13a2036c46980d501c626944af88151389257e2e4898b1352263c6e08339136240c49738e1291a7036c041808100fe018402e805f073a0c1419188151d46083c3a189a88f5b18344de861713820e741828c6f134a1eb42ba90c913711eb63d689a9060a0e74306900b0f0a206c4de881111a6037419182030daa27145aa8e2f0de9234e18288112016020403f805d11a6226445b814703ee43da469c305102226a44b2892500be229c45c8c251362257c43086c91f3a234a4afc6c10d8e234e4e292dd139122e636a8f7c8f5b183493e900b1036020403f805d073a0c141a1805b063e344c5c480dd0b12051c408889b117207da219c4331cf114d6288850f105d141617c81db270a10a40359192887f01ec03b8634886b10d42f28f0f0a0a10fc29a845f11a612123b9c4a719822ccc639474d9cf6163c8c88fce8d070d5c48144a58e9a129414288170f5a2a42252c817050a180c539828515221dcc1428a91105a0e3c2529013216a463c1f886828e9b1cd414280250e9a06aa3d6c603050a4a5c30182852372189417f87ad100220246bb86ad0ee605c412d80188e9b1d34012493b835628341a18a8e926f1cd401244a5850a2a446358285152249dc41684a512670c4c1d444a5850a2a44545927710521e3c4b085d924fa1e3460f8beb146e010c73d868b134224cc43e8e2903ce129416d83df02aa05741c2826d05b209fc03e846509de112424c8a851e162f4450644a583ce05a483d801907ba0e1c1c2815d05262bbc25249338b1e20442888aaa8d07358c34149118e7e009247ccc1b01a5190632090dc8d871b0c81c48dd846a098a465c105066e08f442fc7e70031215e98d930f06611f9e2de81068ee7305c51141e98f1a07a22b5c7cf0efa0a048f943f58ad6119c26c41ab8ee60fd40d58d0314e6036c96d8beb146e371483380b313e91dce1fa87730a7b28dc409853c8ee706ac94c81ab20ce0fd453989f510262a4443e80b2889f113c3be4741a2162a420d5c815035519f66e2858e83570fd440993b514fa2a4452481ab19d2299a0d5c2af03550fd63a08773102a1cec411867d06b60fd23b9ca850cfa283440a8a7d0cc62fa23a0c67d0b9220541fa471382062d32379c1d3207519f63a885c51c2605ba33dc7410b8a05bc2b89067102a1dfc02b90cb091a13645e392c28cdb0e141f883ef003105be3a885c510460d6c0b7446f8146027c344416f8ae21d442e280571f7a1364221816f102a11ba079c0f301e22a8232dc54f0e25181e4278ed71099176e48191988b9f28a43048a34890f2bdc24342c18b76365c16093771b2d16863e4877c8b37115436f45858da236c438e9005150915561d68f311f6514fe052887f20b23d02273c63b0c8a24ca23ac285146d116623e8a24889f0ad47af8802887b18ec86d81110d29102e5be85c109263bc439b81030b5e154c8d143f7a5be426a160c00905810fae10c826487b7184c43b43c58fb24c521d0c2e325250db683c91051ade00621b1c3eb04cd0ca6426928107f20fec16fc7d700310b3678186ce851727bc78e8a06842b038c4f341c1a2ba475a0dcc3f710a102e694587e8812f1d442b885c51012208c12e9294812720940328cf7012e036c1ed40658126010c9988607012e48245d18475104a01946ce828524be06e405c916b158238749c681c10c1a15dc84d8b370b1e164440882a5183e01a444a885d11ae17ac2188f6908be07b47958787125214e43e341c188ea01fc04080831a5d038617388048173010c998882500ca3674142925f01c202e20ccc13b1f1d03860498ca10eaa20940328d9d050a497c02187850ae233b43ff93150fae00643068da90651019602193311036024c6508607012e482441280650e3600943aa817724be45ac0528fcd01c101960498ca1038232f42b880432662181c04b92090f0a2094032916b158238740dc817701c20f545b18843081a1ed48774065833201920e0c60700864cc4881847509a2385c9cc8d2e80cb181c02193312206025c9048ba308ea019438e8a77138a486c3c791011a5619341ea81b9183e34bc7c6888b0a6e4d6c38241b9808632e499840658482010c99880972412181c0bb938d22062e8c23a83a717d6439c48f83d51a5e21fc03290528333010c19f9330820f19ac6434093820e07044128d9d00864cc40dc83d5108a1954325925f197a024c86489de8127070404b88251b3a024c67b8043266206e41ea88430fd61e4c303910106962e040cc41b98c0e010c9988825012633dc0e08d9d2206129c04b90892412238c23a82de820f07044128d9d020e129c04b809319ee422402193310c0e48245d18475173e11f47a788111d3a4ee499081bf2452270c6828cc11a862a7c06288b5158e139c2278440820f209408381b8837f1c0416686fc820f025c9048607104a024c67b84a72112010c9988107271a2e8c23a88e32206)))) (q (q (q (ReplayFast.packedGroup 6 0x84c618827b0192051c045819713bd00160028085000e26241098b0d186219e22bfc1f7005a402c1ce882d0a260a8c3d688691136307c019830503b61a7422e88b9102203f447f83cb1a262e240f580c90bc2051c0428e28865b0a8c0168c310daa09ec40888bb0b0215fc43340338066268c0198165065a2ea41ce882d20161e140fb82031222237437a844b11852376196839d006620b480581f723fe1b64461c61721be27a2196c16500663c12068c35111b900ce0b288c313e23c740b288c3065a0344412836714120d44019498f82ca2d7c4f848c3865a03441ce882506ce20b434e88c3121b351445c48c3867200cc07e48b9860a1eb40fb802d073a20b4805851308ba22de8e288108d3b07dc80582a3073a20b4289802d0f5a0c1445b432d83ee00b43d6839d060a0cb4805882d0a260a8c34e88b7a56a4f041a18d451eea3c6234ec165269e25b44ee83db1222279a1edc1f720160a8c1ce882d0a2600b43d6878707b50cb638d81f7005a05943d6839d060a26644f8832d14c63c74504874b0eaa1cfc53c8a45150208441048e050d7a204461c85831bae22dc43b827b0c2630d2196c9371222391453c40d18ad2034434e8165133214ac05081f7005a1eb41ce900b105a1e1428982a3065a298c3098de311722a1c78c911d041e20141808a088d3b059480588c3065b1e1449b80251aea024a068c569014207dc1018165073a0d9c196900b105a1e143018d770ffe0bfc3e685530a9a154404989130dea01f423284671b06230c2fc869d01a216da461c39d104a0c1463793be865b15a40fb820302ca0e74412830506ce27c40718f1b063e282419c830104d6098c4048059046a1e144dd882f065a3f245d380c08cef00ac30f8589121a21da191c7c91db90a6609781330b8e2cca145c1db006e4e12019c301179e10a44dd81d3016200cc02c8be2806f15a46bb88071af201ac01b41f7860a0e74191802b0f5a402c416851302ea07dc368828b053221a478c889b10221d941ba837b032e02f484d814685330c141ce8323105a05d48058cdd059a059414c8ee106f6065c05e860d1e1a051c44c88c3131e2a3c1e88676931f0c141ce8323105a05d4805829906f602f477081970c1a051c5a28f0d0c2e1e3c14a81f719ba0b343d688250686309407e874b131e27d44f489ef277e278485a8be11dfa00ca4c7c3cb104a0d9c4c78919146e492c957897924ae401476f8a271d3a4bea4c7c617079620945398a6d1312401476f92d1227a3a7496b467780b60d3a145c305073a0c8c2c4882c83ef0c141ce8323105a162418288112016024c3ad839d064620b40ba85130056337416681650f5a0a2c53c898d14fa3c641a182991dc203f4802837b14ea02f436486c710ca219c44d88bb213607da145c39d105a05d4805851300561eb41828fa71f3a21a443d889b117609ec3068c6b073a20b480583050b1203744088147032e0a2a0fbc3d707b207dc33b428b9a262e2414581f68f0f0e7441686132016144c3d683050f0e263a4efcf7f1a25263e22e8810859b263c166490d9e4a2042166c39d105a0a140b28fc9121a277c1ce882d2016144c3cb87ad060a0cfc612881116020c7c6a285551d7207bc43b8f190eb62bd4365876501260dd41bd83cb017a21844c887d10e6a0b32486c9df073a20b480585130f0a0a143d68305127225e4514881113c61354518877d04da2a84486837495430c143cb900b13be278c40893151542213a26ac6cd0f1e1352550c7850796344c92187651461278e3e587d114622bd451749df873a20b4142882524960e74416828502ca0c147e4833f238926ee21191eb0575265e4cc895915410d8e1b1884e931f0f1c3cb48b982ca25644cc87ad1a262e2413a813f271d22b63a5830106a209aa3cbc28513451356703876509a91e1e2f0858303d643da26acdd706f5117615191851171059622e8165073a135484d8a668f071d4c69844d588ba20947f8899688bb0594142937703550e2655983888517022c0a34165851605947448ea482cb059406d873b0da20a2c1ce882506ce402c91087850f9211743be428b8516059406d87ad060a1e0c40a87870e762f9441185c50b761e5c496896d09aa278c4f286af0aea31644ee8c7b0b262044310872d1c9603747ee47978f060c141ce873b104616ec2e2881501c63c6c3578fe51baa27ea3c3c28b02ca036c3c1873b102a0e741828be5104627ac2e28f0d1e36016410188ad14051e0e1ce830506720d7c1b0831f0f06038c74b428b82ca036c3cb839d104a0c141b392111d321cec145882306720c7c4c780e313f2262c4f0428b8b8a16ec2e48f3c82cb1e5c41281652496305a0b2c9a302ca0e7418289bb13ae0a2c19c835f0f0620543c34783873a0c1418f898f1c3d0a2e0b289bb13ae0e741828367102a1e1c2bb90e50e761abc40886bf05161f2471f85250f06410489149bb9376275e39d8be493770e7418289e71e361d0c4ff416582ca3b6476949a3904a265e91e8c168f0f0d5487286af14062ccc78d89eb0b9241f47c34165873a20940b289511322297c8f69349105e1e1c3c887930f5a0e741828df11f3a1b0436a8dd704f63a9c82841658f2e20f41ce83050d7a20448bb93bb02ca4d1489282c1182d0596107872102ca0c8a3cbcaa907a21e14689826d132e) (ReplayFast.packedGroup 6 0x51c4ed80ad0152087c4e88725049e088c0558fe702350a5e10f829713a10e0e03f808100be020c02e8061028e276c10f89d10e4a09041c189d507b626c41a488171eb90f6e4ec927d07b6270430280ab015e3ea434943db9fe227621e6c0ed1fd50e0e4ec807f0102017c041805d00c2051c4ed821f13a21c9405680a90686000c12789ad04460fcc19b82b9136245947ec421f843e09ea196c0e3177d0b4615c89b0843f01fc040805f010601740308147043e26c440a8ea301b626f42bb860d159a26d48338bf513490ae61d390e684973b3410d414780be020c030808100ba01fc0a38ea9049627441a182b913aa02544e287350f5a26b4168872f136a0cb46d287b51e261f444ec884310820f2c31c8383243226f21c1c6390c9e18fc4dc8aa713810cb63d689ad08e61244246849313723c3c31c8383065a26f21c1c5f51bb623f40ae432d9e1e15d484d860d212e350c31d83a710520c4c4ec89c113621e1446942d1828e1cd405680a9049e088c38a9113022611cc3da8f130fa22764420863901a226d424684930bea26e432789bc8573092c4e88343052f017c04180610102017403f88171d46083c3958e228497092c13dc81313a9092e73f827b043e092c4d8427b843e26c41a089a51e2a275c4e0426b8fa2181a125c73b015202ac5f28221a0de269210fc3a70676439a0fdc81313a107de05480ab069a04720d7c093105106ae4408020828f06ac0a38083010201fc030805d00be06bc3e487990dea38fc54e84b90ffd06be75181af0446083c05680a9048e092c19d834306821cb44d889d1134a419c4da41af828e3e5a0d5c24112fe06ac11082b90b4106ae120897f064505ae3e4879b0efa1dec40087ff079a0b442a0851506060064589807d107605fc5678524828f1cf402f806100fe0204041805d0e6a3a8c38d8daf1369034605480af0969032629886948117074c356911d100900ce04580330b8a0322045c8150066022c52c85bb01931e0c0d5408b8cc600cc0d5898b167227d2019c0330356204c9da9125070500ce01988131522172c4fa85bf10fa02cc5394033902a00cc2e188130e8100ce02c853d102a06ac003c35f06021d4c58b826b03f6087a001c2cd0066001c49d8e5f073a0c141668033000e05945478a0d256a07dc1028e39134200b43d68003011621dc2c1881125ca135478c408b8bb214d4308867c8007022c1ce8305059a00cc0038165151e283495a8a7d001207dc1018a67126e000c8748501094a1e143c686f515162f8485a846d003211a43329365251d000e166803302ca2a3c0038a0d073a0c1449d831f03ee38e44d087ad019220bc016887b121e307c1028e2901ba20440018eb4819307dc01682cd02ca00cc5478007141a38e43d68869113621ec45d8c1f256a29f45338937011600241ce830512760c7c10289a11c5203744088eb50cee1b1c545827b150a1e640a3818d1c21022e0b282cd00662a3c003839d060a24ec18f81f7141a081471c92b5134200b43d68a37201620b428981751e32034436591ce800f0b340b28033151e0904045800702d64bbc45c400781160904166803303ee00b43d6839d060a29cc586900b105a0a8c289886908ba226c40880c9000e002c0f58dec82d70b3401983010116059454781f70f5a0c140d78339068a27d448c8bcf07960a2c6898b89122207ac14b8a67028605aa0d7c2cd00660e74182831f065a0b3401983db14fa1d2c1ce81f704060c1418f857f14920354180808b048200b43d681db06ba246414582630796033c68981af03d60a5c09982130b7a22a443e8c7b10f50f6e1668033073a07dc0b28305063e0f6c05e830101161eb4108820902d62d7c4fa835d12320a2c5e7457f86021d54647832c87b70e74182831f059a00cc1bb83cb12320cb607189f482d709044d0802d0e3624443a587550e7e299c53e8a49150a21647028c391561022e166803302ca2a3c1ce8305105a3cdc0b58d4514e60ddc1a292ef079624644fa403380660904635832c8067022c1ce8033105a370c34e890c865b00cc805839d105a144c0fb82a3005a1eb4182886908ba226c40880c907b20f444bc83db000e002c5c340c9873a20b40fb8d13171207ac2f0800681170594019900b073a20b428981f7054600b43d68305133228cc1e88d13171207ac0b5887b183e243c6f982a30daa1d943ca4085a2ee2042019c165000a266401981f7005a1eb41ce900b105a0a8c28980850116344c0f580c9041e3c643b280d183ee00b4805839d105a144c15187ad183e0c146f940c9a0160e74416851303ee0a8c01687ad10ee05944cc830508ba1e1c0038810811707dc016900b073a20b428982a30f5a00cc002808510d223140b2810f07fe0c1402d845d069e22da042c165073a2094182836702c618740b58d4514de0ddc19c81db0796355a002c03303ee080c0b2839d060a402c41687850546144c002861d0c2605ac6a2869d06ee43dc19c80fd079607ac180919d1312296c4888dfb04d6323c0688a4d009628f48b0832d14d2084c37a88a9089623bc8534005a0160e74416851303ee0a8c01687ad060a21a443b887b1136229c45d857f1752090422e8811000a0f6c003800b03d60dd41bd83d9028d001e0fb900b05460e7441685130f5a00b443d88bb10ee229c434889b060a)) (q (ReplayFast.packedGroup 6 0x270c4ca8b75164a263485a898485170d0c145429185220b444b84291826a25f4391803f0076010425a870516ea1c0c2ab8995131a1ed43cc874b0ffd04d60a3898104f604142e08135174e0a5c145829112e2263454c81d100324dfc15c863905590bd61ab8baa826b09ec0a389810b822a5c24782d112e20d5c89e8bcf02690b4613d814713020a2c19c83491bf62f3c4bc42b98e361c947e38970855b00fc61d8841132a1ed42b887491f810a5e19c8147130204145d3829703a219ac09b86b9098616d214bc1471302041400c8297235e46ec169919c852f2f3c19f89788523010401f8cfa85171c9401f803b0082093c3828b750e060b9c4ca898d0f6a1e6440088050e9225f42ab84b484f725b41a28225807600f47bd41f78d7a3b520b4c8171339051e01e8041210d030639e8bc4815f0a3c1438157029a13c403e4081814219b203fc79b023601fc0578081107607dc3bd8781223a0894562814702d20ab40608ead098108963cd8813023601fc057808103ee1dec88e883b1c6215dc3018d8f17ea27c20fbc07f10262a043cd811b015e02044678a8f1076180c26d81f71c6215dc1128cfd14de18fc2f242258f36046c03f80af010220ec17f8633011615c4402842707ce44720fbc79b023601fc057808110762b1431686470ad6051c2f782ff00322edc0b484c1018101fe3cd807f0f921dec0fb883b0a3208946ba8ac50c4e15cc7c542258f361f243bd81f710761464409807f053a28243be8a450236448c38c802703fe0b644f88d8f1d8a13dc2a084c51f1645a44d341f780fe1f243cd877b053a2ccc4098a090efa291408d83b716260ef41df89a709e213b428a88050e320be420d841f004e1274148801913e20334081812e823720948a640af90261e6c057883b023600943158ac50c4e4cfa08dc8130f3602bc41d8e310aee046a0a3c813004a3b04562411b8c062b3452240af90260edc50f8b1315b238c42bb902f150102064098817010229e203fc7c900fd0206040881316262b647188577076e3eb2041c755209902064098bd90d7a1afc5408a8700ff1cf43cd904d02d5018667a8543100d017e71a8a56800f1abc003405d82ca2fac0af82af1b2d005630f8b02800b00144e88147002a036c4de4015815e2754306805d002a2fdc4dc405d800a274408d89a9134a01744c589c080bb0cd400ac00513a209ec00a833903ee0b4200ac00513a201fc040805f010601740308147023626a46968815136a3a8c06d89bd03f627042dd801483f7181467441f7800a274408d89a903ee16ec89241f7823626a400289d10ea644947f085bf102a01640034147823626a4002874313a102be00281fa815b20ac60288428157074435d40a9860202a2018c031016102a61ae8c8a8133026403e400583ee02b40558005136210341e580af023626a405480ab065e0cdc1ab83cc815f01fc040805f01060174030811b135208d44ed8223000a26c40fb82b913aa02bc40d8ff1102e2764751871d23ce30ec3da89cd028e08863aa8571097d03461978683066d02be4e08005136207dc08d89a9015a02a40558503044a26e420683cb227a0882002c005137202bc14b89c0815f07dc05480ab044200144dc80af023626a414589b501a2272439c868712310346391847d01a10a2e0ed83510b8e1d3c6c380551ada478408083f500fa061c0c482f5003215946dc939e800b046c4d4835105162754002811b135207dc05480ab066244f41e6400587ba0fa44d6800513b10a2e40b80af80be018403f80810106017475180af13820a2c1ee89ad0006275408d89a906a20c041c187af16a62c4c6bf4383823626a40588146851707dc08d89a9015202ac48c8220815f3c544ea80ab015e0e0c4d2828b0d310e0e0fb80a9015641ba19ac9b9052f140c112c63b0c8a49f20fbc1f7067e26c20fbc1f713820d144d2822513aa140c145c083010201fc030805d015e017c31c8b2113b219144dc81051c12205c2db85c11d4611cc88789b4844b0d144d281f713820ce411289d9051619144dc90cf0c2e305c4d6428b83ee4b62112c11b13520c0441e896f24fa0e3c58641f783ee0d144d2421f8e962de20fbc339067e26c440d811b1352020c040807f00c2017402f830112324e144af83cb07ba2f3c1c789d9135a0a2c182874b0e7e244475189db137a1af46f883770bc621120a3c9b50e5236ba08dc21f13a20d0c10f89d10236269407181f6823702b414b89d50156046c20689b106a6051c4dc90cf000626b20a3c383043e274403f808100be020c02e8061028e276c392811b108a18e405580ad081a26c42cc8645044a270208dc07f0102017c041805d00c2051c4ed80ad0152087c4e8872507060a5c4ea824f02361bec11183cb107e0ae422e89b113720d4c6588334823701fc040805f01060174030814713b6087c4e8872507060a5c4ea88410c720f6c2cc8c431382046c4d282b9136208969b2868c823701fc040805f01060174030814713b6087c4e8872507060a5c4ea83db0186210405680a9049e08947118965015624940fb811b0176167455b86fd1386242c35e8795063620aa1edc38300fe020402f808300ba01840a389db043e2744392829713aa210c1e580ad0152093c11189b908ba0f6c4d2445da3760b421edc07f0102017c041805d00c2) (ReplayFast.packedGroup 6 0x27fc40a8a5d223a0a6c1ce479d8f3a15bc402911d03a632ba4bed15b0f3a0f841ef8413223a1bce40285690ade1bcc00c49798582296c04b887312de29940d58a2915521e144bc83f107de447400c8569115e09ea4bccd25070a0e1c143828d1ce625c411f8337035225d688e8b3b003125c639d87c9100106ae1aa8b7307ba06ac8cc487392de20545308a650582296c04b89ff14ba0d7c9a84753812e27fc40a8a5d0cf61cec51d8be5073b009c4f3435f812e27fc40a8a5d0e5a1c8451d867b14bd0b06345809713fe205452e82c112de299491e93c913ce009c4b88a3b06aa2ff2160c03314961a2c04b881314ca48f4004815f12e20d544398b72812f206c71880970e86297a04bc35f247a3fc45328753012e292c1608d30812f0d7c91e8a6513161bdc2cc839d1476346404b878525d50e761af923d102a29744c5903513cd0d7e4098a6512e225d41c7839d02be0d7c5328815105206bc3c287530602413421183e1223925d6409882d14c925c65f58a2883cb25fc7f6409b87e6213c2a98e6503ca06c404d481d909e20743bd496f903638c24b6c7990e961dec2a087fe92cb12d4583822892bf1ebc41d494783460cc249bcaf7096924be03488d6924b0424823491d87de3bd2272c91d09c9247e2528de0923b22d425f432b8656034a48ac473161d24465d28f131e060062486c90d0031243e4b089510f6e2552486c3f104a1242e8328332920f1e3c3c683da920329bc52a92f90c760a1453148f589aa12d2477ca5f17fe28ea46ec4f11135234e26183da919f12941ed48cda2b6108a002c005132d1d360028f18800f001c002874c81eb001c00280f480cf001c00280669187001c00291f081e7001c00280f283d300140f448b9800e0014839453f800e001429f48b7800a001c7e84889800a001c9d1436b800a0daa228c005000e1142441c005000e2b0a440c007000a2e4a43fc007000a489243dc007000a3d5a43cc00712390e4e002839290ef001c0028ec690eb0014003922e90d700140038eb490d3001c002924890cf0014003930290cb001c0028f6890c300140038cda90bb0014003891e90b300140038ca28fe3001c0028cde8f8f001c0028fce8f5b00140038b9a8f4300146af4795800e001448a4787800e2f4a3c1c007000a24023b2c00519cd1d0600292128e73001c6f34719800a3852028c00500a11b560028007128d036600280d88d3b001400388f48d2b001c0028ab88d27001c00291e28d1b001c0028bf08d0f001400388888d07001c002914a8cfb001400388cc8cf3001400393ac8cef00140038bdc8ce7001c0028dd68c8f00140038eec8c67001c00290588c3b001c0028e6c8803001c2004613800a001c6944611800e00146e64607800e00146f245f5800a309a2f7c005000e3f522f0c0071f55172e0038005125d156600280070ab116fe00289b68b77001c0028c448b430014600459d800a3e322c1c0071c9d15fe0038e288ae7001471d456b800a3aba2b2c005000e2d1a29ec005000e386229ac007000a39ba298c007000a3b7a296c007000a2f5a28ac005000e378a0e3c007038d141600280071de5140e00388668023001c00844f1800e2192273c007158d135600388608987001c55b44bf800e001454f44b5800e001444144a5800a001c43f449d800e00144354491800e001443c4091800e0014048448d800a21a2236c00510f501a6002806888bb001443b43fb800a2aea1edc005183d0f36003852c870700143d04335800a001c43a42d19456139c51342b99316419c0b742ad8e4e2e4214dc1d10b9204dc41187f103621ae2148ccd31c1e280a145d0bd14f63ca492986de84f720148c98302849f171c7504225866642ec19741f78eaa133a043c1db0b82021c7dc403d993600f20b4c007120a261a0a3c023225504d62bb86050b21021e2b890a30a0a1012020c1db18f100f65b08018800f001c4cc827b007a25c404389911b4e405a01fc73f046a00d434391ab1e2500f601e896d026a089201ec03f000e2664397897d010e264401e80411d16398a09ac0070686266201fd017000e26641a18f61044a25b401f8979102e26748429081131243244c2403fa1a225d4001816880771d1424985c11bdd001e80b800712f200fc4b8808713224a644be8815131a1cb401d403f810e1d0c4c84007810e264494c803f00b220540038971010e264494c897d102a2634396803f12da0d047b0403f810e267c4c8403b807e00ec8f44087810e051c4c081f7026a263438f872112fa480c4b841f7810e07dc9c6424d909e213492180fe826b2054043c999028e260409a89a1010e25b4126835307d237ea126c08712da26640a38981026a268401f8041049a33ec4c6824f12e21c949c686c519ca2652127c147130200ec020874b279625f4391938d096a1b142ab86731329021e4cc8345010e25e4127824d1311093e01d803d1c1509360a38981133204d44d08b49133204d44d0814713020fec1fc80ff15ae0062043c3ff068a021c148897081131f2c1454087826a0224043803f00760104392824d049e1c04381829b05de1b143e3885d11790a4609a89a107d20d1401d803d06a20c046908428851732ec483884e826b0a440a3898104f60a5c4c4813507960a2c89e8970852f199c9bf4135826a25f4391803f0082))) (q (q (ReplayFast.packedGroup 6 0x3c7c8a78b2b03b616547cf443f90263afc3da883d06020d744c18b130f5e20142b7843f16551486409883d16561ed430d922306020d7447f898307962c4c2908025164a298230dc8131d7e20f4120861b0f5e20ec1db8ba91e3d186e589883b0f0a1ea43f592091fe917164098ebf0f6a20f40ed85950b8a207c2e48f9f232e1e143d487eb241230222e4c1db06a641a22e2c57120923ee22cac7b50b2a33f4354911e8b2b16f42e381db10263afc41e890f0f6a165428087af0ade20ec81b88050d6e0e3c1db8025060218e478f917724460c141a18df119ba0c7c71c81ef20961b2c4394595907a171c40f88131d7e2c4c8cb87850f521fac904908908e23fcc911447186024e1a21fc81b0d161ed441e883b076e3c7c0048305209a1d2c01292092692204208ac83d0f522d4c3f5862d0c622cac1ad87b7022a10fc4f64115907a2d4c3188b2b0c5a1ea43f5835b0f6e4d2408a443f907a2d4c3188b2b0c5a1ea43f5835b0f6e297c31f818500d610fc78f8c9d1fc510fe41e8353163e00221adc61314c10d560129021158909762b8825c855f1c74866909115d109762e386bb036e075c5a9880510760b9c73841af8e960c048c4904c835728146958a068093186c0244189814a3b8c252416f8b2a0c4c417413981c627ba074c12b16f5036e03d925080bb01740d585c901b61cec1ad882281b701740b788150356097459982af01d217244128ff101b6025c306835b026e06bc1aa911d014615a41b08c1103ae04e40c486ba86c31df47af880486ab04dc344801906aa075c3e78c1124864bd43be435582721ad435c843f0312417a09bc1d1020204da074c5c917ca076c1b0813706aa03a462981b108521ff485143558b92076c1b08137206215a485186bb0a96153c23881890892033426242af8356041415742b9803215a43339120855f01740d587130b9216c433387b284bb01744c581ab902a06ac9bb80970aee18347c481ab102a4ddc04b860d0aee05bc02e90810b1e116c3578a24835709743ce81aa84bb20544f580e302de20943ce8097268e49720d5c0970c1a05bc60b8beb2136057c1c781ab1f4106e622d872d1b2505be40a8753104a01740b782af0b8a0ae42b881b904ba1ac435c81dd087e4d7c0c281a520e109762e282b90ea2208c12e82af1fe21a246b181a7114a4a746ef425d8ae202840ee8d7904ba36e20dcc7510ae2242c719877f0a9e253a0b7c05d0b8a1d44411920306aa05ba0b2ccef193603fc0dc409b925e117a02ec05d0c2e059404d88290f0a1f7a1acc8511f76141a04dc165013605943cb815e8137026c7bb416580ba00cc30b816502be0abc04b85770c7e421442283591081170e31f8845120a13442f3819711010d6648285e50bce065c29c8880853702f40b3814480bb0a6c02e8a2a85371e7404b829b20ce2b5484b429b8f3a20545348a3d012e365c674426ba6ba27ea02fc05f06b209ac3a1867a84d70d642e1826b0e860a6a135c35900be09ac31c8f092419170e1ac805f25324a2214dc05f0b8609ac54883590dee261452b8ba914420abc4bc829a930b170c4f9899f06b125e62538963120a0dc474f87f08b87170c1358a7112f20a6c91e8c028b87017c40a8a7b20ce27cc071898514164cdc1a08321101a0c1451082af0b8526163a183589217346433d435980be1d4448585c51c26242c02f85c50ea2208c1ac816e9217242c52b80db04d629c491e829b0aee2a449b780b516da0d6c5d9490b81b609ac91e829b0aee09ac9e4936e8b8709ac14d85771be20c94510838f03550e560ab83868517029448284be80bf26141ad890b1666017c2e181051bf62a5c704833318a63af202fc28b072a291c1358a9114ae017c63b8f0f150611cc4e9490b8e862a0c4c28395148e09ac4c58a7124ea31dc9e48a568517291c40a8a7b1216282c3968a89266e0a2a485c74306b2205413583950536291c53d8a911506495438f8d8114ae2614082890a930b20541358395053615dc9298fbf13e50e5640a8a7b26ee282c157815f072a370451a439581b60e5439d881526ee2f947b2439584d60e524bec97d0391260631983da923f2d6c48f497d8922228a4bcca3504d62a441578f4702bd09ae5ed873b04d525c62398b7692df22cc25f488982fa0082439c0dd01ca234a3cec2af0ea705940af406186021cfc030870e8d03223c25a435f834206a409b42cd9b7246c434081a7026d0b066828cb90aea2d0c5f5885d15520f4c44440c18e7a1f440609186812f20544098a65058228a404b925f1551025e04b89ff058228a440a8a5d1026299414d87cb109e2bb41f9815e8583204c532829b058229845b482cd02bd0b0604b89ff102a29744098a6526a2205404b829b13fe297438d872104d6297a14dc2c114b60d7c14d8033012e27fc40d89451c6229943a98a29265e0cec32347538582296c3ce875314bd1e7604b89ff102a297410782c114b61af41aa90e5073b2bac51d429b8582296c04b896f14ca21cc4bc829b14522aa43c2839d07e20fbc88e80190ad246a413d439d92de299414d8a2910e6025c4ff881514ba0b0452d8aa90f0a25e41ce897114be05bc6328a3a873b0acc89b83c902fa422a14dc979076a456c1608a5b10e6025c4be879d08360a6c8208dab0e760be411f91548537025c8728b331476) (ReplayFast.packedGroup 6 0xb5438086d7147608343c28c1103b2109c18089ff041e39aa36bc701041a1aac532867b05aa34444ff820f00064d4450a8a610ffa1e1436e8e4b1052203436b47fd9a4a0e148cc879f81321dea380c09714c61ca43958a3b1a2227fa106c6ab14ca08342b7915b0d5d08361c786ab14ca08343c2870114ba1eac1da86ae8e03025c531870113fe0c04688880714761cfc88b8a5e8e031aac532867b012e298c395820f1f6908361c786ab14ca19ec16a87ff100a1c6c180841f05f227fc3678a67105a180c35b882b0c7210145258701041a2972380c8450e3625143a487351476297c4778d071e462e3423e880b0b02066c1c187008d5738f416a87870f3e1ff435586a70ff6109a3fec79f05aa025c531904910761e143cd8b5314c2076435f842706023fd44ff479f812e298c1c783b7162628542b787af100a0c047cd89fe8f0f1e1c589862f0ade1ebc35b841f10091e1e05786ab16a61fec69e46ab8ade40dc8cb87fd23f102be824883b12262d4a04cc28d050e02bc00c84ed21da026220bcc750afd0d8e3188cfd0c5e0ef467042d586c6299416a856907be1aba16ac36314ca0b54402878507ba1e7a1b1c36314ce0b541e584ab100a41245a98b8512250f7e1ef917e85ab105c16a85690ffa1fec00c903707c21abc5324417882e0b5420cd315220e299a20bc419082e1ae435b86ab0f0e2992446c6bf012e223453148d594ba1c7452f488d94ba024c604484ba00244b41b187e50031032647880c8904f347c964467b812e298c1a289e7067e28a419c867b219e1aba3d4c40526fd19ee33d809714c60d144f3834313fe0cfc51489190f0f0f74357c003142919ee412923d149620b418b8c508b8b0594533454587220d9c04b8a63067e0ffc2a28a67265e162632685651c3515161b384330c7215120b6c09714c60cfc50a830507220c7c1ff8a67265e196420384091dd605b42f080bd1d9113c627888a28a8b28540018a651c36299c284ca151cca10cc07f8a4b0a122cb44278a5f0f962984362924e8a1310cc468854510960f2c04b8a631fe2296c73280ff149628544a28305067e0e448978c252126101c17386af100e1e143d4879b0e36297453087871b2614241ed443390a22b5c46841ef87e61f5c98b91b1035a19ea0f6c09714c61cac38e89ff200a297a037c09714c628a44f3820303da0e9c5548a3b21be1e143a4806e83d7000c50a8c6b071e0e9c188831b14520f742c48d970c3e1714437889f03d63d6c4f341eb928a025c5318c6b08ba235423688a9074e28a418d831103d6164c21981ee83d7000c50a852d03d627fc0298ef725c116261d38a29000628546358945105239ec44685910b2e3fec2bc851121a211744f388d503d6117a29cc539000628546628589104e2234868821507520c82446cc6b128a292c8bb91d126f2314422e8313102210cc3b9c6c909a91626662853914ce31ac4a2882d064a0c746cb861f0b8a03542c480e3042a0c1c4468e2110e6292c23f837112e514e60018a1518d60eb4415882d0546180c6cb832501aa162410a8e210a7201040ed835314961dcc51d49438c3e31642888942929f2a141428a5e925f29741428a7c921712343a688c710520ec247fc19f18c122b65a19379119d208e1ae80e7025d206e7899112902b0f9421347df8f92200a3d9c1b1242d1e7686a8e7511011dfe146801882d343540b447438c12179426e87428ec718e442647538e46354a3a8c6bf1f251d0e3048d150ec6037a39dc6bd16ea06fc4b245078a0e2c82389c73507111abe2638ad68b9305942e4467b967a443419b461b968a0a6a2e4c79b0f962074426409b962a1f445968b230a9e2342000c00d0002026a2e2c60d128a187c1fd4191880e0644207453986020f741a889190846279c10a838f22b61bb419287ad043e29720f7c0e3068a1644310861f0166164c1d3831110221b5c0f7853908bd035e1a280e31906035c192830709860eb41ed41ed81c6025c531834503d616442c9844d0c4202cc63d89450b8a07b440681ef152a0c7c1d683fb08ba227c453853984262efc7aa917883db188404b8a63068a251440881ed06220c2426187a1105507ae4a2809714c6038c2e28a5d068a202c40785790af644646a38321075a172422b81eb10d61d2c4ff41eb8406251422584570dea117403487850f3213544748a6103d61dc43ba85392059172604b8a63068a038c41289450b26165c40785790af6187c3108a950642492c43589ff01c6025c53183450642080c4a285c514ba129c08780591159171622d85931cce188407a45958f0a1e6c3d48a6120aa297228fc5b90a3d14861a68e568a3f124c39e929a88a3083c30c836b0b1a114221fc2f90fde1b3a1adc0b11232174a1aac4dd0c16179208ac35d1af5001e21f85c9087e147c08a86030f6a20f4595800706020d74402842b0aae3542003c8131d7e10fc3da811506aa180c00388171c39001e4098ebf107a2cac911890f0686205c3f5820f06b631748da87e1000d147e08a87b5107a2c4c1db851f0c5e3c7c4028b2b0602453a21fc8130f6a20f421f87b70b8a20ec58985950602413440280250aae15bc5308b2b0a4218fc8cf45c5887e1edc5a981d50b8a148221fc83d087e1654589883b0f521fac3c2922314fe204c7fe8ebe8b2b20f43d7883b076e)) (q (ReplayFast.packedGroup 6 0x28a44a2816d07a60f5440b8a5d041a292c8bb93ab1f3a12d4252888f0442043c1e280dd01ee13542d184551d9611fc8e88a3b14be180c12e91d91e250f1662890290b26143c22a83db09aa0c2472e422181ae28a44a289e7042a2fdc59c90290a1e11541ed80f31841083606b816d102e29741e5809706c6298c9bf820d02160cdc2db8331044611cc1b28cfb046a297a106cff114ce035c0b6932f102e29741b1937f042a01c44f38a2907aa0f4c1e5820d137e36645308221147607762b885b903b9088640b8a5d012e298c2ca845b0cb6408c86f420d86c6035c4a2852b0ad212fc0ee85830b7233c42c9416d9fe2299c06b836314521a2c42187b502da292c10688b9031a2d8c1108a5f220229843cd8545142a42c47ed92a70a3633f42768ab48443035c04b8a631452147c51d8595081a1024173838f100a200441d85570e361cd439f860314ba27fc747845b10c508363da8ff114ce035c1b18a29057e440c3df8a5f14c21e6c8028fdb06c215bc2b49123137e042c2db416d81ae3fc453388430f6a2114514820d0f7e0b0c53084070f360e3c41d8cfd115e05b2106c3c501ae28a404b8a63202a3fc45338d0510861ed44228945102e29741108a5f0cee00d44ff820d1dfe1412110ca5d01ae28a404b8a63202a1ed44a29101055e14f467d8a6113fe08848a943c581ae025c5318ff114ce2d2c5148d05096a2c1c80a85751086251440b8a5d1f3a08ac4b282af0a790ef625290f10cf90d8e3188a6701ae28a404b8a6306c619ec20c8a4b128a1a2c160436381ae28a404b8a63067e299406b8a29012e298c20c8a4b078a0d8c31c8945102e29748bb8f0f18c211cc07683bd066e088c2378a3b11de3c8c22d85c518b24b4c2c98b3913fe3b0c1078eff1c96019c8fe868c88df025c06b863114ce18e420c846f06c615c46d28a5f1a5629843cd822106c118c698a83631add17167878c6108e603b412c870e8b5b22241c6441981ae28a43348a67080a0f141b186390a8a28546528a6110821edc52f83f9a57608f42d643c588320fe41e24415839210221e2c6390832299c06b8a2907de386c50a43bd812e298c395871d13fe2c8c52f43639c920ef2106c9ff012e298c3958e3c835f035c5148097067e298a0b8c35310ad035e0d7809714c6035c3c287ed046e2994106860306c61adc48981d302e230443d58f1314ba482441586dd14be4504188858710210d8e0d7863906c60ef61e28a6686c7301c0d742378fda1fbc3d78b53162618c40ec84270d6e0b8c0d98553003108365f780d682e3035c0d7809714c607640e987ab1e26235206bc0d70c0605c451d80b1041a05c451d8571035e1ed49b285c7046e18e44208a66841b025c53189ff068615c44f38057042a2fd42cb880f22ee112c64185b909b2083c3a48a5c81af0d8c52f83bd02e228ec2b89329041a299405889ff0006285420a89e7042a035a20ac171147615c40d787b50b72171469186b081af025c5318343035e1ed44a28a4b22ee030c62885fd0c3e1884078886b01ad0d8e0b88a3b0ae206bc3da8362877b05c451d8571016227fc0d787b5012e298c3928a5f06c71f447898a6703a6348c35b420d82e228ec05889ff0ae2083441d9329071e0edc4f38ebb142908360b88a3b016227fc2b8860319fa0ef417f88090e361d2452e820f012e298c1a187e117ea23244f34171812e298c0b88a5d0e521a9c52f86bd041a30544ff420d82e2083453286ab14ba0d8c41d838f076e285420a83051232085418f43638c060d8c87f89e6882b05c41068a650d5629740d78bcf0f9a154c530865b1076105416a46ab812e298c1a1834513fe279c48c81db06c62f3c99e82d48d4f06bc04b8a631e261a9c1a1834513fe279c1f389188d4f06bc3e48a6102e208345328a5d0cb620ec8cb838f076e15bc50a91671c9a27fa32dc09714c61ca44a2860319fa0a5422d91b5185619e216acd61232d083604b8a6314ba1ca40d787b50d160834533884105aa297c3e4888c85ab210c0cf87290d7a380c64881770d0d08360d787d10f96297c16a8a6082e306bc04b8a63041a1c6c397872313fe297c18088171e26202453281710d5d08361068e36843f0c0410f420d841a29840d787b507fe1a2c4a282d514be1f4439a8e1114ce06340e988410c72000c61f8a1507c205c435b88090c060c04414882d13fe1e341c783af07f6109444f81cb065a0d4c4f342d58d8a06bc3da868b000628546a992350dfa292c23d85c51082210c0cf82cb0d0d083636881af0f6a0ffc4a2875b102e1f2c88e8a6514ce074c4208639000628541f081710d6e180c416838f075e0eb44858425084e140418082ff15a601f20d7c2d50d56299410686d7035e29843cc80030ffa285221fc5710e921ffa0d7c43f0cb6297c16a820d0dae06bc4ff86ab14ca0ffc04b8a63000628543808a6710a61b3c95686a70dcd1c0639287bb0d8a05dc8808d2b033e220232dc2d5041a1b5c0d786ab14ca1cd470887ff1002074c2b782ff084a01f40018ad3142910fe3558a6505aa083436b87ab03b2109c21f8a670ff21fec17c87850eb6000c4148a150c061adc31c8d2b14be0e146b18d59003234dc32d46d78d56299452e86d714761c04446c88d14c11c063558a6505aa29740018a15041a1c043fec3851a4a1dec04c83868e03) (ReplayFast.packedGroup 6 0x1cd44888bc9021634243ed408d80ca296c04b806114ca298c33d808514be048c6a7894514c2012461f806911e211b4460845d160e0fec0018a1507fe0bbc0b6818d011a192c5b188450d32066c03a855f13fe02543978df514ba12b439a85a51222292a0b6c1a10c9212fa091c06500c248f40428a5f00c229940018a150f9220a44168785071e1dec3be828f01324662021c06114ca021452f804302da299a021c06114ca1abc032883d0cfe0184021818d0c72299452d8945024629840d0c3351081048e091808514be1cd402181b3035a1e6499987c91c821dec5f9829d1ede1bd2091c043031a18e4032806114ca19ec1ff8a5b128a29740d380030342083c0918a67088a21141248fa71a9e11b461e41a180c229940018a15010a297c4ff81a10a16299a0d0c06114ca01940018a1514ba010c0d9818d014218e40428a5f14b6251441e84450cfe3e9c6a7884107b61ed412e83010e7e43649ba915b0341069e52e8043036206cc04b808514be298c3958f7913fd010e31c806500c229940428a5f14b6069c0918a670d0a14ac24d821514ba0e7438d8e3f008630321cec08514be01940308a6514b625144228841059e000c7d384451a9e2854236891700ea27fc9a887c4842b019409186850aa6069c0428a5f09362c3a091c06114ca000c042812314bd069e032806114ca021452f867f02db000c091c50b142901860428a5f00ca048c0b68a4b042a01840518d9080c3205c0428a5f024605b45258215012e298c0328a5d00c2298435f81a70d0a3c4c1f689ff0e56083c7fa87850b4e0e721f6c3010e7e35e20d3c1230366069c1f683010b650fb60428a5f024605b4525821500ca002450a83b71ac501860428a5f024605b4525821500ca1f243cd8e411fb601842a58009137e28541f083b70ff9085680080fe82db01940428a5f024616640b6867e8247048c525808514be0fb4533846f07fe019452d8215101e0c14228cb6d120a0dc45a18880842b021452f812314960fb4533846f1e1e11cc10a8a61217e210435f87b5161e297210ac08514be0fb403290050f921e6c7ed8009189e1df450a80991255048e04b8a63010a297c1f68a6708de20940328a5b128a048c4ff8009142a434440b821514ba33344078309075237442284123810a297c57d8235108a12cc584805902463822237c08514be019431c83ed1b7a11bc0428a5f012e298c1a1834513fe279c11a81052376460c2db44b3810a297c241c351046a4772237c08514be18e403283ed1b7a11bc5308e3d012e298c0428a5f00ca296c4a286bf090627fc03a8afb142a28ec72f80f51be1120e35f820f0e561f8436f8cc5236a31748c887c687db40045b583ec88df18e40428a5f00ca11bc5e18dbc88df18e40428a5f00ca2f0c533846f142a2ea411a87dd179e342a237c08514be019452d8dbf0c72025c531807521a227fc4f38343102e027410a8a5d01da045c6668c670d1e24ca0d0cd25070e0e140ab828d137d021604283dd034107ae53086c5090506860f58a65034202141db809714c600f42378639102e0e1c1c28a5d04da1c7435e84830f36349441d809902fe1dec01087b512e216da241ca6700ca296c3248a610f6e210c72a8777138648d4165843709c622d42df446f834207ac5328085007a299c1db809714c634ac530879b102e349441d8a5d070e0e140bf871d013200843bd87b5223a2ddc6b18b8a834306841ee8084834301940f58a65010a0f8c52583b703420e1c1c2846f1a4a447404c8fda88df019452d8a67265629820d0c1eb14ca02141db8387031a025c531806503d6299404283e314ce36f452583b70dee25140d08427084a0c0419c881713fe38747878a5d041e11fc24086bd10c204921f1c3b707c621444279317035a2b2a044c6ff0e061b1c241408589da2974042845b00ca296c04b8a630d7a1c7450a894515d60844104804f10da21bc2bf85730b1d013e38e86bd15d6083c22d8089009e0d147df8bfb01e9022638e86bd15d608241088c0908b612dc259850d08ee19e4439861901ea164a042ca15060a13b452e86bd010a025c531806514b611bc5308a3b09da297435e871d142a07ac53285990112299c0048df116ce35242688579093a237c3cd848318ae020a237c75b09da285418286f720c2025c531806514b613b452e871d142a0c148bb846f007a299a276c1eb1c6d11be3db86c510221bf46958b671a92134449b843888330b2c44043638ef63f2c40141eb89da019452d867b0c2e0d8c4a28829105a0eb420c9177007a07ac23744ed80ca296c30b8829105a14442cb91d1063600f4237c67b0a71106640885910d921b1c4394363926620b205dc0bb09cd00f601e869701fd00f680f803c85833ebc863828d01fd09765308633108108860be801e83db06b458d416d83da2854285816d14520194532820da47a2faa0f6c06502da1e5c532416d82da3fdc514416d965a2c5431c83f30a11035e0cd88fe80cb035c0328a2914ce08742a28a1480df0f54343406582da19ec06b809714521a2c531894500ca0b04525406580ca29740b680d706c628a49bf89e700de24fa032c0d7145205b41d386d10cf6025c531894517d620ac310861f0f2601941ed81ed1d7246d42bf881106121f1c0d7c593062a1b7a0b6ca65035e3fc453380d706c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cfa2e9c05d186d173602e8cf68b930174552402580ba00922e2c05d25f916b602e8d828b4b0174938459580ba49a22a5c05d2521151602e91c88a7b01742e6453980ba3cfa02dc05d00b50d9602e83648a370174504450b80ba29ba284c05d12b1141602e8a3289db017454344dd80ba2a3225bc05d148912ce02e8a54895b01742e9446f80ba175a210c05d13e1104602e8a80873f017453c432b80ba1d62188c9ab00110b7e02e916314dd0b6670b890509490b0675985e6849b29ac5418609270503a6074870e84430a1402192df161a1e5c50b40df81be08840a8c05d1031005602e80df0f9600548548a3281bf1e6c22987cb109a093440e401584420a14021801505be0cac49c8a2d146a173c0a88a2f0d7a1c741608a2705b220b418880df15d10b063e582c082a300543e581510c72431a0a8c28505be0cac2e78a35002a1f2c02181510afa289c160c82d071e0b020a8c28505be0cac2e78043073e1e140a884db0bc90e7e68a8a3486572da400a40df8f22037a16fc01508a62da451540158f9642a41108453050a28ac5168a35141e173c9dd86c30b1e42842c88015200611541cf886485b33e4c51342898eaa3e0a133c75500aa171c831422184421f2c56491db04cd0a0e840936c84431f2c42687cb0f321dec26d8639102e0a14021923d0aee17920f6c05d103200861418faf07e6008419b82d903fa34dc6ac81ed050a20f410e82891b2e08d412c86f50896088443e858e85070a0c0f64289847e1f445878735218e153c59e9142850708741c782850841088607f85b1218e16dc25d87d7171d00861f98285004216b41c2402184420fcc142802105ba32aa010c251052601dc010422187e60a141108289050508868f78220850709b410e81ed0506431c195810b05bd0cae0f68283218e0a142089267065510463da80ed050a010c6e390db14da0cac2ee87770d8a1f44535432b905a0e3c5b787d703520062141c28507e60cac4d780ed0c7206c407f810d06a60a140218dc7144e499c5f541ed87e60a1402181ed08de431c2088221051207fc98a80ff066e29c41418a5688230fcc25683370966104412844b388de431c09d821d0c720a14021923d1f1d12b6076846f218e18e42568285008619a40828a711c5627ca256cc6114ad11be0f683f308de12b42598b5104a112ce142802100ee05f467f8fae895b0fcc19b87d7191111be0f683f3050a11bc110c38504420e32237c1ed05ba32b20f6c0a103da06c455690c683db0fcc19b81ed218e2cf40d6910c83db01741f9833704462a3454487b503da1f6c1168d0914162a0c392923483cb079437a41ed8142008c0f68aac888b1e7c3be40d381ce034a1f6c0550eaa0a142b885c7262a1ae435884d9030a148c31a435987d20d6442883ed065e0b8407f43ed909a35bc07f405f9b82281a02ec81300ba017a1d2c28500850aae6318a2c83fb07f4155427992de09e21c0c3810e090e763028a2a865707fc2d68d3684fb081427341f98142027c48641eb9ab601f20cdd31d14d5057e771828a8247136c2258528812f057c50f403380662a3a046c4e109ba234a032c7810efa15343364061867e401a021c04300c22992021c09714c6010c514833f024602340328a5b1c2e066c52f84d1220612fc4598e3d0d7a07ac3ad832b073a0c1c10481f9229209f21cec08d012e298c0218a29065625140328a5b1c2e066c52f91031c7a1af467d871d09a212fc1ce88110612139c21781ae873b25142c143358b420c249e1432b83d61d6c04b8a630336297c71e871d00ca296c0218a29011a385c88184d1096a223c4128945066a211442086fb073a0cac4b28a4b0bde031a1cec71d0d7a0cfc1838071041222ac8a48f210dbe144438c4335812e298c0cd8a5f1c7a1c740218a29067e46d40328a5b011a20f46de809714c6066c52f8e3d008628a470b910309a212d458384bf067e2514177832b211a210c29e82288657088c0218a29012e019452d808d0336297c88184d11c2e0f2c4b28337065e090485742ef8e3a1af419f9149055e0844184883f0dbe139c2178b7683d7025c531819b14be38f438e806514b6010c514808d1c2e440c26884bf1166048c41e8a611a56317461d82c503d5097611481f1001e304a10ac2410e4a0d943728c3a833738f4046883d00ca08546de8a4b008628a40cd83d3012e298c52d8e17067e2514630917727563e7425284b5078a223c06e80e301ed0856021819b024628541e58825012e298c514806514b6251410a89e7227a27fc7458a3b025218e440b8a5d041e3ac4713845b06d508562cc808d008628a40cd83d300ca296c70b8945038a2d7425f84b5111e06040d38e7b01f508361d28c21227603ea0d3c1810ae603ec1d1913a8337019452d808d024628545b68845149618e409489e7008628a40328a5b012e05b2094c1051c1216dc24c91a51bf60cdc68481290656055c72c416d821e0604076809c8247010c2a28a28812b2c543898b2c811b299c046875b008628a40328545142a0fcc428816503de213a046c06114ca010c51480650a8a285453385c914c1021618484d480c320940328043041a28a2021c08514be010c0308b1514cd01860308a650246298404b806514c6021452f80430006285441e808d0f7e24144218dbd079601d44ff809514ba) (ReplayFast.packedGroup 6 0x37f42108027096e1cf44888675021602721b4c0330e6e0da439c8743a13a12ca39cc3d10a0a0f2c2a4851b041e37f478684208e6f1d8442480328e27142c2828d8d1b8210846d3851a8ba33a2c242452f8da2173427686bf017e00cc32d84110a5e17446f8470f868210822e8c5090f161e242ba84b30e1e15fc1ed87130ba2146a389c20f1d4d1c3e2e8851b0e423caa2e8c8490a930d4418083cb250e10a403c913d0662042c0ef452f80660d9c8d944d981da041471684b286f70dec1ba813f0a29070e1bd87670bd906f60e181bd119d0fce29c80350a350de61c78378817f13b41f980bf01fe12ca1f9c76307e512261fe809687e7142c1d286050aee1e2c3c486bf0a12213c1fe83f3012d02fe28583a50c0a13b43c587890d7e166431887d90fae00641d2857d09da142440883fd18a2163c7c78097017e21fc09d81e71635121656684b687fb0ff427085e488b311fc78743fd90223e3c185867287db183c35542c18a5e15f424288df11260b0407b40ff81fe10ca1dec6c50f722c2a0ebc57d0e8504de1a28557000627ca067c0cf103500e611d8038816f0a3c00c4067802a370c1a289e100ce1a145134067802a370c05b8a2f068a278403383390b320ef4512875500aa256c2e3857120c615442448da1026e36241f68a371e1e27844ad85490aa215c42e380550eaa136432781d70aea01f41fe84670e3a28b20ebc1d70c521aca1fec9e10b8e019c4e185a3146203b454c81d71b450ef600a8539068a02dc5178dc313c2019c1de437f8c4e00642b486b703ae2d4c41d85fb06620dfc1fe43bd8e461a2c22c8a370ba2202c0bb81bf077a1bee32c92731a0d17463918bff198241dc0ce9099077911661d280df0afa08742e8406788e63fbc4ad8459144d018e03180668dcb191466546898f9a25b2222c40308890f8e01e83e28c6b01dc3d145d98bb21a222ffc5d90c69007e2ec801e89fb176427e40438bfe010a2fdc5fb008505660ac804282bb0574021415382a6010a27ac4f5008518b631680428be717cc021414f829e010a2f8c5f1008505560aa804282b7056c02144ef89de010a315c62b008519d633a80428ccb199402146618cc2010a32fc65f008518a631480428c4f189c02146258c4a010a27cc4f9008519c6338804289d713ac02144fb89f6010a279c4f30085019e28780668daf2e643d0405195f20142017c02f10cd141e1f485068d9f0d4c67c46c783163f8a357c897073d0d562bb83548a431cbc290434d869a2ef2015c02b10e5093e12784ce81e72cc407944798eaa11e2016c02d10d51aae01787c68d4f171c6364697805e1ce2347c3e51e2d0f8e10e83e282e32f3c0b845a78fa6169a340c737196918063a2891a8bf31d3c8f045638e6e158a2fbc7551f8d0bc603d82f0851f16e48604099851e02622e7c4a7211116162c280328b0345842854319863210422abc831012d12e69778032894736c4019447592ee1422166c44309710a160d292a281fb03f428d40b78672370c1a289e126f6370c012cf13006900566e1833f002a28bc11a834513c200d46d38f13144e46ac16686970cfd005619f8015004a128c5134025804a0cfc51580b7144a1c8c80d8f3b050a010c3e0847489470cfc1a289e11456370c89e82150796155a142c025067e28ac05b8a250e460d1423e8d0720362ffc021880b0b020a140df92ef24e61d0200ac025067e02dc37b834513c2370c19c8967002a153c25185cf03c644f430082148b9f283c0018a350b9e28dc07fce6501fd173e2e791b2802b009419f8015146a10cc9778d2b1462173e3cd88410f6a1dea00ac025067e28ac1a288250006283c00a92ef02d234ac30185cf146225ac5684015802a07b2012c33f016e289439186f7068a278419c863905a204142db847312ce17e4012867f105a0c5c2c88333101632ca012c0b70dee18e419f82d1068a27840828dc30b6e259c2398a2b144a1c8c21992ef138618fc51880430f3600942fb8ac50c560bf47a445f98c060e740f0c5f7008505e62fc8042816f370c3aa8dc3067e0d144f093cb0d0202dc6e18567067e0d144f093cb144e01541688339014215d4787847309a6112c62c85930c060e7406a830f008604bc40881e102f21b147ca8a30816f1a3c6e18231016e370c19f834513c24f2c51382cd0cfe000c5b283f1141d1a5e1f88003141d1a3e19f834513c20ce46e1833327961a0607682d118c2289a300c1b30a9e02da2abcdc3046204142db91cb20f64bbc592804286bf180402142cd9b860ce419f834513c204041668b27145d0b3619f834513c204040508339059a234419842cd867e0d144f081011456027c19c92ef0aea205c51686bd0c26010c6f88a0f26561a3c51840c78e4611f479c80c70f821f0c34041378eaa3f1c02a813714564f2c51382cd05a21a5c2ab85670d3200640db810118a60d7c0da469780aa1d5414484d7014211cc6588f10826f1d547e38055026e15c46b980190aa2153c3ff8dff1b121ac43cd8bcc8d1f1e6c85680190d1b0fc41984685a6fe1014118821487db1d547e383ec8cff137419f8a348cf716dc2a184c1093d085608283570665034e60d80d280bb017410a416d80ba05b232dc05d1d7d0d6e02e835a8c630174480409d80ba0272002c05d000917be02e8f008bcf017474045d780ba)) (q (ReplayFast.packedGroup 6 0xe3400c82f9233a202434f822506ed19be2b485530ffd0e36208866f0cca19ac99d8033096610fc1c4cd81096d0b767088389013e06b40d88d091f7609446c78339131e025a14ec5691225089604a878507ba12bc2e687cb044a0a748cc838502aa0b7403e82ff04fe1bcc00c85530f2d0b761ee8225070a0a742b782dd0032198427581e0844b12bc0f683dd22b615bc112838d02b61e7c481865f0f4607843dc84eb00311e7e2b78331066e106c20e87b90f3e1ada3e5c785095e1f1e26e87c5a1a610823dcc2f905c220123d1d15b0ade0f748aa8337083a3e7c2d586b68f431cd4708479f8ade2de440284c70e6a1fa2112d15b0ade0ecc1ee82dd05261e7c0ff8225066e107408681b10d6d0b7617c82dd10091e7e1d98293080a07fc35b841d22a91e4e31286290dde1e4a3cbc54d03c11e4e6bb880907be47e23c8c15b0cca17ea3b0c5690cc21ada0c0c6cb03011d7e373801882af055c0da475d97ee12ca3a7c571198d024e04a809309da14243c287b50cb61cd470888010ffe063417f856f0c6601f40b189068e8b1d2c18081d316f240ea223c4dd06ef000c04b4275888e3c1a0f3c65f03c217ec0be8db716b216dc2238967093613fa0c0c6cd005504fe00184dc817f0ddc1ba8141027e1d8413a83db1092194c2524095830200cc27680bf012a079a05ec0bd0ebd1cde840850483cf1d3c1d24095830200cc05e8095073d060639b80bd073e1cd427680bf03021e4404b875d174a142c0f3857708161d141ef851502b619d42a0c35f0bf614648df4515803223f415a8540881714545e441e7873e1cd43ae8ba50f0a142c8a687450f1e1e341ef86170166163c2c884210896102c0f284b703ce1134015475d896618c42ba88110eba21023c8c18117511d9e0ea8822830302f41cf873725ba060224cc7db04a212640d481ad0b6d1d8e318884483031cdc01a8f130fa6141428582350ec6025c2e491ab066e0604210476387a236345b684211b4e12ca39bc0bd0e6e1d7e3a2850a8eb31d2c7eb880105c60b741c24737817a0e7c40b80bf0e6e1d6427684110be21d7c1ee83510662078c137810b02120da4128801909ea055424a81e1196e11223afc0bd073e142c40b84dd0a97185c2a5475989da1d3e8fb84108e6f02f428587370e8b45342e2c5c521411cde5d4851b09da104432d80bf15ea34ac1ff850b0c96192439b888122011cde2bd85090a1619242bc864b07063ffc39b872718751cde38285790af6142421c88db1e16139a2f8d2c5096509e6163827889b3140426c8e548b4b171441645498d064402101c62d040515060ae838c89b309b48ab8384817f02f405f914c83df10cc0f78caa85b32d0c16c40bf817e04f628290850a1502fe05f811b860a025a05fc0bf0a160d4c1ee811b074a00cc26c8330823702f41cf88170a12230c26e40bf817e1374210880f0166142a05fc11b017b1e1436885cd027a025c05e880f017e0edc257860302ce0d4c211cbf50841059e1ee838522aa45442118d37154502fe05e84ed017e00cc3c587890a16059c88085a508210e6e42187bf032d080e315807c832f385c5a584be8103027c0fe808082cf00cc2768505101e142c28483d507a6059c252919107b5059e3de8649108102f636885cd027a025c27680bf00661e2c3c486bf0a121e1405e84110cb62b9c0b385750966065c1e582030a0a0e6c2a084208737041489e83370a36088c390911484070edc257901d070e18b4315892302b617c403e8d9b216e0bfc00c815d0846109c24a81df023e16da0cbc4ed017e00cc05e91010821059e15384ec801f12fc45a86bf15b6304c007843713861c143908964817b04f427680bf0406142c3028577006618fc3c587890a1216447c78167091a226c2bb85e51f1e1d7c05e8145032e2122101c4ed0d7e080c85f84b284071b442e6813d012e080c1e5839b085b04a408292bb06d10e6e3c28421085a0e6c282442d876e152425b842d004e146a101c6d10b9a04f404b80bf006613b43c587890d7e142c3c282030b490e6e389836907351c4e11983ef047a1b661b2832e8b4b14142848843169616943da87bf037a0f6c1f993008b4b385c319884284070edc1018549096e10b4712851a8a9337242d38f1307be0a760ad8386840712bc316862b00fa0bfc1db8203041e366c28d8369085a0a746b88bb71e251506071833d1cba320c03883db0db215fc2c9451586d21f54781442d876e0a748b3883b0fa636ea1cdc50b0842065604e818181da060209ec6d109da02fc01985cd0f161e2435f850b060a065431c86310c7e192c32485150e6e13b4284813d06ea1c4c1cd8980827b0d9c276850904ea09dc25f83fb02c603941cd85a5027604f42fd835f000a18ac216807d09fe391c2a0911f07e60c7a28ac6310a1600cc27686bf0a12196c28a87450a9200223a2c6490c9618fc31c871304ea09dc3a1c4bf0e5b160c408471386fa1ddc09d84db06bd14be23785ae8a2b1934282419589da1b442e680bf060a065429743698cea19c400c419580661e2c3c4850b0a120da43a187bd0f7e1c4c2598575232231841fd8515097e06541be47138f6a1afc3c287450da21c4c14e851b041e372425b85d30e5a1b7a3a1c0330e8621243a2c50b0e6e1ce62bb86050ba238ac210473787a214141e585490a36) (ReplayFast.packedGroup 6 0x4c40d2851b0a7208f20d2c1a51a1a0e8401a41a5860a0c9a098c3050a0a15c425b8825026206941998279064f0d5c13fcf71084109e619c851b047b20e48a641a58dee14f411a83270532205c2108027073d04c619b8331047a08d41b28019166604c435181b482eb1e1405f809502ea20144048f130e124bb435b81b30e0d05d63c28095012602fc41d811d02ea0bdc00c81a5036606c47bc41a58d6e068c0d28f7882eb1e1404a8093017e20ec08e8ff109da146c91683030e6a1cf43f9809f232608f41cf84b70f121e2c0cc8175235a3be20bac8250d1614242ec83f3159a1c5c0ba80d883331adc3589181025a4d4a08ec0a30ad21f4c40287ff05661cfc18140bf812602543c28603023a15a405f86270aee06640ee85a7027d066604a811d017e1044276827f05ca00cc31380930a0a33f432d82790c9e12cc0cc8577104a453425b82971eda108213cc6c50aee0a54412852b10220ac48a68309060e21241e983d5000a09e42708ada85630f44424427f89da10443628095017e189c67e8295023a180c3c28639098e0aa41598817073e1e242bb850907fa3e3c04b813b0715077605180a10fa61cd48ac8b0f239a200c24b830305622f2c37a419981422e9c08281dc823b025408e869f0c72180c27685090f0a09fc32f8669080a19ac2bb83ab19fa0a5417988051e261044362881703320e7a1d5c03309da173405c83739a56104213fc0951fe213b404a80930a0a047431c827f096615d4301850900660b7467e8817052a0e7c2f781998f12066216ec4ed0126141416e84dc84ff180c1d28627071a09fc01942e59fe20252112c07b00ee17fa08ec11d044909fe26e883d166e025c2e48fb702b6006413f82f30bae1ed432d823d05c90b76284864f105a0eac156c907120a14fa112c225096615d4301809509da14242e6839f0bde3fc43138cfd0f121e2c019864f033312242e481991f6d089604980950f0a04742e68ff1038633f4112810726761aa42dc87ff100a0bf41954225a6fe189c2bb839f0c06077424241c38c4e15dc301851f027f174c2c7411d902e02fe04986030b4a137205cc7351221024e04980950f0a02fc05c883b09ba047435b8569179e109419c83530cdd047605f8785012a02e40ed8225012e20ec09f40b9812a180c05c86270aee04740ed8422823b025405c8cfd05fe189c2bb80bf09da109c1ee8bcf012e0dcc98384108173180c05f8093012a1e142e680b906e61cd47088bcf03a64b24212835308421d740e987350a3e042c5e48d091796092c37a40b98b9a02fc04980950f0a02e425b81c3078e047415688091fae1ab440a42ad86020bfc599838d1e9a1f1a08ec74b16663d34210811d05fe0e3486984dc823b1d2c28d84b716663d34210804d01c60d0409f809707ba109c0db811c838713b420886c509660b740e1874b0a360f943da82ac87cb21547c580331b020e36312862900f90b762b785690d5a2f3c21382ff0fea01f442a86291b0200ca0e1c411096613b436288090ffe0c043da82ad0a3502e62e68093012a1e142b88749087e202417c80b90966070c1e387e883871e1405885710c0615440c5cadf049d02e63a4857110120be4058936500ae10fc1e385b9017102fe04980950f0a02fc0e193570b9a062c2b887490b72202420f86b883174d5c26e818b07660dda0c5c18b05ba2ccc7a6842126ae137403e90d30c490b769bf83510e9602c410f80591ad601f20e1c0bf012602543c281c3071a0b7428f891107ce074c08580470d6e34245e4856f04963e8a16ec38d017e024c04a8785078e0f9416e937f06a20c04209c0b100b22f8c7eb43e587ca104c7eb441d802e006216ec0bf1bfa089416e438d838602fc1c780950e961d2428d8b331e9a10841128ebb012d0b7604b84210a360e3c75d41c3817e024c04a87850b9a0e7c58982d50ade074c0ed8285083a107c35884210f0e20242dc80e31e2612dc195805904de375489f857704c21e5c64440bf812602543c280bf0ad20b740e185ad0d6e17349b28285083e2c4c2b68787256e153429442dd8f0a025404980bf01420b742ad80330966062c1b984110cb61e7c1c693570b991e7e2b48d770ffe0c0417f855100fa1894291864f049e1bce63b84b6871b1d2c3a4851b06f70ab425b4373812a15a43c287d320921ffc39a85cc85bb13b42f786c50f42104205fc093012a13b43c280bf0bde1b1435f86cb0d9a104416e8603229a12cc3c7878d0056314216ec7351c22074c6c785e6817f12cc2ba8095078e02fa0e1c6b70b5a107c66340bf806612cc04980951be2025c8ad80bf08422fe411240bf8ade05c40ed8baf08221adc25b8d810c49024e04a84ed0a121e1404985cd073e3fc43c4878b00660e3425985750d420e3c1db8097060a0b7405f80191b1e3eec210833917cd02fe31c852b0cc20dec05f837303851a8641d8cfd0d421a7c82482ff0aa62f3c213438d880a0f9417c82dd20da20ea16ec3e505f2467421080e3071e0edc58980970ade1ee4920927e8127205c04a83c709ba0b743a4873508221d2c28d838d0126025432f83e505f2467421083410cde180c601466f884208945af8096812700cc04984b709da1b1415684b2871b12dc04a9315080a00cc259838d00323604330438d9b02199216ec785012a19bc5e784dd05ba))) (q (q (ReplayFast.packedGroup 6 0x113404243cfa2121082060cb2d0c0223442b380c0810b0c1c042414182820f3a211cf9d08461842006c00d086e1842242c09119d511166d38420888729a43948a3c8847138427343e587ca28aa021c4f3056e010a20ec23104c9100e4fe93391f250ff61f881b4867f0cfc03343e594e60f4450b43c9861a0dbc56d84e109be23d21e1c3c3080e102417381b71012201435b85530bb24cec0d981b118650f0e51b8b41144d0eee4b188410c7e2932140d11d1b4644c427b828100310ece31d863f14b1095627a825486970ecc1a58a2b164a28da1d9c9e9164a27d21bfca3706922832154c2e70a42088c8aa89b30836176a0fac9571f25070e09c8592827f1d6c03d81f50822205c1cf813f0e7e1cf428d81a5837212da09fc75b102e17bc09f809703ea1044313857719fa1ec4301807b0a120694154851b03860bf425988010c9e1ed430341a5902e04fc04b81f5082233f43d8862710121ffc17f87b50a0a070c0d284b2855315c41bf413f83ea33f43d888170c5e455c20886270aee180c154813e87570a5c2e488ca85531cf42b885a710120aa433641f599fa1ec41d5857103ea146c40b839f0eb601ec42d43b1902e33cc1cf43a188220e841d5c817096e0e7c38f875b00f61b142e986da874310443ad807b0062146c40b885b073d0e5e92784b2859f21143de82cf06e222021c0c4f903c104361ee823b065e0cdc1a9810c86ff01ec27684b703720e7a051c023014613a414942638eea1dc43de84e284c30984131875500b10dce2798780868f13ec3bd4329850e132c1ef85f30a390bee30c86150762123446342bd85f60ecc14382bc864f4b3c00c83038cca078212bc4f90c6a095a172c6e308061dec27c84fb09e60f7c00c82dda2b60e52169c2d30ef50b5e3bd88af05a713cc03e42cd880a34e215bc15b223a1112159c627107509e64208c5b0d21097e3068760847b0c0411e4045808a37ba0eac7ab03aa0ed42124257871a13e412ac66103c105a631f860902d1090e27981e0847b1ebc5a98b130229085e0aa8042842b0d0c07e41fd83da28820f8c3df070d073623f84c2834b193c15841799bba43ea090c62703c102fe30190190c4d025698d841c80f7025403d80bf02f20ca403d80330cb6024c090881709da137420881a50a09023e04786c50a7614dc4e187050eee0b140f8839707a208a41a38243080d06963c6878f0d8a14242a48cb90c9a210c420808f0a6e060e483859d07021dda0bcc41109da18e43348d2b006502fe172803300f602fc31c813186e613b205fc07b0f0a025404980bf024204c404b8179065200ca0bcc5050cb61932098c4b3102e10440f680330cb604c44b184ed0bf605540f084b708fa2fcc64a871b0e4e1bd428d8219042e01f4277812c826300cc32d85710e9210fc35b86b110124cec2e382d726be00642a6896302f104b60ae85fa824301ec20880bf012602543c285cd1fe220ec01981310146048433085530cce06640c141218ad2028c0508ff100661adc3589181024204b414b85c706fe060e1c484b2826301ec3c280950126173405f883b02623fc43f48183033315c440287ff05661d54181418380f602542e68ff102621fa400c80330cb61e1405f84ed073e20ec20880930a0a12dc38f8183033206942b783c10ffe0fc412f8257065d0696159838f22ae01f40fe8215039a061c210825304aa1a920ccc785012a024c03d85cd017e20ec1cf8411096e1c7c7f881310fd200cc32d84ed071e1b1428288050ade455c0fe84210f5208f2098c07b012a17347f880330cb61e1405f883b073e104404984ed023e060c17b82310f0a047c25b8131013e20ec1c78505034a08548ab83bb0b9215bc12c8199065e18e41ab8c771f6216ac25942158d8a07f42108215047b2e4425941fd812e0c147b841a5896e0e3c40488010ade0b8c8ab8097060a3324259913d04fd060e1cf85050a360cac06d91571b82025a08fc5712326060c2f4880505c2047a0c1c57123260bdc169811f8ae20cdc1978365023e4c92098c7210e3e146c25b82f70bd101ee03d8785012a024c09885cd0e6a060c04f81fd034a1374050866d06ed060e78980351e0600642b491f5100501ee09885cd0e6a024c3c286f5047a02e413c807b030508f609885cd0f0a137439a86f5012a028460582b7238e444c019823b04790ade09881a509ba0adc3868003012e0fc41c381a983520cda15bc1310fa200cc3c285cd0e6a1bd40508c0b09ba313411ec377013e04c40d284dd017e358c1f8849903c208f425941a58262173439a84dd017e024c04a8785034a1bd41e188a503da00cc13c809f07e20adc1668c4d09320944259823d02b50b3622182cd0e1a11a419b84bb0f650ade39a8035161e44dc166880284f31cd47898b0f1e06249c7cc41a58262173415b81a51e2600d479a9112834b024c09882b7013e07f40d2423d8c1a0b720d2c0a107860f242e4936a83071cd47898035161e3c0c4939259092e45ba0bec0191e263be2098c0bf0f0a025441d8093026215dc2ba84b30cbe17ec9bf935f0d6e15bc8ab81e6826302fc3c2809510761bdc049813107720adc1598097102e0e7c0ba851b0a7a17a439f826304ca0d5c02c41759b821412098c785017e0254049883b023a0e3c412850502ea15bc03e915702fa060c0c38097060a) (ReplayFast.packedGroup 6 0xee48da83090d5606ba1e4c4b914fa28dc4b0868b104a0dd4524866315d6082433c80d91cba03945bf411d82fa29f451b8201141a04746e08a22823b05f41008a0d094629f4545811d054f083c2bb86bf054e0c1c1848c5d0dbe0ee4355432f820a01720bec81702f90a3e62c86031b9e20ea0f3c7b70c9e2044361884907ae0f641e4417d851e079c0be832e878717dc3d4432f867e15dc9048df115e2287450c808d14350a3e0f3817d24120d9c1478939146228b45178067011b1edc38e8577102246d462e83b908820c2461d808d11160b1456d428f82fa0cbc1479145023f16e408f428f865e0cfc0f3817d0785047e0838571051e00641f7841d0d76047c5a988351a39107667e88370ef10f0e05285772412204434583c314ee29fc25d8309077205dc881869d1d5212448148c71114634ca1e1cb950aee10742dc828f020e00641f783c30fd629d442085cd0c724dfc02e441d814a2e542bb920910220c1c18483c30fd629d451f86fd220621a21e1c0a5088213a43198c92865f0cfc0be81e7065e129c1b383c30aee48244088af1060e0c2425e871d14fe294420e864f1a864eac1e989cf0c210f0e0f3817d0aee0cbc2b8920910222e541838309097a0a5c0528577097602fc41d838f07860f4c2748a5314fe13ae2d08d4289d314fc22044bd949e1fac4b14441877212ec1f6cc5d07b50ee62bb860f22f50cbe90480a50aee2bc4408830706120fb420e83d307720cbc329864f0d5e451425a8a51147221a4220441d9682440452843ed94a6193c82540bf8c0633f405f858f052a115401542978f0a2d4c36e86db02c6172a0f3c17d2412189c14b865f024217ec9ac937f09b6259c02c935f0b6e1d8435b810b003215bc27f8023090e079c41d8785209e1fdc3fd841d15360fb48078a30890f189c16d8ab4852f05f49048297090e283c9278a26890f0a5c0be83ed8c4e46cc31c85fb002604ec1e88eea852f189c0be82db0bae20ec8ab837506560a5c5188a2d145e289c51287b70e3a354a14bc38f052d0cae19580da86eb189c16d883b22ae15bc2eb85db0cc2047c00c42978ade0dd419f856f052d0dd63aa85e90bb61ffc17b86610fd10a5e904829707960f541e983750c72412c1dcc8411a5629444a8832f217d0dd62fd81e109d64b2a197c7bd107e1edc40f84b514a23c8c0424297908a3074204417d852e05f419783ed0a3e15dc1dc848714ee2864959864d07220c146f8876b06e9121e2bb842320ea017a211d08f14390ee66d3833f077228644f5839117cd0ee62bb901107a20ee21c9c577014a12ec3618b4b10861afc3df8633102212d425f830d09aa0e4c22a840725a6364c14f83da865f05f414b832f07db1804518432f82fa0a5c37b83ed1b860cbc95983d108450fb611a832f07960f44509864f16210cbe2bb8b411cd209d66f88a1282fb0a5c31383c1065e197c090937f0bf609d49af85b70ec2042c0be432f852e16a414b862707820c0c6e186f70d16004c1e88391060a0cbc3268b4b059210241618b6311724874242432f865e162450c432f865e1afc8948a06865f3fd44fe9339217d0c0e313873f046a00d438a8f1304ea0c0a14bc11d0aee0a5c5188a2d0d7e0cbc28f8a2508b61ca42748ae6865f1afc49c8577144e03444fc872b041e0a9c183830918ba1b7c1f688b681a300d406883f11e250a5e08e8487079612f413d829706ca1c4c1978095080a44dc11d85690fa60944402935f10661ada14bc297119512f608e848707a60f541e5833f0aee0d9c37b80d1084625345278a770c9e3c3c63080ed2756342495d800d12c612d41288085027642fc3b485ec88470f4c1ea85770846294c3278b43090a2102211c6bf08461cac1078ff50f161e248da86df08aa00ac01744238d7e0f4c2bb89fd126242fc32783092756108c14540d18e7e00d411a82331e261c5419b91ab01a24bb49858fb719fa179a243c33f0aee1bdc3458b41097a147c0528843169621143da8639006a4dfc148926f09de29dc51f8a0313d61efc7df8795096a113424344ef84d6083c7468485096a0a9c28e91fc897b2d044a08a4f14a639a41dc89fd0e56083c8da86df198a02944218b4b0a990ee6661803484f71cfc11a8fdf1221047631385d71e2600d416d883b0772455c08e90f30ade036c993817d04f61c2c25e854509de14a216dc5d70c4e2d4c41a815505b6154c2fd46198f3614143e485dd0efa025c1368b1c859b16e43cd90b1051e0b32070c79b10861ed44578cfd01c1181e3da843f103d18065168a0f0aee41d21e0c3c112bd17ce3cd862700862ad22eec7c90f361b8c4578cfd1076455c2b790410e7e0d822edc6b10d6e4d842fd45d78c4e1e422b2c3910ac9038641d838f22ae101c2b780e08ba744f41f787a88b9b2104329865515ea0c1c61d910312c916ae282833d0a721084342851a8b4f169c4f64419833e10622d3c685140910362068ba108110f3e2598575079d159e2ba884306e210622adc5110a263162220c5771022021422a84410dbe177496a422983e608a22a9c6610031153622a87bf11e91486360802a8a3b115404244f78c722bf2274d3b115d502ee2ba8f2318c2375436180ba89c7199400c44cb8032056c2fd44bb8aee390a169c7a505a51226244864c89331214244c2c30591048632f8120886f)) (q (ReplayFast.packedGroup 6 0x5f637b80ab00c6192c3248639005e20fc00a817d090a0b0c0b682c913de04a450e417d907e1ed432586490c721efc319839b02fa06546d38e8b0012108a0cac6bf24de027404a810b0e3624420bec6bf025249bc6e4803505220252055c0630c961924322802f05a2294c5278e690156482c3db871d0dfa48d488091030c9a16fc048800f116622d445882c512f60972055c6451282293c01782d10c96192400a811f0156193442192f107960f4c25a84a509b20f6c0b9c0610f16203c042811788aa0192055c2d1002a19144a0864b0c921ed43df883f0c6612fc04a872b006a4c7a04ac8eb1856338c2b983db015606f42af81730811018e0178a2b14da29a40be859900c629ac38e910107aa0f4c343853b1385018e0be802f14d229b4515801500c6285c1f285650c99018e00a8599145618e408b884307960f541e986870a562d6c29d8129012a443c0318364822f166431c87bd0f7e1a1c0c9819d025227a456a811682fb00bc536802f149a29a435f817d278a42fa0bec02f149a196432b926514d21afc5158949104a05f400a90bf060e210c1e583d309b2124425a84a511e602141e2845501ca188c62c417d805e293432c865724ca1afc51589490f7e18cc41f84b5113a005485f8307078a40540718313082905d631582428247142c30284b30aea2fd488887f0823f23ec8c8411d8d7a1bf48da8843220616fc2c182ef232237442ce41138f861f04325883f236a4234157853481c324e46a4914f060a397c8da8da70a6a084474940db825206544f540d19f1e186c14540ab837a15cc34d4089842200aa031cafb14790146322878b05b20f6a017c0510a0a00cc0178817073e02240318097060a0e440558dc10a361a1413f40ab812e104435e839680c70144019802f0112205c3cd90b100c602ac41d91570ade047c202937f06561adc8c0828525da068c12c833104a62022031c02f0f36018a055c4b30f3642c42f980890822141441d838f22ae15bc1c481990f6a44740c680d10b8e02aa068c4211ee212cc327850906120c1c42483d309d5022628285dd012e0f441828618805f014401984ed027e01ec282802f012e0224208865b01a20ac431c864f09664d641d884b681a313b420886c50cb601ec0688d950241034618285f108210226028802f012e13b404480510aee209483a914c8113014404b803309da04fc1e08051102e0e7c18181750a3500be028803309da04fc03d8825102e45342f7802f0822196c04480d1023e12dc38f8bde81a315dc40b85ef104a4534276813f00f612cc70184b70ae2034441d915700ca048c3b740d1902e17bc412914d16a620d40b1807b0966380c25b857709da14248fb8f9d00ca216c8358ae30612112c22a86ab0a3609b413884e70eaa19b425f86a7079d02262088825229a205c1ba82db090e175c25b883b0ade0cac70184b30cbe174c8c086b6805f014440b85ef104a453401984ed027e01ec03380d1005e146c41d8539041e0e3c8ab80db0e363ed2033c6f70a3e12dc1d58421004e2f7c28d853d0e3609ec08985c880cb20449d886e0805f20d440b85ef104a4534276813f00f61414068851b0a72083c0dc86dd0dc212dc38d802f0ae206ec0718bc5003210846b191d880a30474028881714fa161425c8a3712c21e6c3ad882500ce288c4ab83911cbe37049078061141a08043428a8514b201942ad871880cf047402884b9102e29f42c28a3712c21e6c3ad882506ce17742f98a850aee12ec1dc86bd00ca1c6414a80612052084467e8aeb0dbe20ec524844b08aa16348ab8571010a14a444c84db0bd5019635e86dd0db61a7443b86d50612180c811831e80c733f441b828700c9014608e881700c601440448939145a28bc50780670e3a1af41828125236a37c4108820f1cbe15dc2ba857f07b627e43138a271bf21a1432f93591901022608e806300a21d6c04480a501c2440c77184bf1166004c1e88179860a0e447c08c2481c34bec50d84890ced02263cd801307a2386c32686390f6a3b9c0be4051902e1e6c3ad88250be642c42bb8089127228b451780670e3a1af47ce881109760ee405f830910761a741c791570e320a7c151856f15d61b7c1928a2508aa038c0cc84c313c201443e682cd0b8e0a244fc4089867e17cc40b81792206029477184b515ee1e6c85880e10796357467e883b22ae15bc0d78e1d01b60d8419587b5223a4c1425389630112171c11186d8835f15bc280838f2206029477184bf116a1294578857706ce1d6c12083b907b600340d78a4f1a86258c42c86f900160cd20d7c4050d0a1adc4f581b701c63064192400d896a12fc7ce871d00c20bbc39d800d010905e640b85f30aee1e6c8588a7506323e7425d80e1077202fc1e5883b071e455c2b781af13da05e406d8361065644742e39304835f038c89d87ad064905e612085a713da29441ab817880c7047440b879b0eb6209437b87c90bba40143be816b1b8609b438d873d002606bc49c8a2d13f2289472f820f1c72009c7358e8f198a018c38c41af823a1e6c3ad83d11c3619345a5863902fa029424c417d8c4e17ec41d813b06f1047640b817d151629f408e8a85035e288c38e86bf12c212e44ab8811236a0f266158c5d1cbe15fc1ed41af82fa29f408e8a850e3a2a2c35f84b9185631741e4857715ea) (ReplayFast.packedGroup 6 0x36c50d80e18722162206dc043018a004a068c02f000a010c50b88450c9a00542b240c5a00a0022021c79b056e03143158042818b422c8ab838707160fc4143801900fa13e43168216817b22cc0bc40718d7a1c7426891b50e85007630a801c80cb15dc2f2803509c2021444c40638c0a18fc0af80a5168a00d62bb8034802312fc25a88b5160e044a007c7b51229001640b802f001e142c002803309da0044276936908210046017850b073e18142bb80330a0a1bdc5fa84210ba2142c31f8e17108224143de8122800b003c01980110cb610441cf84ed005e142c2828063101e15e42bd85f1018a019469586490c96038c19e80710009018e0078033002210441cf85ef09da00bc05e850b00c61412062c421040e041470485b70b8211cc6fb84b680c72044695864b0c92018c032c3d32201018e1838309022e0012008c00f005e141400885750966018c04b81990ce20da42e4806480c700cc28583d100123634222401180c6003c2f784ed005e02f40084065885a1c4a008c6f700660e7c01785050a163ac428488111f3a01946e8830908aa116c2e586ab010a004428184c30dba239448488b10e62098c29c82eb04e221d41159057048d018e007802f0c6218e42f7819900a337c404b400f801e00bc5398a7d151628dc4b080631d6200540288a850e3a02560ca8c5d0d7e46d404a4051801e00bc00a8a3714e6018c7588a7d018a01447588961101e03d45248e8b13ea071464186951df614b2028ca7d00a22a2a062c00f005e28dc53980631d622a2c43e8a7d00a31afc7ce88110612080425180511419018e0078a7d00c62a1438e802f14e62a2c35f8a3712c200548da811f18ba065404ac57f10220c243558593062a47f2031c639001e2a2c51b802f04020dfc031819924d9018e1008a0d094629cc53e86bf10fa204408f8f9d0612014662e820f0d5647f201ac59105363e3a007c035001e00bc4828051145628c4516839d06aa07ec34890d5123d014601a802f001e21040528e1b00a229a453b86050aee1ef4068859080a300d4017800f00a2184c5364051805e24144208d2b0a7e1ef4475835500c6014453540638c0a07ec6464051805e21043de89050a7e1afc3da894900c602542204035801e00d40288a311a5628ba028c035001e4cb40628599005e003c01a92090156014453f88470e3a25547588e1b1c2e05dc24884b5097e005444d889101b646d40a480f90a6a032c108859b09a90316017800f006a4824055805114fe211c529905d0aea190c63b8dd10177385c408891f018a1a640e2874080a33ac469588451082241470b895107961ef43198491097e22440288599032a036c70e913d13d9014642087bd1a56254470b89051d6229440cd857500a102ae5368d2b14d500d601a8a2d14621afc0178a2b1272003c4228841120a1ed43de80ab144e04a400a800901c2369c11a872922e639f2055c9050aea0dc47168f0f1022374425f8881061a0c2c05d874110f2247c0888698806b00bc00780ab006a29dc4a68e1b108a21044828e1714320f2c3da87bd092212fc448811d0b32036c21689ea823b00542488891097e3ac44a68a4f023a09cc716810f08e61d04591800b198a280c1058534806b003c0558e1b006a04a6007802f108a0f2c0d183f906d100d600786f7006a294c42089051c2e4eac2424035973a3ac44228841120a385c1e587b50f7a18cc24884bf1122047435f810f02520654395803513f904a671690bf018a03da08ecb9d023a036c4f2411d9c5a3c3c076847306622c8c1b240db834e31a2028c8111ba2031402887411812071448f86988157003c420802f001e29a453686bf0f6a1ef43df8063108a0f2c1f283d1034610b4389836880c700bc9328a4d102234144228c611e1e0f2c07680c508e60cc43a08b23021e0d92007c02f001e18fc329864f0caa28ac5368a69149a15dc0318a6b16561c7457a92352202440c11181f307962594197833680c7003c31f802f0c9e29345348a6d145618e40d7863f0c9e293432a86390f6a20fc3198a691456025403183490696369c500409594d21cac2218a01046a45ca031c4bb0aee1afc4a4839319c6285c1ed81290c1e446c4f4400f80c6192432580db2412025449c8a31145a28bc3db871d0dfa48d493582cb0b7e2204007836f04ee1cb204ac0db241202ac031864b0c9218e40178015012a29dc3f58a751086440c1e58091093a12d445888e910e2044c70e85cf0e4a44f402989eb055641ba089c6fd246a11cc12e832f0b6d0256017806301b60054324864b0156482404a811312aa047453f41138c9a210c1e98091093a22c445d88e9022605b48f3411387a612d41e5895125f6047c26c817313b5025600a92090c961924487883f02261edc3df8633012a0e6a08ec71d0239044e53f871d022505b612e800f12f60b1204ac8bd012a38748a2872b27964cd420640db8156018c3248639005e036c49c8a31145a1afc0b688430332068c8ea85310af2160c45a8f2682db00545168a310d7e24e432586490c721efc25f8199034647548a783050b06369c1048e9281b702ac031802f02fa18e40b689eb01b6369c9c0417d815618e4017817d035f19340d1c1990346369c7458422834702740768e60833304a404e871302163c4c00c8dc9093614ba0cacc2b07d9)))) (q (q (q (ReplayFast.packedGroup 6 0x12dc3aa856d16262ec41ee80508077205c0468121000a0c04060823d08f200ec5398a7d149204144d581fb024500ee0468005018208f401d8115000e0c0408290d11356047c091c3690b6e363c89e8add0032150c402411f9a4e047a08ac0c1011a00ec0908123022a04a45398a7d03f62922094c03b011a030408a80050eb6058a08ac123000a0d7411e830102520da40ba8b13130604542158203039e0a0488e81050cf620120b1d0d1001a047e5348a6b278a4e4a060c08d0076048400283ff104a0304091920903361e145a98163023e2a2c539803312c229f44fa8a85068a038c38e8877032e450462e831f0b0e37c417d411f824200ec04680c10246066c3d8800506021d542b68b13023e080c1a8868f08560da468f85fa8337001418087550ada2c4c0418fd710764cec171894a823f0304091800506021d542b68b130076482404680050aee0d4408f8bb107962c94855419786120a5a091c00506021d542b68b130f36020c7e9911d176e396c26040c18076048400280c1006629f433189f5150a45147df8cd1068a038c35e857b0c06048a060c08d08de00ec0cb80c1000a0d4408f874706d216c42d7896703c20d7c3168db6832f0234237803b018204a41b485b10b5e042c4b3911d1fb504a63cd80050f9e4b3c7e592aa818302342bb811d0c2628f456a8dd4811b023400281db047a0d742de90691f3e465a046c005006200ec0908127011a48240608a7d0cc627d48a281291f7e0d1407186270af6048e14b89cb1075048601e80048183048c019408d824e0014018803b06020d44060809d011a189c09085fb12ce16dc34780bf1b6e0a7400c408d818200ec093800506020d4404e81950d1e023400c87870ad2412405782850d6d02360028351017e08dc04683050aad02fe00283b702cd02362bb800506a200c40af914524122e540468a7514ee30ec6f8822322aa2862046c15f0aee0014018816d097615dc00291b51be202fc04684af143506562bb906082bf00141d084ec8253198c95489f4824f00143cd830106a21a3c4ba809d83a60f9c214403b82be1cfc0028301025200ec249856d1626027478988072086049a04ecbb71cb60272094c129000905f66938a6c82530c0439f812882e70f7c213414f800a074c31385fb05aa053c5a9416d9486116c0e1415f800a0c0439f803102530d446d3805917a902de2dc80b68247420c002411f800a0d441db83dd1256078c137901d1a3e303c149411d94d23f0c4f5411b94d63f0c4f64117868a3dea089c32909f218d2088cbcf10ad03e600283dd203903d61a289ee81b70da406240d18aee181482240c58702132a05bc107016d0306002868f080901b600283df1aba407467e806c813715dc9834095831e15ac7b34071860a193c6f892a1077238e41aa86cd0b760fec33984df0eda14c41be406d80da1dfa032c065000901b600283b707c220ec1c3814d0f49019633281750bf6465c0a787a480c301341a68119039603c42784005902e001202fc51709f900d601a8e7b11b9001602f800501be13b4030841100e20e9407f81ef023647da030c00500e2017c1cf8b2d0fa244141d2850b03f601b425b405f80e2017c03280611459019600283a500e2017c5788577012a29a453a86050c82037c2198a77241218e46f8806515e90256038805f00c300141d283b915e215dc06f80ff086633540f7863910220c149e28309279a286c30281fb08b20f3202fc071000a0e9437b80c500be28b4534864100c2470c527405f800a01c400a83a501be1f4404d8cab01820a4457883b9012a28c41488423012a017a062c83d238621f205ece050ee62042038c00508a608744108305005e482457383a480c318142c785910c76403486d8dd3087a3a1c25482c0805f0db40e087e511a100160178071000a1414412914d0066142c28480611892025a030c3670c0a18fc0528e7b017900160178071000a205c5398e2b13ea15dc302858f026a03741dc8a370c82258453e866309761b5422a8c251446018405ec5770b1e11547ce88dd006901865398015026a03744b08639076618f40cc93cb150a1564506400d8c0a0312002c005104a00bc03888170eb60034030839d018901863ad8c49017900364a48a2b14d202942bb8f9d0772003473d85910b1e1aac36a845500c2309426a93c51132034401a400d945600341e88eeb0bbe386a006c01509760ee42bb8a2b014a252450b80d1120a211406d8a6b1dc6057c1fd800d042240a42c6836a81b72104482875b0dee12149d58533149a390451e40d189760ee42bb8f9d145602944a486390ca6193c526819914d6440c0c484bf05de0f6a062c63f0aee435430e801d0b1e17944828ee30862139205ec6050c7e15dc86a80630c3901c640b800500e2141405e8043012e386c01940bd80e200bc28580330a0a0014021809707a2363421086390c62041470485b70b82010c04b803307a202f44b38f2f06bd02f602180c5012d01c6002802f008602f449c8a37145628b450780c5145e35245b38015060a01c205ec00500861d6c0178825017a25845398a7d144616140628a85002a49b44ab80611cba0e4418f920f01ba1a7438c8dd110fa03d49e58a48817b001405e804307a2004a05ec00500861d6c06880db00262d9c05e819681b70014021802f002a) (ReplayFast.packedGroup 6 0x3872033c577060a25346f883b919ba38e418f8f1b08ba081406e89eb09aa16f421d8d43149d00b6000801f00a200b4009402b800a33f417f93570f36022c213802b0d420f9c354911d015d0146002879b00a100b600f800500fe00c4182802c8057001435084ab0d71009e3cd80051076465c2b78f9f0d62074c6d6841f098e0062000c001073e17bc013801f022a057c789811f012e001c28d84ed00f637c42ba84b31b920692013c02b004e00ca015cff1003d009e2768577000a007c0af813f1be2025c2578005076e2d4c0ec86e7046e01ec1ee892b01f2019c3c381ad021a3562000c01f000e000408f8013022a020c0138a03140e03f4498802a81071c6c70e90cb052100ae35f91b5079237c2013c01f0002010c013894d0106007c08f80130d160014412838f162614041828e391cbe0c7418f820501b200ac2968e828107189c00282b3046e2d4c0ec8761179e109c3c382f909c5010e0038214804f1cac00f811f002646d472f820f1c723374662838f0d563d8c1594001803e001c00280010086009c50683e3109615dc99c90608087000400f8ff114f900b610785770e5646d46f884bb1c7214841904001803e001c002800103b600b45018a070d7e0d4c834804116660a447a68ae708060c2414b84ae805b007c002800103b6001c013894d14ee0d4c2bb906900822ccc7a68a4f00e202fc50c4027800a000401383b706a6059a013c72b003e001400081db000e009c50e8215041e0d4c182906900822ccc5218f4d08b62b9c734828f0f0a49ea000c01f000e00140008a03140e1afc2bb881126720f74495800713ba015c041826a8003001c10a801f0086000453b8a1d0f4e27ba000c08d003e010c00382150d1600141ff8027129a286418280e30aee2fd4307860b1c0e164c71c83210ad600b444f8f53000203bc0e5832c8087001c02b8005008629dc4f7857707ba24ac041816c8087010c046c02713d5010e0038057000a0f7449580270aee010c041c57101c600141db8bf50c0612bc11b8b530b261e1c0ec814d08961b9c21380190ff2153c2694043800a0f741db8a3f17ea180c257823716a61e1c0ec86e7084e1014154403b8c7e241459286050f39009e39582a6803f205c0028007004e03fc0418043076e0f7449580f921a200ec68f89230dce109c17f82931a6e4684923801f0d8e12bc3c287f9174a0234068855c811b29a4500885b14d5020e0138007000a1e6c02183b707ba24ac07c84af1a4a0264146817f1fb6058488e823f2341010e01380ff000e013a013c0050086009c1db83dd125603e405f83531206347c19b86e7084e07fc17f8292804f020c0218027000a001c04683e9236e42a42838b2d0aee1ed43eb818d24123874367811d023611d440893cd26720c24061911515fe0e0a046c0c1011a29f452c8a8b12ae1d42060ca6914da29349e28750811b001c00283ff0766002450e8a130afa0b3c1dd40838086001c1d2803b009d010e002800701be1e6c0218083076e0f7449580f9095e349404c817f1fb6058488e8c9f0351020e2bb8007010629f452c896114e624ec50684a31446255c31d820f0c0a0a3c628845b01ca037409286d310ee10d2041c007212a001c00283ff00120234509404381be001c021804f8012004a013c00500fe0e7c2f7850b004e020c002807f0126001c28d8739009d020e01380050a1612cc0418097125604ec3028b568107009c259857d1be1009e002807f0126001c28d803b012e0e5c0278083096e009c21081051b1e0d4c6fe8333179e19c48be408383761cf4249817b0816313433a81590a81013e42d8410807700141db83dd125602fc0aa815b06a62d4c0ef84af084e0bfc1014007902e020c0038ff1024e013c01d8a590afa048c5428a8b0182255c57a4083800e0014180803b06a204a452c80070076001418083510252048c090857d0106482406081f48253001421983e91a7e141a041c0050602037c0418a73223a18141f3858b2519048609180c1000e00ec1d2892f129e288c35e930c823f00141db82db05650456332814e811b193c3028b4100db24143ce40658c8a34d2028c06d095e15a43e69048806300143cd8627056625a403283bf223a0b4a003c0c1022a048c003804f0062014450d4031822a048c01d8007009e15dc90480c104ea04540918005000e00c402780c11b022844028c3050329013e002830106a20274018803b0c4e1a3c00c85690cc216b2003c123022a00141a880510602001c2bb804f14ea29ac3028acd14821d542b68b1317620f2c592404f80a2045404680078076048c41e80050242047c02787eb000e30b43db857502d9048e8ca8004824300ec060800500264654904924f14a10236060803b0dee0232027c6f7241200ec060883d0026047c0908a39149a250452793cd21c22044104804f0b0621ba090c6f7228a482462192e2823f0014347835106021d542b68fd7162608f45d8842b179e347c6bc8bb506bd045600283510602020c88e83e7128e10a2041c1270f360014180880501063f2c7ed40c1800a0d441db83dd1761023641e808d149a30b4693408da41215f40468df11e3d02362be817d011a37c450c408d8afa349c4a481e7142d0146002807f0bde0e7c1a8805116321042028c00506a200ec259857500fe13b418087b71c06)) (q (ReplayFast.packedGroup 6 0x165c05d90d11fca1c0452940d98f0a1b4422585110dea1d3438d82088177038c09c870113b9006e30b882d181a0a9473a90d5165e00244fb8deb0e4a1c046a7874d0a2231542c785971016038c18d8929038d002e005817b0066142c2e2850b02f600ac00d80a3016b024c60640ab8c2e09e2051c7990602142c0bd86170e96028c31882788037142c2a5817a801700ac368800b150a05ac5398961039e3a245f58a23146e31ac0f1882d054a0e3c499801715162bd406c887c802f1d6c3a6850d0a221a442c786390aee006a005c2410016005c05a8a6b02da252451583a717d620ac30f862110ba440c11c80bb165629b405586c5187e241c43d859d110e14dc38293a90eed02ee0b68a2b17d61834310861f0c060e9c415894900561b443ad80890d121d3484580d10aaa0a8c0628a4d24ca42fc66286390b3e0c1c2d040b58016005c1b38241019206540b9817909a2018c8818e17097e024424e8491116a22c446f8891003a166405a817d03521b148808d2b04ba0f2c0a687050e4648fc89e84390b1e069c0ba40b582f2440c00e836700c600ac044868901b5007626881630372077c05a8f0f18ee210400e86f90175036e0bc836700c6034684580db0032065c4c940c980561b446068617105a0e3c1528e7521aa2cbc1b3908518d624cc51786e5144e0324859926b0d8a1edc9b481a481931d6c006874d0112143428892a50d22165c31c80d501c60d7c4f084fb11f1005e00b8241099a049a005c02b07fe002c1b380d1173a0324535816d149a499463593792756230c08a8b2b14da30fc57a856708ba254c04241158f320f7408a40c9801603445ce836707fe00ac1ee81510422185c60686e5105a39d41528a5114a60e3c1d7820900924b240348723036e03220a8c3dd0eb61e640068115823e02243da934d108213cc0a840d1801604540f88a6d165625240b683ff0156210c0cf8c6b00e630fc24688a303960d9c86892e101a22b5487141f1814600aa08fc08926661df43bd82d7068e0a3427c83b5023d028e3cc82bd07ba080c06c93d11b0a028c8ad4115860200ac3a581f102e604540be936922020f2c115c20301b24f448ad84f5092a119422441158eb61e640068089022a18e400d85fb06be14648ad4115908209e43da8603022a1df20f8c617105a0e3c06c41a595ea083c440857911c20b1c60940d987ba434406c401b81120d7c27c81f080170ffc00b800b01f60c14001817302c606e4787801b108103ee0ac86e51425005e0b68003142d002e01586d1002e0ffc12080fb000605cc0be86c509a235245b3814d0122124425a872311522244438800b02cd03ee0d28159126a286c50e90d50d8a0684324820f105a440410488d9094a24cc39182cb0dd2204200bc02b0f320c043a586d10026000c0b984d11a922d9c0488491096a22a4448887106a2002c1b187cd223a2f3c00b400b8482129c02983050b32090423c817518de045c641839901f6002c109420f9a9e0124107422594d629b43808a00842f08240be406d8c7e1824036421182e606e4695817c841f30fc1ed4209a20234ac20c8c3a83d722bc0f5420780f62aa2101d2e10d1e48aa000c0010449080600085fe83ff00049d74137800204da0fec0010cfd07ee00082de83eb000412641ed800207b2010c001004107ce000903283df000494f41e780022aba0f1c00123a5077e0009288839f000493b41c580020aea0e1c001246d07060008d0e837f000447641bd800212820dcc001241906be00092388353000492a41a580024bfa0d1c0012599066e00092b0816b000405a41978002362a0cac00112b905f60008a8882f7000426e4179800228d20bac00113e505ce0008a8282db0004538416b80022a420b3c001148d058e0008a5682c3000431b415f8002282a0acc0011441055600084468277000495891010275054631c835e829f0da427c835e829b00045418177096a2c1c24e88e9151249549b4825d187503e688e87ff100215a407c413f800237c40fe413b800228d451092b102f10116022802c825303a410b4127800228d451092b1060a0e443268e1b059208e41618883117a424c17641258006004a091c63f1a2a18243c28278824315f4327896316860dc44828484823f0e5400c406d80da2c9208ec3cb1a79046e0ec8026822b0a3406d40ff8f9215c439e844e81f30be400c40ef82b206d206cc827233103464f490d1142d00962418059046a00941f391aa8183185c18783a8817f076c8ef87a8815f0c14868809681330c046888351013a09841188c89080a32a2046c6030c1a0142045c9c31876440416585a08113055460882b68107187c22b8cd080ff0d146358c7b17ea3efc408844d060e0c2404284c308ba0eb436b882a80cf15d463d90b908fa31ac1a28fbf01e2113426180f307b615540df40518cbe4d62021c57510220c2418383350e82421a018c60304bd00b632f85b0805700040a84027876a05ca00fc30106a20274012400782b600163c88fb70719000640b8005003e001c000807f00a2010c041802714064ce4015801f006215dc002805100261e6c41d9197071e14048da8df119ba0c7c3608088804f001400f800100fe010c016802b000a007c3f18a7d00a2004c03f80310f3620ec8cb8027071e14040334083800a01fc003871b02d6) (ReplayFast.packedGroup 6 0x13e0b9808314fe25441ff868b00be018c52089ed18d601cc61f80d0809300ac005801b0106009c02d80bb009e2ccc1b383ff173a012439287011486294c2ba847d21724eac99080ed0192019c4f740c987ba076c1a98eab23be04bc212823f030e0332024c049257102ee00d802b0016020c013805b0da2129c05980bb02ea058c0ef815f035205f407187250d8a079c40881a318ea0c24061850f0d2d02ee015800b0036020c01380b300ae016c3a48571094e0d9c1ff86d1017603243928c750e02294c4f7857526f2314459c8603089617f426980f108e61a5c78780c30c72181c48987aa819306ac91189fd1fca281c32c86571086164c362888115ca0b1c3bb40b3a6ca076c02086610cca0e34178801881071e6412b83df023e44743c8862502260e3202dc3ff00360d9c005868b0056197c02f805b00c6009c041817d02ea057c0b3804d0e4a270c66b8116810731ac93780bb01660c7c1d680c90e02290c4f7808301a30cb41fd889f18bd03264fd8a07016b1c8c3628177041102ce937880f0b22180c0f089670b6e03b40598701148645e44f740b3901e20344fd807f13b9009e10f874b004e456c31487ab0f25018e32f81db224216f435a856f0ad20e348ad83df1f21016e32f8089269a18942fd401b803600fe01f816a8037006c0aa40438e960c0404e80108037002c345801b00b6018c056804280c700ac092817302ce058c0ef815903de1c8c7a88e5f009e31dc83b865902b206545b38063097e057c71c83fa80b7006c005805b016605e40ac819b01c102ce34580ad80064b7c5078a1b126a284c9bc81f31d3a20ac310869305460a7c815893f0322440c4be405b805604940b981df02b2016c03ad30702f9016e3a485710f3200443a781d30cca0bfc1c686b68037002c00d81250cbe05e40ac8305072231bc9bf8174803700ac005805f00b6006c0ca817302ce05640d4817d0d8a1c8c1828df10af215ec37f88e3044601d4599815f07063d341ec81751092064c196407580be197c3a5830100ea076c2de835d0d6a3dcc1c6407580b205d46208264803700ac005805f00b60ffc00d80658006286c4fb87011439006e005802b060201943c287ab03b2006a032c30100561d2c005904d1fae0b8c170891900b209a202fc65f26b2017c31487aa80b700ac005879900be1664345812502e6059c0ac8b6700c62ccc0af805b11723d345b1832d02e9018e3cc874b0602413400887b503a6210c1e585b280bf197c9ac874f05fe0e32027c17302ce058c0d4875302f9012639189fa808705cc0bc816702c605640cd812703de2d9c68282c90e463a7461282450cf900fe0018a22804f0c0410f915b0eb21eac0ec8761004d00760018a1b1422284c78f87531439006e8058f1f015900463cc80f88017002c0bd850b0022182400d85a48023002c285817b0c2e00442d2400b803600740b68a2b210200740b6801b14560e9c5398949001600ac5f5882b0c42000c3238a1704720f4c0248a4d24ca4eac45684a52056227436b81c8803b006c005803f008618fc00e8179026a181486a80e501ba3e3c6248e75028a2d14145401d8dee18245f5801c807f006c021800b007e006c015873500be013c004804902b1017e005801b00561334024861717d61b9451340498e6a012405c8675004500fe00d803f008711ac0b5403f803600ac00587350086013c005801b0086090401f812680871334015873516e22a4c30b8f131a0220b40ad8b4e807f08cc1b481988037006c008803b9292230c0b64011803629cc4a4816d0056002c39a800318d6285c01d8029002229b45269265187e0dc445682bf120a18e41ee80231e26043400c8b0f00860942011c15b03f2008c2a0403b82da000c03a8a1680370ffc005802b003605ac02f813501c605d401d803f1751017e00d816b07fe00ac005873525ba00240ac801102c606e40ef8450809f01940b1401b87fe002c37b801b003b00744b088c2803700ac005801b0e6a0044015873507ba185c416838f23320e140ad82b51e26043400c8b0f0087125c0ae4011974a102c1ef8515013e19d400840298e6a1f24191879905ca1dec4bf812b0dea2a7402f401b8036013a00ec6090c7e05a4420890521aa39d401481a10909006e8ca800a80232e941ef801902b60d7c2fd86c70a320582005c02b00160024008817b0066142c30b85a50a1605ec05a80970a1605ec30b8411002f0ffc08a85770b85004600b8011234e05aa008c0170016002401586d1002229ac0b68949142e28ac50083a70e4a20b430f86210c1a47ec881823903d229b43a6804904161554526893f02ee010a008c00b002e002400d81af02e605e40af84d100c6440c70b8725003a01240be81a90d8a440469583cb0c720042024c0892116053c068401b8c2e03240f94017801600ac36883ff00362a140b58a7312c2073c506926d0e4a31ac414882d054a0e3c49980171516012457a87bb120e0fec2bf852d117e3e1200dc3ff00160024015801b02da252450b82251186045200dc00b00120ffc015801b035e05cc0af84d10e4a054410b401b801600241ff802b0da2303400d8617105a0e3c15283ff0dca2cbc3688d4f002e03645288a7f140a434448389ed01c6105c05940d99a9e185c416838f054a39d41ff86e5165e4d544bf80d90b1e))) (q (q (ReplayFast.packedGroup 6 0x1c0118025060a1d240b98179033615dc16482e715ea05f43cc911d1001009600580070056006c1fb402387ee056200dc5b90ae23ee435881d9080a1eac17c874e800f002c015801b0e6a001c012802d0cca0014011402582aa001e015801b0e6a002c0128045009600b4332815b000e1e441af86030c523dac5f981bf105a1eac37a838f00bd001e0ad8665014200ac00385710f221894314838d0f560d7c027805701fe158c27f404f8e6a0bf410c87df18161bd2016c04b0e6a3c4c016804f0c520e343d5805100b60062027c02d1e26014c02287350cc2013a016cf13000e1cd42b8802d071a30bc17982fd226e06ec067402d8ae2017402b8563005901766d991470cc20954117812c8097001c0228735009619940ad805d0f220d7c3148f6b17e61eac37a81bd00bf38fc040405d83a2056c33285710b8e1acc1c683f11f6d012e39a8f130096014400c80530c520e343d5805b85e62002029cf130e6a006402281290e6a1eac264880080a3001c02287350ad2198402786290f560772027c0e903c1012e2b885c70d0200b60dd802c800f012c1f0800680971cd4789804b03b2013a025c7351e26012c027c7ab0ffe20042b786ee809718a41da87610ebd012610f915b08e1011639a865f174a102c016815b0f22150431487c90f320b5a016c735019e1452012c03f00361bdc0058025005a04940ca817902c605640cd81270722386c3268d05060a0b2420482e91106178433b889d008a05d49508cdd0dda09f2022c68b021e39740e4402d8016006c012802b0e6a00b4092817502f205641c89282805b16f402240258d1600ac1ff8027005a04940ca816302b205f40ef804902ce012c0ba804f004a057a027c0e3060a2fd49508d4518ea4424030404b824a00ac0168163004e0564024816703be05f4012815f1be238e402786030095013e6288c5908ae0602025c35303b61d8408840498e6a15c40dd8bc50032074c33286b70c520e343d58ec0805b00ac39a8ba50cbe02e45e7840b03a6042c68480ee804f1cd429283228037002c015801b005a05ec0138505040e00163cc808904ae42c42e480050031009e01684110066006c005802b010613b432d80270d8a146c02484b306f60124259808309da024c36884a7016610842ba86c515ea2ce45fb876f060e0c2428784310d2d0126041809309da197c031842101c61b14835876f04da136c0f086030c520e342c887ab0dd6203c620402d8036002c345802b0da200b4542816b12c2012451b83a70096296443e894317d620ac3018621009e2a2c362878f0eca241c57a888f114e23dc1838309010a11fc78785a3033a03dc32e893f15fe1c94109404f8f0a1b443ad8257064e42c43a684f309f6006414a90cd0cca01f41e593b70259012e005865f02d628dc1d3896117d6180c2fd808915161b149bf808d13ea2924071911900fd0126542868b0da2020c54580270d8a2834392804914b221f457a830706121eec57f804b149231dc3c1819d1981012e43e8a5902d61a2c25380b313ea3a440718b390c3e248434b87831d0d0126392808315162584345805f00c629244fa80e3009a31d43dd83bd065a04640c7867d097e12d423b8583010a2bd2016c01b06ce002c0158049009e00b4025895102e629fc5178a51074e4de4415878f27561a0c42e404b809606540bc816302fa3a7436290bf060e0c248818d050116168404887250e0a22c4114404b8d161b4402583a7173a31ac5548beb220608e428980510f6e30fc69581e90eca241c2a4846d091a1c94583888b1182228c04781c917810146529874d00ce4eac815810f12f9012e49c8a2714624de436287b71d3a42fc183830918d630fc2b383db039a1c12016c04f0092002c32f802d12a205cc53f8a2f074e012c5208beb105618843b2937f13da462c21b90de809728bc0b9808d17d500b62cc804f0092002c345805302f206a40be86c5005a059c39188410dfa11ec881806f220100b6005802b0b721d2432f910107963cb402e802d02ea014405b815f01da045c1c6823105ee012c1f540538016013c024801b06ce00ac36880530cbe4dfc635926f00b62fac554910310ba180c30f81e109b6019c36287b7187e060c695406793de1d34151893e80b7289405a8a3080a7002c024804f011a42cc5f5882d016e01cc8808d2b12720afc0cf85f4809f012400d800b00561e6412b90b10032013c0b98a2f17d6180c3c8404f801600ac3cc801b04ae42c400c818d0092013c044868b00ce05e40b181df1d3a440c248849d094a23cc478886d00a6059c0f7872321724c847a8856109621134079806902e9014e0bc800b00561e6412b90b1003202243a4805300d20fc40d1933308960792029c4a70d16090402d805302ea06fc0d18e850a1e188a033c79904ae42c4044806904ae0064332806680d3422c00c866503a204041fe406780d2019c5f54069944e27845fb80678c06031202dc57104cd013e3cc82570112197c2fd835f0c520e3427d82d7050e44748f793b28093006c1b3800b0d1600ac36883ff0106009c024895102e629fc502804f14a215d49bc93ab18d630fc1b883fb07b601a4456889f112a18cc46b81cb0292210c163805b16662904397832d049227b410280c901da3b2c06584c280b7129c05989ed16722b9422f86cb0eed) (ReplayFast.packedGroup 6 0x29c641401b813e1cd45d2885e8003001c00d817b0e6e006c20880330002001c005802b004a12cc32786f3008305ec30684b300822fdc21040418e9215c4208803300824d940ed804900b60f840d6805d09da01ec32d933b0d8a1ffc0358d4a80bb0f843a487992666092c37a846708c60b7202dd3650b8e1d242b884b30afa104400885d909da01ec2a784cf089605ec306816f23ed0096005801b082205ec0008007005600943e24045a12e05ea012c0af23ee13b43cc90b105720f84022401b804a006c003804d00b606540b9817902c6193c5a08e9d03fe21041e983d508fe1be425a8085217d009600d8007004a01360b59081146d009600d8007009a0174012818d0036001c005805b032a05e40b385771e860ee47719103031212d41ed83a300c21f9c0ba40619f7e10dc7b8405d801600942dc8106806b0d94085868c804b006c012816b146e420400340258036001c0268035004a006c003800b0d16016c0ca817902ce057c88180a5031222747a183b907b60e8c175820b081e271c0e4405b8c1a2fac027c939118500d600d8007009a00942cc801b0002001c0058035032a05e40b38ee3220602940c484b5111e174c0ba820d0aee3d0c7df83db089a0e8c0428c6e806b174c01a4025801616e401587490ae2006c0008007004a0134027836500ae135c247848b00322474492404f80b6090425386d1009e05e40ba817d0aee038c3628bf51022182c18383090b26440c77180a50d2e25942178704809f18342bb8282804b006c0038025009b05cc8408a2e804b002c1e18001004a057c3928105174e00641f7833704460b8465281c2804b00ac005800700360f0c000860d06ce2fac4fc870100b642ca00dc001000e002c345802b00362a140128a590afa013c0c68745141a1c9402e8a49166611f45798cc101da013406489f480bb15f40b585710e92183462c8bf5089627d412784f726c9013e52c857d02d62a140278a49198203b43068c511d2203540ed804906a60a62026c795009a089c7998702809f05ac3068e9102d618343a4857114b24d9402485d90a9e062a012c01b000e00040b5860d0aee2fd486889f48037001c00d802500ba013c02f8d81127a230a02fc9411185009600d83ff0002001c005868b00561b44012818d0e8a0f84022803502ea06540b3815f01c615dc5fa8fbf0c1e113463a805f0659011633581d30b7a040c89086b5036a15bc0bf8200804b006c1ff8001000e002c345802b0da200940ca817302ce1c8c2bb83b921a201640ba80e31f7e1134022815f065a013463a8117031e017e0e58063010a2282022c74b060200440be8c3b044609a2012c001000e002c0128035a4de230a012c5bd03b60ae417c86e704b60e3c82d8f9e8037002c0008367000e00ac2b88749008a06540b9801b02c6193c0128799002202c421f818d02be1ed43928f391e56030c2398035049e180c225804103450096015801b02c6193c2bb8173032a06a40be802502be1c9457a8d43090211fc43080d71091009610f80b10602456c3d581d906a210aa00dc02500350116005802b0002001c022800b07c200ac3a281d30e92426c73b838f0f0a109c21f82ff267634941ca821b08c61bd2022c045009f2544461404580361d2400884a707fe0d9c0228e770f0a181c4b18a530e0227f2022c21f01620c04688915b0f561ed408e884280371d2400d804500be015c043804f22b6106c852405f803616e43a4857109ae0fd4247820100320be408d404fa6ca076c3738404808b006c2dc821f0602344410081d90a8e046a000c03f009e011400081790722066c0b9819500c2001a027c003008b000401180068003000401f402583a615c402f4001804a002c0e983ff031a0284003868b00561b440278305000606540b98577008a059c6c08ae702c61b24362866b02fa0ee43cc806302ea16f408186b50b6a00044b38147093d018e0718fbf19060c7c22b82a107f611b444f88a903960cb410940458006074c2b8805f02c601143018c5117ee03540ba85c726ca06c41a98132808b074c2b8805f02c61d240208fb90d6e01140ba81b30f322ce41ad844b00ae134c37a8f450ba9013e027815880bf19ac2dc86b8804b00940aa4053931e05ea012c00700160094029812502d605cc0ac8b671dc6017c0bc813b014a25ba02fc17302ce36040b186030aee2fd42c8817501aa3882029c00700a605ac76c8a2280a7002c015800700a606540b9815900be05e40cd839100c310242038577060a0c7c06e8df11c0a1b2427385e080bf15dc18281730e92004457a817c80a7002c0128603000e000c029405b8f32447421f40538056008c3a4801107fe01945f780b0804b001c0128053007e016c02ec17302c636040b3405b8006286c5098d811421014e01f805b000e014c0ca817302f205640cd8305038205047718b671c36178c0a180bd0969016e1ff8025000e002c345802b00a606540b9815902ce0c142bb8ae70d8a05f41dc80110e962ccc0af8f4d02ea038c7df804d069a115c04a811680a7001c028c003009f24d44614025809e009400580070d1600fc056816303362d02027c025001600ac3a4800700220104022c045009705ac5118b5f13e901160228305000605cc0b192c502f901165098f1f12c500b62ca816a804b00fc015800b0036)) (q (ReplayFast.packedGroup 6 0x14f421080332356369c1e58762800b000c7fb80050002000c8ca80fd0682108419c802b0e6a001c04b817122d200e43e984c5092e2c3a003c005000646545d48032800b000c00091950429000e000800301be07b400281fd067e0dda002c005078e000a002c0010006037c0f68005002a0ddc0fe40058002000c19c83588007000419c8009001a000c2108341067a146c28283010056010c10f874b08261eac0e281d9179e00dc2154003801a05ec00480070a0a00ac103850902f6000c4618005012d001e006817b0012000419c800b03b6477c01580071666000c04b83dd019207542128101001e0e3c00c807b006220ba007c0010672076c8ef800b07ba03242128101076a006488e81ea800f000419c80090056001c00684b3082215d4007809700224c1c27640118e924d947dd8010801f0024015800d000e0104059400d8012000410a833f00160c0419c802b043e04dc1ee88cc80170c0448c847103b62f3c01b874b00550026003800b02f6142c2598009166a1082004c00b02f604f4003800b0c6212cc20886f30056001c00586310a161044019817b0002003400480970262185c00b400d894e0ffc368810f006605ec12080a9069e088c46288e70e6630ec27680a306ed002e0038001002a0d14015800b13ca27a44fa89ed0002003499580f4801b1914000834502ea08543a583010f3202aa005c001000e00540068013001e0d1400583dd003a006c0dc816302e6059c0ef8bfe803b29342c08a6b147a29b45958d528037006c2008a508037185c0108757173a20b4136831718a216442cb8a53147230b4405857908ae083c3bb84d11ad1004e0158799001a000400a82150e960c0400d8362801b0004003801500560034009800f82d62a14539887d001e2a2a009c001000e0054015800d0422000410a85f7002a02a4116802b0bf2001c006829300aa1d2c00983dd00420e14128915b02b611840ae4013800e004c0018a1a802700040018a17143a48cc007c0c115e90036006816b004a00fa006c799042a1d2c1808c8f00aa02a42fc800f02da05cc0068367003a181400b400d8eb608b44d3800d0025003e0078025803a00865ce88c2803b0f743cc811f0037363c88e400f87fe003a009c3730baa01f427d84c50ecd003e00180fb142d002e00e81b902c605cc0b386fb018d001e0008007001e16ac0008339017e10841a0851b06020274015874b043e002c02c8be31ad6038c202801900fa01142b4838d1225003e0008339000e0cfc05f8215060202741a28175125a00ac3a5821f001601645f18d6b080a006403e88c30ad218a4489400b8ae216e4058801b01321bc40fb4007800e00ac00584210092000421083410a360cf4282850b02f600847448556801700ac00380010016003c285817b21a23b4404b400b8672002c007c1fb0a09002e01990d10016025c0078ba8801704148688311012d001e0038001002a004c10a830100561d2c1a289f513d2048c0ba400780020ce40158013042a005418080250e96001c02c846f17c60da42d785b102164982003c001002a085419c8301004a006c003810b0212002c27a868f0031009611693bc800f001c1b485b680430f74115401b8916123c5e793d08027000400a90d1020a001c0158339042a003c01d801302d605cc69387b70019004e000801507fe000c0368a22801f0bd4180874b020a0da42db8dfb179e154424a854310061eac0a980d2800f00544d582148003003c003802f0001001e009800101be006c000800f043a001c00040138002003c3348b150002008406f817d00260e92010c00102ca001e00383f70749003e003800101be0e94015800f0fa22c3c23980250042058c806816c804300841104025801e470c000401b874a058c0be81730afa1b1409f400f8002001c007401382e61b142bb813e801f037c0f683a5044207d40be809b02b1001e0008ff700020e94007857701be07b4003817300ea0562003c3c701be07b400383a4801f00f4000400b89163592003c0031706285c50e8a130c76075a000c00b0002006c003804d0dee00ac009816312c6003c6a14013809e0e9c02f8aa90ca22e6432782ad0241002e00d802b00021cd4003800b003e008c01281d307ce009c256801300521b1c10085270ade148c35c81e503623422014c1d31f3e179c0d6934c804f00ac00580010036008c01283e7003e015c39a85710ac6004c01487db1a1200e44819199110a4d32009c00b0056000400f80230036001c013804b0026014c2bb8051032a058c0be807102bd009639a8f1322ea3c0c58784ad0032125c2a791710d621ae43ff81850f55008e00f81db06a6477c01180a102e1008e39a8f1300321c4458785690476125c3ff84c50f56039c14c401b8056002c000802500b6006c0168035004500b6015800100b6008c1f88046804700ac0058001000e009402d801b0e6a19ac5538023005a2f241b2806100ba1e145dc817902ea0c1490f406182160cca02ec02d06ca042c11d8331250a03ac03c807708d2086c37a402d805a2dc43da899b1085016e05c802a8093434c0bd40258016001c000802b017219ac0e98735174a00941ef8bc9021634240ab4025805602e439a80250f5619ac0e983e702162f24684814b0369009601580b90e6a01442bb8159060a006c0ba80e30b26) (ReplayFast.packedGroup 2 0x100061bdc00280070a0a0fcc29c833d0f6a1f44789851b0a7a108401991ab07e2193404b400780020cfc002c0050006000400f80fd000e0d0c387400780060014011802a800b000c37b8001000a005428283f306760cf43e88f130a36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h44 h56 h58 h59 h61 h64 h91 h106 h120 h122 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u27 := (R u91 Z1322 91)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u120 Z2907 120) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4040,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1590,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z4155,Z1034,Z1034⟩,Z1763,Z2430⟩,⟨⟨(R u91 Z506 91),Z3757,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u120 Z1207 120),Z1905,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3959,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,(R u57 Z2080 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u122 Z3094 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u90 90),Z4088,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1634,(R u42 Z2348 42)⟩,⟨⟨(R u71 Z312 71),Z3471,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),Z1796,Z2465⟩,⟨⟨Z560,Z3897,Z560,Z560⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u70 Z1947 70),Z2651⟩,⟨⟨(R u71 Z714 71),Z3977,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4107,Z951,Z951⟩,(R Z1661 u161 161),Z2386⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1830,(R u57 Z2496 57)⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,(R u26 Z1389 26),(R u71 Z1988 71),Z2681⟩,⟨⟨Z752,Z3999,Z752,Z752⟩,(R Z1528 u90 90),Z2258,Z2823⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4135,Z998,Z998⟩,Z1720,Z2410⟩,⟨⟨(R u42 Z434 42),Z3661,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1155 71),Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z628 u69 69),Z3937,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1420,(R Z2035 u56 56),Z2704⟩,⟨⟨Z789,Z4019,Z789,Z789⟩,Z1563,Z2283,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u120 Z2911 120) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z854 26),Z4045,(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R Z1610 u64 64) u160 160),Z2332⟩,⟨⟨(R u7 Z294 7),Z3390,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,Z1773,Z2434⟩,⟨⟨(R u91 Z516 91),Z3800,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1918 6),Z2627⟩,⟨⟨(R u70 Z677 70),Z3963,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R u42 Z2124 42),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z919 u27 27),Z4093,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1638 u128 128),Z2359⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1086 70),Z1800,Z2472⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,(R u91 Z1354 91),Z1952,Z2661⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1496,Z2201,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u148 148),Z4112,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1687 u105 105) u113 113),Z2390⟩,⟨⟨(R u1 Z386 1),Z3606,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1126 7),Z1839,(R u57 Z2503 57)⟩,⟨⟨(R Z604 u5 5),Z3923,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1393,(R u71 Z1997 71),(R u120 Z2685 120)⟩,⟨⟨Z761,Z4003,Z761,Z761⟩,(R Z1533 u90 90),Z2268,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4140,Z1002,Z1002⟩,(R Z1741 u106 106),Z2414⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3670,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1168,Z1879,(R u122 Z2582 122)⟩,⟨⟨(R u6 Z641 6),Z3941,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,(R u120 Z2045 120),Z2712⟩,⟨⟨(R u1 Z795 1),Z4024,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1567 91),(R (R Z2300 u61 61) u173 173),Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z863 26),Z4078,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1614,Z2337⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3427,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1778,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,Z3817,Z528,Z528⟩,(R u26 Z1274 26),(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3967,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1482 26),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z929 91),Z4097,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3505,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1095 70),(R (R Z1820 u44 44) u164 164),(R Z2482 u128 128)⟩,⟨⟨Z575,Z3905,Z575,Z575⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u7 Z1967 7),(R Z2672 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3989,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1505,(R (R Z2219 u105 105) u123 123),(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3260 u123 123) u125 125) u128 128),Z163,Z163⟩,⟨(R Z977 u148 148),Z4126,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u42 Z1698 42),Z2395⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1847,Z2541⟩,⟨⟨Z612,Z3927,Z612,Z612⟩,(R u91 Z1406 91),(R u71 Z2003 71),(R u120 Z2690 120)⟩,⟨⟨Z772,Z4009,Z772,Z772⟩,Z1538,(R Z2272 u106 106),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3353,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1008,Z4145,Z1008,Z1008⟩,(R Z1745 u106 106),Z2419⟩,⟨⟨Z478,Z3696,Z478,Z478⟩,Z1191,Z1884,Z2586⟩,⟨⟨(R u6 Z648 6),Z3945,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1440,(R u120 Z2054 120),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z804 1),Z4029,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1572 91),Z2306,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4083,Z884,Z884⟩,Z1621,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1067 6),Z1786,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3854,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u26 Z1283 26),(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3973,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1486 26),Z2170,(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z88,Z3204,Z88,Z88⟩,⟨Z937,Z4103,Z937,Z937⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z368,Z3522,Z368,Z368⟩,(R u70 Z1102 70),Z1826,(R Z2486 u128 128)⟩,⟨⟨Z579,Z3913,Z579,Z579⟩,Z1375,(R u7 Z1974 7),Z2677⟩,⟨⟨Z745,Z3995,Z745,Z745⟩,Z1516,Z2254,Z2818⟩⟩,⟨⟨⟨Z189,Z3317,Z189,Z189⟩,⟨Z986,Z4131,Z986,Z986⟩,Z1705,Z2401⟩,⟨⟨(R u42 Z425 42),Z3642,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1148 71),Z1851,Z2560⟩,⟨⟨Z619,Z3933,Z619,Z619⟩,(R u91 Z1410 91),Z2012,Z2697⟩,⟨⟨Z781,Z4013,Z781,Z781⟩,Z1550,Z2276,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4150,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1751,Z2424⟩,⟨⟨(R Z499 u27 27),Z3753,(R Z499 u27 27),(R Z499 u27 27)⟩,(R u120 Z1198 120),Z1892,Z2606⟩,⟨⟨(R u70 Z661 70),Z3953,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u42 Z2072 42) 57),Z2742⟩,⟨⟨(R Z814 u145 145),Z4035,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u91 Z1578 91),(R Z2324 u105 105),(R u120 Z2898 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2908 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z4041,Z845,Z845⟩,Z1595,Z2329⟩,⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,Z1768,Z2431⟩,⟨⟨Z507,Z3769,Z507,Z507⟩,Z1210,(R u6 Z1909 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3960,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,(R u57 Z2081 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3103 u123 123) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4089,Z898,Z898⟩,(R Z1635 u128 128),Z2353⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1076 6),Z1797,Z2466⟩,⟨⟨Z562,Z3898,Z562,Z562⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u70 Z1949 70),Z2655⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1492 26),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4108,Z958,Z958⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨(R u1 Z379 1),Z3583,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1832,(R u57 Z2497 57)⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,(R u26 Z1390 26),(R u71 Z1991 71),Z2682⟩,⟨⟨Z755,Z4000,Z755,Z755⟩,(R Z1529 u90 90),Z2259,Z2824⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3322,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z999,Z4137,Z999,Z999⟩,Z1722,Z2411⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3663,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u71 Z1156 71),(R Z1874 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z633,Z3938,Z633,Z633⟩,Z1421,Z2038,Z2706⟩,⟨⟨Z790,Z4020,Z790,Z790⟩,Z1564,Z2289,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2926 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z856 26),Z4046,(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R Z1611 u64 64) u160 160),(R u42 Z2334 42)⟩,⟨⟨(R u7 Z295 7),Z3422,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,Z1774,Z2435⟩,⟨⟨(R u91 Z519 91),Z3810,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1234 57),(R u6 Z1920 6),Z2630⟩,⟨⟨(R u70 Z679 70),Z3964,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2126 42),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z924 u27 27),Z4094,(R Z924 u27 27),(R Z924 u27 27)⟩,(R Z1639 u128 128),Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3498,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1089 70),Z1805,Z2474⟩,⟨⟨Z570,Z3902,Z570,Z570⟩,(R u91 Z1356 91),Z1958,Z2662⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1497,Z2203,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z141,Z3257,Z141,Z141⟩,⟨(R Z974 u148 148),Z4123,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1693,Z2392⟩,⟨⟨(R Z391 u137 137),Z3609,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1127 7),Z1841,(R u57 Z2505 57)⟩,⟨⟨Z607,Z3924,Z607,Z607⟩,Z1394,(R u71 Z1999 71),(R u120 Z2686 120)⟩,⟨⟨Z763,Z4004,Z763,Z763⟩,Z1534,Z2269,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4141,Z1003,Z1003⟩,Z1742,Z2415⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3689,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1174,Z1880,Z2583⟩,⟨⟨(R u6 Z642 6),Z3942,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1431,Z2048,Z2713⟩,⟨⟨(R u1 Z798 1),Z4025,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1569,(R (R Z2301 u61 61) u173 173),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z4080,Z868,Z868⟩,Z1615,Z2339⟩,⟨⟨(R u71 Z301 71),Z3430,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1053 u69 69),Z1780,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z532,Z3818,Z532,Z532⟩,(R u26 Z1275 26),(R u6 Z1925 6),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z695 7),Z3968,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1483,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3201 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4099,Z931,Z931⟩,(R u1 Z1649 1),(R Z2377 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1097 70),(R (R Z1823 u44 44) u164 164),Z2483⟩,⟨⟨Z576,Z3906,Z576,Z576⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u7 Z1968 7),(R Z2673 u56 56)⟩,⟨⟨(R u71 Z732 71),Z3990,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,(R (R Z2220 u105 105) u123 123),Z2804⟩⟩,⟨⟨⟨Z164,(R (R Z3261 u125 125) u128 128),Z164,Z164⟩,⟨Z982,Z4127,Z982,Z982⟩,Z1699,Z2396⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3632,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),Z1848,Z2547⟩,⟨⟨Z613,Z3928,Z613,Z613⟩,(R u91 Z1407 91),(R u71 Z2004 71),(R u120 Z2691 120)⟩,⟨⟨Z775,Z4010,Z775,Z775⟩,Z1543,(R Z2273 u106 106),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z4146,Z1013,Z1013⟩,Z1746,Z2420⟩,⟨⟨Z481,Z3746,Z481,Z481⟩,(R u120 Z1193 120),Z1886,(R u122 Z2587 122)⟩,⟨⟨(R u6 Z650 6),Z3946,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1442,Z2059,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z4030,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1573 91),Z2311,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u90 90),Z4084,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1624,Z2343⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1069 6),Z1789,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3866,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u26 Z1286 26),(R u70 Z1941 70),Z2647⟩,⟨⟨(R u7 Z703 7),Z3974,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1487 26),Z2181,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3208 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z939 91),Z4104,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),Z1827,(R Z2487 u128 128)⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,(R u26 Z1386 26),(R u7 Z1976 7),(R u120 Z2678 120)⟩,⟨⟨Z746,Z3996,Z746,Z746⟩,Z1517,Z2255,Z2819⟩⟩,⟨⟨⟨Z190,Z3318,Z190,Z190⟩,⟨Z992,Z4132,Z992,Z992⟩,(R u42 Z1707 42),Z2404⟩,⟨⟨(R u42 Z428 42),Z3644,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1150 71),Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,(R u91 Z1411 91),Z2016,Z2700⟩,⟨⟨Z784,Z4014,Z784,Z784⟩,(R Z1555 u27 27),Z2277,Z2843⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4151,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1752,Z2425⟩,⟨⟨(R Z500 u27 27),Z3754,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1200,Z1895,Z2613⟩,⟨⟨(R u70 Z664 70),Z3954,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u61 61) u157 157),(R u57 (R u42 Z2074 42) 57),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4036,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1579 91),(R (R Z2325 u105 105) u125 125),(R u120 Z2901 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u120 Z2909 120) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z847 26),Z4042,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1601,(R u42 Z2330 42)⟩,⟨⟨(R u7 Z292 7),Z3386,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1037,Z4157,Z1037,Z1037⟩,Z1769,Z2432⟩,⟨⟨(R u91 Z510 91),Z3773,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1912 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3961,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2083 57),Z2753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4090,Z902,Z902⟩,(R Z1636 u128 128),Z2357⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1077 6),Z1798,Z2468⟩,⟨⟨Z563,Z3899,Z563,Z563⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1950 70),Z2656⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1493 26),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z4110,Z963,Z963⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨(R u1 Z382 1),Z3585,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),Z1833,(R u57 Z2499 57)⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1391 26),(R u71 Z1993 71),Z2683⟩,⟨⟨Z758,Z4001,Z758,Z758⟩,(R Z1530 u90 90),Z2266,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3323,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4138,Z1000,Z1000⟩,Z1725,Z2412⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3665,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1158,(R Z1875 u5 5),(R u122 Z2578 122)⟩,⟨⟨(R u6 Z635 6),Z3939,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1427 u90 90),Z2042,Z2707⟩,⟨⟨Z791,Z4022,Z791,Z791⟩,(R u91 Z1565 91),(R (R Z2297 u61 61) u173 173),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2927 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z4047,Z858,Z858⟩,(R (R Z1612 u64 64) u160 160),(R u42 Z2335 42)⟩,⟨⟨(R u7 Z296 7),Z3424,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,Z1775,Z2437⟩,⟨⟨Z522,Z3811,Z522,Z522⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2639⟩,⟨⟨Z686,Z3965,Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2135 42),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z926 91),Z4095,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1640,Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3500,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1091 70),Z1806,Z2476⟩,⟨⟨Z572,Z3903,Z572,Z572⟩,(R u91 Z1365 91),(R u7 Z1962 7),Z2663⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1499 26),Z2214,(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3258 u123 123) u125 125) u128 128),Z161,Z161⟩,⟨(R Z975 u148 148),Z4124,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u42 Z1695 42),Z2393⟩,⟨⟨(R u65 Z396 65),Z3610,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1842,(R u57 Z2506 57)⟩,⟨⟨Z609,Z3925,Z609,Z609⟩,Z1395,(R u71 Z2000 71),Z2688⟩,⟨⟨Z769,Z4005,Z769,Z769⟩,Z1536,(R Z2270 u106 106),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3351,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4142,Z1004,Z1004⟩,(R Z1743 u106 106),Z2416⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,(R Z1186 u56 56),Z1881,(R u122 Z2584 122)⟩,⟨⟨(R u6 Z644 6),Z3943,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,(R u120 Z2049 120),Z2719⟩,⟨⟨(R u1 Z800 1),Z4026,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1570,(R (R Z2302 u61 61) u173 173),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z4081,Z872,Z872⟩,Z1616,(R u42 Z2340 42)⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1057,Z1783,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z538,Z3823,Z538,Z538⟩,(R u26 Z1277 26),(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3969,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1484,(R (R (R u42 Z2142 42) u58 58) u170 170),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3202 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z933 91),Z4100,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1650 1),(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1099 70),(R (R Z1824 u44 44) u164 164),(R Z2484 u128 128)⟩,⟨⟨Z577,Z3911,Z577,Z577⟩,(R (R u91 Z1373 91) u123 123),(R u7 Z1971 7),(R u120 Z2674 120)⟩,⟨⟨Z735,Z3991,Z735,Z735⟩,Z1510,(R Z2221 u123 123),Z2806⟩⟩,⟨⟨⟨Z187,(R (R Z3262 u123 123) u128 128),Z187,Z187⟩,⟨Z983,Z4129,Z983,Z983⟩,(R u42 Z1701 42),Z2398⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,(R u71 Z1144 71),Z1849,Z2548⟩,⟨⟨Z616,Z3929,Z616,Z616⟩,(R u91 Z1408 91),Z2005,(R u120 Z2692 120)⟩,⟨⟨Z777,Z4011,Z777,Z777⟩,Z1544,Z2274,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3373,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4147,Z1019,Z1019⟩,Z1748,Z2421⟩,⟨⟨Z487,Z3749,Z487,Z487⟩,Z1194,Z1889,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z651 6),Z3951,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u42 Z2067 42) 57),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z808 1),Z4031,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1575,Z2317,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3092 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u90 90),Z4085,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1625,Z2345⟩,⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1071 6),Z1794,Z2462⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3868,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u70 Z1944 70),Z2649⟩,⟨⟨(R u7 Z704 7),Z3975,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1488 26),Z2188,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z942 91),Z4105,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1658 1),Z2384⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1105,Z1828,(R u57 Z2490 57)⟩,⟨⟨Z586,Z3915,Z586,Z586⟩,(R u26 Z1387 26),(R u7 Z1977 7),(R u120 Z2679 120)⟩,⟨⟨Z749,Z3997,Z749,Z749⟩,Z1522,Z2256,Z2820⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z994,Z4133,Z994,Z994⟩,(R u42 Z1710 42),Z2406⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3645,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1152 71),Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z625,Z3935,Z625,Z625⟩,Z1418,Z2022,Z2701⟩,⟨⟨Z786,Z4015,Z786,Z786⟩,(R u91 Z1561 91),Z2278,Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z4152,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1754,Z2427⟩,⟨⟨(R u91 Z503 91),Z3755,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u120 Z1202 120),(R Z1900 u69 69),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3955,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2076 57),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4038,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1584,(R Z2326 u125 125),(R u120 Z2904 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u120 Z2910 120) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z4043,Z849,Z849⟩,(R (R Z1609 u64 64) u160 160),Z2331⟩,⟨⟨(R u7 Z293 7),Z3388,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1039,Z4159,Z1039,Z1039⟩,Z1772,Z2433⟩,⟨⟨Z513,Z3797,Z513,Z513⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1915 6),Z2626⟩,⟨⟨(R u70 Z676 70),Z3962,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2122 42),Z2758⟩⟩,⟨⟨⟨Z35,Z3178,Z35,Z35⟩,⟨Z905,Z4092,Z905,Z905⟩,(R Z1637 u128 128),Z2358⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,(R Z1079 u150 150),Z1799,Z2470⟩,⟨⟨Z567,Z3900,Z567,Z567⟩,(R u91 Z1353 91),(R u70 Z1951 70),Z2657⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1494 26),(R (R Z2196 u59 59) u171 171),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z972 u148 148),Z4111,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨(R u1 Z383 1),Z3602,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1124 7),Z1837,(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1392,(R u71 Z1994 71),(R u120 Z2684 120)⟩,⟨⟨Z760,Z4002,Z760,Z760⟩,(R Z1532 u90 90),Z2267,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3325,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4139,Z1001,Z1001⟩,Z1731,Z2413⟩,⟨⟨Z448,Z3666,Z448,Z448⟩,Z1163,(R Z1876 u5 5),(R u122 Z2581 122)⟩,⟨⟨(R u6 Z638 6),Z3940,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R u120 Z2043 120),Z2710⟩,⟨⟨Z792,Z4023,Z792,Z792⟩,(R u91 Z1566 91),(R (R Z2299 u61 61) u173 173),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2928 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z860 26),Z4077,(R u26 Z860 26),(R u26 Z860 26)⟩,(R (R Z1613 u64 64) u160 160),(R u42 Z2336 42)⟩,⟨⟨(R u7 Z297 7),Z3425,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4166,Z1048,Z1048⟩,Z1777,Z2439⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,(R u26 Z1272 26),(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3966,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4096,Z928,Z928⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3501,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1093 70),Z1812,Z2479⟩,⟨⟨Z574,Z3904,Z574,Z574⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u7 Z1965 7),Z2667⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1500 26),(R (R Z2217 u105 105) u123 123),(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z162,(R (R (R Z3259 u123 123) u125 125) u128 128),Z162,Z162⟩,⟨(R Z976 u148 148),Z4125,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1696,Z2394⟩,⟨⟨(R u65 Z399 65),Z3611,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1846,Z2511⟩,⟨⟨Z610,Z3926,Z610,Z610⟩,(R Z1400 u27 27),(R u71 Z2002 71),Z2689⟩,⟨⟨Z771,Z4006,Z771,Z771⟩,Z1537,(R Z2271 u106 106),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3352,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1005,Z4144,Z1005,Z1005⟩,(R Z1744 u106 106),Z2418⟩,⟨⟨Z475,Z3694,Z475,Z475⟩,(R Z1187 u56 56),Z1883,(R u122 Z2585 122)⟩,⟨⟨(R u6 Z647 6),Z3944,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1439,(R u120 Z2051 120),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1571 91),Z2304,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4082,Z875,Z875⟩,Z1618,(R u42 Z2341 42)⟩,⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1063 6),Z1784,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3824,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u26 Z1281 26),(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3970,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1485,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3203 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z935 91),Z4101,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1653 1),(R Z2381 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1100 70),(R (R Z1825 u44 44) u164 164),(R Z2485 u128 128)⟩,⟨⟨Z578,Z3912,Z578,Z578⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u7 Z1973 7),Z2676⟩,⟨⟨Z739,Z3992,Z739,Z739⟩,Z1511,(R (R Z2222 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨Z188,(R (R Z3263 u123 123) u125 125),Z188,Z188⟩,⟨Z984,Z4130,Z984,Z984⟩,(R u42 Z1704 42),Z2399⟩,⟨⟨(R u26 Z424 26),Z3641,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1146 71),Z1850,Z2551⟩,⟨⟨Z618,Z3930,Z618,Z618⟩,(R u91 Z1409 91),Z2011,Z2693⟩,⟨⟨Z778,Z4012,Z778,Z778⟩,Z1549,(R Z2275 u106 106),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4148,Z1022,Z1022⟩,Z1749,Z2422⟩,⟨⟨(R Z495 u27 27),Z3750,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u120 Z1196 120),Z1890,Z2594⟩,⟨⟨(R u6 Z653 6),Z3952,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u42 Z2070 42) 57),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z811 1),Z4034,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1576,(R (R Z2323 u105 105) u125 125),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3093 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z896 u90 90),Z4087,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1627,(R u42 Z2346 42)⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),Z1795,Z2463⟩,⟨⟨Z559,Z3896,Z559,Z559⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1946 70),Z2650⟩,⟨⟨(R u7 Z706 7),Z3976,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4106,Z947,Z947⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1110,Z1829,(R u57 Z2493 57)⟩,⟨⟨Z590,Z3916,Z590,Z590⟩,(R u26 Z1388 26),(R u7 Z1978 7),(R u120 Z2680 120)⟩,⟨⟨Z751,Z3998,Z751,Z751⟩,Z1523,Z2257,Z2821⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z995,Z4134,Z995,Z995⟩,Z1716,Z2409⟩,⟨⟨(R u26 Z433 26),Z3651,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1153 71),Z1866,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3936,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,(R Z2034 u56 56),Z2703⟩,⟨⟨Z787,Z4018,Z787,Z787⟩,Z1562,Z2280,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4153,Z1032,Z1032⟩,Z1760,Z2429⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,(R u120 Z1204 120),(R Z1901 u69 69),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3956,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R u57 Z2078 57),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z4039,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1587,(R (R Z2327 u105 105) u125 125),(R (R u120 Z2906 120) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
