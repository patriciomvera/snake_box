import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507057873125) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 3252619) (lf 15369347237) (lf 15369347237)) (lf 16980091067) (lf 6107586579)) (node (node (lf 1433735) (lf 9372022478413690945710) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 17046683655) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744829) (lf 14832853197)) (node (node (lf 252219172996677640) (lf 69826371108926) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 486445941139456036)) (node (node (lf 2080595991) (lf 3277083) (lf 2080595991) (lf 2080595991)) (lf 1107989974287310998) (lf 7315497035) (lf 7584161865))) (node (node (node (lf 73733) (lf 9298240007368016167116) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 12214902838) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211759) (lf 120960776290452)) (node (node (lf 1543675923) (lf 132507191877809) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 8523604047)) (node (node (lf 1269787) (lf 141304359002353) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 128656283091016) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 1044961022799544484)) (node (node (lf 14966841503) (lf 3309867) (lf 14966841503) (lf 14966841503)) (lf 12416639145) (lf 15906611405) (lf 1049465172316979368))) (node (node (node (lf 1630343) (lf 69826438324327) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 16107217008) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 51133398278219)) (node (node (lf 10268876947) (lf 6577340466) (lf 10268876947) (lf 10268876947)) (node (lf 11879686315) (lf 119856968712216) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 6376104017)) (node (node (lf 120409073868947) (lf 3293443) (lf 120409073868947) (lf 120409073868947)) (node (lf 11289668611578869858322) (lf 131956831289446) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 8560262142083443769540) (lf 135805726957799)) (node (node (lf 864779649611399312) (lf 3277119) (lf 864779649611399312) (lf 864779649611399312)) (lf 34638576115755) (lf 16040730831) (lf 131407546245291))) (node (node (node (lf 1286289) (lf 132507192058063) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 12885426183) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751548590) (lf 122610245001371)) (node (node (lf 3691175955) (lf 141304224653533) (lf 3691175955) (lf 3691175955)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 13758963909) (lf 7181459523)) (node (node (lf 10805813403) (lf 3211535) (lf 10805813403) (lf 10805813403)) (lf 34638307581975) (lf 129206509478091) (lf 62129454243941)) (node (node (lf 1017906985415508131) (lf 3178833) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1548349) (lf 7583965257) (lf 62129722712141)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127639781) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 1105925) (lf 30239321546787) (lf 30239321546787)) (lf 12953559197) (lf 14698569923)) (node (node (lf 1695919) (lf 62129856716849) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 11275477032) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744817) (lf 139103053766813)) (node (node (lf 119307280507017) (lf 141304358887647) (lf 119307280507017) (lf 119307280507017)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (lf 1035937878814244998) (lf 130307766132963)) (node (node (lf 6375596055) (lf 3195173) (lf 6375596055) (lf 6375596055)) (lf 35737953558569) (lf 6241755205) (lf 132506789404901))) (node (node (node (lf 1122437) (lf 9298226494919463764140) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 12885991488) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956063) (lf 6376022087)) (node (node (lf 5570224147) (lf 141303419314385) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 15704662122) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 6376087583)) (node (node (lf 50031738707987) (lf 141304291885296) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614601) (lf 61029808365639)) (node (node (lf 2214846489) (lf 3244337) (lf 2214846489) (lf 2214846489)) (lf 101717107875993) (lf 5436465223) (lf 61030211084363))) (node (node (node (lf 79791760533807327459983364) (lf 69826438324271) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174991453258285064) (lf 17046741118) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691372703) (lf 423388948615282714)) (node (node (lf 10537345173) (lf 16510632146) (lf 10537345173) (lf 10537345173)) (node (lf 11879686309) (lf 131951596797976) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 6308986960)) (node (node (lf 981886983818403986) (lf 3178761) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12684927125) (lf 138554169589866) (lf 12684927125) (lf 12684927125)) (lf 8560262142083443769480) (lf 131407143526599)) (node (node (lf 3422855203) (lf 3195205) (lf 3422855203) (lf 3422855203)) (lf 279256166205571098) (lf 14966972615) (lf 131407411962059))) (node (node (node (lf 1417349) (lf 140203773485287) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 14630469639) (lf 128104447385737) (lf 128104447385737)) (lf 9371806279240076607646) (lf 999920078253801626)) (node (node (lf 100615582834835) (lf 140754468831452) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (lf 8412634141899923931268) (lf 15369789635)) (node (node (lf 10805813397) (lf 3326223) (lf 10805813397) (lf 10805813397)) (lf 279253966913847318) (lf 120410416439491) (lf 7584161895)) (node (node (lf 10773096719422698307588) (lf 3277149) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 68723570860077) (lf 132505178595529) (lf 59930565189677)))) (node (node (node (node (lf 1204359) (lf 139104127639725) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 1187845) (lf 56628540153895) (lf 56628540153895)) (lf 16980091053) (lf 14832787653)) (node (node (lf 270353) (lf 508967238012370992) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 12483436602) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 1826911)) (node (node (lf 119307817394325) (lf 140204310388927) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446953) (lf 126456722931776) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453701) (lf 130307497681061)) (node (node (lf 10805829783) (lf 3162407) (lf 10805829783) (lf 10805829783)) (lf 3825655849) (lf 13758980293) (lf 132506789404841))) (node (node (node (lf 1105927) (lf 69826572574827) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 14630821978) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705583) (lf 6308905030)) (node (node (lf 10403094675) (lf 9445818464107210014896) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 16912621692) (lf 7315234859) (lf 7315234859)) (lf 5570650179) (lf 8523603999)) (node (node (lf 102815008792731) (lf 3162371) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 138553095848026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 495453140528414758)) (node (node (lf 4362346525) (lf 3277107) (lf 4362346525) (lf 4362346525)) (lf 106115288604825) (lf 6375989323) (lf 59930564976683))) (node (node (node (lf 7379382255801213173892) (lf 110621361578709332567638062) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 1187975) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 122610379350227)) (node (node (lf 1237015) (lf 139654554501302) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 102265856147496) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 1859683)) (node (node (lf 4093878299) (lf 3326217) (lf 4093878299) (lf 4093878299)) (node (lf 12349374612) (lf 139654889193596) (lf 12349374612) (lf 12349374612)) (lf 50033081278531) (lf 135805189808295)) (node (node (lf 6644129827) (lf 3162439) (lf 6644129827) (lf 6644129827)) (lf 105016045559963) (lf 1712209) (lf 1071986469458690250))) (node (node (node (lf 1679533) (lf 140203773485231) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 15435874311) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 6241869901)) (node (node (lf 819738705199775878) (lf 139104060407996) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819243183) (lf 128655075131446) (lf 12819243183) (lf 12819243183)) (lf 5302198343) (lf 15504007331)) (node (node (lf 14832345237) (lf 3277077) (lf 14832345237) (lf 14832345237)) (lf 135802505339063) (lf 981897982156300482) (lf 7047274537)) (node (node (lf 11342749859) (lf 3244397) (lf 11342749859) (lf 11342749859)) (lf 11658630518499585654812) (lf 1080978823360086160) (lf 62129722662989)))) (node (node (node (node (lf 1597587) (lf 139104396091597) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 10201636888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244535) (lf 14832836757)) (node (node (lf 1319057) (lf 141303419363561) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 13422960712) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 6376087583)) (node (node (lf 7969822190145161576596) (lf 1153061708850118846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318524526761) (lf 139650862661696) (lf 97318524526761) (lf 97318524526761)) (lf 468418346611163204) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (lf 4362543129) (lf 14832771277) (lf 128108474212521))) (node (node (node (lf 581639) (lf 62129856897103) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 15436128358) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96111964126363120197550110) (lf 14564270233)) (node (node (lf 945840594210685075) (lf 9445818463007429755056) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 122610177917086)) (node (node (lf 120409073885339) (lf 3227907) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405347) (lf 131956697071716) (lf 3691405347) (lf 3691405347)) (lf 119310502109321) (lf 495452590436827174)) (node (node (lf 106113677893785) (lf 3277113) (lf 106113677893785) (lf 106113677893785)) (lf 34638710399019) (lf 7449862223) (lf 495455339819909162))) (node (node (node (lf 368669) (lf 140203907735787) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 12214255623) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866527) (lf 121510733439131)) (node (node (lf 2080579607) (lf 8389492796) (lf 2080579607) (lf 2080579607)) (node (lf 3288719403) (lf 125355600674856) (lf 3288719403) (lf 3288719403)) (lf 13490495683) (lf 6778806307)) (node (node (lf 6241394717) (lf 3260685) (lf 6241394717) (lf 6241394717)) (lf 31339772796951) (lf 12175328513094859710530) (lf 9076843046387410583718)) (node (node (lf 15235063971) (lf 3162443) (lf 15235063971) (lf 15235063971)) (lf 104466222637210) (lf 7583965263) (lf 1071985919098699946))) (node (node (node (lf 1302673) (lf 9372026984762366017710) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 16107044871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064398032928) (lf 68725718605853)) (node (node (lf 18143619768329) (lf 8523726910) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (lf 6912794691) (lf 1876069)) (node (node (lf 2214846491) (lf 3277079) (lf 2214846491) (lf 2214846491)) (lf 105015642742935) (lf 1679437) (lf 62129454227497)) (node (node (lf 15369281699) (lf 3244399) (lf 15369281699) (lf 15369281699)) (lf 106115557187741) (lf 745555) (lf 68726792429645))))) (node (node (node (node (node (lf 286739) (lf 139104396091627) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 3187075) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 1794259)) (node (node (lf 1695879) (lf 1974385) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 17046757502) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 16980353243)) (node (node (lf 88520954929301) (lf 141304358953199) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 468429893160960036)) (node (node (lf 4228112411) (lf 3211553) (lf 4228112411) (lf 4228112411)) (lf 1107986675685179542) (lf 5436448837) (lf 7584161833))) (node (node (node (lf 172037) (lf 9298240007368016167084) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 12482723845) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211743) (lf 118761350267028)) (node (node (lf 1812111379) (lf 141303419347177) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 15435874321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 8523603999)) (node (node (lf 17044376608787) (lf 141304359002305) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607919) (lf 131954818023496) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 1062975421309026468)) (node (node (lf 8191210140627843104918) (lf 3326251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416639129) (lf 8707854109071898132676) (lf 1080992019110232232))) (node (node (node (lf 1122313) (lf 61030076833871) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 16912449541) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 51133398278171)) (node (node (lf 10537312403) (lf 2023651) (lf 10537312403) (lf 10537312403)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 6376103969)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685090981) (lf 138553901154406) (lf 12685090981) (lf 12685090981)) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 1335331) (lf 3309887) (lf 1335331) (lf 1335331)) (lf 34638576115739) (lf 13893198023) (lf 130307900334283))) (node (node (node (lf 1417361) (lf 132507192058031) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 12886007872) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588751548574) (lf 120410684874907)) (node (node (lf 3691241495) (lf 141304224653501) (lf 3691241495) (lf 3691241495)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 7181459491)) (node (node (lf 10537361557) (lf 3244303) (lf 10537361557) (lf 10537361557)) (lf 279253966913945638) (lf 120410282221763) (lf 7047274597)) (node (node (lf 1351717) (lf 3211601) (lf 1351717) (lf 1351717)) (lf 35738222026797) (lf 101553901283135817486237712) (lf 62129722712109)))) (node (node (node (node (lf 1204357) (lf 130307900350669) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 1089543) (lf 56627600613411) (lf 56627600613411)) (lf 16980123837) (lf 14698569875)) (node (node (lf 927837191354318982) (lf 62129722499121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 12214255633) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 16980353229)) (node (node (lf 119309428007063) (lf 141304358887615) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416605737) (lf 109964048269376) (lf 35737416605737) (lf 35737416605737)) (lf 1035941177416278150) (lf 128108474425541)) (node (node (lf 6375858207) (lf 3227941) (lf 6375858207) (lf 6375858207)) (lf 35737953558553) (lf 7315497029) (lf 128108608659657))) (node (node (node (lf 1220741) (lf 9298240007367613317292) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 13422362629) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148527) (lf 6376022039)) (node (node (lf 3422773267) (lf 141303419314353) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 16107044881) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 10404224882845128286226) (lf 141304291885248) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 56631493189671)) (node (node (lf 4362346527) (lf 3309873) (lf 4362346527) (lf 4362346527)) (lf 12953526441) (lf 6376005711) (lf 61030211084331))) (node (node (node (lf 79791760605864921497911300) (lf 69826438291535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325256) (lf 139271) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117047) (lf 423388948615217178)) (node (node (lf 10537345173) (lf 17114783975) (lf 10537345173) (lf 10537345173)) (node (lf 12685025453) (lf 138548666662936) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 6308986912)) (node (node (lf 981886983952621714) (lf 3211529) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442385556) (lf 139653681234026) (lf 103366442385556) (lf 103366442385556)) (lf 8560262142083443753096) (lf 131407143526567)) (node (node (lf 6644080675) (lf 3227973) (lf 6644080675) (lf 6644080675)) (lf 270248416591036442) (lf 16040714439) (lf 131407411962027))) (node (node (node (lf 1679493) (lf 131407411994831) (lf 1679493) (lf 1679493)) (node (lf 101716705222793) (lf 14630838362) (lf 101716705222793) (lf 101716705222793)) (lf 1581121) (lf 990912328639266970)) (node (node (lf 100615985504407) (lf 140754468831420) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 119858981978166) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 15369789603)) (node (node (lf 12684894365) (lf 3178773) (lf 12684894365) (lf 12684894365)) (lf 279253416822489110) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 10773348923200854310916) (lf 3342685) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 68723570860061) (lf 132505178579145) (lf 68726792478797)))) (node (node (node (node (lf 1335431) (lf 139104396091621) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 16980091037) (lf 14832787605)) (node (node (lf 401425) (lf 508966138500743216) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 12885426193) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695665) (lf 778331)) (node (node (lf 119309428007061) (lf 140204310257855) (lf 119309428007061) (lf 119309428007061)) (node (lf 91880723694654925561987088) (lf 128655746220096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 125909316706469)) (node (node (lf 12819112095) (lf 3211559) (lf 12819112095) (lf 12819112095)) (lf 3825655833) (lf 14832738507) (lf 128108608430249))) (node (node (node (lf 73735) (lf 62129856929871) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 15301640197) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705567) (lf 6308904982)) (node (node (lf 10403111059) (lf 8892402629997261095088) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 17046683665) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497287824) (lf 139652607492186) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 4058752127208773959718)) (node (node (lf 4362346521) (lf 3309875) (lf 4362346521) (lf 4362346521)) (lf 864792845495894168) (lf 7449731147) (lf 61030076801099))) (node (node (node (lf 7379454313395251101828) (lf 110621361578709332299202606) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 10201653272) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309471) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 2072701) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906349229) (lf 105564391079976) (lf 15906349229) (lf 15906349229)) (lf 11953832472922519257092) (lf 6913040483)) (node (node (lf 6241361947) (lf 3178765) (lf 6241361947) (lf 6241361947)) (lf 12617810068) (lf 58829979639883) (lf 9076870068535266394310)) (node (node (lf 3615787041520735256611) (lf 3211591) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399583387) (lf 5436465229) (lf 1071986469458690218))) (node (node (node (lf 918828892453732484) (lf 140203773452495) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 15436144742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 2398355985748246003744) (lf 8389369947)) (node (node (lf 819742003801809030) (lf 2089087) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16040468655) (lf 131953610063926) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 14832607389) (lf 3162391) (lf 14832607389) (lf 14832607389)) (lf 101717107859607) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 125905424130211) (lf 3342701) (lf 125905424130211) (lf 125905424130211)) (lf 11658900734477227884572) (lf 1080978823225868432) (lf 62129722662957)))) (node (node (node (node (lf 1597603) (lf 139104396091565) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 11274616837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244527) (lf 14564237461)) (node (node (lf 1450129) (lf 132507192074449) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 14630469649) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 778319)) (node (node (lf 7969822186296669536392) (lf 1153061708849987774) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783085) (lf 119860189937736) (lf 106114751783085) (lf 106114751783085)) (lf 468414498119122952) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (lf 3825541145) (lf 15906513101) (lf 132506789159081))) (node (node (node (lf 1122439) (lf 62129856897071) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 15704342533) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96114251527134608856825886) (lf 14564262040)) (node (node (lf 1220629) (lf 811091) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 14161584323) (lf 139652943790238)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691405331) (lf 138553766936676) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 131407277777123)) (node (node (lf 725166411895472272) (lf 3178813) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638710399003) (lf 14027448523) (lf 486447590205374506))) (node (node (node (lf 630813) (lf 132507192090831) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 12214919222) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833775) (lf 121510733373595)) (node (node (lf 3691192343) (lf 8389361724) (lf 3691192343) (lf 3691192343)) (node (lf 3288719399) (lf 126455112319016) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 4093878293) (lf 3293453) (lf 4093878293) (lf 4093878293)) (lf 34638441930775) (lf 12175328519692063703115) (lf 9076870068535266164902)) (node (node (lf 11476983971) (lf 3195211) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 5436448841) (lf 1941613))) (node (node (node (lf 1433745) (lf 8855513644349823500462) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 16107233392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292766964886405152) (lf 8389369933)) (node (node (lf 252219172996694036) (lf 8523595838) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 6912860231) (lf 57731139018789)) (node (node (lf 2214846487) (lf 3326231) (lf 2214846487) (lf 2214846487)) (lf 135802505322663) (lf 5436448843) (lf 7047258185)) (node (node (lf 11611218085) (lf 3285391) (lf 11611218085) (lf 11611218085)) (lf 139101174472891) (lf 680003) (lf 68726792429613))))) (node (node (node (node (node (lf 548883) (lf 132507057873101) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 1728707)) (node (node (lf 1433759) (lf 62129856946257) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 10201735192) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744825) (lf 14832853149)) (node (node (lf 101715094462613) (lf 141304358953183) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737416622121) (lf 131953878499386) (lf 35737416622121) (lf 35737416622121)) (lf 127007486173379) (lf 486444291670442020)) (node (node (lf 6375596059) (lf 3277089) (lf 6375596059) (lf 6375596059)) (lf 1107989974220062870) (lf 6241787981) (lf 62129453998121))) (node (node (node (lf 303109) (lf 8855504637150434525356) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 12483338298) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956087) (lf 120960373522580)) (node (node (lf 1812127763) (lf 132507057856689) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 15436226662) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 6376087631)) (node (node (lf 50031738724379) (lf 141304358904001) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 138551887888456) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 3178801) (lf 1318945) (lf 1318945)) (lf 106115288719529) (lf 1695823) (lf 1080992018976014504))) (node (node (node (lf 40134926082057) (lf 61030076833839) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 16912523388) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117051) (lf 423388948615282762)) (node (node (lf 10537312403) (lf 2023635) (lf 10537312403) (lf 10537312403)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 14161633475) (lf 6376005665)) (node (node (lf 981871590655615122) (lf 3326211) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685090965) (lf 139653412798566) (lf 12685090965) (lf 12685090965)) (lf 8560226109437932765320) (lf 135805324288167)) (node (node (lf 2617548835) (lf 3350935) (lf 2617548835) (lf 2617548835)) (lf 279256166205636650) (lf 14966972619) (lf 130307900334251))) (node (node (node (lf 1679505) (lf 140203907735759) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 13422362631) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751483038) (lf 999920078253867210)) (node (node (lf 84022336846697872777953286) (lf 141304224522429) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 102266795671606) (lf 7449468971) (lf 7449468971)) (lf 15369576645) (lf 15504023779)) (node (node (lf 12684861595) (lf 3260687) (lf 12684861595) (lf 12684861595)) (lf 279253966913945622) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026781) (lf 114912858317001) (lf 68726792478821)))) (node (node (node (node (lf 1335429) (lf 130307900350637) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1106053) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472877) (lf 14832836819)) (node (node (lf 1187857) (lf 508967238281003088) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 12215001142) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 16980353181)) (node (node (lf 88520954912905) (lf 141304358756543) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695672361) (lf 119859653066816) (lf 62125695672361) (lf 62125695672361)) (lf 1035941177349128326) (lf 128108474425509)) (node (node (lf 3468267126628559306774) (lf 3309861) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4362543159) (lf 7315628109) (lf 128108608659625))) (node (node (node (lf 1351813) (lf 1957999) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 13422862408) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148511) (lf 5570617367)) (node (node (lf 3025491222364862709779) (lf 132506789224625) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 16107315312) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 10404368998033204142098) (lf 141304291786944) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084346957107568115856) (lf 128657491050586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705) (lf 61029808136231)) (node (node (lf 35736342732825) (lf 3162419) (lf 35736342732825) (lf 35736342732825)) (lf 12953526425) (lf 7449747535) (lf 59930565173323))) (node (node (node (lf 110512261243017) (lf 69826438291503) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750308872) (lf 1187847) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117039) (lf 414381199000682522)) (node (node (lf 1253525) (lf 17114783927) (lf 1253525) (lf 1253525)) (node (lf 15906250925) (lf 139648178307096) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 6308888608)) (node (node (lf 1286173) (lf 3227913) (lf 1286173) (lf 1286173)) (node (lf 12617973924) (lf 138554572243056) (lf 12617973924) (lf 12617973924)) (lf 1663051) (lf 135805726941383)) (node (node (lf 2886000675) (lf 3293509) (lf 2886000675) (lf 2886000675)) (lf 279255615845777434) (lf 16040845519) (lf 131407411765419))) (node (node (node (lf 1417373) (lf 131407411994799) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 15301640199) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260913) (lf 999919527894007962)) (node (node (lf 100615985488019) (lf 140754468700348) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (lf 4899528771) (lf 15772475619)) (node (node (lf 14832378013) (lf 3195157) (lf 14832378013) (lf 14832378013)) (lf 105015777091751) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 10773348923201055662084) (lf 3318163) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 68723839311917) (lf 941365585509941392) (lf 68726792478765)))) (node (node (node (node (lf 1597575) (lf 132507057823949) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 1187973) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401632412) (lf 14161584277)) (node (node (lf 663569) (lf 132507192107241) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 12886089792) (lf 129205167038635) (lf 129205167038635)) (lf 141300197695649) (lf 6376087631)) (node (node (lf 6789122479188201341064) (lf 140203773386943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91882494582086001678942224) (lf 131954281152576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57729796874311) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3227943) (lf 14966595743) (lf 14966595743)) (lf 35737953443865) (lf 15906480331) (lf 132506789388489))) (node (node (node (lf 188423) (lf 62129856929839) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 15301910628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672815) (lf 5503500310)) (node (node (lf 14161207443) (lf 9445818464107209818288) (lf 14161207443) (lf 14161207443)) (node (lf 4094042157) (lf 17046839422) (lf 4094042157) (lf 4094042157)) (lf 3615931174303144902723) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3195139) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827363070096) (lf 126459138850916) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 114912455598217) (lf 468430992672604198)) (node (node (lf 87045020344130017658339344) (lf 3178809) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1531963) (lf 6375989319) (lf 495455339820105802))) (node (node (node (lf 237585) (lf 110621361574202983892762670) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 11274616839) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866551) (lf 122610379350171)) (node (node (lf 1677910035) (lf 68726792364093) (lf 1677910035) (lf 1677910035)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512599404548) (lf 7181475939)) (node (node (lf 2214830101) (lf 3195149) (lf 2214830101) (lf 2214830101)) (lf 103366442385556) (lf 58829979607107) (lf 9076870068535266394278)) (node (node (lf 11208532131) (lf 3227975) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 5436465225) (lf 1071986469458493610))) (node (node (node (lf 647199) (lf 140203773452463) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 15704342535) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292768064666533936) (lf 6241869853)) (node (node (lf 819742003734659206) (lf 69826438225983) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11745452199) (lf 138550679928886) (lf 11745452199) (lf 11745452199)) (lf 6912811079) (lf 15772442787)) (node (node (lf 8117414157133615939732) (lf 3211543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 135802102669479) (lf 1053962173398221003) (lf 7584161893)) (node (node (lf 11611185315) (lf 3162479) (lf 11611185315) (lf 11611185315)) (lf 12953559227) (lf 1728595) (lf 68727060930637)))) (node (node (node (node (lf 873787397950718084) (lf 139104127590605) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 11275378728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244511) (lf 14832672917)) (node (node (lf 1712273) (lf 132507192074417) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 14630920282) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 1040479)) (node (node (lf 7969822190145161576584) (lf 1153061708313116862) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030849709) (lf 125357748158536) (lf 132503030849709) (lf 132503030849709)) (lf 468418346611163144) (lf 1062977070778040516)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (lf 11511056563710617518104) (lf 14832738501) (lf 1080992019110461640))) (node (node (node (lf 1237127) (lf 69826572574799) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 15704563818) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 1794139)) (node (node (lf 1243008891726479364) (lf 811059) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 1144036915530023070)) (node (node (lf 120407194820755) (lf 3260675) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840803) (lf 139653278580836) (lf 3959840803) (lf 3959840803)) (lf 128107668971721) (lf 128108608643271)) (node (node (lf 864779649745649808) (lf 3195197) (lf 864779649745649808) (lf 864779649745649808)) (lf 33539064487979) (lf 14027448519) (lf 495454789460115498))) (node (node (node (lf 630829) (lf 132507192090799) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 12482723847) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833759) (lf 122610245066955)) (node (node (lf 30238650327059) (lf 68726725247036) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228259887) (lf 128654135607336) (lf 4228259887) (lf 4228259887)) (lf 13758931139) (lf 6913024067)) (node (node (lf 6241361941) (lf 3326221) (lf 6241361941) (lf 6241361941)) (lf 34638307680279) (lf 113813212455107) (lf 9076870067985174806694)) (node (node (lf 15235080355) (lf 3244363) (lf 15235080355) (lf 15235080355)) (lf 103366643761306) (lf 62127843418185) (lf 62129722712165))) (node (node (node (lf 1695889) (lf 9372026984762365821102) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 16912449543) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 8389369885)) (node (node (lf 252215324504653832) (lf 69826371108926) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 4228128799) (lf 3162395) (lf 4228128799) (lf 4228128799)) (lf 855785096552431766) (lf 5167996997) (lf 7047258153)) (node (node (lf 125905692598437) (lf 3309935) (lf 125905692598437) (lf 125905692598437)) (lf 12685107373) (lf 679955) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 548899) (lf 132507057873069) (lf 548899) (lf 548899)) (node (lf 25841275035683) (lf 57349) (lf 25841275035683) (lf 25841275035683)) (lf 12953559213) (lf 1728659)) (node (node (lf 1695903) (lf 62129856946225) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 11274616849) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 119307280507029) (lf 141304358953151) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (lf 927851487757353094) (lf 486445941139210276)) (node (node (lf 4228112407) (lf 3178789) (lf 4228112407) (lf 4228112407)) (lf 1515577) (lf 7315529805) (lf 7047028777))) (node (node (node (lf 565253) (lf 9298240007368015970476) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 12885426181) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956079) (lf 120960776175764)) (node (node (lf 3422740499) (lf 141303419347153) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 15704342545) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 8523604059)) (node (node (lf 50031738740763) (lf 141304224686273) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 139651399532616) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013063) (lf 1892455)) (node (node (lf 35736342749209) (lf 3211569) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719513) (lf 5436465227) (lf 1925227))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174995301750325284) (lf 17046683653) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372719) (lf 3468402267056396386330)) (node (node (lf 1220755) (lf 1859795) (lf 1220755) (lf 1220755)) (node (lf 15906218155) (lf 128653061865496) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 6241787937)) (node (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416491669) (lf 131957099724906) (lf 12416491669) (lf 12416491669)) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 2885984291) (lf 3178821) (lf 2885984291) (lf 2885984291)) (lf 279256166205636634) (lf 16040714443) (lf 130307900137643))) (node (node (node (lf 1286277) (lf 140203907735727) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 13422878792) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588483047582) (lf 999920078253867162)) (node (node (lf 87421443301523) (lf 139104127525053) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 105565330604086) (lf 4228243495) (lf 4228243495)) (lf 15369609413) (lf 15772459235)) (node (node (lf 14832345243) (lf 3293455) (lf 14832345243) (lf 14832345243)) (lf 252231819058266134) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 55528357437477) (lf 3178845) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 132505178595533) (lf 59930565189709)))) (node (node (node (node (lf 1597573) (lf 139104127639757) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 139269) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 14564352149)) (node (node (lf 139273) (lf 508967238281003056) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 12482723857) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 1135028616763637916)) (node (node (lf 101715631349909) (lf 140204310388959) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446957) (lf 125357211287616) (lf 62126769446957) (lf 62126769446957)) (lf 1646665) (lf 130307497681093)) (node (node (lf 10805829787) (lf 3326245) (lf 10805829787) (lf 10805829787)) (lf 31339772715033) (lf 14027432139) (lf 132506789404873))) (node (node (node (lf 1613957) (lf 62129856929895) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 14630469637) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705591) (lf 6375923735)) (node (node (lf 10134659219) (lf 9445818464107210014928) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 16912449553) (lf 4094009387) (lf 4094009387)) (lf 5570617411) (lf 8523604047)) (node (node (lf 10404369013426501156891) (lf 141304157569216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8855234388183685070992) (lf 131956025983066) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147913) (lf 495453140528414790)) (node (node (lf 2214830105) (lf 3195187) (lf 2214830105) (lf 2214830105)) (lf 12416524441) (lf 5302214727) (lf 59930565173291))) (node (node (node (lf 6198790635083801870468) (lf 110620845065368920025317422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 1105937) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 423388398255423514)) (node (node (lf 1286293) (lf 16577781943) (lf 1286293) (lf 1286293)) (node (lf 12684992677) (lf 100066832859176) (lf 12684992677) (lf 12684992677)) (lf 55530505150531) (lf 6174670880)) (node (node (lf 2214830107) (lf 3293449) (lf 2214830107) (lf 2214830107)) (node (lf 12617973908) (lf 139654083887216) (lf 12617973908) (lf 12617973908)) (lf 58829979623499) (lf 135805726941351)) (node (node (lf 3422871587) (lf 3342661) (lf 3422871587) (lf 3422871587)) (lf 105016045559979) (lf 8781650092566125297862) (lf 129207851638955))) (node (node (node (lf 1679517) (lf 140203773485263) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 15301927012) (lf 128104984289417) (lf 128104984289417)) (lf 35738356162593) (lf 1810525)) (node (node (lf 711652314142883974) (lf 1153060608667254972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 15504007363)) (node (node (lf 12684861589) (lf 3227925) (lf 12684861589) (lf 12684861589)) (lf 105015777091735) (lf 129207314768067) (lf 7047274569)) (node (node (lf 95119098552483) (lf 3195245) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 1080978823360118928) (lf 68727060930661)))) (node (node (node (node (lf 1335443) (lf 132507057823917) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 10200743941) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 14832836805)) (node (node (lf 1187977) (lf 141303419363565) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 13422362641) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 8523604059)) (node (node (lf 7969714099905612644488) (lf 1153061708850118878) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 91882494649641645491191824) (lf 138551351017536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3309863) (lf 10671579287) (lf 10671579287)) (lf 4362543145) (lf 14027432133) (lf 132506789388457))) (node (node (node (lf 319495) (lf 69826572574823) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 15435874309) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672799) (lf 6308806678)) (node (node (lf 14161240211) (lf 9445818464106941382832) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 92369177608216) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 139652943790286)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873587) (lf 128658162139236) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 495453140528185382)) (node (node (lf 106113677910169) (lf 3211577) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399027) (lf 7449731143) (lf 495455339820105770))) (node (node (node (lf 368645) (lf 132507192090855) (lf 368645) (lf 368645)) (node (lf 101716705222823) (lf 11275395112) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866543) (lf 121510733439179)) (node (node (lf 30238650343447) (lf 8389492828) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 6778806339)) (node (node (lf 4093911069) (lf 3244301) (lf 4093911069) (lf 4093911069)) (lf 1499191) (lf 12175256455500821782594) (lf 8781695141208057757862)) (node (node (lf 11476967587) (lf 3342663) (lf 11476967587) (lf 11476967587)) (lf 104466222637226) (lf 62127843434569) (lf 1062978719843958954))) (node (node (node (lf 9961593105864873607174) (lf 9372026984762366017742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 15704580202) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064666533920) (lf 68725718605901)) (node (node (lf 1253401) (lf 8523726942) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (lf 5302181955) (lf 8634112179769926238370)) (node (node (lf 1302559) (lf 3227927) (lf 1302559) (lf 1302559)) (lf 135802102669463) (lf 1053962173263995074) (lf 62129454227529)) (node (node (lf 125905692565667) (lf 3211631) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187757) (lf 6107586627) (lf 68727060930605)))) (node (node (node (node (lf 1089541) (lf 139104127590573) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 12214255621) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956091) (lf 120960776290500)) (node (node (lf 1204243) (lf 141303419363537) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 778271)) (node (node (lf 7969822190145161560200) (lf 1148553160883421374) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783081) (lf 126457259802696) (lf 106114751783081) (lf 106114751783081)) (lf 468418346611146760) (lf 1062977070778040484)) (node (node (lf 14966579351) (lf 3260715) (lf 14966579351) (lf 14966579351)) (lf 12953526455) (lf 15906480325) (lf 1080992019110461608))) (node (node (node (lf 1368199) (lf 69826572574767) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 16107044869) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 52233044189259)) (node (node (lf 10268876947) (lf 679987) (lf 10268876947) (lf 10268876947)) (node (lf 3984766962290204688420) (lf 109961363914776) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 13624729795) (lf 139652943691934)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959840787) (lf 128658296356966) (lf 3959840787) (lf 3959840787)) (lf 128107668906121) (lf 128108608643239)) (node (node (lf 864779649745617040) (lf 3277117) (lf 864779649745617040) (lf 864779649745617040)) (lf 33539064487963) (lf 14966989007) (lf 131407546245323))) (node (node (node (lf 9887797121271134814212) (lf 140203907735783) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 12483354682) (lf 128104447402121) (lf 128104447402121)) (lf 7084410014100092207262) (lf 122610245066907)) (node (node (lf 2080563219) (lf 68726725247036) (lf 2080563219) (lf 2080563219)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 15369543875) (lf 6913024035)) (node (node (lf 6241624093) (lf 3162383) (lf 6241624093) (lf 6241624093)) (lf 30239992635415) (lf 120410416455883) (lf 1908841)) (node (node (lf 15235113123) (lf 3342667) (lf 15235113123) (lf 15235113123)) (lf 104466155389082) (lf 7583965261) (lf 68727060930667))) (node (node (node (lf 1302663) (lf 9372026984762097385646) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 16912539772) (lf 32438613270563) (lf 32438613270563)) (lf 106115691421873) (lf 12839492372788972978204)) (node (node (lf 252219172996694024) (lf 69826371108926) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 113812943986883) (lf 486445941139456068)) (node (node (lf 6375612447) (lf 3195163) (lf 6375612447) (lf 6375612447)) (lf 1107989974287311014) (lf 6241755211) (lf 57731139051561)) (node (node (lf 15369314469) (lf 3342703) (lf 15369314469) (lf 15369314469)) (lf 12685107357) (lf 6107586627) (lf 110016824881924623630434348))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x290c46c88c917421b94668ca3b0fca28ca667cc8918ae289c21783f514452fce01380210ede2fca666cccb16c2285c0688ccd143e0e0420b80cd02320d3c0d2848b07c211dc5134ccd99962d8450b80d11422282400f80cd02360464666805316ca188c310866f0b3a05b403981fb06aa0f8420888db148533366658b61142e034406681190236013450d8c2f146e33146668a2709220d3a666ccb5199228fa665cb61142e009c01083a3075a0ebc50f8a27143632d451f8ccd185e28dc6648639199533365b08a17075a289c1d78a1b0746287c65a8a3f004e00846178a37019a33246628ccb94561e1c28d8c2109d608143ad4cc9905a217c5238cc7884a23e2662c027004a3314519877d0e06308436882050ea93316504801f0dca13943a987210c4614040fc86070039330e3be8771146628dc37284e50e42188c0fc86070c0a007265ac02500421e0c63e4ca3840a0e0a644c69d1903109447d4c7d8622093261acca3146d2d8606880db143e2d841cd83991436289c61583871186233c51b8c8907c230d2615cc25082e320221cc0770872308e4b289fb13812d8606d8c7d196a289c50f839f119e28dc4668a4711860344011802102022d846098a33198628fc6158927184530ae0d28a27073e315c20b837d040a30aa661c0d1106e305447b84170c5e0df410287369847233c51b88cd148e24a434e8c5711ee105c4208c231476286c40088c3198307fc3cb871e98fb036c50f80d1196a289c6608c7d148d26f650289bc9983289c65fcc25197b105c62b4cbb8d4e32e620f88fa9953104c2088ca8996f1b6c3b48b80996b00840118ca69967180c4644cb18dce2322657c1ff0f2e1b9c400871e98cf16ac6334cad8e4632ae30e835298930eac6244c1f8756307a654c81900e5329e0d98100992f009c0108781192d32961fa834c985f08446174c35869a30d40ff8ca3982628ca650c3ab0656125a4b4c077128e25a264fc47911121b3264ec5e10d99326e2fc86930c9132660a0866c992f178428f4c9587f623b2649c81500e5324642588f6991f20044594c8d87260402644c38716c23222645c40b06993226508801f182628cc0ff834d080e1024039840b09ce290c643c7230fb62362642c1ff17a5308e0128021073e30941be88cf040a308a641c4e50e39319640c8c649903315c5238c7f919a31f62258c2496c31dbc5b08a2a98f720dc63cc6d30e5d31de369873498eb10fc1c04c7384521d52638c45507b131be439891698db213447c4c358ec630d2635c2fb011531a635086cd18cf16b447b4c65903601ca5b0c75f0ec61dc45198b611435318e27287208e73210439c4c61866e0d8a4beca0312f9317e34888fa98bb06842334c5b91f616e447c497f940a25fa62cca4718af1a7447d4c558dd2181426f855d099130ae612839f119e233424f8a37148e30bc34e8a1b11ee0cac6154c53882e23ea628c40b11d9313e31885b711ed313641e88f69897102c1cf849a98930cac24f4c4788020f62622c3490e45310e1148a36988307fc3cc871e987f1b6c3984c3d89ce01ca61dc3e711b530e626e861e986f207c0394c35982228ca619c69111ed30c642f8918985f1dc46104c2d8d1623a2615c837147d30a62228b7a984f1a5c47d4c25873e0e02611ca370ee20922610c0250042092260fc32b094130762b7866c98370e841be4c19881a01ca60bc3a10705305641b88f898271b4c6064c1183fe0d32607c7ef1465303601380250e05302e33988da981313cc3974c078da61c0a602ca0f0002281c03b821d12c6300e50089949803248c4744bff89ca152a5fec80911d52fee27d86310b721cba5fcc4eb0c612fde50089d497eb1b6c4604bf389ea146a5f8c84111f12fbe2fc86a509f618c25f6c85f116d2f9e013802117cd2fae20584a097d3248c20588ea97cf146c2d4851e97cb13ec36d88430e5d267e4c089fb133d2f8e36e8be18bf623025efc6d30e012f76063862097b7139c30d835308122f662038072977b164c5de4bd785b20a1a5eac9d91406271a5e9c7210e3e167c40b8072978b172c5e24bd190ea172c0454bcf853a1f625e6c6d50fba1eda5e5c8570fb12f260f18352978f1b543f287b4978b0bfc0454bc38de200725e0c6d50f792efe2ca82c700e52ef62ca88e897771bac4644bb990ca248448b4bb78fba1bfa5dac0e301c22dca5d9c93301c6257c03b4bb18fba2ebe417888c975b04c41ec4bab87b206843334ba98282199a5d3c0db06c92e961088362974723ac48188c89743232c5cfc6ed11912e7646187d09737182c304801c97331a1c0394b97880a2dfa5cac7d30fb20b4c2ca8072972725845c8c05f171f24dc4aa4b8d905e1cc25c5c93100112e26379856f0fad2e1e37986f500392e16004805f1262280c4a94b838eea1c025c0c4f50e5d2dfe408880f00e52df62b686b30cc92dee1fa83d896f310bc47c4b7789fe2dd62b484c896e7085410b8b71801201dc49a8a0512c12dbe4b0807696db0cdc4604b6b897a12e43e84b6984461d625b3c0c70c452d963028607019a00740f8835096c703343114b6189ca2d7e0ff872096b72d645ad81ff16bb2b9c1cb8ace96b72d641c8838d03fe2b4a5acc38706992d5e5ab8b350ed22ce25abc7630eea2d025aac143001601ca5a9c02b0162058c0a1807900e5) (ReplayFast.packedGroup 6 0x34824aac7bd0f6e16042ab47339552349c36a86f9013a026c04b806500c60eac1d08a95151a34b455a8921156220a43f289550dfe2a64265879b0a8a09d439988b29a5b2104663495587422a341d58a95070e220c11e86d5149a284404687e511ae236437f858907de0fb402f8b8112a625544228843126624dc4af89a700ee0c54695c1ab084611e2693c6d50136025c138827b040a1e6c6948a989a432aa404e809b0ec634843ed88b5117220b43cd8a990ec61b545c04d2195521b5469086fe97d70e345f58a949a432aa436a81e30996348454c809b012e349c13882051a51349e55486d503c6132c6908a99099a1be404e809b00ca018c5c0882d116a20a46938d2989ea1cd2693c1e307422a3469483ab1a4d34a63968841156a210c4168a4d1422023448e8691176a18da693c07b00f2117c20088ed1a4b18641a94d2387562a52690c09d0136025c3cd88b704ea1514399c82d040a13ac3994d1f89ea2a6268ec82d1a371a7447b4bed813a026c4908bec9a330f5c5484d1784520e1268ac95300bd344e13a8a889a230f8446d4d0f8136026424e89251a1b33c45564d0b888a1272684c27904522a32683c79307362a22682c8f9082e0f5a681cc0d116d2e2e4998b8a9a032a9467fc4f50c6133f63f288d699f733cc5464cf98eea2ab267bc8b919eb1f6c46b4cf38896127a678c7df11ad33be03b884f12ce27b44fe48fd883e23f24ecca0313b133b60ea837306a133ae3018666985b249c6748c19103230b2674c8ed11d61a346324ce7874a339611482789833103c60c4ce38b36165c38e4ce1845a1d6266fc86319a708b43aa4cc9874a0dfa662cbbd0ae11dfe3bf8cc515aa1de458e4cc58f0a1ddc56c4c8590c622da62cc85f154930160318065013a20a445c477f8efe2ce25f3cbe7103a207c6024c438dca1c82615cbe710362064602ca0f00e6103c4764be791d223ac2068a0e97a30114080477f96461dfc56f4b9997322c7c3bf8ada97331d943b38ad496cb06440ce849c941f1a245cc4a078b8e16ec45b452f90ca17a445b42698896246a000c0d104d2289c5b28a1b00020e446158a1e836f102c1a740578a061d4a000cb65143606dc515878704d2015c5078025004200045038249049a2fcc5f38c9705b60c5c4d2893312be264403b80e3043906de5b08a1704d2289c6218639075a03440668119036e069408d8b651436334c51b802500420924126820505b614bc5238c69180a315a297c52f17a233143ae853b118e188a5e8ca11141221d4439808a8a5f28445048bd10a5e3312621cb651886286a602c18706c23012134cb6514360e5c0108025190a28ac3c38249040a03441348c590706287a62ccb61142e007c5048a1116ca321402980d1143628ac3c38397019a09a408a81a5004a0084124836108ee12461f0834e84d309a45b28a1b190a28ac01283970f0e00841268311147e009c28d84eb0a3e17445f98a37060609241028b61142e0e8c50f8cc90eb622d42488c58990b2d9450d839716c2285c0688a11141200940108c8519a628dc31c80cd188604641268311147e1e3c662886310c233240458a1f03260e02621cb61142e18e40668c4299a72d8450b8a09003e1dc46098a3309ca18e406686230c0e18141a881f90039330e3c78754990b2d9450d839716c2285c01280210746287c31c80cd188609241268211062228dc51f878f19923312621ca09003e1d7c6614b6599a60e1c5b28a2b04d2310c5138c8516c2285c01380250042337a621ccd316ca28ac068838d1885334e5b28a2b04d22d8450b8027004a00841d78cd3144e321466fc0cd17e6147c51b85d1192e28fc19587911172335c62c4cd396c2285c1d78b65145609a46698a1f019a009c012802117e628dc64b8a3f0f22335c519877b0e0e147c3ed85d1199222ba66bc1ff06a1334e5b08a17075e2d945158cd717e628da665c41908ed32165b08a170f02321451f84090372307a642ca11003e1d7c3bd87810ede28cc51f8a370dca32125b2cb61142e18e45b24c598fb61c1c5194b6596c2285c1d7804d199509a6134838716c2285c0688cd316c2285c5b286391456034462c8c43943e305c5f98c4298b309a41c68a2706b62d8450b8b650c7228ac64b8a3f124a31625b2cb6504d13376282875d19b720b447c4b65870e2d8450b80d11422282400f80cd16ca0464311862102da16740398cd983f60d42669ca1b07220e5c50f8a27184a333e0668ccd89020d3a665c0d1185f033408d4c218fb61c72606c82d11ed12463af802500420e8c1d683af143e289c50d824d04920c441088a3f0f1228da134cccb0ebe2d8450b8027004209a431c8a2b17e6146c64b8a3709d628fc3c488990f2228cc50d8c0d18421b44102875c84d3332c5b08a1701a22844504801f019a30bc08d8119199a14ec515805317e62d941348a370c420d543c888e5092224ba666c1a50c46189c301866f145e32d634986ca985f1d7c5b08a17004e00841d183ad075e287c5138a1b196a30bc6108a3f146e081444c87890f1e28cc5158c0d0a361b44275875c999733346658b61142e282400f80cd0c7228ac64b8a3f17e628dc66b8a1f19a6231c303860506a20d3c00e8ccf03aa291c42f875499af03441c182050452286c3c38c2099ab10bc62b4cd3869e0f846678a471242)) (q (ReplayFast.packedGroup 6 0x1f6c37f4d93906e23da6c8c6d31b1f08443984d8d98a612723d9c645118223dc2a686d10f6620b43e88aa89b171bb43e84beb813602641c38bea9b13044c08580b89b0f005c00c86f69b0b130c25e85449787294450a86ef1785360e37288c89b03026404b8387073235fe08e8a849afb22dc45c885f10262a943b18aa09af731fc5464cfb813602641c3839319f535e6473849c9aef06cc3654d758622092a6b9c099012e01e452880ef01ea0e8c08f4d7180f2018405b81449adf01e452880b501dd35b606886329ad7036c3194d69813a026c42c88031169359e188888e9acb20b44594d63905a1cba6b0c83111ed357e34186649abb1b543ee87009287250c6aac0cd1509345e1f088f09287048c6aa8d171285356e0d486cc9a8f2e0455249439562019403186f910522aa436a8943156a1c0436a8a11013a026c046875f0eea2ab4459882d178e1edc47b87051a72235c253857d055e18fc2d8815f00be155c4ec89529a13026c04b8387072634224a1caa90daa1be4380875f0eea1d8c4a14d179aaa048c55486d51a2e351c4908b831559345e68b8d479a8e18644764d59845e1d726abc22f0eb1354e0d98c9c9a2f2ad46aa8d470176048c37c8aa900ca018c6ab8a9d0d2e345c4128d529a2f1b544938a95073206cc47d88f719021c0407d841710822a343be80d1154a233c68b8a889aaf35540918aa90daa027404b807d00f2019438087050ebe1d8c3bd84cb154a2a642a286bf0a02186430785730cc935566a38aa90fb61f945588d538c3223c26a8c5730cd9353e49088ea9a8f2aa41f08d470fb61f943ee8ab1155a10042058a91152a353c55a86191a95353e1cc841f1a9b06cc23b4d4b924223a26a3c12315521b541a483450e02026c04b875f0efa09ec5444d3b8dee2322699c8410e5d343e19b83649737178444649e98bc2224a4d6c417085e12741fd8a90926f210439845f7873e1282091caa90daa048c544877d173617dc1f08345126e2a541cf840b07ea2a345588a910fca2db437f88dd0bea35024cac66f0c4924de554812315122e6c2fb8937150a0f843be83870daa11ac1d98d391562100454881b308ee11ec20b841f062208fc55a8aad119a248448c882d10be1cc4552493787c21b5469d83ad152a0e8c54683e1070e078c49b8401117e2a4420c8363047e11d22fbc1e30bee2a1449fc0cd06a517de0f1835302462a245cd8387155202ec68780db151a0e7c54a85f7194d24ce26886fe8bef048c5448b9b15521df41c380bb1a1e036c546839f152a0354063860f0c3207940f386d50df22934508808d048a03e44ca8479135a17dc5588d331182254c498c5fb171517de20b8aa9149a284404688d31a8e1b2c366815f0b0a017c4a98959126624fc49889bf13d200241f9867f0bee0eec2aa864e9a8f019403186910d3a2ad4466891b11e2248441249ad882e2aa45268a11011a01f403c806500c20edc5488341135a26c4499893f12a626ec49e8009094615cc69983f302be0f6436581450d221992699c6d50fca0fbc37f88d70b12017a687c3870136026407e80fb048206cc54a839f151a0d9c1b488bf082e18cc24e869d0d862ad44918d0f15612e6e0f18b9b0699348e06d8d3297370f840f18123151235245428d471a462e6a6a4c0cd06a1351e69d8aa89a8b0cfc460493782260e8c1a989371519350e33788f09a8319bc69fc4cb0c4934f63ed88f09a772ac469cc7e511b134de10887349a6710641b24d2381760d425cdc3e108162a544cac39b036611ec122810092872a946978aac926f10045b68a908e670f841a641238e662a940f18aa90136025c03d8063024624dc13a8205044608a4150827b15521be449b893b155a34bc55a8387151a027404d807b00f201940318943132a2a54233842506c623e419b882d152222cc45b882911c60f5a4cac3b11323036c5424943870e0da42128d2292771b543ee87750dfd24de36a875f0f221bfc3ee8aac82471ccc55281e31552026c04b8943155a048c5468229074209c249aca0512691bee0d9847a82471bec37e8aa5047a078c5268a110136025c0468b9b040a071413a82710f262a6431d84d1099a17841d88893111a2a5415982df1066086c4c88993132a24cc49b893b12a624d44b1805f001201dc0d880e102461a7c211818c9737078c26586fd1736036c54280d1075e34ca69ac1b117272e4c03b4d338132025c698c0cd02292e6e6988a851a6618cc34e8693156a2a741d788cb0136025c5288a1504e209ec111873f17362322699c09b013222fc1b3836b070e0e3420b8a95092e0f8420588d9156134c604e809701ee0e4c31d83670f26151445f89a389d618d24a1c1e30e662a9404d80970f2209d411489431519251e06d863492872aa437c8d2f156a1bf436a809d0136250c4a3882d116e249c6448a94928f1edc3da88f711f22de415681c705c60a1c253857d0d421a5c4d18557128e277a4a1caa90dfa1b5437c8a11013a026c046806500c62ac441488d711b219f44598589057220b402f87b711f22de44ad81c705c60a1c4a189a09a5f027404d806500c6217c5f688291165349e15c82b308f5348606d83668e672aa436a8733155a1f744178761047a284437f87310e5e223444781c5094a160c28882b303d226344a189cd09a51cce0f187630e66) (ReplayFast.packedGroup 6 0x2a5461d8a909a031c344644ba3953a2e8c6808d99155a366c3c4879512422a9454c8ab51c3f1a5c70cc5f919fd36666cc8e1915311ece55a86a70bf21eca70cc961153a027404b84e50a8637ae2758de78bf21a4c3184d99953a33dc3378e191106340454e866f1bcd1ece3d9864911f6048420b83c31b31379e55a86971bd624b2680cba312c22a7467b866f1bce2ab470f8d0117ff027404b8bfe9bcf027404d8de69c3f387c552878b1a032a646808ab50d2e36ca70fcd01156a387641b8e129a03027404b85f90d26340454c84e517f2150a70ac4f51c23178428c4ba39c223854556882d12c2027404b807b00fa2e8c3ed880910fa21ec70f8e1d15321e2c2a54e1f89ca2a6470ecddf1735385603d807d0dce1b9443d4ba3905a2a745d18e149c371a9c3184ba399ee2e8c5528a9d0cde387438e878b1c35387667b8a9d0cde139470dca991c3317e43498d00974701f4708807b0e4e21fc4b08a9d0cde2e8c54c8aad1c2f1a4c6d94ba3813a025c27287230a86385c260862306922e8a70bca5100fa1432708c82d153a384442c8e149c2320b454e8e1110be385655a8e138d2e23da708c813013a026c03d807d1102248445c875f0f2a37fc54c4e0f8dca07fc3c687209c1b107c47c4da79b4e1c8a705c85f10d22ab455481230eee3572704caa90fba381e09186d50e0138161b087369c070d945da83629c03258c03b4d038ebe340a6ffc82d10be351e6e38d469bfb13d431a4dfb8dce24444644901882e24026fcc7890e3937de37188c09a0722dc3b78c5892c32a7467b806100ca19bc34789610c722a642fc86931a062ad4680cdb30c622ab427a89211a022a946f0c8cb122d340e3498639153203dc3378def1bc219bc2fc869318ae061c47b82eb149a023432286490c6216bc05284f500ee2a944b28d0313f6249c4bc8a9519020392681c09d0136340c3af878915421b2447b86310a2220b445a87db1006048c3834d03813a026c6814d0190be34026fac6931ad537ce4098d4e9afb027404d875f1af925864b08ab5150a33dc3378de38bf21a4c6b586cb151a06cc4668de292c319bc4b04df18f2e2a226bcc09d013602643378db30d9623dc47d8aad036620b420b8a95124e35e24b0ca850c76143c62b869711ee0bac2fc8a4d011a1b2c36481a918ce01dc4b0895f140a280c4ed89e10c8a18c42bd84ad0bc635842ac4def8d2e37b62fc86329bd7249c6f04d799af222d26f4c84111ed379e40988b49bcb10bc47d4de39bba2a526f0cdb3155934261cd8d091511377e3af876f0f022a945f68aac9bbb248c1344ddb8136026420b8419093e2a526ecc5f90d2618ca5e1c5e10d9d2e1e3498d768cb30194030868f0cb2241c30188c9156219bc5288a15170e2aa446b88db0fca0f845508bc30dd61ba41ee814100392e1e3018ab119ee19bc5288a15170e050433687cf1a220f726e8c01902823542656c543153119666e88cf70136025c03d8a5100ca018450a865912422ac43478603195a216448f88c3119a232c1eb83d9151a2a9414e865b0282007411d87d10fb6228c4008aa10ec61b4c38086ff03c6132c13a84c9151213ac69b4cad87ae2f0e554866f00f6018c15081df03ae235c3ed87e5195a2a8232ccdd10cde2ab432c88c312060f5c1ec8bc31bb22aa467886831561376632c8dd107b2230c48183d71786196c3e888e11562375e3ed8dd58cde235a6b8c34f06a607fc1d94bc38cde01f403d807900ca018c0308145002e006415085710fa21f6c47087cb91ae2ac232ccdd119ee01ec03c806300c2247c1eb83d90cb205146b880170f96232232cc65902822f0c4644dd38fde1bfa5e1c07d00f6294450a8bc3170e21ea6e8c8e515620f846e7c66f11b537160ff8aa08f971f2c1504dbb83c61c026c0c5f5119133de6e28ab11b8619bc6e78a9519ee36045464cf799ee2ab46e28ab11b9e2a546dd8a851b861a44337809b013235ac1c980db117e17e46df88db11ae0d9454e8aa107c21f6c3ef84170ca637426c0c09b0132112c1cf8d809b77373c54a8cf7155a1a443378099012e03341d6811f0c7236ea6e8caa9093a1b9c48487d09b7336e408b4d819a22125a6b9c38d073236045468a8501d203346b94dcf9b8a2ac467b8aad1b8619bc03e807900ca018461d8a9111ae236c3ed87ef0fbe0f845508aa90dce373c6e887d10ae2006430281451192244c1ec4dd1921e24544648d7107b1373e30186531192372e48787d099ef37145588dc30cde01f403c8cf7121a249435c8a950caa30ec5488d1107b133de3378dc31b8a2ac404e809b19ee33d445a4cf7956220b442f88591b8e2a945548cf70ebe1cbc46b84f51b9533de67b8ab09b9b2aa442c88b49b971f9454c87951541372632488c102420cdc6148a909b8f217c42c8aa50db62aa26e2c07d00f21a0c35c4dc380fa01e435f4cf7813a026c67b4dc1819a047a6dfc7ef11ad36f61f38a909b7736cc54c4db98c3a150a679c09b0132248c6794db7905e36d636d872e979f1bd45e74db38bc21b226d7cdaf08f136c620b89189ac713ac6b14dad882e36b44474daf882e36b641689189b57031c1a94da987660d426d3c1ff0f45369606683b29b47361c4644da18996150a6cfcc0d116936760ff827a9b37027404d88b711c222ca6ccc3d91521365e6c98aa49b2b))) (q (q (ReplayFast.packedGroup 6 0x2f2189c093062507ae01281ea83d300940f441ed804a07b2072c03501c9086e01b821a843300dc10c421d806e087227ec03909f9134e01384d28093008402440478042011a2f1c0950bc5012e010804a9e17026c7854e55813a3952647c789191d35a64908d689bbb23346ee45f1813a17c2286c0410a19141e02085068a130104284450b8082142a029c03b00a517ce04e85f28bdb02742f645ef813a17ba197c09b065d0cb604d832c8667026c199433581360cd20dfc099037d013e01d804e838302640e04051807601425ebc2ab17ad06ee04c81ba978b01045e240ef807a03ba079c03d01e503c601e80f0847300fc11c4233807e08ca07ac03d01e90cc604d8330837b02640de4237807e08da11dc03f047508d601f823489d300bc2744203805a080a74cc0991d3139162c88e449e1f07c40fd82a09e1b22f419c81e90e013c2e16083309e1320c447c4f078ada1992782c56d0fad3c0e40188ea9e0315b43e84eff8b9a16fc45b4efd9162170445c4efb8ada1bb443587d09df315b42e74ef7827e2dea74fc3ab1d3d3bd621a88f89de71a746b04ef1809a047a777c4eb0eb13bb63e3866a9dd7232c48c4ee987561262773c4e30e493b9640587d10b221c72771c19b07b13b86402880700e53b7e3ed888e9dbb0a541eb495f92be01da76dc5610fa13b6616382a09d2313d47484db589ea36d276bc1a50d9d135628e851f094a135276ac2eb05d20d8a769c8bf06cd3b460eb83d692b7017c4f6895a9d9f1a9c766c5f90c613b2e3ef88d89d93132c28c4c23984601da49ac935001127364f689cc9d8f19cc6784b8f8626017c5c789a6939728044e54ec585ba0b6c1b14ec385360f5a760c3e107ad3afe41b8d1a939328144e44ebb905a23d475d4ebd8d3a20b475dc63709d61d5a75cc04d02293ade3f78e969d6b16b44494eb383b60f5a758c6e70dd63abe15083d69d5b0b0c1eb4eab90d2247a754c2150dbe1cc2753c839107601dc611843a9d4b1a5c6f44ea3853a0f5a750c4db0e393a7e0ff8ca49d3b132c3814e9b8ce636fa74cc18f02c206ea748ce910e5d3a5e1f088d89d2b19cc46b4e938ad61322748c8bb0c693a3e271871c9d1b0f7c1eb81651729324e1fa84969047205c6494821904201c44114da3816e368a745c31300ee257c4d249d194062742744c7010e0e1b5c2694e8784520dfa742c7791acd3a0e19b842f078d3a065bc88f91cff107c5734e7d845e0e1273dc06f00da2092231c66505a605945de807288c3118c042846098e7233c6394e7989ea18da73bc0db0c6d39d633e88db02ae1b2a739c4371ce31ac447d4d578de2233c6ab4e6f8a0e16f42e588b29cdb114c5e24e6b85f20a82734c68d0d1601ca733c69b0d9a39962d486309cc71234240837e9cc306842324e5f8bc220bc3b58e5d8fbe223272dc7630e69396622480eb0701395e58183e7162539562cd85ec9ca70cdc728c41906c531ae01f8c6a9c9f219c726c4571231392e1908867116d3926015802f0c45391e36986d5167d257e501895e9c8b12e42b94e43805605bc6324ca9946a32a2720c02b005e18924a9c85f15591f2e71d8ab1154219bc4a98aad0fde1f2a71fc91f122e38f6222892e92a72a944a98ab5119638ec5588cf70cde217c48b8d99924a36624a9ce3b15622a840468a110cde1a7446d88d70d921b2c68d8c5702ae0af43f787e50ff2319c175805f109e254c4faca0313e938e62758e389c771a0c3d9497980ee03944b289fb12f133ce3f9830f11252fae491838717d633cc5464e3981a218d271bc455070938d63ed8e338622224a656c09d012e13ac27a8cac9c631d8437f48dd87c22372647c09d0136215c6474e2f90d2245a715c31108f1389e04e809b0fb622d445c88570f122aa43f28aa09bc71b6c4208d8e9bb7031c1a74dc983fe1c8a6dcc41709391f3e3e783de9b3720dc4188aa50dda2aa26cbc42f1bb6106455a8923152935e641687d2974717844eac82d1119258e20b88f892c320bc55447b392c22a7467b809d0132025c3378e270f662ab44b18ab50bf21a4c6d98de315322a14318863309d603446dc49638d2e365c39385f90d2e36cc526808d11ee20fc41e86cb11f605f403b8963140227543188645095a13f23d9ce2719ee1ecc5f68ab5153a258404c80970bf21a4c5d1878f153235e47174bed9242217c6f04ba39c4e2a7434987b31b362fb441688f715691ece4b08a9d154a1ecc2fc8693135a33fc54c49ad813a025c528807d0a92152c26c850c8f672a945d18aa10da6389c4b08a9d0cde1ecc4d68099012e17e43498e2b156a23345468dc9152a35dc717ca850c660344716c0cd022d1ece7138a9d0cde239447089210f6526b65528e27153a33dc4d68e2b156a245c4168e2c9b9317e43498dc89c5b2e8c55086d30ec6389c4b08a9d19ee027404c80970cde1cbc27584f51bc62a6454285430c3a047a715c69711ee027404d8e2a935b389c54e809d013626b455a869711ee38ae4168841116a200c55449ad935a2a347138a9d19ee19bc1d18de3150926b67138a9d19ee01ec03c8357135a2ad448d8917112a23ac23e840108bd26b634b88fb19022a5404d8099135938a604e809b0fb61f9445988571551389e03080650d1d389611187549c4701141244e21882e0dfa5d1c06100ca2e8c3474d998cb2) (ReplayFast.packedGroup 6 0x54008803ea057011412550298f6e16043de50218dca200481050278dce20343915025808a147a811c6e520431e2438f501f8fe2177c4464fd38daa21247e9501d955235845565017881e30645de859f0cd6405c312446391da23a42318666a0372dfc47550198b8a391280bc0b11eb9405636f8b70a027212447c501190ae1d4a807c83716f140367ff88c12017180449c50098ffe017c4f950078bc24016418888ca0072a8c5388b92a0031e1c58e4fff8dc23ff62ff88c09ff7083c1058b709ff306a47fbc95f138d3fd63388ff38bb61b227f8cce30bd93fbe18884749fdb093412581c504393fae4e889c69fd30c445374cc59012331473488e89fcf2d1c2f08b20998b207c37388eb059e0b1439187d30fae137c2e38cc49fcb17443644fe38baa2e4a7f0c42f17493f7e21783649fbb172c2834fdb8f063f6618889e89faf181426f84c89fab16f42f64fd38e022dbc3f38b909fa310cc2188b929f9f17e44604fcd8daa230215fc1e707c60c2c14082be9f971d7c3804fc9883e315a7e3c12917093f162f0851c9f8702943274fc1812a02443664fb79f6e1a343458b7f183223aa7dfc69316512a7654e80150022004c4ed4fbd8012273a7d6cfad02553eee0bd80a5029e04aa15fc7e9057d3ee636986d91f613ede47488ed081e2dfa7dac1b51f6725144c24fb1807216bc27e800913ad277649c89dc9f5f1b4c4604983930606d27d6c97f16dd3eae34e869316653ea614787d49f4f10641f384749f4b0a747464fa38bbe17645c94fa196062c4c7cfc419078d3e76298853711653e6e4fd8d3914113e660678409069d3e5e7cb8acf07362ae27cbc39307222ada7cacaf10fca2bb27c9c19b02893e461cd804504993e3e3398b329f1b2cf43be8ae29f1706540dd4f89904601cc7c3c4e70e453e16116875c9f070a7477087d29f033b843e84f7f8c4a136431d4f7d811217143ec8a73053d3dee3c787529ef317242e284c89eef01fc04186b89eeb2b245628e5f157d3dce0cf80f29ee32c0c6f28af09edf16fc2f84f6d959238cc55b4f6b8b92143249bc6db126d3d4e3398b2c9cff39fc7a94f69883e10bc5734e7f91f6379473f4f5b9eb63d9e5a587e516793d966f28af31ec735845784f6196962d3c5a28f5f905e1ed27aec19b02853d6e5a58f4f16793d664a18aa09eaf391c7aac7e50dfd3d4e57c8c8115c93d4650489fb1e9f1b5437f4f339e662d1c3f28b389a6f2cf45718b4515ee1b4c69b4f4d8b9a21fc7a5c0850d7d3d26016802b06a11aee37a88c88d6f1aec04386b69e8f020c03f86be9e8b226445187d09e8718147a0c6f311913cfe0cf80ee9e7b13842a14f3b89b2150a79cc19f01e93cde37787529e6b23240ec834c80a7025c0294f338fbe1fbc59b4f31802e0bd414f806300213cbe56080db15d53cb6795868f0c3d3cae31181710c3d3ca630388c89e1733dc3408f0a9e4f0cbc1668f2585821f4a791c0cd02313c8633989da9e3f12e426e8f149cfb005c73e4f1d8eaa1d7429587a49e37010401f875c9e331b4c1088f1791821cd4316c62d06cd3c563e88a7310553c2e329868514e601ca73ec0c71c130d441a782cf040531ee0bd895e9507180c2b785670ca629fe274861e871310641c4847494f71b9c30184df14ef15bc2644a738fa20b1c3ec4a6f83660e5423d4a6b866e10641c48ba494cf2dac37384e70ae21f42531c1e717bd297e3ba8e0894af1d8463d4a538ec6304a00eca41003929465148a56949f28845294a45948a2942518ca49149d282651e8a08940b28b45024a039432280a500ca39140127ee51a89fa93df28744f749ed944a27b24edca3113b5296e4678e7c8117285404549c5942a27124d9ca13136500ee014803a8063282c01849b1803e26c2506c2ed1e15014e0148052809f00a4027405180520142024c08f0091011e04780468097023c025404980660122023c033008d012e019804a811728340454015802a022a009c01301150046008808a803b29ec00e4a5794c60072529ca5b0039294653f801c949f2a0c00e4a0994ee0072502ca670039280e529801c940329cc00e49fb94de00724f7ca57003927b652f801c93b729ac00e49c594a200724d9ca4f00390206040801c80ff01fc00e40418082007201fc03f003900ee01d801c806300c400e49b194120072041c083003900f601e801c80bf271402f4009938a00224c7c9c5131d25ee4e2897a92a327144a8407793da01da4a0c9ed1281253e4f6894e92b327ec4ac494593f6251249ec9fb127924e65008938931728044c54977940225da4b7ca0112dd2536500894c92cb28144b249af940a27ba4cdca0513b52666502899a931328144c4496d940a25b24b9ca031331259e5018972868326c41a04965935e0d024aec9b3068101de4b3807692b3259403b405f92ba017a4abc95700bd25164ac805e8013251400449419282002249ec93d001124e649c800897b700bc5ed4ea7906e3a9a5dac03517692dce01b8b729cdf01047374dd18c163742615c9271855396e3698e5a9dcb1b9c7724ca9902632a2602c09b180932de4178cb68e731b6c39c4c31919630c2736c0411cd93a1e4678e869e270e9c72c4f11919e360a6bec9211af9337e3788cde99c31bc4670431781260c5a5e5c6ed17950c560498314836b02440da40bd8046)) (q (ReplayFast.packedGroup 6 0x340058a01147a472c5fa51d587f60f5a8e9c02b005a47462058352a39f0e1c7a451cb801e00340058337239e11144f651b1947a003c006800b003a17d48d88923148a47268e58cf0a36301a4033802f00d6002c01691c90286111448d83d711860fec413872296ab022c4378a3d001e00340058865003a28d44398a0100d20a845aa91b123a228828e7c00f001a002c8e751d1801e00340058bf5239f0cdc4f691cd87ea0f5a8e5c00f001a002c33786651e4146c62fa802f0056003c006800b0bf2276c31286830cde46c25aac08b10de01ac0348873001e003451e800b1402171c2e68a21142a019c2228a2516aa0cdc5fa91c98bea003c006800b0cda471e2fc89daa38b284c505801f036206ac7d151c38d22247a738c4331ce147067628890a37f20f435788fea37b11e40ab8474a377038c85c51b98d261b228dbc3091daa223a8dac6af189946ce06d80faa36336fc522518b801e0034005878b0f32462c5005183805e00b48c151af81c218ca8d6c4351daa23e28d5c29b0fa546a608b91a781b6280a8d2c42506c540368068556a34717e43224d799af223e28d0c8d91489467e195827aa33b236c720c66f1c81466e433886501152db62fc8b6ca333261c0f451978ea61d644318232a32b1b5c36c8b8aa3270c44123438986220e228c8c4f51b6d463e08f811b032206f28c6c8030fa142d62a390b50a95462e10889eea3131cd406c8ffaa30f066433651858fde00728c1c7db0fde1c8c51a51818b8a19aa8bfc195037945f634e8e7e91bf1fec1f688dea2f720344058072a2f3084436e836701c224e28bbc06f00da20a2239c30505d6411423981e322eb0f841a9517389ea45c63b98734a2df13042de850ca2db13e427d8b70a2d710442098072a2d3100c2028e6900e6167c4745167896e14328b2c69b1ced458e06d8acca2c30f6416283de85c30b840e68286a2bf0f641ee82f71db145760ff871ea2b70c443c18890a2b31b444639157a2621bfa8aac3ef035a11ea8a9c365227e108c4af515188aa0f5a8a7c57d09a545360ff880d10160d341a8816f00e540463769010a2971fec46c514980722e448a15147875a32928a2c6ef0de228228a1c5b52283062c5b7513f86ca0b9c1b3513d8bf613b431a4c3d8c42188c0b98c3c97b33e645ec513b809a151a5c6c6db171944e638b87190b4544de009801500791aae3558c908f5f1ebc1e5513590ae1d52899c02b005e189a898c4cb0c3d37e62738df8a25f0254047851f152d44b635588f6a2570c5c7f6512986521272893c329116944963ba8ad8a2471fbc4465121878a1eac47c511f8cee19e47e8511d9bca2bca88dc30908e9446629284b709d1445e25f85c30a0d445647b8d61106e2cfa889c431222320fc47c4c37903a30da887c6e7101200b40178722a21b4134460510b8db634ca884c039006a18d2883c94900914416126824905b60c5a881c05f13c944062c48b84a1ff319c2da851ca1fb13d487dc72f117618c287cd0ef21ea345487bc67b0fea235a87ac67d07d6236a879c30d112543c673a8ff31a2943be1f490ed8fee2362875c3e911b143a61ca81b308f1082e36f820b0e61439e30f90e58972438e2c884e8a1c31a746d950758f1641d286fc4f50a3143764a68956a1b71b240bf86cea1b3106c83750d78bbe162c446504183c6410286ac6e11181434e27690bca1a306c40ae86caa19f02ec312418d835203640c650cd8dca1e8a865c6d31689432616e824aa18f180c3418620a18b180c341905ea0c71b5c4e584d283a3074483150c38b1a2232860c6031f5542fe2728622a17b17ec31850bb861a1fdc44750b9812a3e8a85bcfc1213a1b3285ac5bd0bdd427e84f8664a1671394858c795215f200438e50ad858a1f4a855c60b119142a64b98288a14719d48514fb38d961b240bd81b50bbe3eca853c5e11b66056436650a58bba1f8444650a3824a1922850c6490afe193a84fc19b0cd542760da89591309426e36685850d9542163c3804521094266118875ca12f08ac1bf4fc5807200cc7e28a64a12b08446305093901223c2848c8090e45423e4af8949008e1472846c09501221b3a845c3e911b20ac41e25089886610c45b750878baa13c428e508598ce16dc28e50838ff6298a7efc3371fbd420620f9076a0ff03140ba507d91f610c421988db11ae1b2481f83e90b0e2e4a83dc63920bd41e62c785eca0ef0f9c6a650758dca320a525c16d023d00262ac89df00be292c0045073830202940965071830e05f407f506f83161a6c5b7506d8da61d9c381506b802627ba7f9c67b1fe541a631b863101520392833c0a10bfa18ca832cb9116de1a8481f8c670cf63ed436650638f5e0a22011c02300422d8407e506189ca1c9282fc4e50c3d41762fe80a50c65416e26f861ea0b305f4365505792fa3452627c6af189d41563578c90a07f1a8481f50178d0623a44768603202e118a829c8ed11d6207c507505193362dba827c5b70c61413636c86d71269412e373871ea093076c14f50479632106457b504585be0ba412344ab89562302821c3e102420f1a820c4cb0e4540fe63386c88a231444366503d906e2c424cfc12d133e0a2281dcb3910622cda81ccb1310622c5281bc205126d40d6447888d060e3e8a819c6f505261f4a818c1ab08ed40be0ca849ca05b) (q (ReplayFast.packedGroup 6 0x197c7c951a9832e03ba8d0c20507094246007800d001632a44f791cf236200bc015802d1f3628a4848801d062246843ed87230da21b9c51e882f0fc62244398820f22ea471423d51a1801e00340058ca913de46c47cd8a29212200741889221111e20bc504919da21e4682848c00f001a002c017802b005a424439187db1026485452250918dce28f44638f9b14521c9c007800d001632a4045802f005600b41a8835307460f8450190911492210470689ed243229148c1c99511b542461f088c7239e466c8489182a3370f8451484171a99460e461808b001a246448d919b10ce067c11a8384a123003c006800b124246745224da9924a36a27cdc08b005600b41cf83509b53112c48c4ca9811600ac0168a2187420d4250ec2e705b611d250ac3a106fd26a6373909081172854015800f001a002c0169183148226a451a835307c2022c50e91e70fb632a48d0408b801e002c0068da9140200ac01689a9146a0d4c1f0921d1442484c0458a291426282c00f91b108ea11dc185830504220d8c45e83690e6a1cc40bd9227244a16dc0ac858d172536a64d48a3523062904017802d0f12310a4d4c00f001a002c8c18a41243a2884909808b145200a4016922108ea0c0c4d48a051b521e6c911827b040a0ebc8d44da9801e003400589a9140a3e6c045802b005a18e46d45223805200b43cd82749353484c0458a29243a488423a91830ef648a491282db2456488c26887070dfe071411f86d304360c5460189a8a45748849149225040a1dec909808b1452487423a830323062904014802d05660c2c5ef8a1d14721e4413a5223a426022c514921d244211d49149223244b2884007800d0016484c90e8c6113da236491252298ef6022c5149213243a2884910847708ea284c505801f056e48a40ac858d12ae34544c5922b06d20d8c0bd88bd06760ce449c84cd0e0607a412283050a3e146c2d4895ea45748a42c69213011628a490e922108ea0adc911c4770ef6488a914d213011628a490e8a21001e0034005922108ea0adc3bd8477005600b4913922909a2161c3fc851f148a090c90c8a1d06a228941d78337140603e41b25229a442489c3bd808b1452484c90e8477244611d2913ca21001e00340059213243a31844f688db244b48645225223a44a022c51482db0356488a912c08b036228a2911d1831426282c00f8d151722257c4d383150486421a910c02b005a45d28d3c6cf0b56178a8c1c00f001a002c8c1800f001a002c0458a29243a2884909802b005a48641a88353144a0f8419b836508ea0c4450e83af234d487e27a85e2a43b002c007800d1442022c514841913da4864522802b005a0d4c7208d109f3700ac016835307c22884005800d001e3e6c19b89ed2432291446d866f2265460e8c18a44a43700ac0168352a43300ac016921788020d4a8d4ca0301b60da27cdc08b14522884015800f001a002c01691a9083227b41a983e10802291472088da9d833e6c1508ec0a307003c006800b242e1f7c3f7918314121b9c51a5217805600b490ace9706a546a68d49213811628a41c68a20a35328841b280d1011628a40158029001e0034005802d06a60f8423b81a523514846188920f8bc22242906c45707ad482e1598474a4131a5c64052078f221d52902d0dd008d480e17a87d2a4030bfc23351ff8536115c1ef51fd8d5e13c431851fb832203d28fcc425174d3906007800d00163904790408b811600ac01683f506a547de4188bcca3eb08cc3ae51f38fca3d428f8c62f0e6d47be423895ea36300bc016875f0ee246c28f6c43706ca062447d51eb8b12235a8f4c4d10b0a14628f3c02f005a1e5c39251e5805e00ac8f1c68323c3180c31251d3928a26fa045c00f001a002c04591d31489022e5128a21011629248e7842f066e284c50588f91bca316c1b283631daa062403b89a1066e10bc845802b001e0034005802d06a20d4c1d583e113de23641e2820922420a22720c6031c81022e015802d011611f61a8847d06a5476e2d991c7894e155a045d1c71442022c8ed8918a3bf17e46b551dd918a245a82cc69f20b10d2e071863281172884045834b089e471c8ed891b0d2200ac007800d001600b41a883ad1ad6280a8edc02b001e0034005802d1196473c1a8835314020eac1d683f513de280c51291d98422475e06d91cb866e0d9a8e4c945137e0fc28e3c02b005a0d442468352a363310c51c518b8d6a19925aacd1106a50d2e510882d011605dc8c58b550bea113c0428087001e0034005891b12462494522801d2362280411d887b069632c451a51b1801e01ac4348a3d0ae647228c5c8bb0bea284c017802b001e003400f800b005a230c4658a010bfa17e42fd89db0c4a1a0c3378a4511ae1f6c3918a350ec61cbc39884fb16e52d56007800d00161ad48e3434b8ec222ec6c78a1d005600a401683ab0696123c138408b905a2884045808910ce0be4438887505e60bf45aa91cb001e002c0068a01003a288451e86db00d615cc8d887690bea00bc0158029001e0034005802d0d2218943378db31b1e28143988a1d231609d25aaca210116219c43a82f305fa003c4388a3d0016003450086db105a003c006800b003a280451a8761005200b46c78a1d075609c2045ca2100d2003404588650b9a171c439886f05422d548d891cb801e) (ReplayFast.packedGroup 6 0x28c42128a389f37002c41684130eea00fc0208a4114022f7c0f18f49819e0d4a520c6ed11961d7251cc00b1012200c00e846b105a0d5c4e28b7f0826203c408803f008228c441b8a010dda1d743ab88c5184e290451c89db140a39fc3c986910406199c5a983529c831dd40a6803113622234447830f2375308e518800b007e00f46118a4f073e38e665e837c9847308c682ccd513d9308e2098f990756080c1a9817102c623b42428c46970b002c4e28e0d13da1004524880910222dfc5c288ff184e1a444ed813907ba1f1c5078668970b002c200803f007a105c2128c47149e058c1be83530742080a524c00b01023b646824a41801628c400e8a51007e01040408083148227ec4048a0910fa32dc41888f914021094372875d119e293a520c00b003a1e042878a3114a200fc020803113661be452089ed083e383488988fb18b6309c416883710621a4435889db1402282403b86ed0eba1d5c4cb88c5119e1e943338a4f047a048419b838d18c20f340e6821a9483002c5188a510fb6271401889b313620ed451c888d111e17742eb8309061e290403b8b6f13422e440a68b7f14121b545e68701038e2f5a520c6b1085223fa51cc00b1462294403f803f008202044e2882d106e20c45008a090dda1d745bf88cf149e119c2128c47184e04e44ed4a358d3a1b22516c00b007e01043af8763140228a637688570ead2866369806900ce197c50c4a258c6a16d4319406797be298c0334a199ff62dbc12382b71721197e10790450e61022e06c863302fe03ea035c24501f901a60f3806783ca2e12016c3a5087e3a1a015c44b003f0e941be400b81163d2400583a31431003e376886d2355002e0458f49073e28a40d9800a801b21a448c400b9e92022c1cf8a2900ce48645129221239e003c006800b074227bc23b847b083e0c445248a4100ce00ac0168353239e3d24045839f003e28e4467885f2336248448c4067805600b48ba800b001a003c7a4808b074227bc1cf8a2914de003c006800b148a3d24045839f1452197c51a83a113de34e4504801f14720c0c1888a4110ae23643ed80671c822812033c01f1472003c006800b148a3d24045839f1452197c51a83a113de1df469c8a090622290442b8067048a1bb446787db0ff21bf428d84eb0eba0db43e8801f1472003c006800b1e92022c1cf8a290cbe28d469c8a090dda308c467806b1192180c4ed85710b8a236c48f92131491019e00f8a39001e00340058a451e92022c1cf91cf0cbe28d41d089ef0efa34e450486ed119e01a4033802b005a23643ed87ef1482215c7cd83031c8228b40228249040a0d4c20a88c90fa60f3c71c4e419e92022c1cf8a29003e28e43c788b30ba206cc72086ce9f37197c51a877d0116233c007800d00163e441238a05040a330a76bc7fb1c930fb446c4c23801e0034005808b1e920e844f7839f14520c2c9108a6e94271a9c6b04a0b8f2231ca239c92711d5007e7a4808b0742007a017c4f51bcd00a60688384803f308c007800d0016007c349860313b5007e61185f50cbe28d4007800d001627bc3b386d317f63e6c8e7802f005600a43188cff0c6613ac27c8a0501a2180c4ed801f143218e48998543022e19bc2e88ed6803f197c51a800f001a002c4f7876714521b4c5098a0b0056007c0d98d7701b2035433a86711ff61cc491b84731725308e005800f001a3e6c7a4808b1c92276c8f28a450746003c006800b13de28a48e7808b06ae284c505802b005a280c0d98e410d9e0d4c6bb8c3b0b560f8434e869f14de11dc1828c2308793926007800d001628a4017802b0bf21a4c67f8a051c9218e450189951aed48de18581e7048d48d61f7867911b548ce35688faa46303548b6522f9f5623da916cebf0039480e11a82fd240548ae24d8497115624a2914c4f51cb5489e2e883031165328e0688ca2a44b06cc07d52239292011a90ec0d1082e0e0290dc4551231484e5098a0b003e17e4613867923fa109c2148b9284d3233413451e790b61f428e2c665236317343e8519d90de1acc48f510f82fa05fc47d509185e20cc27c9c91f1132246a654c455123d28f617d82348cbf003c006800b233a197c20b9221212228e4016802f1886003c006800b0f12007465489ef239e022c51e8a4908963fbc5144a3d801e00340059091147200b40178c43221e28f432f84170f123c2400e465f805e00b48488a390dca1c8c3ed8c43001e00340058789003a32a44f791b10cbe20b4007800d0016223c1888f9b14a1197e007800d001646748488a390dca00b40178c430f16197c51287230fb628b4007800d00161e2400e808b119e32a44f791b10056443c51e91c51f260d428e2c91912463f645144f93801e0034005801d01162924418839f1f2538e62fa808b119e1d7471c83848cbf197c017802d212228e43728c430f16022c4678069001e00341ef91c50542022417a85070eb94716007800d0016443c8ceca45244200bc016909114721b94643465fa44200bc016909114721b9439187db18861e2404588cf001e00340058ca913de46c4464865f2436247c52491c5233a1f6c007800d00160074034806b147a209c41883fb111e0c4451451c59492003c006800b003a01a4033806b144a05240a18663010a0a7c3ec8a3d104e20c42058f939c1a28a232fc0670016))))) (q (q (q (ReplayFast.packedGroup 6 0x1e408f811707460ebc0688a8d01ea2a24212860706d2188410887caa52b033431052938a92459c2a54c93813602646495291887e4a3c0b18b7aa51f0e7c1a7528d87ce2b92945c32b11614a2620083d6801b232c00652878fba1ed2316c8bf0c59438e5b590e2a50b2b945848de316054a0e1c18a3d07014a0614e87d6a4f30d441a6816f24f149fe1a6927d87fa0ffc039527b8dd60d441a6871f0e4205bc2cf927985a601ca93bc75f154a1b9c8a6871ea4eb25a44ff52738d3a23dc31885b709f949c633986970c9549be48f88c30fa5444616e9110a4db235c46d87f507d63452935c3d907be05cc1628072a31343ec3188637109622ec2fd85fd231149a63758722a4cf182c3048a4ea4cb16840b98072a01717fc805526382c205127d6c33d1181060e32786450306054c7d65261930204aa92fc8ed11d21014632525d96fe104c476525b8c4a1c6c1a952598ff224ca92bcff30d921b2c2ea8157172549564918875089a2462929ca8d0026004400a8a4ea4a31ba43758a4ea49f236c926c6c308ed394658b8b071ca22bd2925c0cd069d492601380250e0d491e02f89f30ff9491606380cf02894606301918119d5490e05a8f3ea4832a1400980150022280a91fc8c506fe0e0c0ce80eea2df152c8b78546a47b0d8c1b2821101b62b1268bce3b073206cc68b847699f335f467c4fbd861e2e4a4a1c4cb036603dc526809d012e023403d8079142201f4312861f017618ec07d81010a1e036406a8943153a17e434986311cce35dc85e84eb0b1219d42698545138e273c3af89d112a213f450c804a928706cc2658625017603ec06a80f70c3e18ec2878943149a01e4508807d247a1afc55a86670cca1a74058856f1aee42f44e2858909a6070c7de523d8996187c3128943036602ec07d80db151a035407b863b0a1e2934508923d119a1a446bb8589217a134c4e38b8b0386031c7a189c4a17b129485e523d99d61994312861f0176250c05880fb0ade036c4e28a8d2477233435d510180f601e403e85f50c0618c43498a9ca1a3132c0d98d27149a023403d8079142201f4252923b0176189430386050c06271454e81c30d2635dc83390d1220148ee25281b3149a284407d81010c5e03542898d770b12134c4e389cf171625440f2804aa4731f6c443916991e20f8423d400b801645a25ecc00b17b145ae005916aa26f002c89b4c37801630da8bdc00b22f5406e005901a9f6f002c7db514d8016453261ec00b1879118e0058462a0a7002c829502d801640b280bc00b202d3e260058f88998b002c6624f8380163e0a7d2c00b1f49020600580809eef002c7bb4f4780163d1a7c0c00b1f013c2e0058f0a80ff002c03f403d801600f2041c00b010500fe005803e8083002c0204f1b80163c6a734c00b1cd1208e00588229d1b002c7464ee180163b82674c00b19d131960058c64985b002c6164be780162f9a60cc00b183130ae0058c2a941f002c5074bbf80162efa5e9c00b17a501ce0058072972b002c5ca4b7f80162dfa5cbc00b172d488665b8a08a433167c2745213819e18828f2c639022d473e2c88570a3770b2c1985153873235328a0c165028538e6273862494931fbc5ef48e7801600fc01e88e7124628c48a08e3914913906161829e9493239c4918a4f146234148a088e7124628c4720801d081632941a7800b00fe271452488f102e232f40058c4707ae05141618a0e949328e452488311411450600588e7124628c42058081073e12145278cd513da45041eb88f114723b628a0c00b188e01fc4e2914102ce05141eb8a0f05860d4a8a0c00b00fe05c434189db028a1a5c6238de513d9239e0058e4108160204473914107560cbc16688eaa283002c4738e41081602044e28c5111d628e416685a1065e01cc412817103fe0d52473c40b11da002c20588e7094227148a0901b1c8201fc4758c370b422094168913386aa03340dd48e78016102c4e291412036282489984171c82007401889b313620e1c1d583ad073e27bc5018a4f11d61f6c61b88e713f628c422289ed066e1b543c188c10e021bfc2548c6106ca08fc0f2820d01ae02a44478939106638028a0c00b138a01b47348c50a267102c24c849d075a44cc0b688eca267002c03f81ba9c83102c4938e41201b206c4754e41924e102c72088ec9f3705a424e4e41801627147344c2382da06ea5c2c5ab2281239e00588e7147228243ed89c5006226cc4d8868d186e31944fd801d0daa1dd4418888d1ea21c045e687b51ac223e45248c670b06071c17184a7031627b44b48e010782277c8064a39801627145bf8a390d1a2e1251cc00b101227145bf8413102239044768c2314a244cc51c4e41801627145bf841302e20d3c1c38a39801627145bf868d001620244fd8803003a1dd44e28b7f0826053440887db006226cc4d888ed184629447cd8a4f147222344478e85203e1764184830f1a2a256c720898d1e1a454a7cdc00b007e00f44668c17070a0e0c4f7841707460c448748a02970b002c401801d007e01045188f9b149e2e1441688371402466e37688cf0eb944ce1c38399069e03245014b85801628c44048811138a2dfc20988ed18462e145284f9b801628c44048811138a2dfc20988ed1846294451c8cc69847248c6114a398016200c00e880913f627145bf87db1f36) (ReplayFast.packedGroup 6 0x1c2c38788b28e93027404d80970ebe1d8c45985490e922a9295cc6450f5223da95bc06300ca1bb43728828a56b030431d52b38dda1b9469752b1819a18ea952c61f0c4a3d6437a86f32549440e88185e2a55f278c2f152ad818e1892955c6ff0fca2aa4954c6f5254b031c4e252a389ca2a6294bc7c90cc9443644088b29b37366c47b4e2d828219aa715c23b04e9373604e809b0fb61f946e64d7f90b22aa26b7c4bd09d1342e04d80991a15314e25e921896a73acc11949d386ae081c55a88cb13a6026404b8079019a045c31080b501e9274e39387cb0f6626463728cb2927b026c04b8229075209e2103c9d31532081c34e90d291ff3d0c94f42078d3a26443af8e2d01a22d4c552893d0f1a2a246bf8d6f0f122ab44e98a9911fe300c5528a8d119e03445268a1125462a1406a80451272081c7f68311152a31366298c2491ff274c54c8b53154a264449e8789155a31343af8e2d01a21e345448d7f1ade2a34526808d11fe38ac9518a8501b201147008207860e081c12548ff81a2293404c8097011a035406f8a851c02047441f83a711fe109c54a4e2b9c5a03445a98aa5132224f43c68a891afe2934508893512ea38aa6bfc099012e35fa715c9d315322d4c5528991127a1e245568c4d1ade1e34544875f1c5a29340468e2b01b20114700883f060e23fc173824a9c572a340688099012e2a14072811d030e05ec1d38e2b152935be5a98aa5132224f43c48aad0f1a2a2471680d113a62a645268099012e023450880db01c60384542811d1ade1a748698c4d20b62dc26b7c3911add416e21a883f11fd35be19c8209234a0eb454a493d9c5a034404c80970d3a24f406d8c81150a2a541d6811c927b24f45464a7f81c20d74886493d96a62a944c8875f15421a744e98a991c5a23ec20b80d1119e0e141c08c25040a08a41c383a3152a2a245428d6f008a092c05d846f02010d0649e83409323274c5a98aa500ca264446386e50dde1f2c53f499193a62d4c5528e2d00fa26443e5869d11ee20b482d85070c0a12dc30f505b8d3a034404c809700f601943ab8753118a233c30f8a8d09d2036c640801b150a2a5411983b1023926464e98b53154a38b494b8ab1254a1a7447d88f7082e20b44c887db11b20f84954860520b54aa634e807d0a0e1d5c3a988c5119e188454680db1bca2a1454880c11d6627124c8c07d0e3a1c7c26f85070eae1d4c0ea88c5119e27143108a8d01822642952d2971562274c54c809d013619bc46b87db0d3a23dc41688b321c22ab294bd2971012204c94ccaa91de62ab294bc71f0e3a07e426f89c50c0e031c31090c70f6538b694c89d315322d4c552869d227a18cc31b85f5117622fc2fe84eb11ee20b447d82eb254a4a5c95482050c5a2a3446782290ea62a243728e2ca55320b475d875b91861d6a952c77b0f0e2a8454486e518e61d5c5468205252e0d9a94cd2990d3a18ca870c66f21c14a6634e8b53154a4a642fa8789155a1e344e98a99254a1884953c66f1b654a9654480bb019a2a14950c39b008a03f294cc75f13a62a645a98aa500ca2a843e5869d11ee20b489e86370c6617d445d85fd11f60bac7168a890f222ab44188aa90c3e132c2748d9516d538b65a98aa50f96187c54c84f1154229340468a1100ca132c2748703097a079449a8b6f1ce62a34656c8cf1191274e5a98aa5149a027404b8a110a1e32b4550869d25321d7c3c9878f15122ab471686370c6623dc27588bb0bfa17ec41e854309fa132c4e9870303ca24d2716cb531c5a4a626bfc387073635fa716c0d10132025c9508e2d15094a8e04b809907460472950c0d1154a1a7404e809701b62a3495192a10a854a8e467874718a60e12950c78f155a358455484d90a4a23dc46786ed105a1d74117929f9e52271294ccb53195a1a745508aa5149a027404d8097011a28442a4854b09d6132c3188637117617f42fd80d111ee23ec416841705d6061c94c8a851cee2a34467838504522a243be86ff0e061f6c0f288b3126a2ab441e8b6ea533026404b8e2ca52f026404b83871a1237045424cad96a62a943c58bfe96a74a5c34e8b531be232b454c4df1949a027404d808d142213d467f863721f622ec2fe85fb105a20dc420884b11f61cd45568aa9030e20047fd8df111652d4e5508b530cde38ec6b98ab0995b1c9c4d6879509ca2ab4656883721f54a5e393809d012e01f43af876f25262a625a9c69d16a62a1494a8099012e17d48808cff0c6632b454c80d10c2a47925a9caa111e601e403e86bf252e4a6489887630da62934046807b00f2284403e86ff0e061f6c15d929b153a2d4c5588d1b1d7e39d43fc905518ae213402f8b9113ca2dbc0c3910f1cf24a762f186cc96a7018c03288f119d610045a9529b8da629340468a110bf2309c6f78e13118218c417580d901aa07248b652998c424a5e526808d00f601e4508807d0bea181c3018605220218cc4e28a9d01b203540e18c271c2648c6175916c9ae71a74526808d142239d446b8d1b20aa315c3fd87f9109a41645c94d6f8df235cc94b8a851ade48c4310866f0d3a35da918ca4d011a01ec03c8a1100fa17d430386030c0a2a744e286a7184e37bc0e186310852109c9184d6f80f601e403e8aa50f96188430386030c0a35bc54e89c50d4e309c640841714b62a3294bc099012e)) (q (ReplayFast.packedGroup 6 0x23cc2358d1b105a21045548837155a4c2c426884b260e0d5c526808d0d3a081c99793310d9a4ccc07b863b0a1e178c4f08fd312bd4cce34e8511154a4c1c1ab8d1b1096213441b8aad11e611ac416884115524c2c103932f26621b347e9921f949a0234700896912ee279490f9068a6631d8c526808d142206c40d981ab1c02257c4bb8d1520d21cb427a8a990f362a241cb9236a65f2934046909b036606ac5428e0112ee41a427a863915314cb603d807900fa1a4434b8a9d2652199a995c2b7057a11ea97fc58d0b0e1b3a96ac2b506293f4e3518e07885223ea639c15f172114469838d1b105a31cc37c8a4d011a284434e82070a222ab441e883f1c0e3f4c0d983991aee1b342ef8889110a11ec23c815f08524b547d189c905723a227e9ca99040e18e45424e07955a233c1ab8749149a023428785e10c761b3407b81ab1c0225dc83484eb0ea61d7411487a48a23081c9838d1b105a31cc23588f31c0e1e3c54c863b01ee1a749838d1b105a31cc46787491972315c54892ff084e10a4103869d1a364c1c1ab8a4d011a284455481230daa211c38187011c021fa44bb8fd320d206c42884e07813a026c459930b0fb6381a639c7490ebe1df463953298ade4c32993c6d30e614c963018a9ca6471f9436a8d3926431c041f0931f83c60d3298ec67319f94c6e1bf931983aa080a98bc7f31a294c5636987671b1d4c4e4de8b6ea62324ac45a530f8c1618244e2530d80f201849868017053a050a986c07b00c627140a0829ea617027404d88b71166200c4955309900623a2983cc89151934260e287009a0f341c684530582b211da981c63f0f694c063a488c8a5ff4bec46452fd813a026c3ed87e511661e2455052fb80fa019430186070c0a15c45e789c4a5f319e433b8b909e3f137c78f52f790fe1f4a97ac7db1d2d340e04e809b1a054bce47d92f1830e18ca977c43f19254bb604e809b0132235c46d87db07c222d496e849ca5d70fb446c82b708f54ba61c683689f7b0c247de52e78fee0c3c4474dbd882e36f2972c7db1b914b8e38e872304ce1e8a970c64511ae15343ed87d0a5bf02ec8ba52dd882e336a77ac83f1de94b6e1d08455070143b61f690ec9b7b11d422a8dbca5b31fdc46c82b5111d4b5e1d28e86a09f16e48274ba98c162ea296aca4d011a109c2148b6ea5a707e41a952d1884e31b2967c78518fb01141ca8c7c9843132c61052cd839e2302965c3e711b14b261f68474a58f16ac2dc888ca58b15bc33252c3907e2dba703ce07155136b66d68474a5770c4423d52b79062331a959c78d22b94ab626285710c162712954c7831acd31ce6398a88a54b2dbc0e28934a537100469e529781ae06a407f510d813e2712731c92718a1366e261850c9a6702fc08a4d13856e11d23d9c7db110e23c41f084748e931d245588e3b118e34cc25e8d130c424aa43d94d7d870a09741c047b39552344c69984cb0f662a843a48ab11c761b441038ab519f235f46ca8d4a9afb1ecc550893b1559344e03287b31a6635bc2658aa10e922ac436885371a262aa409187030e0a1f6c6be8cf9156935f63d98aa1013a026c34e893b155a359447b4d1380ca1ecc6998d6f0c722a1429b84cb15421d245588e3b118e1b4404e809b00f601e403e86ed154a1d8c37f87030fb6344c55a86bf0d3a366c94d8aad153a4a5c4594d138e922ac43d98e3b15421bb455287631a66132c36886ff0fb623c41f088e90e06078c0328d6f0c722a1429b809b012e35a44918aad152a0e640d9923908f61cc418882051a2535ce28685449a671d2455887b31c76231c9524d1f813a025c68f4d0d87462a32440c92318a11ece37286e900fa14343a48ab10dce34344408aad0f662a94554809d012e464454c8d1f89ca1512440c09d013601ec03e8813116622e449088809a1b1b9455286e715521d2455886d1013a026c3af87091a1a2ab43ca8a9909ea1cbc699882d156a248445a4d0d8e922ac471d86d10ebe1b9455286e7155220bc3978d0d15121e6468f4d0d8e922ac438488f107c223a4368875f0dca2a943738aa9105e1cc4102872f0dd61ba44e2809f118629340468a111b1e082c1078a8d1cc62a54188839708f611d40be916c8f671b9455286e70e922ac404e809b00f601f43b48aad1afa204c88647498e921ecc39386e50f951ece3a487b319ee19bc463807d00ca2a946b98aa10dce1ba43758573138a19b46e880b11522343446d8c3b25760f8454a8623069e36661d6863a9a1b1d2403e8aa51ae62a84374850d0dce2aa4337809d012e13942a287951a1935ce3a4866f1ae62ad46cc88d6a55705041ee4d998e9219bc46987ef155a36646e64749a55a234c46380650c3e4b0c5508d6f25561d8c3ba8aa5155a4adc3a452ab918e4ab430f92c3154212f426592b30da24aaa961c8c72576187a959d2ad118e1882956c8c725661ba437589c5255a4aee3728aa50dce2aa436884e515321dbc27a8cb70e5e2ab441692baa5831fe446b52bf8cee235a959caa1257e1bcc37a89c511a64acc46386d1013a026c03280c70c4a132c6b786ff0a6e1f6c3f78aad116620b442c8d1b15694afe46992b315421b445548123257b1f9438052b39542027404d80970ebe1dd43b1877d155a2a9454486ed25664adc60288b30e9609e41d5892aa577027404d80651ade) (q (ReplayFast.packedGroup 6 0x4a5c9764a5f81ae03fa289cab50a26297a697c989155a2ac43f786f900c6019441585e10ef6143c2888ab511961d2403e888d112620b416f875309d6147428c804509a234bc2358f7726162aa2867d30d19d53dde0468a111aba33f4159867d171d34be3bd8989155a17842888ab511962ac43f78d07911a20b454a892f03661b3434889169313144455a88cb0df21d2442f898915121e44697875309d6297e8808ba093131dec4c48511156a249454a839903662484558885f0146011491b80ff0202028452f8c3b19fa2a4455492fb1741297e0468a110cf619f44a28971017926262888ab510be1dec28780a311961be43a4809d013601ec03288b70f222a241cd804513121d7452f8233003613a412489538a222ad403c807d12a6180c35c91dc94bf026c04e8511156a217c45a87db0ef608bc52f87010dfe132c4a986030c0e18147bb91dc94bf026c04e8511156a217c45a87db0daa2aa46b4800d1562115422588d915220f9c54a498989d626224a9c6f90e4e1f2c2888ab512a6187a4c4c511156a232c3a491011191254e5d081228147144455a88cb0e92081452f8a9901461d7c3bb89530ea9028e2888ab51a0e2a341c98a5f153208144658749219e1d743aa84eb13121e445448209041a011428e851b0baa176c26692a5014603fa952ca4d011a284406b80d316e1028e0228511149a023450881b3035206bc5b78077172224d44e181e701a60cec7c880fd06ca0ad415580a3079610ea4c4c2050e92144455a88cb219e1d5452f8a990e4e1be455685e10f4a08f49528aa90fba357444688931a120acc174821b132626240f452a594be08143a48511156a232c867875d00fa4a943ed930b8fa24bbe25f8506a54b144455a87a714be2a6455685e1040a1d2446590cf0eba13ac6838a8d0e4e223417492a5035245949764d098db23422976ca4d011a44c2952c5110e4e297c54c8d07151a2ab42f082050e922ad446590cf0eba13ac1c9851d0f4e2234174914b0a3213446398a95011a284436686cf01f61a44963815d122e247c42a8923088a27dc5588a9121d62e428a5ca4d011a035c07c86cd258e44c693a885498e7224c55a87a711961c9c0468a1103660c3c36686cf0d224b1c48f8855082e27dc6398476a19f144455a8a5f153220b442f8869155a2aa42f08e638fba2232683cd07152a08142888ab5119638a62258da1873e0dfa683ca5f153236840228511156a341c10286f90e4e1f2c46581b301fe03441c2841708aa11dc23c8a9107c20f9c1888ab1155a24844764da19512144455a8d07040a232c60b83a101a20dfc20b844b152a06cc07d847701761242683c38707360e645448a9508963a1a52fc2051b422a344d1cd070e92144455a8cc3155a232c52f89a301a20e1420b844b152a06cc23c8311182e2a2252fc7490a222ad46618aad1196027404b8a5e9347144455a88cb0e9236044d14da181b6144455a83930e9208146618aad1196027404b8e29117e268c52fc75d10d22aa452f8da1127538a610287490a222ad46618aad11960d9420b8e290df21c9c3e5809d012e2aa452f893b0996150c27591010c3d38a6434891f0eba1a442758e769abb1dd46ae4cc39196217c6614d19909a23e4173932694af176441e888c8a23144454a8a5715621d24526808d00f601e4508807d1cc619cc33d867d153a180c68c8a8d073e4bbc54888c9119e2a9482a8c571fa236461f4914a9a3301e403d807d14ae2ac47318673153a180c2888a950df21d2404e809b012e018c0328d19105236443af877d0ec61dd45448aa5155a0eac13c88b30e9e23226c8ca5715622aa43f286d500f201ec03e8e630ce62a74301866f0e021bfc09191309a33398c52b8ab11b222ab43ba87ef1a3220b444686c111ed364603c807b00fa295c5588e630ce62a743018511152a1d2404e809b012e36443af877d0ec61dec5448aa515320eac13c8e2911b20f84464834f040e1d4430d85449b23144454a8d19105a364447c8b791512105c54883ab192534662888a9500f201ec03e8a571562398c3398a9d0c0619bc47990cf1a32370c332527189961bfa68cca5715621f6c46c83e10f8e315c20b842f1a31433e3a487d10fa6433c99688fb1bca105c5bd8a909cc7144454a8a5715621d2446b88db19fa1f6c3f787f90ff60f845548aad25da40fc7318387090a0eac1cf8a89151a1df49388a9116f636441eb90cf0fa149c67398a4d011a284487a8b79066e345476a895e9cc7144454a809b0132398a6c8c82d10ae364455250cf824201ec03c807d0a9a49c49948a9c9cc732f424b4a578a222a542058a571a7b0eb49254a578a222a542058e3b11e2081c5428511152a102c69e86f91c7623cc3a4806300ca398c55688250eea4cbc52b8aa5219e3ca47a1930b138a07c40ea86bb1e3a430460650cf8a221dd452b8aa50996231486792a494af1b4c41b8bdf14ae1cc4447888d203e129416d82b3047e0c4c2f084d3266327344d552a58eea29340468a11119e2a3434e80db217a0e4c6b5905b1cee23dc07d88bb0bfa18b441e81a9254a1c02997ca850a222a5437c8e3b1cc62ab43ba806300ca2094103840b1a7a1bfc38388bb0da6078c552930b119e2a3434e8d6aa6171d247948f43138a1aec3078352a60f186c1a94d3d9c7634f2288c511154a) (ReplayFast.packedGroup 6 0x3554546833708320d8c6d683af151136b65468387152a29340468a1107120c4410683e107c60f9469588f11f4638d26aac0a307462a12686c0a3150a34341da8387127a144455a81231286248c54a8921155a1be471d80a3150a2934046806300ca0ebc2008a8911e20c443ed88251126223c4f487a70b5a177c6958d5525da257c10889490092092a6aac511156a048c4a18923152a2484556831111a624f40468a110842083423a91bd246e345e8e983f2931318e42a149438246250c441892f15621fbc0518a85075a345a4a1caad156236b409180a3150a1d244a187e5155226247a2889911461be46aa8dcd0cde1f2c6bf90e31bc318e43104dcd8246144455a8925152a250c3f28aa90e9226246aa889911461f4c37c806311b630ec1f08a91053a080c1a94d55814635526d6c0a3150a1d240918ab1155a250c3f28aa913123d1444c88a30df21e6c1d790e31afe144c46d4d7f8cde1f2c697c0cd0c4933e632c862493a70a743e949899286144455a809d01361f6c3f28d7f1165250e2888ab51a5e24f60518a850ebe1d8c3bd877d154a2a64544893d151a18e44e941238a222ad4091875f0eea33e44c4412382462ac44a18511156a34be6978aa5119635a646b87490f962322697c0a3150a2f7c0f188d907c224fa68bc0a3150a2364289c3e12495048e28981231531254e110837e8247048c5568511156a38ec0518a850132220447488ed152a1f6c1f084011522254c4d18a8899f7106468749a3875e18e40668ef092a7144455a8397062236b41c48f768a27048c5568511156a38ec2f088e90fb6144c54488811c662a52289c511156a38ec47487db01462a1404c8097075e033408f811501a235240f1870111761b4c3198aa51c161a446f0412382462a942888ab50136027442f88b50fb635a455486d50dfe1c04265895282471c9c28981231531144e2888ab51ad22aa436a86f91c7623a43ed85129313262455649438a222ad43f78dcd15591f2e03d807900fa19cc99240a381462a943698511156a1d2403d80630f962ab44d18ab119f634bc4928a950ec61c041cc87db0fca2aa442c8d170fa6250c548829f20ee1aec20c8f77919a2a324a1c511156a268c5588cfb01462a9436987cb155a34bc4928763152a345c38183990cb2250a697cab10a222ad46e68fcb131133ee3e58aad0a222ad46978a95124a33ec4d18ab10a222ad46978a950f962ab44928f591522028c5528dcd0136026446c83e10942127460f839f082e2a2484a8a8c9eb30fd46854d2f83c61f2c0518aa501ee144455a8a4d011a11ac0d98d2f119a2a341c580db01f6349c05d835106a60ecc1f0823d08ee11ec68382dd084626946bdc95f09f64592697c9a315624c0468bc07b00f201f43018a9d0d2619cc6bb4d0788ee11ec16e8314980b21644928445123128563f28dd48a271bfc265851309ea44024d1c7cb155a028c55286d30a222ad437c807b00f201f471d8d69124223a43ed812315321d9437f84cb0a2617d43018a9d0d2633fa091c511156a248471d88e90fb635a455289a3024626b63b18bde934726b437c8e3b0a222ad46b48d17124223a43ed8aa50da6027404b807d0ebe2f7c37f8123099614342a149898a222ad437c809d013622dc42c8c048f971f2c4418989125e1f2c5588dbf0a222ad40518aa50da61f2c55887ef0ec21bfc26580f700f601e403e866f0ce62a7430186250176031c4d180ef072635ea4c4c0a3154a1b4c3e58ab10fde1d8437f84cb0a222ad403d807900fa262454a8cfb1b7e19bc3398a9d0c06189405d80c7134703dc03c80ef18fe2a3406d80fb0d861b1c6b58637111a1cb4316498981462a943e58ab10ec21b4c3f786ff1b7e0e6403d807900fa19bc3398a9d0c06250a3e5c511156a1f2c1cc8beb15291f2e0518aa50a222ad471d87610da6220454a81b30f964c9c397820513121f6c47883e1080211ec23b8a910622105c20c8a89151a233450a498981462a943698bdf21a21bfa3e5c0a3154a38ec3b086d3036648e45ef86ff21a244044a140a381462a6437c87270f96144455a88cb1312341c4d1822f0df21d2494f8d178c0a13642894d078a222ad4465874900f601e403e8a8d01b62324639c6031bb22a724c4c511156a232c7a18511156a21a40518a9911961be43a4807b00f201f40328ba125f6180c30385710d7227143ec8917123e076c66189a31e2a248c22f45138c3e3d6431240a38a26028c54a8511156a1be439387cb1101028e2888ab50a26262455685e1119606cc366869101461f6c3ee8aa910d2247c20b8d168147262455685e103661dec1cc86cd0d221b3c2888ab50a26234c05188cb149a02344468893258e20b4184830f123e105c23b815f18e62a34630836907e6035c9894c7393122ab42f081b30ef60e6436686910a222ad428988cb111a20b448f841711260c247198a890d9e1be43a4806300ca08a43ae84eb1a2e47a463988248a27262455685e10ef6144455a88cb15621fbc6838513155211ac37c850f131234bc3d2823d155a2ac43f785e10ef624ec44684d1106a3ddc44945138df2143c4c48d2f0f4a2ab455887ef0bc21dec2888ab522962a34446889305be144a8a5c44b25ad144e3d38989155a1fbc2f0877b01461c9c2888393252e452c1b388bd0a261bfa94bc51d0b6e)))) (q (q (ReplayFast.packedGroup 6 0x2ac45088e3b11e1284655689d50f022da43f087e300c22a8451a8a950bc21d241f08cb7154a28449598a88942329340468a110622456c1cb847b106a20cc5d7c1ab1a692da655685e116d22ebc5524b6996d22ab24eacaad040e018455087db1b5a1c545548c8f00c22a8410384df0a1e01f428389d496d30184550820709be1e042878749119633dc4648b69151127563c085e10e9232dc55288cb13aa1d4a647cebd1569299e3ef8122946b081c2658061154201f451a8c8f1562048c3ed8d03155a17843c087df1552146427a8aa510d22e843018a669a070184550820709be323c55881230fb628d43a48a4d013a026c046807b00c6284449288b51172340c7ac8e27105a371c42c87190f2e2a441518aa515522a243f587ed21ea1cbc6e1820b1a2a13bc1028b8b03c24432647cddf146b2ad475e8ab5146a2ab4647840b08e5323e55a8a35155a2ac46478aa91a36048c416884125fa2a92647cab500c22a8451a8aad191e2a943b78df0a00b443c92b4fcb8d2e3e8e33986c8946b178451a8fa31562048c3fa87f71b1b1a746c64fa380c22a8420590931f4528d63378a349f473bcc5544ebd8fb637346d68aad155217843c090049bbf0184550820709961d246ef8e3b1802373438a8ebd155a20b42f0851909d636b4554882f154a232c3a94ebd8fb637345cd8aac9a8f22d4713882d1a8d360634f895e9aff01141ca824c840f1d240308aa1040e1c746e68aad1b5a2aa46bf8aa50a1e36046e2cef3156936063a4806115421c8446588c90e9201f430386050a0e27140ea87589aff081c0308aa10e921c8438e81ff1b9a36b45448aad15521e148c842078ebe143c0308aa11b021e343c48aad1afe1c5c6e28aa91d7a2ad4103863b21c23dde0308aa103f2033431286070c0a271275ec06115421d2403e8065119621a43e987d103ae4ab46584dc595120184550874900f601e403e81f919ee1f8c3f087df15623bcc55a88cb1b8a1a4c75e8a9c9b8b1784526808d142236cc85386cd0cde34544408a950356456c41a883312bd33de0918cf7156135fe3af8d8100c22a843c68a890f122ab43a4806300ca1c8c3ed8dad1552209c67bc5e1111a38cc6bf882d152a2ad44408923119633dc48b4d818ebe01845508749154a36045568dc523222aa43918dad80c22a843ed88091b5937166c0850f0f4601846e24e35919a11541bf4d81954a13d43af806115421d2444187971b9a2a246c08a8d072238d439181e30422293450887350e6e22ec45e86db0dbe413c822885122f227e26c0c75f154a01845508dcd1c6a2ad43a4807b00f201f439181f91de22a743498d809de323343a48ebda61e23226c0c8cd0e92360467f4e3580c22a846f8c69d1be1382e34e86369b9b018455087db102636b26e1c82d1b8e1cc26d6c123156136368da8a4d011a284473a86cd11ee2e4488792c29aff1e1480347cb8c761882091c12300c22a840ff87cb1a63033446ec3af06a11f2e0308aa1024607fc69887cb150a237405d88d907c20d341c383a107562a3454a8d69836646ca46ec62106a619bc46e4d3180c22a8409181ff1a62186c90a4d3180c22a8409181ff0e921c843cc863a9a3f17e4349864496d30184550878d0e9201f430389c50a0e2da2686c3ab0699048e0308aa10e9201ec03c807d00ca2a24091875f0ee22a943c3878315322ab468f8c8f09d614042b988d7220219bc3398a9d0cca370c49ec8cb1191048e5448a4d011a28440918aa5127a2a3410883911a1a1cd446c88d7117a1b7c639867b0cfa45e44ab4d0d927a2a341c88211128531ce15c82b5048d250e27580611542293404e8097011a284431684f5153213942a18639150a35ac06d869f06ce0da445e8339067648c4398493d9ad214460308aa10e92233455a869d1be2346c54c88371082139455690b11551048e09185110f971f2c46b4511919e4c02091c8d70f96048c55a88cb2601048e5448a8d11a6293404d8099011a284447988d71ce6236433d867d07c2048c556892914ae3bd45b78b91061a0fb44498a950d823632091c3e10cfa19ec5448a8d072239cc0308aa10e9229340468a110f12323c5548d1b1092211c0918b6f150a2e4415c82b5048e036c1028ebc824723cc46980611542027404d882d116e22cc49580cd1afe0eb438d8354814703446ec40619a1a028c5428d49127a144455a8061151a23343a488c901462a146868099012e01ec03c807d069204540688c7280c334342888ab50246250c4918a950df2018c0308d31082e1064548840125120d346aac1d7040534c62888ab50246250c4918a95071a2484556806115120c4423a83e1127b3434051924b150901862888ab50246250c4918a95071a34346aa8a91127a081403083631b5a078c200834c80c335545488d0d1286105c2008061069924f66aa8a911a1a026c04b827103c636b4698841700c3078c686893d0a222ad44a18e3b00f601e40318061080207c49448c47069e23c415080b1028a1f6c9878bdf17422a926d6c9431c7624f445e929b0e01365e20088f09a63025c6868511156a048c4a18923152a0e340518a85013234c26aac511156a048c4a18923152a0e3468680a3150a026404b8d97066e34c61b280d11a61343649e8511156a048c4a18923152a24845568e3b01462a141c38d0d1522) (ReplayFast.packedGroup 6 0x3f5e10891709f73170c25f85709f67006c2b582a09f63141c7c8c01901dd3e1643a891e9a67065c6994f1f83423c7a7bec7890ea93dde20b8c269eb3105c62f4f5782720f727aac2950fa53c7e0cc86669e33176444649dd850a2772778c211042a07a275ec5dd09a21462720cd1512ae257c4c58f0d236d38ee17089731a2938c61f3833718764b2c8778c61078e0f142c681530fbe345450e81cd2151389e43289169bff067405c426b80c209ac0274df98b7641e26f8c0e700fd377e160832c9b9b08946644dc7835642e26e2c2310ea9370e68a8973050d36f636a8f548ecb13d43b28c789b5b164c2b94d8d833a117a6a4c66d0cca059c0a14d47897e143269acb050fde2bfa699c0b30285342e1c5841920ed33e60308011226d33de3698e30992716ec2c785ee991f08941bf4c6b88b621c448c4c5985fe21ea629c061002600540088a4497ff06745e24beb83c621e25c2c2fd00cb01840324ab58ece3c62558c46b22f92ab61c591f894931e9c7ab48798ec229223adc06102c601ca3abc75b0ead21de43b808910f12aa67e08fb280d300940344aa58ee2363a550c03922d92a6601b8ffa952b024484e4a91897a3c7a546ca3720052a2636a9286950b20546fc4a638ece298a533c4ad1f6112ce2598fb8949b17347be4a418f0e3e4251ac7672105284604a8b8493ab00e48a149c58de23e124b0c6f52501250e4348a408563129c8a741d18562074247ec6e91fad1d2617a90488cb31c3c629451183ae3902091c6ed228902762a385bd0a95026e030801300220054500409980c2004c008801514a1015e02b807a811b21a43e9407d816646a203dc061002200540098f1a80f301846354065802640b2031c6dd09f21cba030c09d00fa2a2403083971529018604e807d15120e6c542838700c22a8403181f91a91018e032809d00fa2a241c88a8d070e023454c8061154201ec4e284db00c61e2c11a8079156a025e22588cd06fd01e60308aa1011a2a643ca8aad0f162a9403c8d9280c70184550874900c61c72032c09d00fa2a241cd8a8507222a341c38099012e03a46994063813a018c0328dcd1b5a2ab4554882717d6371203ec09d070e023454c80611542026c04b81ff0f3209ea03cc09d011a2a640308aa10e9201ec03c807d0d3a1a4c55a8a9d17d62ac409187db0a221e645448391151a23346594511813a0184550874922ba1c7c54481f907223bc4546409d813a2a5432c80611542023454c8795155a25843c58aa50e9201ec0318511105a20bc5548dad0fa6139447e872303f20a7c22283f51926342c97d834719f1144604e8a950cb21d7c0308aa1011a2a644b0878b154a1e64544874900f6139447e8ab102461f6c39181f9046a250c54685111c51250e10889430e6d25860308aa1011a2a643c58795154a2ab475f8ab48cb3023454c80611542196455a84e50d3a018455087490e3a37346d6901c8cb3027454a806115421d2403180650cb21c746e68dad104e23f671d88808cb30184550808d2545081e2178c60813b081c54680611542023454c87490cb20274558812319121f6c55a88cb154a23f43af87990f2a2a244b08aac813b027432c88c5040e2a340308aa1011a2a642728bff1c76189431c80bb1ad22a1232cc9d50cb22ac247fc20518c102761038a8d00c22a840468a990e921d7c3cc87950f162a245568aa506220844123809d11fd27561038a8d00c22a840468a990e92048c3ed88fd0ebe1e643ca878b15122ab455289618622084412388ff83c6139439148fd82461f6c0468a9900c22a843a48c82840f0184550808d15321d2427282070cb22ac409187db0e3a1c8c3ca81f9155a299c47f8aa88cb30184550808d153213943a48e3b0cb21c7439187990f2a3ddc5448aad150a0c440d991688cb30184550808d153213943a48dcd155a23247948605138a07e4390875f0f321e2c5448aa506220272103c0611542023454c84e5119a2ad432c8ab1040e37346d69298840f233c55280611542023454c87490e3a1e541034659919e2a940308aa1011a2a642728749024614443ed875f0e39081e556846b119a2ad4647869d106e100447e8a90813b1f6c6d68961111d02365088a3513aa373404e809b011a2ad44958d1d116902364ea8dcd00c22a8404e809b18b233dc4598789154a13d40468659149a1cd2046cc5914222ac451a8a9500c22a844ea809b1b9a027467b88b30f2e2a243c48aa5072e081c26584f50a32023428d80450baa048c2c3888305d208441218a8d119a36f48e18e79243e06ac0c38478949b27540308aa10136373404e88b30f122a94103874900f601e403e88bb0db633fc55486910d262dac3e990cf153902362ea8a111562048c2c384f5146a2a544ea888300c229340468e9121fa1cbc39b81890d8a1b6c107932b0ffa26bc5b74cf79bfe275262cc9d51b9a027404d875f0ede316445946598cde28445588a35152a048c4ea8dcd013a026c61d8a910cb2351a508c9d51b9a284455a8e3b1a95284651a8a9513aa373471d88f108023f2454849d59422275451a8cf71c76340e49688e899ef2ab455881230fee1fd45088ab50bc23632647c92d11d528464ea8a111552323c5528aad0bc2081c265878121bd323e103874900fa01944348b6b0fa215c45b4c603174128464ea8aad14ce)) (q (ReplayFast.packedGroup 6 0x506c9df86850ae233d4858541b80da05cc0b383dd054201bc93584170cde005446188d711f223ec3ed882d0d221f442b8806f118a04e43338cbd24d550665b98362a82f0e1c1a7541580e6159c7c054138fa620147708f57a3a63d5aa08c2fb08cd503e0cb80b301e950363b19326a81708141178221168a4bec99354098f2a320a962c6092589501e215842d16dd50160ff83ab06a9500e41786db0ed21cbaa00c1a90d96062407f53ff841e211439853bf80264efa9fec7ef0e014fee195879104f14036208900ca7f3180c8c08e450cd54fde341860320a623a44048c3702ca05bc8c0866b1c8a18929fac85b10ba33e29f9c8b5115e0bb4160879706594fc626b85450b1e13229f7c07326f64e029f6c797243d4fae0948a66a7971b9411193caa7d31b943a9875d0f1a08ca610c88d18421462902c1fb06a9270e0d881b3240910f64e1843c9b8f371c23c53e78eba1d5c37287a4a7cb1fbc96553e38dca1e343aa4fc7824a3f1a7f7c3971fdd4f8617d8232a7bf24849b2533b8dca4cea9eec5e122b54f6e0cd83df1dc60b1415053d988b648e29ebc03f070930064be812a881f3004476840f186d4f561d3837ca7a7116c22e8014a7a308941be41078c4a041c30f53cf88ba03b41c252bd90e64af2903c85f240d4f365c28758a7971e343ac53c9887e0f629e3cf8b09394f165ff92d6a7870bc445a53c181764a829dfc011002a28c29dec4cb12754eee2248079073e111c67c8382a77321b44358cf8a76f22dc45782cd06594ed64c58956a7670f8460553b190be249448e53af8ade43429d6c3a11d0d4eae3ef8d66a7530e849bf53a78fbe223a9d2c3e521714e8e20481baa7431e0c56d539f92be25264a4804aa26f219c4329136a73b09e413b82c906614e6e437891e991f0e846474e238736388a02bc7550462015a9ccc2c9065d4e5e2de8506a72b07e41a8539390e621d467c5391925e245a9c7c20124f21c8a9c6cb4515c6383c59e538b90ba0c84459538985de0cba9c3c7d50fa2077c14f51ef909247ba9c2c44f12314e0e727891910ca33e29c0c0c9069d4dfe11488cf07054df645588a305a94dee204840700e54de6301937799d6199409c856700e54dd646387d926e729cc3a453718c12182c500536f88063b729b6c3a124f14dae9b48abd071a2ae29b4c39907262b9a9b3cac707322c4a91fd23f044200fa9b2cce926a24d8e47588e90d1645aa9b0c2c505454d7e467845b1f094d763c1888ca6b7102c1a688eb18a20b442d08824a6b307cc3905357862243a29aac1f106994d4e47688e926a320648b54fdd8eaa3f743ac52f983f21c8a88fd11325f2447c936c83d2259447e21990ef223e257c93652f9a22643bc47d8c5b0d5a257c5b792f924d94d3e391934d8c2a0d4a718c4191c614d2e1f38ecaa6930a64009534783ea10441a953458eba1d543c58506a68721d448c5341845e08843d14f87a68210442098f86a6830d4c7a48613186e23c299fc3dd0332051299ec3d707ba11640a243f987f20fdc039533b8f16015a99cc8f1266f1014201807298c71e6463153358a9e2e4a7c3c8c700e630dc7c35333880639a2997c4551c6a247c1c283a91e7d4cb61a68da506a54ca69228352a64b23e462d8ceea6272b6c56289a3163d344e15e8d12a4170ae4905530f828a01cc0cc8403261b0a441eb530b9232246c17c85cd00214c0642d885d002137860608de0a5fb4bec56c877116694bee3b1877d15b5499659d877d15c101860309264a4d70184935527980c249e293fc06124fd497e030925ea4f7018493d400b80c2002a8b5c06122d544de0309136986f018461b517b80c245ea80dc06120353ede0308fb6a29b01848a64c3d80c230f2231c06108c5414e0309052a02f018480b4f8980c23e22662c06119893e0e0308f829f4b01847d24f8180c23e02009c061002500460308010802b018400a4e6980c239a2411c061104539b60308e6c9d1b01847464ee180c23b82721c0611c8533a60308ce898cb01846324c2d80c230b25f3c06117cd30660308c18985701846154a0f80c2283a5edc06117b52efe0308bbe97a701845e9404f80c2013a028c06100a12f160308bc480e701840394b9580c22e525bfc06116fd2e5e0308b96a5db0af48e452c38f1e218495ec5030ead4ab603080650022005400980410ead4a9636987630dfd4a8e40187d4a53f0184342868100e54a66302860706a207c401e529787464a1e0668bd8a5031b5495e527d80c245ac475925d85a20d4a91cc919170a0e1291bc0611cd2209a918c8c70b3e1684312521f80c207fc8ae87210b3e49e28fccb4f084a2c528f4cfd7117a0d9a718c38d1c61474e030927c97b30184925835117b246a6167919182e610528bec2d305a20d528b8c0c9075a0d3a8b6c4191c6145a60308b7f0fa5453e030860900e6283c2b18664a0d7018400a906a97ff018446783830eb22ffc3aa514582ce34ca8a1c45707ae0be448f4ee383423b8a886c4f30baa1472880c6810cd543860308011002a28e2868c7d70fa20be414f50cf80c2004c008801513d941263e890490fa942c646189110fa142a620c909d871a380a841c06110b23e043ea891920931bd4816c2f7053d407603086870d1245ac80d500380c249744744ffb80c2139482f871d0e423cac2d082d100e5) (q (ReplayFast.packedGroup 6 0x33c501807321d2449c04c50e3a1c6537427454e58c06199433390e5291e519aa71c37b28d20bfca388b6b21c6020429b860317b9538657683931585537e3818aff15da379459e54dd80e24122a38c2ff1f524122a34c37b28d251c4385841709be180c9fc94d9028223244898c5f98be28c2a6dc8fb146153665d494b30cc9535e00885c51c5b182c71654d596962c9c5a78cb71689534e9bd8daaa9a32d245a1944b1649533e5a48af51686378c57054cd8db645ca084c10904e14a16580928515a152d65808837160951c6a5a947128d2532e38c84e727f2523ca6254c98e162322a62d37b06a552d6a3894b508ca0224722837b291a1184a348719298a0dc4335948f06a1531e5a48b511ac22d32a62d4b506f651a4385947108ca523446454c38046285aa60cb030fbe2c12a5fcb4b0fbe2d3aa5ad4690e16180ca5a94bd92262322a5ad4b5297723344645471810e3914a3854b9822e0dbc08f54b58cce19940cc8e452933022422f547f8d2252d2a34c60328fe0dec9fc8141296619941e888f1290e105c265949928d145ce1089172a96f24ac45a879ca9331d7c22b9495002a5262a5ac4cb1c7952ce72284b9010551fea43860328fe23c49fc88e9291e1204863853721ca199448684652963022435f549b873e3822a3fd49b082e132ca34947ea95f1494a5454ad9062395aa55c3ab069e0f84a4454a9896e141aa53cb4910822d0a988d49f2621526e301837b09961d7c9fc819928fe1acc48a890d122601e4a4f949b0332523c178844d116a529c25b84d9097a1d743ce54a781023ca43108da30e7a14dc31d93e709d25296a4094a0a9472c0c57f893b160952861d7834ea93f14cc2cb85eca8ff4fe40cc948f0c0619942c884b928fd5276008801ca9370054008949998a647ce50491f313f5525e1088b8ca8d31a44a3454958d661994a49c6090c16020aa48c1e304e1523e058946ca91b18243058080976f2cec5a48bb71699522679988d8a907165c45a548180de01c420a437b86f6521c009948128fa520ca44547d8dd61c64a3e548b83ea0b52a44d48127f20f44478860306f639143328691290e004c22b8417099651a2a40c37b290e004ca40871900f2004c17b86eb03c1521e0d0819919d552161888b0ea8ef3ccca3b8b3aa9035204a41c6f528e5520604286030036005c9fc814328da01bca3fd46709d151f617d947b852e0782a3cc45708b2004aa3bcb490fba2d32a3acb3d169624ec5a7547385fe0bdc3e9547183420664334546588ba116c009437b86f6519429b80870c06005c8c0946d0c4151bea2b80cf03ea01caa36c16302855196043837b011251942348603002e51b43758719195a51c42e285cd0fa251baa38c6031e0e180c043808908d21bac656801728df46040a1806d054650daa36c08706f6006c00b84e900de050c8c0546b968a34a459354698ebe38f2a32c60306f6022404380170d662df433291810abe050c036816302ca0584151946528cf14dc31054658c06006c27486eb0e32519449e87a311920784466890704ba0964250845ea8cb1bac3cb878928c723240f088cd047151868b588f0a8bf2d345a48ae115ea2d0ca2ec82f28b71b6c5525391919a112c9c85459983223c2a2bd37b28ab0e7c1a65451a8a2050aa29cb51169224dc5a1545182c651060b283529c7b23eca23437b811238f48c0860307aa510437587190f2e1e240f088c906f608e2a27cb37166a2c74a25c4f5221551068c083d111e2512c2e289610ebe132c71e94411eb2511aa26c485090622d2a25ce3d23020f44a2086030ebe19942b684cb11e2105ca24cc57288f3d6c5a8544591f2510e59b8841166951068c081390c06006ca1f855f09d214dc3cd845500e611143108da503ea49faa1fc6b3283950f63818b3aa8771c0c59e5439865a4c42a1bc8c903c20dec46854358d3a2d42a19c69d169d509e39b84f51641504606d8f759eea2b1a9a0cb4109ea2c8a723ce47166e1b6c59a4e3d9c7a021ca1386eb0e32460430184e509ce0f541e881391192078403987452682504416a83250f45509e71e860323020f541e894330abe04e4039856d11e2105c265875f285e506ca1394350d3a3d6aa13cb4f0d3a509aa19d18107a223c43018e3d099625843329433283550d688a8f5aa8671a4420b875f286323ec7ad542f8de207d4464874503c150b647888e907f624b2a15cb4d1692357459d542991a22322a13c8fb169d4ce636a87029c7b1acc71e94270abe4ce2a13c669284b0f4447854238f3a232c3788cb29c7b38f437587192302180c27284e707aa0f4409c893d0f460784039825905a950865a68b25168632dc5a4541f962a2c2c5888cb7162538f671e83d1230138f63598e3d18de1e7c3ce86b32302180c27083d50272199403985c703de245c16a88c304b20782637c8cb18dd50763018664a8372d345a4893b1675505e20280729a4301bc00a801102ce5074690926b13d93486690866f002200540328cf9283a30ec1be839f14a134860b881730cde004400a92532836505c4f68337187629441a783ad075649044f78ba7085e4efc465809b04223482a0ec17302e250741b8834ea83b05c40b9941b002a00449299417082e27b422f8469066e232c04d834f174a0eac835541b802a05cc0b3866f00da01bc93583dd0542) (ReplayFast.packedGroup 6 0x22423e845ea9d74a7c342860329d61134a7b94f0a9d7180ca76845f01120bfc1788e45116a19b44838f2902852f9e4918be6a9d30bdc1788d1105a952e61d18350a8e32914782c01d176f33c4504448b86f62edc24581a10ca651c47828b6b2787173400a4f05976e0dec245865328e2068494f8f050d06185c30e86850b3a19bc265875f09d214ec29993c329721afc2328f470b9a1f54a6ec51129a552e634181a1122a1acc785801118a61b44a7589faa7870684782879b278611a4a4d8464a787068448689150d66449ca5c845e89172edc1bd859d2232132ca7485370a7614cc30186850c3a1a0c94f84d929de122ca87929f0c0653749e15515960e2bd466a8b50a86f1d0435d53c388c24a7c30184170ebe11a417f82fb05e251cc81986d10dda50dc3cf83b12785543ea8794dd810e0214a8686f520665374464550f925219bc20b875f2a1e20b417f84651e0a544c0088efb0ada1e7c3368325074a34cc08d8e9909420b3c16282710fae0814368873111f22d12a89c9fb2a2a2912782c29300261bd4782550f8cde105c3af8ef92066547403c82f128e651c4040919b0da2196c3cf80b906de4f0e13881e318ae50ea245d29f0d06180c3c7879b27862344245885d2a2611a2245c461253e180c8199127289a122c08f950f286f545c23453c3aa42217442d93c30892004ca4d53c3a786543414986f503ea50daa90d0332a1a4f0c893944d199954360ce81992a2153be1bd8bb729d2136494f86830c3a14cc2ce91190cde5434a77844f089a547ea8e886f2a37004ca8d551d9df240cca8dcc53002254664fd95159b7e0072a77c6830c0653bca8a5517a8e20204079865b0171545694f86830c0624bc6c682ff1222117ca89c1990cda1f24858cf290d7601fa6c6d033122e230c85894730cb6117c6c69511817201faa77c45b08ba4e44a5d886f0f9253baa86c37b176e53a4299853b0a6e167488c866f099621645b586850c3a1a0c94f8ef9206654344929126aa1b1e6ca5c950d08be36340c981170766543e73e807eaa1b1e6c3c784170ebe51cc36886f5010239f41c3950d212b2c1c57a8b43212a2b82a86c8db07c20d4c0f187032a172bfc61d8b0ea973105c22e845b28ca06f46298011219e41ac04c94b914060f9c1cb924f1aed53a62ce94e8aa134dec1a75507a8ee541646b941aa787119449582ff2785540e9bd928ea9d3180c87294e909d1540666d94ff916a53f616482cb06a52ede1bd8bb70d06132ca24c4170ebe5122871c08908d12ede1bd86830cde132c3af8bb70342245448986b3295e01e4a4f94f50d66245448681a121c653ee62991f3802a004c00891f2a1c70bc487154f58da21d747234bb78c060dec5db80190972539a5dbc60329da0dec94f86830c2e1874342859d099613a429d8533176e53c4337875f29ea53dc70894f98da224f472354f7924a219489354f58cde105c22f81bd119a52eca5c94f5272221cc2e38d8729cd53d63c788650dee245c0ef81d911560b541f094f391b62c5c8a98acaa9e353b472294ef8022539aa76c087033239143364bb786f614cc94f86830d0a180c2658089010a0bfc17b82f1089a39143368143176e245c6d1878f125d2ede3af8907119622d4723879f03f60b541f0947711b22edaa74c01929cf37ec3365469a8ee235a871c8b51c2351dc46b8bb69bf7059c0cc814286f7105c1bd94691c22438c385871928e6137ca438dfb29ce535c62f54e79bf6180ca398ba926f233ac041829507a21f4c16a8cb1113a53763a0887e9bf7180ca5e860326f20a546fd87d2a5bb474c1a950e3a9ba521c70892dd21c6535ca34837b082e539c26c8c5ea9cf521c20b90e529c6173400a94e8a9bb521c70892dd21c6535c301946906f6132c48689150d662daca7194af00f2527c2b390e5128614dc04d88e913f61b4c62989fb082e539a871ce1128d20dec17f82f721c6538c0a0856723a60f7296ed4870c063844a34837b082e132c9628ba926f233ac332808113f6020c038829507a2439447885370a66314ca7692dd0fa61b4431094ef29b94b7696e8a30a9db0deca348e1117524b140408083290e33ac1e888f118a6010429b9379052a00fc301866509961d7c4a1809b0da653b446187c9122e53be3af91590e061fbc0f1937d003953b69628081290e020c01f80411286026c36984cb0fa62164a75cdd30039538e3e887d5118e0f5433550e385fe2dac0404e11a1c6137c1bd84e5290e51a4385947309961c6427394e3149a105c70894e98022317a708d48728d2438c385947306f6132c38c84df09ca139ca718a4d0022281402080790ebe243448a89430fa6527c04d829f09ea0b0445a8e11003906060c08b92a9c7180ca39875f19d63c1c0a1806d205a1f4ca71846528ae11a2a71cf07140a00fc02086650ada250c42c809b1c2a0072783c60b1e0e0042871d48729c6438c47888e929ca12044868464a1c7538ca3494870c065394a748019002246042e6948f28ce438aa74c69106f651a4a4394e90c06105ca7584d929b553ae872866b028601bc0368d6f21a153a6a719469290e180c5be8c5306f651a4a4394e30c062df400a801113f601e4020894301361b4c20b84cb29ca2454486949f21c614dc27094e78c42537600a80110ebe1bfc3f7801d116a1e6c18189ef252a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x332e1bd811f294a1e6cab393d70a6e425446486f50c424a540638a0314a227b452781b326d20f9c66553d786f6047c4668f93294a14dc46486f50c424a540638f3f27ad52961bd811f2ace216487284e90f421f44335918b00de01c4461948f2106188449294a50c7555ae5a18cff164955a620c8af4aacf1e3c376800d21ca3d1208fc603023d490e462838524860dfaab2cb010d3a32e45885563aa86315aaa0c38106fe00f41158cf8823f047c34195492a8214dc3419561a7f2431caadc19b291d550608f86832a921a44aa0837b21ca13a4335806f11e230b40908f5d1a660f84058955b1cfe2c2457b8b191f3f0cdc7cf555baab61e841d08a2104aa0df2aadc8cf11921cfc1c255598c5a1cd2a9fd5631c7947ee6068300823f047c348954106f6132c3af953f0a6e1e3c3cd91fb0d22132c27095592ab6558494b9294aac339f47a38f3f06fa07541a8861d019e3d749fc555b9c7a23dca21839f2ab6550aaacc4cb288d54fe34884cb0ebe4394274944700de15e48808f5d1a6654fc3c89560aa7f1d7caac87a1119e54fc1c251fba3f6511aab1c8f72a865554aadc84114922d0a8fdd55b23f623eaab0ce47225e23ec47b94430e061bfc01282bb294e292453a8b03167e415473a8fd0aab3511ca80ce3d23f64a16583842f15e947eeaab842f2ab1047eaa095012a9e1e3c3cd954f0a7614dc265875f2ac2552430e9447250a0eb408f8e7d23f6046a942ce4725095586aa784e126f60e7caa4861d069d4a167cb9285299e555caafc3371bca3f7caaec62b1181556e5838b4316922bd44208b78aab3556457f5557aaae2bb2aaccdbd1605555e5788f951e9d555657f841f161d5406aa785332a8224ac265875f288e55243379500aa9f4394274859d0cc9540630e929f2a0251f4aa3cb07083e2c5aaa1cb03083e2c4aaa0c6032a81490e1d19242aa8355043418d4aaa83550c29b85332a8e1e6c1bd84cb0ebe5504492954f2aa2219caa9c3231169554635986b529f5553e492891d09c2219444e8e452a9619b2aa6c0110285552e9bd8d3d1d321272aa0d5412a9a1ad484a954b27f2523c310554da12a5524aa5c66f28f942565838ae115ea2c5c1c884192129552633294e5010e3912aa3c37b2a8223347c986b50d6652ecaa2c6f703be004c0ee8867123222ac180554386f6550487284e90f4201bc2cb859d220250fc8c58665028600446c38867064222d44828f28a4532cec5929229168555063c788cb10be43942748919123e01bc038910111561ad43598143002e004415283012a7f1cfc794553d88322c3aa3ed50b11b633f472b5449a89220dc4188b3ea8932d044208b4686f751f426f837aa7870bdc17882d489172c4c3ef8b1486f7122ca3e93c306f619bc26594490d06541a9e1c4bd097218243eb947316d60f5433681a1278554c622b86b300295126a3e84bd0972122c1bd929f2a660dec34184cb091651f425c84b7253e136430494ed2a625122a9dc69d1c7954c630484572a62005445688a90b7e31bc33687a107aa0f44a9ac1fb05a954ce14a87d6aa63115c22c80150d6621942e7547d89160dec2ce866f082e1a0c94f953128fa52f4a99870b0f1a54ac62b9534aa670deca98859d28fa52f424584cb0ebe13a43c98683253e19bca83952b0da2105c62b8dd3967a2d3c6e98b50a97b1e5c3cd84e8a8fb0dec3419531091619bc20b953328fa1104221953b09ca1e8ca9e8efb297a4efaa9ed535297b1a74a5e553596962d3c6788b50aa335464629547daa6654c41bd929f0d06180c245859d0cde54d4a9d870b09ca1e8ca3e82950fa61d04658547da8fa119ca76c1a129d951f6044808528fa1afc6e88080aa770dec245929f0cde1a0ca99860309961e7ca8382950dda1f4c3a088c8aa6b180ca9a870b09ca54e646488cf0f4554d6265875f0f3e233c46486d10dda3842a99c37b0c3a122c2ce95332a6954de38189faaa6b0dec2ce84e90f1e187424584cb0ebe54d2a88c6f52a2154d694f91d325ba078c16181f507ba05044fd8c07140154c61bd861d09161674a9895338e324b72a98c37b091611143428459037a115494f861d0b3a13a429d92dd05860b3c0fd834f07ba0ecca0791e49df31acc4378ef8aa5f391c708552d90b21f4aa95d473052a1f4c3eb856d10fd54a60ce8cf8aa4f2bc43ef8af2aa2f283c2019052a9df20bc6b3448b8c06122a6c6c6530fa2173443f448b9b1a122c385871906f61874a779516aa4b315c58450e391a242c26c6d0e309161c2c1bd8d8d2a47194c48a87d09b1b0dec87194e7253e1a0c30e848b09ca180c38594730b3a52ec49e95230f4653dc22f892f216224446c6552389161c2c871871910b21f4ca90c2c506a5539e30494e6a9d70e445d254e7803215bca7354bd91f62c9c6d98b4ea1c752f41bd848b29d6068438c859d0d7e0224871945708c952f61bd848b29d6194438594bcaa3b020422f54f182e205cc1a950e3810e438aa75d4eb06f6187424587190e1653c4a8bc47d08c153c630e860329df0d441b888c8a9d7122c301870b297653aca77837b253e1a0c30e848b09ca180c38c859d0cde1e8ca7b94f0aa1f036c55d54f7a6f65012a78d4ed082e117c17b82f105aa0f841a883af29e553be301848b0e1624f2a75c37b09161c2c30194bb29da187438c94eb293e) (ReplayFast.packedGroup 6 0x427c0438e450ace5182a1bc0e115413d362b3916a823f14cc341811f1e9a50ec3ce5423815e00f27a6cf4d0a661a0c08f837b1df654443d294e50a4a544c35f53d187424f42909c3b31c113d3629986832a92047c7a6879d0a6e5582865caed15e224ec5794f4d9e9a14cc341811f11d223c4205892c9e9b14cc3419549023e0dec3598e450cd655bc47890c711d2059429b863b1212553427487a52846089c03882a5075e0c0413283508a67180c2994dd387560d426c6cbdd0ace502c3e9828f2ae52f763e882f90fad2d9657f8b7915d914ce5b2811f06f6132c3af94372a221e7429b951f0d2214cc7a68087010a067c43f90cb1e8e2f744618d7d1ba52f766c68bdca197138437a90331b1a484c0394f4d823e2d94a1b95112a3e14cc7a686bf011215b43e887d50dea144414f82c506a61874ab74dd3a196374cad1d59d106e2bccad0cde5160956765808de515dd48b6008922ca19723dc6e9cb3d2196374a916c09b002648b49df558f851e56740404533823e2d94a1b95110f3a14dca8f85250a663be427086b52b1d567e4388fa8ab3b087c0f055678022559aacdc8712b33502c040558f8996563c31080c7019e01ccab3887120660202ab3cc530136004c4fd801d0fde4a92a8fc11f16ca50dca88951f0f3a138429b95672b1f19bc30e958f253d565e5a68b431d7e2d42ac7c1fb1442563aacac1ef03c1564e5838e8116a156469428c14aacf19942b6862129ca559cab6c08510fd547e08f8b65286e54443ce84e10a6614941bd956d0cde1a1430e929f2a3e2334ac7c1fb06a60d44a6283e1070e0ebcac6c8db160e2c5c57a8acb08323532ac5c871051e1f4aa8fcef9123e21c4a8f86f50f9219b4ac4d54d2b0f04f403f551f923e21c4858951eaadb2d943338665286e544408f879d0a6e138429d837b0c425394ab3875b0162063c0cb882d0f9a1f2403f81ef2162233448181e1040a097412c811d093e0b541f0936b298655b459d940d168555b646c8d352ada2a7c5768b391c622c3aab6d40d0fde2d02a88c7931df61bb487284e92a9e1f44880806f10da066caa6543796ca047ca1b866f0c3a544494f5513ab0e3aaaa88c79f0dda5444a898f290e8255b2755c8cb1d5550de5b2811f0f4a1e7c29b852509c20deca1b95871df61afc37686212162031c06787411e8e40cc03955878dda3bec00686b51212250c46587d305ea01eaa1bcb650cce047c3d2879f0a6e138431094e52ace02c4a1b807e96cb180c5b254bd90ea089c3ae54ab923e537c3324b65823e132c3af8b65297a132ca7f85370c3652ac2745585aafa511aac1c1fb0699560675f8af2aaff3afc58a54aba83652aca40834f04ce0d4aabed44911ed52f6337859d09d21e4ca974b65823e132c3d2853716ca53fc337861d253e1d7c3cf9511288e3844a8986d11e52233ca5e5511a85e07d4a9054ffaa924fe4aad8620a9bf171c72254bd8d3a54025b2c11f0f4a14dc3cf84cb0ebe232c5b2866f1c221b444644b65aa924fe431086b5291d047e08f8b650d06352c30194df297a1e6c03780710b22553c335909f2af9537e08f94a516ca1a0ca1dc8f127af13848b5531195f2332e2128ae496cb180c08f837b09961d7c665931127ae167430e929f09d252f4194878f26f653fca1d8899093a2d9424c818f2a220e7c871543ba06601fca69949b03c60b0c3e986d129be1a74a1d54ff8b3a4dec94f8329297a047c1bd94ff1132127424c83ad184553fe2ce937b253e1874265875f206653fc32d957f0fa60b5436881e3293634f407980b92a6d55fe16194c4a9ff3ea43ea851129894f5e988811f29fe427c2b390e50a6e4f5c44e87cd0c42033c063937b00e6522c03f53d7823e53fc84f90e50a6e159c31080cf018e4f5aa7fcccb023e53fca5e879b00de01c42c8954f0cd655f67ae801726021f54a58829ea9ff047ca52853719965394310956f0ada1afaa05c6f526921f4a988cccb023e4c442ce861d253e13a4a5e85330f1e502c04294ff2afa196c3e487cd21620dd403f80b91c1203b407383b286eb07d40f0835106ea08e2abed57700fe04f43369579833e02e2abbc6f505261f5aa7fc92b29fd502e49594ff10ba4c0442d80131462291452889ef13da55dc1f38397083e493a988cccb023e502ca5e879b00de01c42c8954f0cd6427c7ae801726021f5414f808906424c42ab8c133027a4f5e9eb8072a817332c08f94a50f1e502cabc9571213e1f248715571823e529429b8ccb09c255c4310540b9996047ca52878f0a6e1d7c27086212ade55e4ab8882d0f9a1f24abe80c71e8e033ca058072aafb13843af86670eb602c403f940b83ea0784102957b28162bfc9938b00aaf7346c58c540b9c1a502c59e5571aace1a44ab85579823e529429b8ccb0c4255bc2b684e129ca1a44ab8957790ba55d69df90cf19720262ab9c073053e03140405571819e031c03990331462294465c89ecaadf1994aad866aa94b43943d088571b15332e08f8ccb10b24a7c30e956f0ca652943ea556f823e0dec42c929f0c3a3e4c461956d8fa6529616195209997047c42c837b16fa52942998ccb124a247448c9127116a1ad446183230fa6004c14f4ccba94a1e6c2998537023e216466588c30fa21f4c2b386212ace241445a82ed1bbd559e33394e50eb602c49ebd03300fd)) (q (ReplayFast.packedGroup 6 0x426084811f13e62ac43ca87890f2e146ca6695cd2b86575aaecc0db1fbd53365a58b4515c62c9ca668af6abaf2c0c56e95d59fc22bc2ae9cb17072e2b8228dc109023e2ac43c487970f2a27cc38c84cb0ebe139ca2b851b2acb558c68d88412ac9146e5848b51168a2b8c593946b163213d41f3839711b6146428d86c7048611eaadbcafb083e2c2aa65c8f711f6532caa1553980ca33e41be54cb908256f2558d5b713e6042408f9539156134369bd8d0c9563532c55850e39eca438c5814ab189ca1d7c2658ab0ab772acc5238b09169e56ec5a855b9969e2d2c5a28ae328ba2bdaa9cc11f021227ccadc95390f1a5354ae8d4491a35573e059803caa73047c38595b90c0654e2ae6c69d2b39570e4208d1aa08f411c584546b96962d1436d946aab7f231484f55bd9602107c58855b793e6021c7228603213d5696a2487af16f24c06adb8b02a5ef067c9804ab1956250cc97b958f96122d4458c94bf25954c060cb8668a5ef3bccab150e39ac22c124f9c109023e1c6438592f70f121e5c30191c513e6438c98087d3281656946758603238a1afa980c85d2602494c04d90cf277e3f8483550e393e6047c385860302124bdc3c490e293e7047c3858603238a139c08492f70e3227cca4f94572b7a24acac755a5ab4a3e24147954cab7b20b442e8099219e38349df49f3823e1c2c30191c509ce042497b8719293e515c3c487950ebe24ac4f9958fa7e61f4a4f9c603213e20b43e689f319d61a44adf49f3827a01fc0f082051a362d144f98b26a5ef042408f87190e164bdcac795bd0f1a139cae68efb265a180c46487412816534ca6280cf028627b45188a4f2b8633aaae6c11f0e161c6408492f72b1e56f43c6837b09ce4cb430189292b9a0214ab88f27205e33aaae6c7412161332e66588f8ab7b0424ac795bcab9748ac136849ca38b15b48e255c9851e0c6c16a4fe1866e0e447f055c7ab4623daae1c42f18bd563eac795c2ab8b00f401f801eab1f563c08f51b18ada46c281ed03d1629570eadc92f7023e1c643d195c187420d3297bd2f7023e139c9bd55bf91ee2d1487e8b26a5ef042497b811f0e16132c3af94812b7e1e2c30188c90e821f4c162807302ca33ac3488ab1a25e570458b8ab116a1570673f8a47161256ec5a755bfa5ee0424adec11f0e1650a2addcb191c622bdaa14c603285156e6272811ea5ef047c385837b25ee56e4467937b073e16441bf87430fa156e697b811f0e321c2c1bd95b90f464dec2038a210b2255bc3eb90d1118a076c66455b9a5ee047cad6c4e326f54bde08f92f72b1f180c78852f78212047c38c870b09ca1e8c3018a212ade05bc063856d082a0b14ac792f68213047c385810911d223c430188c9120a56b2adbcafb160232dc58255b58cce19ac3598e44ab5b19942c8916aab4f25cc6c6559b9ad62b12ab9cd6b158d3cc6462838500ca56b401f4dcb91220adc44641098c0604226c6c3cb078e0b8c14447fd826601ca084c37b02121ad408f8d8d1b963aac3d380850e321c2c37c84cb0ebe462c33385910266063c09e957100e601fc41687cd05523cc4466890303c2518c102825d04b21e6424f82d507c20d4406687fd283b2d345a18e1516491ff69b594c30ffa2bec58089f389ea1cda3fed12f21ea236446d858d00be2e444f987fd2b5e3f148b68c6116222c2c215906f21f93cc6084811f1b961c2c8584dcb8d6a021c722941c9b1b1ad4043837b1f2623148c586670b22391442c95709b13004409b8a0dab1601ca3d7cae915e62bbc65b8af084df216448e4109823e139427386030e321c2c1bd87af16fa569cab988cb119a372c3d18a0d04de0044438958b1b1a0c7c3e980730c423cc409b810884df1d7c1bd811f0e161c6427287af2b4e55cc46686031b96232c3d18a0d16fa132c07a826f19d6243ca05801d140a3854500426fa91e050c310816502c209bc31d4a0d8c062df4497959b002221c4ac58d8d0fa624743a48621141a1984084c63b1b12042405c559bab3656ce00990cf18a60264929801d136226cc71855af95d21784ad755a78c061ebc5be949f023e1c64385885928161f4cab995a719d6241445a93f306520c8c14f55a790b21f4ca0595a52b4e3e22ab9c11f0e1632ca3d7c11f09ca180c38c93f9291e18843d794c911961e8c86fc8dd0c7509be1d8811504de125a7cfc90909391ebe08f860327f2523c38c870b06f61ebc359949f1192241448788b528823e7a7d0ca05299a28227cfcf89063a55323d7c4e50f2e1e2430193f902421c6438584cb0ebe1994a558e452a22233404485a5124a08e4ab98f890286005c04f82a726fa0f843d78b07162e3e7c57a47af91b2236c89787af117622fc2fd90df1f4256cc57d8ad122e62c02ad9c3c707961064215842d050a289c5308b70a1bf2ba45678ae515de287c57383c709ea1cd420e8a988f5f437c36095b10f5e2bec67f8b00ab632ba467f8aeea1bf56bc3d78afb21be2c023d7c3371f421ebc46055af95d2437c57755ad918a56ae1158384ab532d0c73c8b249f3705bc7cd55a7ab165532ad2c06d026e020414f4dcb9b961992ab9ce45011201b409b82a303c252caa8fc499093a0ec474c55119c8a537c359891c823f180c08f53b5a76a07a2a42cb1508322bcaa1dd48515b114ce03d89c51e35047e2998683023e) (q (ReplayFast.packedGroup 6 0x182484f84b709ae1acc00a84df063213643ce87a5297b232ca5e431984b2182425c866b027212f426b909f0d6600541bd893d09be219c26c84dd0f4201cc18c91d31b3d47ee1f082d489af096425c84bd2c2a1824335909f09ae47eca89561f851a474c1eb51fb89be132ca0d94771d2e04e426e807309be13643d284cb097a0decb0f94750d22588400a8227051a0c648fd56218d22561446782292c0d587e19289292a3d561647d96191ac247e2a89c4d704b212e425e96150d22132c3af95851c7b137c12c44d784b212e425e96150c1219ac26b8e3d07ea24aa71ece3d0f221e3c3c4813906f61d7c1eb84dd2a2558765878c8115d9544e25e8609099601cc1618cad25ba02ec0669512abf3213c4fa90f09c7b04e471e84dd23a538f61bd83d709be137403982c31256136468687a09b3f0a34afc82d489af096425c84bd2c2a18243358139213e1a4425b837b09961d7c26f84d70f22367c1f091d307fa0fd42cb948310c622d4177875d119e38f4a234b5d96ba50fe1c6839115a538f671e943f162e320457a5483802a0cb4b0d4d9f87ae367c17694829b3f006c15080152c360b041eb44d784b212e4304866b213e12f4b0a84df02720dec6cf84d700e6474c1eb828d0582586c00a4d9f8d220dec265875f0f42587400a832129060f5c8e98d9f2c1d5876b0d84dd064e01cab0dc5bf0b9a22d2b0ccb1319022bc2a41c28d05f2520c0394d9f8b2e367ab0ac609213e47145ee80148f9f19843e755f7abe657dca0a5579ac2a1984865869107be0a5414d807302de5864abc94d6ac33280400e8d931461585eaf7866107b1303660687d2ac2b19ac1e987d6ac27227416a526f90b249bab08c21f06015776723912f289e23dc37f870314920bac3fd88d5004a29d4aee8b20ac1f2cf45a58a4916a1554e43389252aa5583633286670b2204e4039560b827e0f7aa52c78f0f225292b03c5c90b9a1d72a3dc6f128f608b400955ff85220782afcc255060151165a6883116a147e68fc8af2a8732c442128aeea61b4c34502922126e14c3646395fea57701cc1fb930ca1bf2d1c58992bb15b9432e14e83de84b304241bd82590b3a3bee30e929f1d5b474c75692dc9d832bb45878425288909660848d970c060dec26582590a6e186c86590e509d2553c71680710b2e437c77d943901023b0452254398c06427c6cb86f1119224f431d87410d7e0224a9b943903e22372a1cd4390f4954de1fa8d3c9df7427c77d8ba10d7d437e3af87a12bf2391c86f81e303e254da86fd0df0f4157e64b089fb14021b4c38181e321bd50feaab88d9084a4cbe58787e51625432e38c8c7b89ce4b7212cc1091b2e180c1bd84cb0ebe188494a80bb019e031c12c8c7b287e439484f90cb0f225294afc86f101024cbaafcc7910ebe32b4a89d51315c22c9457a96091595544eaab95131b7a552e5618b1d2c122b62a89cb21158e582456e50cb8c061884067929506f604246cb825918f61d7c063943f2a9e3e2c34890e5213e13a488084cb219601040408a4501061afca8991f2a1971e949d6875f0de207c41118961127a0784a23892907a6432cae58e3d084a47e458794b792762c4aa1fc4cb09c2474c03983d707b20a4414a828d027e4cbe522808323e531ee067870b0e32139c3c4878d1e2224f493f91d300e6369449483d707b20b04aa542598c06188406380cf01764a540848d9706f6132c3af960b18f657e4038859109c219943d0869104b227ec5228a03149228247a38a01140a00fcaf98859118639e406d932f149d096608486030ebe132c1bd8d97252a188406780c7017631ecafc85910cca1a448808e9909c201443d0909f0b2e582c0f8960712c250fc2e6944725ee0964650834d04da52da12cc75f2c061e841f083f5068a52dc12c837d11ee2364a2187e51f2a320458955f9a3a601cc1eb8291052a57e44fd4c7bac16180c3af870b0e32139427387971f1249fc8e982a9070e0f5c1488295140a00c44d889b3148a53645018a0113de282434886db008a4a84878910d27fe31ec080560b8996582c3ce84e12bf6474c9868072ac171d7c27284e723a601cc1eb8295052228145228a01003a28242f0882f1cb9582606d92a0ac0f07c40098297043e0c841eb834504e158161a981130699580ea688b50ac0328145009221a4420072affc013043e51eaafed44311ed57ee040808300fe559aafcca0914922912a3dd47b002557de41695f591ee4efaaf9c859282957c64b080832bdf1f445ee887eabdb5554a2252f7a5ee03ba7a5c0891e9548b6040808300fe48b2af5c23106fd57a6a119282abcf180cab793f91c8a5796043948ea9ef2c4c5788b3f14d62b725aacb09168a2b8c58c8a6b15ed047e0ec8e08821304243418b5529ee047c38595e3919632caa7bd4f716ab04242ce811f0e32187433794c516a9577682c925696ab2d545838b511f922c5aa7bc109023e1874301859d0cde1c6438594f70f2e5314aee55e190ce21644328013054d57765aa94bb212953de084811f09ca18742ce87190e161e8ca7b860306a619bc1f094bb2bb9577eaeb9420abbb2374ac6d36b2b19576e0758cf8abaf236c46b8e570fbe57365828c3b162956ce03f95b2a8972c0c57d944b1601042608f81091af3139ca304ab184fa35e24f9ccb9207a23da28dca990e69) (ReplayFast.packedGroup 6 0x1c8c10081f92c65194669093d50dce46ac3cb81090e4608040fc823518be06840cf8ee307fe474c1a194150ace0df444d85a311a219444644c5f8d221b9c8d591e7002a004462f84172bee04e4b1bc3ff07b158d61d693eeac630674b184d21a7aa1b9c0848723040207e46909633ac661824305807eac6704fc65893770cda23442b3845324d5348637391ab23ce314c30186e719624ddc690869d2bed58c60b880b8a35721748d5562da8e63b0a8f3c56d23cd4f56b188795164e1e5c5718b4b168a291c559962d0d221d7ca66946b09ea39e410280d121f6434c67f88430bfa2a640bd80d9030e2b349ea8b19072e11dc289c3a30a254f5621f93d4ab9719bc94f88db0d960aa4ae55631ac5a1e543cb81090ebe58c2a41c441290558c634886032c562a8c5388a3716862c7c80292b0ac5723dc47d8c9110822a9c51d8b2115ba434c27a8e792c5633fab17cae107362b2a802c8fb11ee0bac337929f11b61b2c1549004ac5b1e5408486032c5a5294958929f04021c8c37486eb146158b6301879502121d7ca5292b1253e080439186e90dd6280450488412c594ac630f92b10c4958b694f82010e461ba43758a050d3a43f2b15c187117617f428d54a58c06005c0a08ba9018e5294340820125b957ee4af89a5062d540617a837ca9f715a404154c98ad20052735ce6b27e55296336859323a651fe1ec83dd05ee0a8271ecc4f151936f637486eb00790dee100872286331a7459e410986321a0c1bd825928fe36f475588cb123e537c439891b1f263e1418c859d1c7a5294084801b0c120054153866d026601cc26c892f0f4a0c946e9c1fb1ba55296265875f0c0619b409f94fa9e0b3c146294efb8c12005409f866c9b7b0c64341825928fe0c642ce837b29923bec08480190c1212e43368167028601cc0c78dbd16d62e24a52882d058a0b0426c89290f4a12749d68d1b2b7536f62ce8609097219b40b380190286063c265875f288e36f49bd869d2a013bee18c859d06f63beaa97c69d2c39532618c837b253e137c084962d0632096426f81090c061c2c94f87890e3251fc337866d2a660504a6487452bfe51c27b4cf69208d509e5818b0916022be46968ae4a45b45acb025129a25201ca6e9d37b05a9367e61f942684b30c64341859d0cde0dec265875f1c7a09643ce84d9021254bc341929f2c561bd48b081412bf5096691683191c7a1a0c94f861d28fe19bc1bd8f93119a096426c87a11b3e48a40fd8dd311ba0d4c1f094f328fa2c5cab4d569160d48a642c8b6a9b3f0deca3f922d0632167471e911904b212e4b17929f09b21e8419386030cda1a0c337813f002a219c1468d9f06020f841029228ac5f219448e88a90b9d58ae94f95330cb649aaabdc6db0e6948b618c86830cde0dec265875f2af638f43ce84d9021248b4a9755dd843e5652916d29f2bba1bd48b0814124595776b16953289af135cb0c557b86321a0cb15929f0c3a167433784cb0ebe577412c84d90f4255ec72394472c0651f4a2787032b27078c96e557b897a12e45b58b892a6620b41618a212b26346cabd88db07ce2c22aeec3190d0658ac94f860328fe19bc1bd84cb0ebe096425c84bd09b219b43d0962f288e1a74aee8c56ac5f0ca45c48f45058a547ab15c3190d0619bc1bd875f0e16139426f81092c5658bcb018d1107ad58be94f87d72c5b196c8b0562b89be4a7c2ce8291052a49ac0a08a011412570c518562987f20f6ab11cafb15aa2c7c5748a6b1615583eabe8b4eab9705f492b549f822e0ecaa3fd60f2b960c6433784cb09be1a0ca83960f06321a0cb1195cb09be4a7c34284bd0ca216741bd84cb0ebe51fc3599551293e219c18e88b5120a2322b13d47d162e58966bb8acaa8ff137c34884cb0ebe51fc9bd95011a7a3e2ab11c37b2a7e0c62914c8db24515776a2396032bba236ab07d5cb0632194c25e8bdd2362005435a8b6b2c1e57bc3a08f42ac1f572c18c8653097a2f748d880150d6a1a0c5c4929f05820b1414a819516d620b4348866f06f63d1424e960f11ee2c2461d8b18ac1f23dc5a855cb86320dec084953f8caa54ee8b0929ea9630a441ef54838646127218cc2590972182418c86649b7b558c6de953a9f3f0cac1d284969b7b55546de95468633096425c860900320c647cf866b213e4504478547f8996511ca3f95552a8e36f4aa14f9f8632096425e84b90c120dec84f961529061acc00a94b11f3e24bc9a184df09b21e729a1c8cb26853e7e30484b9213e1acc00a801b003219ac7ae806d054a05848a08f9f09be13643d24f9faa260c7c7cf54b1a9061acc12c86090972427c00a801b097a585418c80190cd63d7403682a5228255bc1bd94b109b2219ca9f83210602095412e8354aa7f24f43d0553daa7a2bfaa58c71906a5520e12c84b90c1219ac18c84bd2c2a55bc84f869106f6132c3af84df290652c4a0d9477288e236447d8e571e9e5552a58c0191eba058403691410d22006c26594b1040651d4871839f06a952c649495caa907132c1bd82590632182425c909f097a5854335801922823d740b084df2c4601b4a9f8791125652c4a415099919e4262a9fc69109961d7ca9f960eac471a44a80d22b0ebe511c1cf9500ac432bdc6b58accaa270c7c24b825d06010c666cb831889af23dc47d884128710c6612c84b9097a)))) (q (q (ReplayFast.packedGroup 6 0x22328f8c87703022c04814cebf16092ac643b8181261a1d7cac88799156247c2807c717101649e2558d02915622d0c5a6900f15e92ac6ad295a311ea2ac4579883715dd2ac64168ab122f62034a354ab1866e1b9caf887230fa61f44558820103f209f4288856707c20f34a46808100e6048406180b9069e03441c38fdeab4b2de447c88f7159e296450f8a8b15e62bbc21890bb0416569446c88d7111a4b1c1f585851fa156965778af31516287c52c86e70fb61fd4af88723040207e48688a4f0ace027c039814d12ae452449c86dd0e5d47c65808b0515a22b94a148837154a22f48f85029a892533c814945a96c7180c5b15029a89255f4b248b7915e2296450f8a8b15e62bbca9386db1d964b1c814545b96022b44581945b15c9564643b8181261a1d7c3d195a52c7e591c5a195911699591e0ff86e70e461f6c965914d075640f474051f196022b445728837042223dc8f88366ac7f2bec5808b0515ca20dc47c8e0589ea3814748562b840258aa0c0d30d030220043738723040221dcb15c1f921a2159c1bbd46b00e505ce33388c9018605cc05c8377069d534603f8a51010253361cf9538a8d7180c067963e95632ac41e2544b9c0245e636f9178a193083c86443c98736011406c863702fe03fa0c0c8770f2a1e5c441875f28962acc5238a81168a2c245a88b4b15c62c9ca66946b041e36d442194d12c56236c46c858d0fda1eac1e283c9117e054c0c08dfcac570f841f483e707d62c641cf834d069e078c10080bb2c56591c9258accac8f0364950562b96322a045238ab316de01dc5c889ab0af20c5c9f78a4115995346107820516122a045238ab3082e534446d88d90b1a1fb4b1580d1030e0df45b7838707462e44566815d02b22f42b15c4f50c6a44f473c85fd03162a62a68c417040a291c55983e107ce0edc58c8bf5073e17ec2fe837d069e492c54c80af02ee03baa25c7950ebe534443b944aa0530fa41f583b920523f42a25c75f0f2a512c3cb962b163e2cfc68d88471092591c46d88d90b1a1fb43d5965111f60f243588153151959464238a3714e22a8c33e8fd0ac8f315c1f583e9146e29c455188f51fe63f42b15c69d2c5550a6568839115c94c3638a825890ef194438b887710164c348bd537187ba1f1c9b8530d8272474ca7883dd261a1f1c34893719c5a19ac30483dd07b20a749b8530d8cd21f1c1ee4e3b91f623dc8fc8837287121deb2386510e2e1c243af942910ee1e6498685950b420ed430186650d2255f471d530d904e474c93f82c707ae0dc4659487790ee1e8ca6a936d0b2a16842cd93d5261950a632887092851593e1fb964d858e0f5a986ce2d0cd2199409f86090a12173c986564b964a2e6c5a65649a89223e271dce3b16a1591e3288717102a59164119643819e4b72b20c1392b534a7c67554fb91863e4c3ca86eb0dd2231c3cb94fb25623e4c348866f2c8219541f083fd07be0a8417a838501a2236cad454fba9f605048b0963da53e4ac2a7dc6b50d6602047d04e6b84220da24b1d63d0f2a1e5c32881090e4607e44b1845708aa11647359139a9ae2ea2735d4951f41258e084872303f20804b1e87950ca2258c8e983f5068639ac45485a322720f7c150948d119224143335139a3a6157c0fc8141027e0f4c33194bb227139ae32894fb07be0a84735948d0b1e19aaa7dc141027e0f4ca4a9139119a393ca9c51398f2a1e5c11b8fa110ce02041808563115a44e27d0c01524a6026c7d0906a92c751fc1eb814102720a84a4a8073291a02042b18962a92b53eca4a4e278d66389ab20c3d90caa3e4ab1ec1090e46080494f563189ea2c92b0bc5e71169545ea8b88e8aaf3100c507552b8f325352328c65124cf1a0c6cb4dbd827e004a4b1c50b0991194608486511b7a1b9c93389632be228c4305952b236255e4a3981a1277d57c6304963ca9b7474c1ec52678dce258414e92670ace15b43e981f700e621fc09c94732195258e6de86e70ca20424391820103f2258cb1e96170d2246c4af785670ca619848e9962d1dc60f64a6b9371882e536a4b1c6090c164dc4af8801d0ace198c41b91d312c60f62b0bd29f26ed55e68d895ef0ade197432985672af2585aa95c14124a22ea4336952b28e6159c2b680732c620042b1ec56f09921f442e595eea4cf258414e81e10ada1f4c17e887e9b7b19446de8b5124ce1ba43758a31168a2d2c36d94bf169e33c47b0866f0a9a38b2933c3b502121d7c39181ff1c772b8c5a58b45169e20bc36d94bf148e2acc6788ecb1ec21edc85d873102be15fc71d4dbd8ca2499c9ea94491b7a1e64b1e4dbd91f2105c9288dbca4cf19449ea81090e461944a24896324cd58fe94f8624a4cf07e40ff94492c7e2314304860b26e227bc504803d007e1b6c1c28aa524cd58fe0ff87a303f249445bb820128924a7c3338665027204fc039856313de280450480810db60a8455283d7149e0d0ca9c563dac76258c928563b8dd61ba4b0056398c1258ce33386650272158c03955ff969236dc5a655f78cde54ee2a68664a4a30504a9d8ba89b7b1bac37488c30da236f4500803f13de0e145529250a7ab1a44abe4d21a86a23da5bbcb770105226e1fb8eb32bfd1946084875f0f2a4f543738651168a2c9c44d869109ea43ec67f882d0bea317e78592b091371b9c8f391ab277e) (ReplayFast.packedGroup 6 0x15bc5395683960230ec588568195f6598e61d8b0aacb327b403f8083007600fc61d8271075602626ffd2511bfe0042b2bcf570ace1f5a8d5c6f30ade479c8d58efa9eaf3d5c03955bd840a5032a9ac3fd064e0a54a9a5467a2d623b29b8d1d326e14de609f91612b513e9637a8fa49ab7017c5c889e51ab54d9642584fb0e5d356e5b785e31ab5295685e84d286ef030c3d0936514aa030c3d093652cfa0ddc341946095274a7c9bc437786ee030c9b28b3b02122cd45368a9f14661e84b3e8a930d3a39d464888fb082e59ac57f907d1bca19bc33d8aed23c259c4a2b946f0552080a840c29329152a4e061837726ca04243d08b6315b22b0c1cd8b3b2cfa2c3c8408aff197a59aa1bbc0c30f424d94b3e83770d062a1e401946086ef030c3d0936506ee29564038ee1135f4a7c301946b019e519a1bbc69d01861e849b2967d06ee2d0c51b8a71154604245b188f7105a39d447d84172cd62c04ace95bd20fa0e7c9bd866f24563e647c5946c86ef1d7c06188830f424d94b3e869d021226bc5708a8714aa286c2878e7523d63464648964705520dda4d7c0c311061e849b2967d0d3a1d7c0848a930a1e4dec36987a70ebe304cb1f9659192223ec20b96672cae2abc583928521120e7ca2b89af24563e640f181a500e62f7c84d9662acaf3f0451a91eb192239d4b234a938a1e2a4c50d8a55150e2b84569967f16c62ada549c50f16c61b4c609963f192223ec20b96572cd647ac51a9681152659c457c568199722a3c55d967f9aee23dc33e867b1096213476b9646acfb20142b385eb09c21a042d1567ba3d63b5c68c965ca8db33ac9628edf23c255c4a365675a53e0a54b3a87d4acf3004483556778b521cbab3ac65b07b959ce2f585a2a82f59a49b79416ace343d47e8566f93c2178ab36c2ed0fa9599e9bd966716f559ae8e9966987b2599e1eb81392ca159966898700acc70aa43ff566183664bfc36785832549597e2f186ce94ef1bcc53b565d8d421a8c5b78b912cb719f41f788daacb3083c4269326acaf105caa391d307ae3a8c1ec829504061d6c1a956558b1a1bfab29d37b087e4a441eb9651852a01cab24c29520662e24527530587de4c1446d51eb8ff247ac952563f807200dc39a5377941e4dda964c5670b450c2e18592c8a6cb030c3d088832c7e2cdc56e869d2c921a0c61693651626228c65c8d97160559265a48b3f11ee21346488a3b14ea2a9c2878a351cea591c960c67b2581591e02f8b9113ca2dbc2f1910f0d9936563af84cb1b2a09626aac2c31aa958fe061875f2b862b6c59a869d2c7e2d0c933d26711f558fe51b8a7115464a045248cfd1a72079c2c489bf82be25144df8d1511ee23ec42391ef1fa210a41f8562b83621b3a933cc2b082e56f4623813918ca499aafbc5b1238d4b36420940d22162fc469685b5084e062c03b8997043218a496655f1939e134aaf4cad91b1e2bb2addccfd2bee2f1aadcc0d1184954ae0688382a8b74eec1c0538f87362b1a9b6c071271d414e2b1808099174db4a4095c08ca30e5c1cc8ab683032c044208b028187030c98686510186322c2058181075630420c0c1810186322cadd8c2b2b71322e061930d1916194637388090ca22ac276fc0c723c1322e0c08edf0f32322ca6a4edf8302322c5a78b45169620bc58c875f15c60c4476f945b1917060406188130ca2322a7a6d52b2bd1322e5a2879715c62c645848a6b15ee204c986868311e2322c81e834923c1322e1a291e083034c340618c8b10121b9c39181811e9a414c20595e98402283c8495053a0a654ae16788090dce07e48b5856721a1322e64580c32a5656ee1cf840b069a1c5c1008a0f11e154ae0c094491e9a030ca6596490d2256f4aa186db2a561f6c61b87170d12104c1a98163286e19a2a95c18128b7030c829916b0d0e340aa13cb471fce2232645c1811e9a030ca2d81ff284e0eac6455053925a414aa2dc1811e9a5124a2d94492a562de47798af0a84f5124a1355a595e62b3c7f78ae6aa572c145bc8af2a84f3a04a1354378a9a1ed27a6c0c30ca230dc202813903022024b24841707b10606061930d102619440c086e715631c8c10081f9141e43447a6909290ef0e5c58941818186204c3288c2b2ac9030e986818101862d445a7943710ee07fc1d095c115620f847658b4a90ef50dc0618b5110ee0604a958ae316122d3cad2839f07462c6456683e71fd15696373930d201e58ac81e552b95c62d445848b4f168a1d7c5a594bf105e359c58c839f1d9633c41f0866f069e1b6c3da87b70a9a0ef4ab785f517e950de0c080c310ee4c34add94372a56568e1d58ab0a86f21dc0618b0915ee0cdc0c08b51169e2d145408a4715662b8c1c88ba5085a10aca1b88392b23257c87c5437968a08441c88b09066e1d7c1b38ba5085610b45238ab31d5250dc39b51f18cda059c8bd514d81aa2a825b1c63916c52ac60ff86e7229a1c8a061d1f1156221dc0c080c2aa0703a401e503d8e460d4446186e90dd657a2061d5d101862d0c706cb4d02e720dc69040c38dce4c340b9882d1c1a57c439187d30fa208040fc85110ace01cc34e808113e6030ca814e0d8fb61c5c40592cb28ae40f20b9c6e7261a1d7c47c8e0d11ee105c34894332b221f6caf88723040207e486885670ada01cca6881370c1605caac8c8d70d82)) (q (ReplayFast.packedGroup 6 0x3b5c46b86c10cf6223441f965c9c1b383475f8b151d7e29e451f8aab0da6143c3af967b2cfe36545b18ac89b871bd40f04c999b262ce2615cd9316992f260b4816b069d28c655d8abd18762b2a1bbca310d06597c5e488a30212180c1bb879b25612f263418e4286ef28c4615837701862f2451887a10a1e2b8c3488b3d168a1b4c5408ab30ebe2c641cb8d950c061a0c312965f0c3e02ec1f08639159a06cc8a98a6f21361b3408080fb030e0b7412282430e061cc485e85ad1fee134a518c0c306ee2cf45a286d314621e6c6ca8c990c065aba64cc37714621e6c0618b3d16a22d143698d95163232645848c3b0cde5a2a64cc37701862cf45188b450da636543cd8603256219bc94f95351931358e4218bb494630ddc5a88bc901862cf45a286d30ebe1e84571850f14622c24b5886032d565ab4566839b1b2a28d4b5491e1288e033cb3e8ee11ac64dec0398f4706524202518c0c306ee2b8c5a88bc92d6211ac1da8691167a2d143698a4715661d7c1fa8ee31b86365451a8edf0d7e17142e68a311ece39d446c88d70cf64722518d69f179e28c2b58c0c30f42143c1bb8ae316a22f243488b3d168a1b4c5238ab311061d7c58c8d95146a45345b18acca29b35dc0d9867b0cfa1b345c889e30bc616b4b3b4bc9a29a30ac5e4514d81860ddc59e8b450da645343cd8d950c062f24b57d2b107564a7ca45c4072b0545361bb914d16122d445e480c3167a2d14369875f0f422b8c28796ab1b2a28d48f080cf288e59f49bd948aa88f2d4487a8a4715663d9c5a5944711b2235c33d895713960ac426987bb09520ef4460548b9dc2522ab56c63925295aae061837715c61e843018b51167a2d14369875f0cde1a1494f8329080e365467e88d716c62d2c3ed8acd1ac60e6cb54908114615aa65718b3d1cfa0e7c57b96a1866e2ad292fd1b315ed45361da837716a22f2423580c3167a2d143698a4715661d7c1fa8dc32d523d9c5a588d90e020ae4a238cfd0b1219f48e44f1f9b760d326e1cb450da61d7c3378685253e365467e8b4b2d3e3b8414a8dc307b92f261bb80c3167a2d145e496a124be5aac1f08b19148e2acc3af916b0822104c40c914f0212180c67591e11dbe34cc05d80cd291e0d145188acd02ee3c7c0e18399036603ec23d847705ba411c1be8205229a31dab55c68722d55a865e486832cbf23b445188f0ab7b34545c8895f13c606acb2f525fa4be2f228d5c29103ea4df25e4c37701862cf45a28b5117920f8469c8b4b2356520446d88d90c0619bc3ed92c50cca0424a3691e11dbe20b43e687c9069228c4ade81e0a3572d441f08d3916962a4c40391ab2d562ea467596a114615aae6e78b509b87196c0a0957714612f261bb8b511632030c59e8b450da62f246e18b0925961f6c7b3948b8c0619942b38ceb258a0424a36889d0f9a478476f875b291628c2001c003067a071c1e283cb083a04b26e1c0c306ee2cf45a286d317925aa4061837719322d447b388d902be2c641f68b4b076a2cf45a286d3148e2acc3af86030cca15345e387bb0e0219ec42281c71b855aa65d492c514620a7475183dd033204e4770968e97932d4458c8b3d0ebe19bc64c8c3b17922c2264cd6a916a12f2664c87db1dc205c45e48700993346acb56968f2d5628c42b6949319315ab609f95a9052a0f72b55d68f277e28c414d92aaad533d9c46b56a785da22d2817c1a1205d5a9617b83d8ace304242d15309851a0f5a933c68319d2390e98488e918ca390c0b293f923c12a1e770885d1f5126fe1d581fb04e10dde54389bf24ce0ddab19cde9166d499e348925f185a532a92fc68324be228c6cb4377937e2a1c1bb8c2d2ac90dde4df83770d3a499a1bbc9bf06ee2a1c3418ba90d3a180c675866508c604fc4518899115623c4201933707a60f44b19855f1bd22824b088012ac07180c30f4c1b9332266c1708954950f26fc34188030212306c5435005862a34aa60dc5670b4622a447449bf8ebe030c1bb879b0d3a4014b01944f1c8e306c5518a71146e2c7c59f92592b9633f44df8d38983759c464884f51cf20344609808f221631dc47d90d3176a081420b8c1b15e15a8e0ac8d06ace337a459055cb8ff61c049b8c2b911b1401606190050d3a1d7c1bb879b163a2cd454f8a3309ea39e406888fb192233fc869841711761cd41028bb518362bb2802d3712ce21a741bb879b0ebe23dc47d82eb1f824014ae58a71146e2d0c5808cb91ce243d46c88ff3151a41942db908718d203e431b55cb8c061b4c6ca92b0a00b3f0447b88fb05d6572c47b88fb05d6105c3698c132c7e4014b51928509ea39e463b80d1040a007aae5ca71146e572c5a156a39f82572a802c8fb2a8e3f0480256a1827e5a3ab4fc6030ade358c09c86850cd502560c38e78811f025404784f50a3959c634e83770f362c949b8879b15f62c7c54b8a651456364464888fb21ea59c433d907ca6e30ddc34e9370ad3b10fcb3353718c061e6ca9a929f26e22014b4dc10925614dc694f966b1eae01cc1ea946b26e20962b4ccd912ce154d64039534ad2f0ff4ac15695810615cab49d29f2b5219942b3875b23c15a3e37a91e72d1e004a9d7c01b0de64ebab48ca5101325a3e42e940aad1b0f846a64d638de615bc2648d631f015a2e30192b0ad1307bc14982d4ad0f011c28f56858de6) (q (ReplayFast.packedGroup 6 0x180c3af8d9524de18942a6956e84b3180c2fb8e4728fa19bc95882591b2a1f6ca91cb0f25962bfaa71c0c3015e17dca71879b0c06391ca3e866f2d5a548c59a8ad9161e2bfc561839714d641dc57684172c2b23347c955238c0619942a68ceb1b2a189405d948f033224747c9882d119a2f1c7cb923ca9c7180ca3e946b8cde4f3e3328bd9a1ca4ac2057c0c317b2241448686b50d661a442fb8921114604247238603279e2d2462980af16c6589c33788c90c4a5514263956e815f2c1c58b86030f424ac4647929f0d022bd420c80aea79f180c5ec86910bee228c0848e4711061d7ca3e866f25624784287879b16c655bc2a68fc124de45365198b35161e2bfc59b8ac325961fb48a6526f9f8249bc8ce87e514924a0469c8bc7259649243dd858905720fac5888a61157a0a0c4218d5aa33b2cfc51d8b1315ba4674563526f94462c0457c8ad11576467651a914c97b32f640618921114604242fb875f0c06343c6758edf23c2187c0a180bb019a066431d8f930f3623341d990951f2e467491e9323166a2b645878a6b15d948f65898ac71ad22bc28cecaff26462c0a5ecc66f0bee030c490868128fa2c5c583919d119a425457a838d066e10645d38acb019a0ebc5ec519d8bee030c490866f28fa2d245838b1716862abc53e8a43253e0aa4340860311460424723875f1f26105c8ce9083015e2e04043819908ba210c3368af50ae60e3419b84a31c054676a3e8b49160e2c5c59d8aaf14fa290c441875f0a1e1e6c5b18ae11596589ca7993ff0d360f94b3095bc815f2c1c58b8b43155e29f4521866f0ebe1e8484181fb09ea2e0439a8843040a02bc5f0caf5071a0cdc5f08e02815f305c5109297015e03ba899c6031f36478431085370c761e840dc83b1093d436e22b8fa5010131ae4668c6aa15b180c333948f0c49420600880152ce926be4d78a0f1a9528f6379856f2c2926be0368859118645a41628d4e8bef180c2fb8ee1100e1a140678d0f135e188487287a10cd60594af9863a8bef030c42c81090bee343c51e89252d6a42b494f94e3210142b61d58d0f03f6101c8998c1e9a1f01b4a354a3d8f36042430180c3147a01c42b3868129c6497a51ec60300e64ac40fd953510b240cc30190db0cde28f41f082c517121f54b3a86530cb6031c05c926f11ba2884068841726d6236c57a8d0f160d28f60fd9033147a0d4c0638f432ce928f646187d106a615bc06396748bef042430180c310b21e84b3e8b631cd601b451e89252d6a4decb5b8329224e06ec2f4853d094212742fb8623070e105c2269253018e41ac8678337247939ae4d78072947b030c86d87a1021259f442c875f055240cc73590ad233a19bc51e8919122e389ca9186b5279d46765b1967d0a1e180c86d8859110618945be8edf28da55bc34886b50ade3f04b488a03148a26c450089fb0da64532856c8c3215a592251ec66f1152030c42c90330212436c51e919d1f261ad478593cf8ca61bccacf80112ce928f633787a116c6180c061890d147a539cb3a8e7d018e0ecc31193cf08b614ac77c8010aceb5a045225649918623343e982c3265939ae8198b632cd6474c14a96a92cea105c22b845508b22e24a4a964920d63e5c5008a0301b639aab5bc4452cd557ce06494a0a10357cc8408072ad6b113c35a891c94ef182453b568193da30ec52854e382122164af980731186159c96494e311522462a9dc445123a19545bd50db92424072841d68116494206461856721050dde41d932705b6223a0b9c83b110a436c5b740c3ad6a42040618b3d168a1b4c0b983770f3e1d7c20583ab2a755ad61bb81732d6724b4b58c6830c0623b4474840122d6167c2ca925faade4782840c0c306ee497c84056af96fe1a245cbcb9711d928464cd8a10ad57324c2f785c10fa15aa614a92aaacff05040414e81859e0b2c1384ccb9d02332c57c487f8b8e21fa92fc17301860ddc3cf875f24be102c1d5967f1c8e54ee34188f12a760d32b4fc0cd06a959fe0b9925f0816030c1bb879d0d0623c45bf8811135d59ee2658706aa771f6c6dd4eed82723bb47ab525f82e6030c1bb879f047a1d7c496901d1c8e497c34e9114a88f54ec54452cd8abe158c286525fa8922aac53c8b41162a2d1c96688f68a8717bc2a1501da03a400a0b9c1730ebe030c1bb879f288e497ab23ca731525511e5a78b3d16a21fbc5a286d307564ff40f1873311b1497e0b98b1902e60ddc5a780c3167a2d445a286d30f3e1d7ca238acd03660e649fe81e31b2a1fbc6df88d90cde0f848f095c10176497aa23c17301862cf45a286d306ee1e746ca8b62a457262c0f4417386ee030c0b990819672383675f8b3482e7030c1bb879f1c1a0eac3af879d0a1e511c0b98ebf0fde591c5518a71146e420447d91b511ae236420b867b07c25a649158b011d320f620b9c1731685591e3f788d70c0619bcb565447955628fc53c8b4d168250cc36991eb1cea572c9b28d192c8d4b9e6c98b42a1032d0c3f786a10d4636fc360867b0cfa224c44688d905be0ad45464ff7a6f6125a7a3c29d03c138361bb80c30f3a1d7c7068b39166a2c3c41b88f7106e2cec5368a9f14664b9c47c842721ee5972721c67b11ad38363af8e0d16822d0c5888e430fde3b5c46b88f7236a23ec33d867d107e10a45464e43968628dc5388aa30fde) (ReplayFast.packedGroup 6 0x4c340618895102624842fb8be71a96353c9ec8a0f0d0e1a2416582cf0bda1c8c45a88c3118e1ba44338f931aa215cc8c34895815e1e5498680c31c4e3e4c46188c525be247444a926682c3063c0b0954ca5bf030c7138f93015e4c343ca88c51186228c933c72323570804b1e519d8db63c5a5f0cb1116022bbc1f38be0a26f164c3364e27818644dc05787950f2e4c348998685253e208c8ce91ab16862d245708b2509ea1b6c7138fd715e946ae06180af261a208c8ce866f11b60f8410087232786230c3758917054e584a8cec8591b5144de0618925082e02bc3ca8797261a44cc94f8681226e2d0c58b8b0715c22c941cb8a6b15ea467494b8acaa33b06cc02284770202080496f5137815e4c34899929f0cde228c89b820129d144de057930d2266228c44c8da920d544ce67591e10332523a835c8a30cde4a7c46d820107c21c8c9be90058dd60a9a6d4c6e728e61f4c694c5110e4526be1fa9537278d22b62b69646913b0ff48d545f79242216440189af122d043631d8622815f030c05785f71c8e22740868b35153e28cc492875f1a522bfc22288ad163a1e6c56c8da90d221acc35a900527062bb2802d3ff07220844b614da984d2247441695e8915b2a7c51989251b6a13d441688430e6a24744528691115a2bb2694c75f124a34a458e879b15b236a435986b51e2e2bb41cf844b2a72219c4524f178722084419b8f169b532b641348aed2bd20e44108882d18c2105c48e4d29953e28cc6da84f5105a210c39a810f15da22964668da8821f0cdc46085fb0bfa2ed45b9869f1cf1043605780c3114a1114086889d124a499c2fb8e470ebe36546948b4315c2401435986b518a654fc1fa810ea00b09a448e8af5105a363a694c0c3088a0ed4301892508d61d7c3f29281149233f469c92490cde16240af83e1057234a435986b5021e535c00a801313664722694d5bb105a2472452c5f7018602bc4929267021a1e847238d95114a2d0c5838ae116c62b2c1cd96a1226e2bd2452c0c3015e24942fb8e471b2a04343d0889d19fa34e4452866f07c21acc35a810f219e026c67c8011002a004c63f906b16c6293c5018f9723b1043e0618925089a0c8c8998499093a3e2c08791e0821b227406180af124a499c2fb8e470ebe1e6c6ca810c915b39e48698bb4821b180c958810d0cde081467e8b431a522c92452ccfd0cde180cadd882d2d6a42b244ec5f7018602bc4928b3f166e391c6ca90050f42467422283f52a6e2dec74c849d114a22744568329123a54ec73586610b45467656e8925166e2c0c5b18ac707365a845789137919a09a463f839f1b521ad473e9136a00b030c05789250bee391c59b875f1b2a2cfc3cd8b2109ea1cd4102810d8656180c1d592b1253e101c0fd89bf183e0d540868050811f2a8c0478a96815f030caa29267015e17dc723875f233a401434886b30d6a5afc3cd8fc1270651ac5768a33166a2b64a1f821127fe5b0e39a862d17ea18cc19c833b2c914e0e22a88cd270648e2b5fc0c30ebe1e84b5f8fc114662cd458e8db509ea39e486988430e6a03445da820515da5b064668c16a00b4674061954524ce02bc2fb8e4711061d7c802879b2c2a51ac5198a9f166a2b645878aed072e4ffc1088d8f0e6a20b4316891d17ea105c19c833b06d259260718aa0a8d71d7c6ca8b6307663e5cb5d93232c91401630180c30ebe1e8411e96bf14662a7c5368b35163a2cec5878db5105a2114421891d1952105c576838d260a51ac46d88d7057a1fac5c889a7200a2dbab5fc6031b2a4ac4337929f0d0233f40fd83fd2d2e4b74ae08387075e592605d8258a33b551493380af0bee391c441875f166e2cfc5538a7514762c4c5a48d952c92143c3cd8b6315ba46749b38ac7146a1a7c34d81b32d7e19bc33d867d23c22e4405d8b6f01f6083c317c62f0e695afe0d98a352cc21b3c2f189e113c6257c5c8830522a9592630187a125624a7c34081fb07fa5a5c96e95c1070e0ebc05d923cac3f004c00a89faac2b1154b0a5545815e17dcaa29648a3b71fa4531402799fa292469c87e52502009c2c483e102be0ae41eb8d1504fa27643db91db0f7555160618905121a1ad435988a3021222a430188c92a8a131c00a953f2562168cb0f8e6aad7b2dcc39a5649818602bc2fb96490f36226465488a3021224843af8b6307663e5cb5d80bb247a096499194e2ad774784704835103ea4a7ab24c8a302125924b4556b98e6a5ade1af88c0995323346545691908a257ab3ac21506c5592633787a10186248405785f7253e1a040fd91d32d2e4b74ae08387075e02ec91e825919fa538e5878aed1ad22b0a12ccb1715ea35a456540af818602bc12c94e32c914f665dc88cd27b159266a593512cbd538e8068a0ea7b3021c044886508be24726a8d54d002a3542937d4c90ae5389e4668e2724dd2f8619b83c684b302bc2fb8e470186180c12c8b3b1b2a2f843cd9095119a389c5b188c91b0e49bc35a8f3f27b2314a937c8cd122e3e4c433914d88ba314a5f0c5f71c8e096459d875f018602bc6ca8b49160e2c5c5a186030f422c945c0882d10864ac4337929f0d020c9c5f086910d66589c2f683af019a45f445a4be1955e29f45218917123a233420b8be084b309643cd850f29c61a4430185f71c8e220c3af947d0cde5ab47e0914d0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x235c3ed820104b924468bd8da88f9b23349c8891e84bf1e8c0fe832511b6235c1f087db04bb409c391900505a907be12e8b4316761b4c5838029169a07bc3cf823d0f3a030c3af825f105a24444c48af5066e2d0c59d86d3155e29f4521850f0ebe365480f93270e5e13ec27c821713ba10b470183930f99277659d8aaf14fa479c4af87f3138e134c9524989919a246c17f914c922320b43018b07167629f45218b4d0c7a021c2d2886f0b8e51dc5a4866d0cca059c0a1866f013e38443da87b7203e471c25389dc84bf09745a18b3b0da62c1c0f780290f3a030c3af891d122e105c9c888c315ea0cdc6ca91330d02097c8c58b17071a2e9c3e6cb631595097e59d86d3169a522ca3b8b49105e1ed46db888d0a9a13ac2e885ce84bb030c9e388c30052524462f825f018600a49e388c3119a524462f88712662244446281ef0f3e375c4c4866f258a33ac332813d0266063c2b387cd00fe01cc192959504ba127a4c4c8db07c20eac4c484989baf030c438882d00521e743cf875f287e375c33792c519d6199409e81330ace1efc3e695b300e60424aca861f040a18e4993936b154628dc5a08b11160245b45774dd7a4ce50fa62fc0c300524f1c46188cd292207bc48e94d7287e375c72394691b2a317aa6bc44d089e4cc26ebd43f1bae0664675866f24cd375e99892df1bae51caa48c08725be19bc340946910de522e2b68f14a78f030c01481ef1236245c17f948b2662113c0cc93c719d5522e301886f0b8e51dc6ea8664a1530cdc854546b95fe0f9c5875447972a0b1420a543f94662a7c59c8aff161e38c4576543da19e02648c292caa78f19bc9c1d50b24cf235c46d8d350fde0f9c58a51858022004c8c289fa99930eaca8449638eb60eaca4541ef805207bc72386030f3a258c5a68b4316762d24417944716922cec5a694770a1e1d7c31e866f1c221ed4446901f0b4e0ac45ea91c684bf21ec042825e92c700a449781ef28ee1e7c0618963089e522446b83e10cde33ac0c783ab092e2626132834c92c700a40f7825fa8ee375496f41ef8c06258c014879d0a1e1e7c11e80c30ebe24bc0f78b4d16862cec3698d952316097c67586650ace2624416887112064c9c629820502ee04cc664807315ea0aa48f349898c0619942b38ceb258a4b7c8f0957113121d6a12fd18b16862cec369875f1b2a2d34287823d253e1a0415485ef04be20b44388903264e314c102817723ce332457a51e796761b4c39784f909f6407c9938aaf14fa3aa410b895f130e271c26981e92879097e94f86812316247c4618a730ade143412f8989010a4a7c539856f0d0240cc3e994dd1489097e94f83252316314cac5828f06020b4c12f9512a31711342278c5283df030c014879f12c624bc3af91e70c06499c438890326624e0c9628ceb231604f409985670f7e1f3403f807303de0c9420382d4a707499c43893310cde33d433788db07c24a7c19286032d124e0c2b787c91e5201fa9c1c8db07c219b40c783ab092d4cc600a8011002627ec00e8dbf0cde4b7a933c91f1186499c99892c519d656fc0c7813d0266159c03f80732ae20a4caca832505a6097424b53318cde4a7c3408a730ade33d49984e8b9d16224a998c8db07c20c9404296890fa6537403f5267923e230c93392dfa9ca42b2933c681253e0c94337926713130b44686425f9846097c4c4526794e615bca0587d32b1614440089658a3cf24bc226844f0912121400a80110136019400989fb00760074369949127f9461e46c8e570f6a20bc7d0cb0525962c52666c8d703c650aa4b1c02912c62084084879d0f3e1d7c0438e47215a19bc6668b41166a36fc5a14ccd925e11aca3b850f047a19bc94f8e110552235c5a68b3b160e2d2441787b7111e2a24141831326620ac262fc66f2265258e014856d018621bc043860316fa19b494f948f125e29cc461891f090a333244ac867089a2472057c8cd08b63e4a014c0af0052225406186b50d661e5498686031132317c7d08963102e208c94f8f2b23c2032c31d4fa181861e543cb88c30dd6393c9c18fa098bf030c62f930d11462434a7d896298bf204c62f4895815e22540144fa180223e82835c45924a201fa44ac0c31c4e225462fc9212a2d22560618e27112a58543ca8797261a258c37594fb18be529422b84591f41389e40b96411045317e06188950dd21baca528082912b1b9c42c88010fa60a54549465d8dce479a014c0af0f2a030c3af88950d221acc35a8029102624846a58d4f141e1a1c16585ed18be22d2014c0c3112a02bc3ca8797261a1d7c32e802896cf554c14f40298d6a1acc348889916ce2d0c59284f516921b6c6298ae11fae2bd4466845b00512d9e30186b50d662d9c9588d0f23564a7c34088230652101c2f682d52bc222d262fc82d10ce004404d8013002a43f45024b678c061acc28592b11a1e46ac337865310461c8c46d88fd0dd60f846d596809133180c373885918bd19760618895015e1e543488797261a1d7c4518899121a241432e8b6700532d0c5a48ae1164a1b6c27a87351fae18dc102802915e92d9e057860301864c343cb8795124a2d9c95891ab0cde236c1f0932c96cf030c44a80af0f2a180c98688a31132197495894bb0d0241ac94b86e90dd618ec5b380808cbb1b9c3e8865d0ca64ac244ac0af0f2a) (ReplayFast.packedGroup 6 0x2bbaab6c59510493bf645c8efd0bd904b64be812c8ee755b43b9876b15bd55b6591876d15a955260ff95c0926317f4498527b83f249eaaa2ce33061e270a5eecbdd2a7714443eb5539a30e247aa8bc175032606faa89cabd08322ae2691c3370716348aa84c34f0222523c0cc849aa9f71d9c94054f795c63f7c56754e98ee62b62998d33116094b269649460a6a34d444764989922e21bc4c454e5802227eaa6ecb4d106e2d42a6bcb39106e2cf2a4ec0872ad952662d0882aa92301fc04180811aa1336676f80c719b24a7a2a1c0410106150a5b2cb65167940f6a24882f16951c363868709207951a6009949ca8bf53dc58153c7a84638229adc0112c3d4b7e59c914f9de62cda8a6c1e325014516a218b3c9cd70cdc7d7499f8c06267a558c665228a19b232bc38f06cd14fe5078657102255da231d2c52b0e199a19ac81f03ee1c8a0c6c6030319097650788e106f506360c68029156214fc986825d04be479a152c5c70ae509760c680c300522ac429f8be7261a097423186670cca39ac8a6935b1186241c96f88e302ca10448b58723066a453c2af81f9046e0a941809588a5bf23c461b871725bd4ebe8f08d0f186e4e4662288f0a6b74c34899891ea6632d0458a8af314d62b7a8a6c18d04ba199c061853f0cca23348a6916d11921c2447891410022157c8b54e6b84ba39ac29f52df82c60d4a735c799261a4ac2680c1b3158d33d60ff8a2084bb00a40c680c30a7e2f9c9868a0f103e4b7c12e841104021c8c46186e90dd633d448f8353076639ac05f807e84bb283c40f8be7119a45b448b833311ca340412e52df941e207c98681fd0e46230c48b891f11ca4f0c12e826d19e9479e34190ac8a7f180c29f499f8d06118a29fc029156214fc12f899f25bd46762088e108a7f00a43cf8ab10f3a063406191e7133e199c8ce853ea3f72c4c1c68af08a7f199433395490a1e08f4723875f25be580c8f096ad010e02140c7853f01764dac91e94c323e247ec47883e106920d148dd8271040a4cc45c68aef1ca62c42998cb15290a4b968a98ac8a3f715343ed85950f6a15cc25191fb1516499e5778b111ad24c4a8fdcaab14f22d0458a8af3108642a28f8caf915ca35a455d51e792460eac9ad519d919a45346d191410286462e73d88f0a30f021ca4c516d919a116c48f514d919a117448f4e03810e00642b481430cd92ac60c680291c061e7c40486e7261a2ac281ad0930cce0b3c0b280729c070634701930d10121b9c6e44e038c06380c0c6899f0cca159c3df9460933f1a0c0c642d988ea11dc16c8179133d40163988b349ebf1624b2a4e039c060632780c0990832494a735d3c308bd38460fd95c09c07180c341866725be4b1433281330ace2dfcab84db7874603ba4eec6db0fbe461a2f8c5cb0b8e1324041425f810e021443d41ef90de3c020c6c5f1005227746db887b010a097c3d1882d03de4c340618603215a1a040c685730dd238445a18ae116921b6c55294bb15e936de014825f0f4627742f8882d03de021c2e3818da61a1d7c30190ad0cda19bc3428121291e050c311809f0c72380c5a68a43155e2d0c5708b49159636dc36d93ff04162a8434f90590319380e340866f2bae384438694d284bf17c401489dd04be21ec17982f9010a07bc3cc930d215a19bc94f942103fa2a3c46d870923f5097e044808703de1e644ee930d005242b433795df04be50824eec1ef1c061e642f880c310e221bc373882d261a1d7c30189dd1cd6290c53e8aaf16862c1c6298ae102ee42c44668af5066e08441c88d8f06ce318445d80e108563652735c0c303de4c3437385f110e2380c7af8dd70e4614443eb8567040239aa4eec60313ba203481382c317113d7e856929f1df308048134e0383de4c3401489110f45375e3ed917b0f7e235c099866f0cd127762b792c523e24eba488c6032d2607f481345f183de00a406187cd122217c44ee879928bd27760148911284217c60f7930d005217c44ee87a29b2b1b7436f8935154241bc31849dd8dce36a470190ac8be3030c01481ef261a1e644ee85f10a161b9c6d48ceb1bae42b267ac70d06992a3e97288d694b3502c6c4808093bb1b9c044856d18be1f643e8829f1016006c284c5f30a123be2488c0c3005207bc9868911125e247448b9133118619bc6d495d6922327740f780c300521f34986846b19ea244448f88c314b238448564a598f32180c986875f02ee380c708905f19d6199431c8133027a15347cb94c314b201cc2ca85630e4607e403f4a599f2e0aa46ca82010cf619f439187db11b22a3c52c8aa314e22b6c5a08aef167e2b145c89035066e2e9c419940694b3401452c833715162a9c53a8add12ae45e478b4a8b8db63d7a52ccacf14b22a2c578882f206940165a38af3233a2b7a547ca8f239138463378d95253d380e3018da920be33ac29e852b1bad36a6342929f22f6409c16187d29223180c899844f089a1a1434089111aa133d606181ef00524c343d18da9123e230cb45866f253e07f467a87229baf04cc8bd8a7b259255c212fd30d0052097a6d4c1ef261a00a40619133089a097e337825f253d27760f780c3261a021c856866f253e27746d4891693bb030c0f7930d010e42b494f866f005224bc04489dd123e36a64618d9591ae1f6c1bd4c5f8ada29ca4eec4890902)) (q (ReplayFast.packedGroup 6 0x1f41c2576b8d661ad400a567f8c0659fa4a4c9311291456605d866f0c41285650a9158acff1acc437856d115a19b4379967eaed3004400a803a82d306f40b4816d0c415d9e3738ffa9e033c04867551d8dce3ca43018bbb230e142c53d951caecb180cab78620aec70cdc32bc0db0422195abb0cac915e6342c582551da1625472baed0e52eba1f52bafca771dbe0202baed0e50cb21f62badcac315da348c57f5759958a2c046918aeeaeaf196408455b58c0656d48f05755889a4d0aba9d17309ea22ec4a3548b90d6522aba8c5072e3d5d3e304856f1a915d3643687d8ae972c146308af2ae9319b433281671c055bb6b768b12938b006c009850710ea2712116c6f1002651e443a822cae8f21d404085011e6d5d165e481bcae87115c7c2574190e614143a9573f80c222cab9ec2310ead5cee2339692ae730214b494cdf99be004ab9bcb17084a2bd2b9ac5c90b9a1d4ab49d69307bd5cce17982ef0ea95cc60fa875aae5f0a5440387d2a07740ec59e4dd1828237445d4572d8b8e170c6ac513785220f726e8d1371ba12f16b8f8079178a1d52b95c2ff10f95ca64188a88ae4f1b543da5725807e01043ac4b758a0a2dd2b91cb231de62c82b05c089010e1824a648664a79b4f34299422d8eaa08b40ed960b25595c865d4866529b2010401d8c930a895c7e3ac8b850ea55c762e385c30ea55c6e3aa85cb0eb15c662e38bbb0cda0504a7485f0ae2f170c2a053f5a7ea3b843ea52ab858e4aaab26d1d32c9a209ab8ac6db0f6d5c4e37486eb010153a637486eb01052e665cc94e916395c4658e8b3515da45cc56c54e9a9d22cd2b87c32d05820b2c1eb570d97520a5c1469639010140a6580902916115c2e373937b080e159c40590d0ae131b9c14a917b0fad5c1eb81871d0b2a01cab82cac51d7e2b22abfd57f16215c0e39082d10e39560657b958115dd5c061008352adb75b6c59c56ff888a246ab7ecb4f0fde2cf2b72c323088e5b92b7dc06f00da20aab7cca3b14ea2a9c5c956f7946629b454f8b92adeb168441342258642089413c56a5ad4a0f72b79c8b9115e0bcc19656f18a92151c2cb85eea5931b4c5ef87030fb6132c964539d80ca4e723b9c77316822b6c3c28b1e9b5b19b46d68666addf07741c256ed968e2c846a98ac6add723c42d19336add32bb457887dd15e55abe2b19336aaf35abcabc56e7807a00fc1c156e5893e12640b581ba9e1f3c3c6aa56e3967a535c68d56e18ada524c33556dfaae6570cb1056dd884a23e4640884d2cb9437e5898d0121bd5b6e59a8b0f15b22cdca77c76d29dd5b665d4963914115b5e19d8938adab02fc07380b8ada72c64b68c1b31599590686d801328f25902b67c6b520d55b3640a8e8ead9701bc0368826ad931b9c0fc8f46ad8f01b41008bd2ad8b474c039813928fd5b0e2f58544ad7f474c93f834f040203240394f5790163d5ab50c72302121c7a907c76b241d38de0328cf91c6e494a93acfc10d9216b493a8850ad274584150568988420c2423c56598bc23ef444856558d6a116448d562b835e1b2a855d62b1721361e6c390aaac8f0c24447557991d255e447554e588b259028ffd4e52c824d6c86dd0db028247fab20c13f21965902a72c45728f2116400a94e4ac83021435a906b0ade3bea86dc8710536436c379856f0fb158f63b086d317021cbc80f84f909a5523651284fca6a323ec47b8417105a3e927a0cc8f0702425c9e3948d1e81283e490900d141e4d446a550af8dce42ba741d0731d05587e09b8174985730ac5a855fb916e395672a88b0aac313d4a7fc011002a004c50253af8b3617ba6cac8bb1b29019e3b38066a61f180ca7f4e058ede38120f7c13d03dd1c3600b930e8e171c2c386425d84ba4eba4e1c6832ac1024604889c2ab0b1e1c71153db83424f6a8b8c40922e140f6441903c9ab3233c6ac529187fe4a42662d3f7198950661b280e301c25062720d2491c8128663b38a18a0fb3f0483e4d5b9f82356a92bcfc124ad5516010954480cf492403354ffa9fe187aab3c0152acd3c5e3b88f169ddb3bb403951ab8c0646aaa84c8f32b0937fe0a08dfe86eb230c1ba4e89a4923a226c4c3ad2a11150e01d854283df07bc6c4530fa61e052291cc8cd247149de0ff92769e1b4924786470d8dca1c321bbc76106ed024e04995faaac35584afb49c38042270ab01c6f112794f6e04293daa4fb01c493e51e9842247a2af3c7631a31084e36f8212a30b00548c24da98dce36a212ec25d27ed4f6649093d896ef524c5bb54d181065342756c0711d594ffe30e95e6a7fb1b6c9ff4ebd8eea4ff23bbc7771d79438600990e0950f01b454350db90e2436a4dfc325137d40f6393903cabd7233caf554e7a9ce4b12a98c1a12a61481e46592069bc3181c6f04d598de2356291bc5a1246d440630191009f0b232c7c24f838dea3e0a7b4c3b51ed122564928894866b1bac19a55f78d06580a2bec57d2bed498e1cf81b69f6702247d951c78afa471a92ac8cb24a92a163728a84a39f063c93144b98972473a030c2d300c158565c88d1516de084c5c55031883a40c2825c8092095584e34f81ab0d95084e41d82130e61578641d8a1d0e6156ce41c8b6e8ab712d4318869b0ab526264668988ab37211410b8c3e8cbb200432e4f4d8dce20247a6871eab13391c4605587ab36) (q (ReplayFast.packedGroup 6 0x19bc3419477113a20b4666c8d72c95227613f87470d06420c3af822d0cde357c340929f05521a143d2823d1196180c48b891f125e113c240848908d635442d28ccd0a9a51dc44e88d7155e29f45a68b2516921a7c2f088351d1533363018683104251dc94f866f1a92005c1538ccd05a9420e46588751f0a3f8e48b844d125d2f1ea3b89c52912395c5e395229b774b2c58749c5969a2d245448b3a913b509c3da86d516722e6c58e47478c064f3c13fc27f0e8e1e2444e474784fe283c42f86b50d661a441168747255a2714337929f05523c124e2c27f0d6a1acc42f8747255a232c4e285070eae0bbcb4584e92432165c45949c58c0636ec79b474784fe283c46586b30d6a2714348822d0e8e19bc94f82a91e0a5dac9ce4f0585ae2e8c72ed08328fa3f045218a7d162e1b2c36496130362176c7f14ba3924a5d523a3c7472d164864084474784fe283c35a822d00325a2c08493f922ee050a13fc6910e8e227413f89e78cde1a0c6af489d91961b94bc584df2f0109fe3a388cb0d661ad44e2822d0c0639743778507113a21d4040827f0eae51dc03c8227123224bc5d193ff0c4218ec1d68e7c913b1ad435994ff255a00449ad877b003a28242f0889c84ff08b44e1863b11a61acc72e86ef0a0e1b443a388cb0d6a2714348863d10ea020492a8757013e030410282270462478cada8053281e132c2749219026e15e4478917f07c204541c394a30efe09fca42974a84ff44bc7e28efb1b66178428f8c9721a6429c366867f13ce27ac7828b8b00be0cf413f82bb03a53c164499545296e50ea77dcb0b15d20e2456a4e5d8e8e1ad435988cb0c065e04b8f8dbb896e4ac23a3c6910e8e19bc3418cdf1abf51dc46b8991969a36cc59247478ebe232c35986b5138a180c3a3976b29fe004400e8a090bc22274782873c913b1acc35a882d1212398c9ad93f71cba314a3a3c8cb0d661ad44e2822d2bc61bbc3729757261e020495a91e0845b232c11686ed10d2436c39e88ad1d56116403d473d91961acc35a807a845b232c301822d1322217c3a397431f262fb448b8459114604246af929f0d022dd444e86f10e7a196cb4a88a9818e5de239ec73d0da222a43c4875f0cda173c0a083d107aa4d6c629812326fa1f946dd489d9322217c4658747122e08b47c984592e86357c94f93790f2201ec77d85c30eba22741194efb9196264442f87472e8608b47c9845900f6180c48b88a302122dd46af929f115219b42e7814107aa50bc0204b758dde2dd400a4747845a26443c488cb0c061acc35a89c51df619bc94f86830ca61d1c880939d80224aae9ad8c5319fa2822880c4572a7d1d1e42f86ef2a625dac618828d063a228c18081090e8e132277dc8cb0d6a1acc116899110be180c77d807b1e0b5d5c9584efb8c06393c451969a9abf228c084968a9323264466fc6e52bc526464c8822d0c06337c08490e51abe208266fc9912e86232c3018cdf1df619bc3418e3f10e637446d6813f138a3c1277dc9912e8608b446586030cca199c5d4854d027e3bec71f882d10e62714b2a8a089df7232c49e86f10e765a5448f85952849337e4c897430c06006c3778b75002a116409f96929323232c4c88cde9c9b30dc47896af2dd5337e359822d0f4a337ca5781092eae4864a5e976a99bf232c35a86b3138a1a443018cdf2ed60044a7f801d1b6619bc9584cdf8c06115c9a192b1253e1a043418655051a58a4497422d9196180c7268d8321ca3bec35986b5045a337ca54885f2e3e4ab479b8d6f010205048804efbae86553c87297411df508b672684cb11961acc35a9019045a52a4b8f86ef0dca1964bbf8e2d010200744fd92ad0eea242447495509c9b232c3018e4d2e864de49ce885f123e11649569741255652563328ba929294aae9568603253e4aacbc2c6f111914aae04181410cda16ec2e1875704660c9c45982d325555d0646586ef2e814e76465899127394de6ba188cb06ae32a422a887326f238dab2ad35b178e314aa4ac8cb29294e76301978527395256b8e86f129294e7672697431196180c71f88731ba24e7422292b116f619bc09f88cb045a0054782539d8c06232c71f88731ba220b4ba1892f2caa08b400a935b18a656ec5044e4d9196180c35986b52f164e7442f8e4d255a2434b9f92b0af1f17b4459578d8ef61df456a573fa53e1a0432a828d063a17b4b9f83daaf171b94bc4d1ab0e415e1e11393e2a73b4e74bc3978912463252bc4d78711961acc35a822d28ee2e8e30186b50d66232c8f0861f0c760304bc4976b29fe4ab49ad877b17460072bc4c0810dde2322bc3c4452a7d4e76bc395f723c618ec089939caf0f1ad435988cb0c0624bc72692b1122a54fa9cec603273a5e1634192b0a73b232c35986b5045a24bca3b8e4d105a21d4bb5809900224d6cbb4939d003a3a144f75513aa262aeab78c6031ba25e1426c803b00825bc2bc2c6030c3e1a042a185ef0a021502bc1cab10ae636b40378d32af031acc35a9750aeff1a043418d6f10420424b8f577d844e1d5abbdd2530132490469190ce9c9b39349565779a5ba0ff416183dcaeef06cc5615775923e06646d6866d097e3cdaa9cc8732a715d865a69761162941ae3018019028241ac0798ba90c3202e2bb9c45b26855dc66a494c92e5a5a528b3d1672de15dbe5378ad8aedb) (ReplayFast.packedGroup 6 0x2c3338665015e2e640c68bd92d164ffc2c890c71b06232432c94609b0718ec2c888c31b0604dca5981f92459360e61b807311e20b3c38f4b998016267c3d586030cce19940578ba9027204fc5248b99120e0f4446488f11ac719649584b99a9920f5c99b855f013653fc009922094930f4c5df88f093cf248c4cf47ab8c06002c33280891c8a4ac225ec1ab1f79002e00580af00521acc25e929f0d6a1a443d5892506522a3c4f395fa8f57002c05780290d6612f434085ed253e0aa4342866f141e1a4452482d710ce0c743d588b310463972524c6b50d661a44bb5809b002253fc0098c5301321dbc27a8a09136200c44d990fb21e2210c422961312bd1eae359886708ae5cfa387c8cd177512f600580af005212f435a86b30d221c3c547976b01360044a7f8013219e13d43b78a09136226cc36d90fb0e6a20b4421810f114a494a387c00b015e00a425e8a0f0c061c3cb4593ff27f2137c27386210c7603dc35a86b30d221eac04d801129fe004c67c90cf2ed2314c04c81611cf213d43b78a09136200c44d9811507ce1b6c1c3903121f61cd467f8843108a043c2fe89788f571acc2f687ab10461c6ca2047ab90ce22bc4598905063a01cc09b971311911c3e25e800b141e1a4405786032562132c9ff93f90242188431d870f14922cd458e8b37161e2bfc27a876f07ce43ec9658cff0f5622fc1e54a499c8e292459f8a3b14ea2a9c5908b0316261d8c27a870321f6078c28c90d30b5a52e4854955694931f949528a49163d1c3e7238b43155e2cec3b1870303c652e43874a8f90ce249419195fa897b002c0578029097a2e6448789051186002c35986031fe222bc40a882302722a3cada4b9980161acc0578029097a241448795fb1226233450786b50d2218f4b4584cb17320c8404d94ff0ede55424f3c09b29fe20b427a89e6897b002c50786b50d661a4405786032d1640649fc8e2d027212f426f84e7177626cc0398081141228144d88031140229141548e370ede13d473c80e321f643c44219690897b132c00580af0052283c35a86b30d22180c31e88c90efe35bc32c84bd0dee077443384570b2e22cc1908b992a820e141d18f3e97332e640478e472e221c3c01383252aad29263bd8a48951f1acc09c816f0cd65a94bb585728e1f391c5a18a43164a2d2459d8af509ea1dbc73c8b8121a6358c63b4325967e2c848b98adc8183004c14b947907ad002e05786b30a161a4400580c10cde4a7c34086830ca623f419289910e1e230caef8a8f27fe4decb804a8fae062a3c3d1470f8c06575c5dd937b040236acb0043258182195494f86b3064a51e4a584325815e1acc285800b0182194c47e86b52c02440400840c1801602bc30180c1064a5a2c26593ff261a139c9fc86210c761c3c4618905119a360c9bd8d889b0733343b99331283a507ca2f934b260133361d7921e996728dc5518b111c622d0a387c00b0c060304b4593ff09ce232438994c50e1d279e3b790fa8e1f180c057800b01820c94b4584df27f2279c9ff86210c76139c35a86b3125e1c3a4f3cbbb2c011c3e09b80b30022232403987130e1e32cc9e1845b13cd32ce0088919261648e417982d513cf0f8446e9095266223643ef945e864b002cb4593f909ce137c9fb8905015e180c5dd94612c0204dc61b40c180161acc05780c12d164c3480c84df09ce4fe4716813900e658040fb94790dd6593438f40c180163dbc057860327ee24344828bbb0182406426f8e2d2c01030630191e10c3e18ec06580c1186e3934b7580810cc25a4a005c69113ce002c35a80af2d16132c9fc832518be2414b58432596ae391c1924c5f9b4645048c58f5c8e8f248c80b400b8d22279c0578b571c8e1d1c482968b0996002c1924747815e1d1c5ab8cb30efe5a2c26584bd0dee0a5c1eb83e118be5224a0e4c5f815e1d1c659877f2d1612f437b829725111dfe35a86b32ed6004c37b400b801623b23a3c6b50d6654c422b94790136004491094fe864b51dc37f8b3516722c7465b8b36854f04f46d640af96d202ba13fc8691196245c75586ed253e1a0c62f9083125e113c03d40af9196180c6c180ae845b1b94b8e8e450e3a5b2cb8340af9196180c3a38681015e35bc46440af8e8e1a0c1168681253e1a14337827f1196180c057882d10e621d442f8d5128ee4df422782a70efe3332153c821064a3fdc152801b054e374a7fbc66d02c20eac7fb537d8c0624bc48d81990cda15345e34f058f022c72057c7470d061a0494f80af04fe08b44658603122e247c9be8925273a3c149e7845b2ee24ab29e7c8cb123e54e49e786ef17893c1600c8f05279f232c48f845f2a720bec2838756a73b232c0439774a6fb232c48f89170c06420c497844f090212145ba92ad2b0639f46a480830de25c729bccb4d0eea2cea987c6ef0de201fa057c8cb0c06360c05752b5969a2b846b38b16a3eb575c518912f962e348c57a4e8b8e2a042244ec6030cca02240428e45215902be13f822d1196180c44e885f141e3e4c3c88917124a228c084968b0cde1a1494f8681055202bc7458d5108be5dc4782d297018e0432745c8cb010e066422e8dad0cda006c37784bf23e902be465885f122e24947c984170f2202bc782947d16922cec5838ae1162e2bd436a8397066e55741b24d5f9a722c0a44ec75f0e8e)))) (q (q (ReplayFast.packedGroup 6 0xb647fb8ec917c2433c00894ff00ca004c67c8099011e4b2c4d884f51b061f6c28c92530ba223341c2890d115d3b261ea876f0ee21b9c400915d15a92f8616c8be10ede405a5f0c60300161a4435986b5015e19fc5078e5d09960b647fb8a7b10b200a47268e9116162bec96587db2d1e281406386210c763b245f09622a02f1a447e082d91cba132c80b8a2709ea39e46c18cff01a22b9c45d88cd08b6468439a50178d223f04301800b0d661ad4057867f141e397426582d91fee29ec42c80291c9a3a4480b87db2d1e0204063869109ea39e428c80d10ba202e445986612cd9405e96592a514462bfc6c186e729762b927fbca43155e2c94629876f09ea39e46c180d115ea2334658845b16760e147b7c20518ed0b6633f8a0f015e2d0c00586b310b200a47268e5d09963a4458086b501362c4453d86910f4e180c31e8e7525961f6cb478081013e031c310863b1d922b6c1cb82d915de2f86466845b01d2362216ccb1116020f9c1ab8419066e31841048be121160b641e24a7b815e002c33f8a0f0d6621640148e4d1cba132c748850b147a29ec3ed8f6f254a548c59d4f6f96222d0c9658b009d231ad4359869121b6590489c976b29fe026c4d989b11b0638de71b88cd24a5397600586b30cfe216405780292d163936342929f0d02194c77085ed15071f5416088b28cff1ad43598691001619fc4978e4d152e2a0c33789911b665732541c6032562132c057800b0d661ad433f892f1c9a27ac54b876f0d22023c72e88c3119a243c6b28a911d223b2431d97650c422a0c0678e8b22f64572764c0cd29422374a4081ff09d13a469988c971b05397626580af00161acc35a892f0c06397465895669cbb002c057887118d62a4448c951d05ee439490c87d49c9b1ad43598691001602bc30190db2c825dac00894ff013600743b78dd389ea17846d9866f1b6b3b249584a9794562c8c5928a9716162beca7f8e3118d62ba24f5cb411602026c6598c6b15dd19fe00586030d0619fc9fb88e911da2dfc0b2816f0cd643948f1467f8d06234c7b780af0d6a1acc348800b0f4e180c479863d121a24143e792b1099627ac5ab90e50cfe55bcbb2863b1b6a2c7496481e329722374b114db5811e2fcc73c8d8301a235946c4c3a3070119fe5388aa316222c7c5a0809b05ae19fa4f5ce8b1e9919fe2f087811b66146485386cd09e206ac4b489eb13fe19fc42a90c29b071dbc27a8e7921a633fc28c90fb0152038c45d85ad2d793596ad78af28f9f2414484890d0d06180c46494170f9e203c3ea866b07a623c262cc40709391ebe3b4876f1645196627a80db128e44f474888bb117e17f441c8735174e17c62118b728907080440b872487a3180c34186650cce04e4524845525110c9622a865880170f4434084830d060c94057800b031a4a7c342866f0c061ebc49283291dfa1f6c41182d129a6316441688d70be1316649288b72bf65ad42dd8d488f5f508446b87db28ee0804a69963b0e3d120e057800b064a06341e8868309061ebc5ecc681253e1a14337860328fa236cb6382010dd61ba41f08b999b5652423d7c0af07a24a7c3408683064a002c1548b43164a1ebc5a44a078ba235923d7c6db0ede13d45838b1714fa2abc521866f17021cd4b09882d108a210c087895f15ea233494b891f1462105c0d994f30d9e0f942ed8d14890719bcaef432587a21a0c340929f001602bc31e8483088a0fdc3d5964d2a6e2dec75683d700fa18741618c7f1a1a1e8c3b987251c8e5c44a1087af011e009c19247ab888a00a44928329123a21942f6964f1171120e1e88681253e1a1424186170c3a474c756977925ba0d3c22c8455281e07ec0de8053293d120e1e886830d024a7c337800b015e120c01487ab08ae116422a91d3140e389c8d58724940f391c1548b9917b20f545038cfd18b22c3a503ce4716422cdc57884f5064a281c72d4c5991b633f446b83ef163a4d6c3f596131b6a169442296f697b32cfc67e8b3497332d0c5928af5167613d47eb8e5b15c2281e10283272b0607ec13a83af00a11eae0578029001619648e98ead07ae033414682c305820a440288e2b265919661ab88cd195245844338865027e38da2f8cb43164a2d241ea8db489070f4494f86830d0219bc00580af0c0624bc24186590be2529446187aa8be34db497187db0be11eae71f88c918b253a432cd4770be3235ca104483801602bc301891d1236494446191d307ae0a3414885f110f50f4605783d10052180c00586670cca19643d5892504d2503cb4593ff1c8a5444503862109060cac243863b16b7014c08a47ab8cb202bc1e880290f56180c00586670cca5a2c9ff90e529be39142c880870b76188431d8b5b2956461ca5d871329712d6e46196c7199a01cc196813711661c6ca284659815e0f4401486030016199c33281392d16180c87294d92c1a208c37581f70e3d0f563b1876f16390f463d586030016199c33280af07a20f54b4593ff0b22188431d937b1a790f562228ba9027204fca6496010026157c95d43d18f56180c00586650cb224bc1e8968b29be5444a7687cd08bd0f460578659125e1eac301800b0cca199c5d48139027e5324b0080130b8e157c71f87cd123a01cc461841707a20f5495890e51d1607dc5ad81e128c6081466687af284250441b446598c06) (ReplayFast.packedGroup 6 0x24140398385010223242bc936b09461b44377923116ae02ec91e94e30e02023c0bcc1e3021f08f4996408fa6d6499c9b58f4f0e02134c4e78951131e012c04780af9572329c573408f811e2b246b48b14811f20bc5c6888f05663bc2023d72f1525002e0bc800b015e011c42c8029011e0b6408786e71002197485796c71dca1c7c3e992292b52296428842d98c06021c18d8685253e1a0477090330bda22cc16082cb05922e246d5807e821f011c047800b10b205e416c8685253e3b840878509a066180c044856d2e92020c3ea80c708071444a90410f821e011a18dd2c50cca199c2b381331dc255c2087c08f015e00a400581790bee216416c866f0d0a4a7c3408ee12066043c2f69081124a22ba087c00b10b205e4087891f1186562a16cc603258a553c856410f8c06539c178954f22661a143408ee12f1d023e0578029001605e442c8a93122232a403888070f5617b445982cb05920c9c9964047815e05e418d818d05b2002c28489eb008e22b43e4808f0ee62d5c3d7927707562262047c00b02f20c6c057818d13d60b642848047115a1f240bb8603011e100c0878a2b1646299457d8ae91c6243e419b8b0b14ba2c745308abf075a34f493d970a94c3036c1c9913f1af529763f78cf70bb739346df410f8f4e180c08786e70bb6132cbc445db8df2023c6b28e15147e2c149a08d8321ea146436085db11b6235c1f492468f9305e40058603119a1f3435d8f43216201fc3e4813d0cd9043e0478a5d14f228fc582934116722bcc63b86d3066e043c1088215118244348b289312445297652e8c9721f217847e284f50a32132c958866f1b6636fc34d8aed12be20ec10b873694bb29746e98d3515fe2b9427a869b13d20ddc5ef8c771c020acc4c58ef0880702bc047800b02f20b6418d8509008e22b40bb818d13d628dc58f8b411602178487a90f921de100c53086e71bae20b48ae888d1122308456d87f509e20c1c5464a61960229c40bb87cd11322bbc19b8ee526f634f456280db072644fc4af84f122c9100e3018b351b7e19bc20148ad831a53fc00880130136005427a801d0bc21ebc28c84cb215a19bc94f88d7230a1dde3739702808f002c0bc831b015e06344f5850905b2180c5a18c5314862abc53e8b25169a1ebc0bb85e109ea22b4a0e851d105a20e441d84cb0f9a38044af92b115ea2534337929f1b521b3c1548b3b0da61ddc7eb8d15035e011a4f5c6030d063d34201d2c52a9e4ac218dc2d902f2002c549807107fa0c6cb3496a9088a116449784030f5e2444b208015003a002c0bc8a9307fa01c4b348459088a244404c8e37071a53fc2f096a9002a0c6cb2089b118a602bc04784f50cb2146492084cb019a0d4c0f191ab10f247fa488c86f0ada2f3cb3f48ad964a2d3427a8b810eca17843688c21167514260bc800b015e180c5be856d2e921a04284489996822c046598aee8807002c057840310de539404d4403801605e4549831b015e38fc48e88c308b222b404d431b8d06204420188f085b305e400580af010a436c438818d05b22264226891f11862444337929f2b1620343ed8b570636235c592431b810a063416c899111ae0c6a4c8c8d7168524460bc800b10e2113448f88c321b602140448603258a199433390ad0ace3a4452c4899801621c40bc808521b602bc0c682d90f9a0b5c0448603125e27ac54b8917123a1ebc46194730fb6023c44c89111f424b1c4c892cb144e29846c090f89323288c52e8af915ca178427a869f1fb60e3432c908e92231ebc6e992cb144e298458a8ae721fa39e487c883917652266057800b011202140bc90db031a0b6449789eb0f5e21c448e8417152e1f345218b07283a2bd419b84cb12222264856431b810a507427a84cb215a4a7c6d4831b051e2cec7b7830092231ebc0478b1714fa507484a8af50d36132c488909d099a2cea44cc66f13210b66301868323ce4b14aa784e7206a412a0bcc00b05b202bc35a86b30d2205e442c8029124a229454795fb24a65dac00894ff0026026c19589b313621dbc27a96791b0608442658c7711324d6a502c9231f6d05e616c80af0d6a1acc34881790f5e023c502976b002253fc0098cf921fa26c400e8c7f09ea39e467f90d31072494c45d85fd01c65af2502c0af02f21ebc04782d908d61a4400582d721b61d1c5518bf314562c8c57d90f9140a19bc94f865311ae1f6cacf4a0594ca28ac16c800b21b61d1c43887af015e1ad435986910c064ac42658a911cba13e4748940b140a027c0638b8b0c421b7c31d83ad1a7a0d44b8581e30e062c72748c59f243245ec38d80cf298939765918a2b011e18dc31890fb01a222ec2fd883918fe1cd45da8d6497e71a4416c846b02f20b5c3d7800b21b61d1c5518871015e180c5f992b10cde4a7c32988d7051e1f6c3ea4bf389961ebc0478bf31cf2360c0688c7f1ac9374e3d78dd3160939363378be189964ac2551ca7d164a2d3487e84f51cf2429c2f088390a3a1b340bd80f9152929ee85390b682f30b6405786b50d661a4400587a70c0623cc51b8aa3163e2d0404d8db30f02178416b90db0cde1d1c5808b431cea19ec87790f90d9a27d495884cb0a3213c4546885502fa05ec0bc888d0c66235433fc8bf078d0b66057800b0cfe283c35988590052393472e84cb1d221ad4348860314f6)) (q (ReplayFast.packedGroup 6 0x3a649b587db2ada0b1c16880bb0a9a0aa41eb932d08ae08f4a64926729c648f45f38701038607a44c3898d12e6253c02580af17e629645644bf3905e0ddc14387b88e77002c30188cb2e8624f437886ef17ce38fcb6788730e764d6c6e88c532e4200743378dbe97cf180c3418d970cca3b7c2ca969490f7337c00584e50c0623343e6845511925c6443d92512e252f5600a8542977f002c31c801720d507de044800b09ca180ca748b772e0607dc148879928c52e2622c813f22c12a5e005860311965d0c71f94df10e619b46de96f094a31dd459b49dd84fa1ee2035c00b00d61394348860313ba19bc94f86810d062d8c1008a5117122efca6995d7152e28c25dfc6e90dd651c25c4c20129765c0c39187990f161f6c46b8bb11691294632a8681253e002cbbc88a907fa5a9430c8a50952f35dc58b4a518d6a1accbb580130a852776005806b09ca1ad435986910c06417c8f086390176343c76f8f3f152e2e24ab7854d192608b453289dd18fe29442a297070dd65c4cbb44a518ebe1e647cb8a5116062cfc5638af123b22b72538cacb1ad62bd2528cf97176229c45a08b0515e6294456f4a7194e21f7c7658a8b1602561c57788bb117e2e9c1dc87ba97632d0c57a8ae1160e294636d8f1693bb277437586e914a229144f6801d269628224eec22d0a9a1394b8394bb0f322264bb08bb113ba517a5c4c06b0c061ad4005905f0c72139468781bb1dbe1acc5518b89088a0fd474f80c107ae2efcbb58e37013659e400e945d14112efeb8982ed1192241424e4b898c0601ac5518a970016417c31c84e51dbe3cfc68791e101761ad43598691125e2f1c22b9713171219841ec83df06922efc3914bc7a482026471b8bb3872635a25c4c45724724dac5c4923c97634dac12c4b89a6d609645c48ac9162a35a45794b899d960f84060808111fa13aca018ac51cee2bba551c6e512792a5e005860320be18e42728edf1e7e343c35a86b317ce4fdc12e8c37121a241437586e92e26365c01f83852ef52a3e1dc8ba6845b232c3c5822c94e32b1455c9497156d296606d80fc93875184047c1df104901ae35a86b30016143c31e806b105a2424b58808f2ed60044009935b003a28243ba8e632caa55442ec87ab85622f548e3408f801601ac48496b1121e1ad4359860310ea023c26584d909c240643d5866b135f19bca8347ab9b46020446481d928a214de8e980c0811f01ac43a8b571c8e0b5c00589092d6251dc416869116c63f0429b866f1322235ca83808f2c7e2d3459d8acb2c7a1b2c27d8ff88a6f1a44005806b12125ac443a8fc10d6a343c5b181bb05e6245441686b30c0618f48f08edf01763cfc29b956f0a9a324c5328bc705b20eac24f4537935e1eaa035c6b50d6601ac33786830a6e5daca8d453780d61a0c32a866f0016180c29b8017018e02e43a38f7316c6132ca834747919a116c64785f79232526c497453780d61a0ca3b866f0a6e132ca82453780d61a0c16b9477253e0aa433786910016180c5b1865d16ae235c4c88fc1169250ac5a68a431596506c4178b8d0d9627ac6bb888f035e08fc5c7431f919617dc66940b38bee1f22047c8d72bfd01ae35a86b30d22002c287860300d6023cbb580110026433c9ad801d141226c401887dd0eea1b5437f84cb217a27ac26989c713a24784ab7854d0f761ed45458285106624c427e8630811f01ac35a86b30016180cb56808f1dbe031ca7c84cb09c24fe431081370166148c29b807303be0c7ca3b874716ae506c37f8b37167250fc59a8cc9105e57a23a3d4770eae081403c822726863e5c49794a3298a078c3828aed23ae2b0a0efd46122d64972047c60300165ab435a86b31e7e023c0ef831f88b631fc497923883bf01ac04794770c06002c35a81df099613649ff93f9010245041a994f92c06078c0f88b570e02528c59a8aed1e2e2b620efc08f28ee180c00596ad00d61ad48f08d0f017655bc0dd854d19261d1c52c844d14ca0b641d5831f03be241424f41df889a180c4e1831f010258440ef88c894b35d849b58899151648f24e1c603098e23223a3c6030cb9023e03586b500165ac44e18905011e13649fc85370a4602046708c5e811f180c00596b1120a296448696ad0d6a01ac3a381bf1e7e4784ab7808f070a232411584c7007d296652c8b56811f5ab49b58c9301761a4428794e3247a47c452c8a5d011e08f416c8a65897e3daa52ed6e90fba2b246918b14811f1b5437f90bd13d6023a52cc5f7119127ae2c485830d9122b65a486d516751f2628084c885b31e7c14bc04f0a8901ae35a86b30d22002c301806b2ed60044009935b1c6e007450487750fba35740f18f5109965ab48f0924101760e4c06d91b31cee35ac07e81b30c5a02641208ca5075659e2035c6b50d66115c03591d301820f5c14696c480d7180c00596ad05b251dc14b84570d6a1acc348863d00de13840dd8edf23c23cfc05d865d1c8e2d5c7e087ab16f631fc1fa866107ae168c13e82ed0ba2125c1c383ab0f922d1c59b8ac715e22d2456e8ebd1126036c03547c98f92009c3db8b39105e2cd23e4cb4d16862ec459d47ab96ae391c497923926d60964a7180272479197649e85f78dde1bc404042d99b2e0a5e22b800b0a1e180c3ed88211cf65ab444092890802311cb588e9900fa0a3414b82f50282) (q (ReplayFast.packedGroup 6 0x274136827f0d061a0494f866f0c0603040c688a90eee17bc44e896302ee270c41680370a821864059403796ae13ac6cd94bb006d02ce3bb8a770a8a0b6403f81fb0dea0a4c1a8825b03c100de4e289910e6e1cbc01b88d7117a1b4c69a8b3914662a7c0594991966a2d043f78990938b2cec63c8b4293874a7c342968500fe143437a81f5052615045ca8d24913b0214ba7850d0f9e0b62060c6830d0201ac86d89112c82539444e80c1013600549ad8c530c321b4c00e95931d7926be48894e50021258e0098c8e9153021c2b68d48913b01ac00589112c8253945ea487b9fc6247a136c09d00d6002c3018b7d258a1994333856719265ab46878edf23c201cc05d826d10f642b4899807f1d561bd435d81f50526063428688cd204e518c0f08d0d0a8a081412d927928c251b4416873b1133503444c487b80d604fcb358445178d09b604290db028502ce5618aed14c243e204ec06b00161acc35a809d04da02cc94f86810ca617bc44e8b6311525dac0328013002201044a1887a9153002c5b1806b0ca6227494f86b310e2567c785806105a21bb43798d9b1b5621ea44ed29f0d0a1b9c6d4917b204e21c4a9d40b384da0274035800b0c0602ccb568d0f1dbe4784ab7856f0ace324c53280731df221ee35a86b300d6002c16c87cf00ca004c6299769137e50f23e7c081051e1bd4aee45c180de01b478a882b0ade5662257c79926b111f62168ba6816701ac005860311961bb4434873d01663b7c35d8f1a816700642b780b284db027435a86b30d2201ac86d96412ed601946298011008200744d989b1128609b43378685253e194cb848dbf23fd09b603590db013638dc00586032d5a08b41c99240845b180c30f91e10c7202ec9208d6b1cee46cc2fe84af0c5a13ec0d48b72813b01ac301868323c60274ab785671a1e2dfca30409d8f9e55e2035c00b045a1394035809d08fa138413684cb135e2d5c72394770c0619942a686ff166e2ce45458b3488fb002c27284e104da180c465847d0f9a537c46486650d0a22a223ec00b09ca138413690831196208408493ff0c060a9434286170b82324c32d94df1c8a580c1e8891f2a724af42a4847d04a608ca2e0c8cb0c0619b443d86030cda232c0058d492a9a005ca9c92bd199208ca152c8cb0cca52aca6f94ed08be245c9bd8485069d09b69ff8683138508b604e806b0c06343c2e0822d04da23343e688c9115222746c3825f0d02352426382a491531f344668603210621cc377874b1b5a5e0c1c281992a9908b6687800b0c0608b40c688a911865c1cb81929f0cc922a60c68d0f0c062eec454929f0d020804b8187250dd201845cc48a98c06199c13590ac845b232c116878b0dca2eec3e48f292e4909b604e85c100162d8ca3b826d113a19bc34088d716922c1ca158bb123ea078c686489d8b8251dc04e800b16c601ac30186650cce3b7c856913323c21534649808704be2474497889d29120f844548d4705b122a61d58963069a07c40fb489d96922d345458b4284db170404e8d0f00d6180c4659083113a19bc34088a9105a21cc6a889c50a9a09b24e2c66d10f704f443d48a9a106232c6878603122e247c497844f090a12045ba8f352922336473e489d9196027403586031dbe21ec85645c180162d8c04e806b0a1e180c341866713ce479c8f186651dbe227474c817701761534454826b1186233412e94f926d62d5ca7191f1247a29742e087010f76078c13e89c5047a518c99681f722d527163dd82e5038e0ab493381e92c7e2a2c42189871556257a454c6030d063b7c8f388cb10f74c3c464473baeb62c3a2e0d4e32e4e48f21fec78b0dca5c0a1e8c5c3097e36b2136d47711ae2712135c25f0332247a0fbc06f0ac601fc0a1409d80d60274a528cdf04d6030600584e5253e1a0410083fd1712317c0fb92dd0182005430c854284d701ac04e800b09ca343c135887b19be529430186650cce478409f826d00e20ff462f81f724dd09b609f875b0abe1654136833383f249a2136d6392db2293c0408a01003a5c8436d882f0f322a94b3c426b8d0630dc6cb409d8c0653e4035800b013a1364270826b104251dc084826d253e185c30e8a972ef24b745ab814103c607d438089fa84db002c27091d309b2180c33294d92c1a2fcc2b985c7052207d471f83d705aa49fc461844518420cca135c00b013a13848e984cb00d6143c30186830cce279c6cb96ad29b2583474c87db05a20f440ef932d16b2580c05d823d24ce4a94a71409d80162d8c52c882117ce4a7c3408b89013a17040a088a8813b0ff462f829103ea004c1eb82d524fe4b74222833304d61864136809c8b832f9c94f83fd18be2e24340866f14b251dc035873b16ae002c5b18c8f16ee020c46184c31c7e170416c81fb2d2e343496e95c1070e02ec30c8259247a2854a714c8f802a546262fc45726112f9e52c882100d61cec0058b630c0619943338edf192604fc5f3807107fa2fcca649695054a15cc14881f51c7e170c93f82d511860b64610c2572b292fceb86920c97cf180c333813f0cca324c2a691e100163b7ca3b8b630eb6157c96682d917ce51e400980c1043e07c4b8683f503c224bc461891a97cf58e4b6c8a011516007252cc06b0e762d5c0058b630c0653e41da850f0d06199c4f384011b2e478c1e88665027e) (ReplayFast.packedGroup 6 0x63472280370bd2283c27294df09c2199c74c854d0052143c1da94d92c1a32a48e9949529f2070c0fa82a906a60d3499680bb070e08f4193852511650636301800b2d5a009c3338665006e00a45078edf1a1e478405d807d0522217c433886505aa44cc0c697070dd61ba40fb9694831b15340c688cd29760e1426381dd0ded0b5609f8bc68523478405d86030016343c01386650a9a5ab401b8029141e0a44899891f11862334b83818c8523002c6878edf0c06009c3338665006e00a409f82912e0e53a455186eb0dd25c4c6cd97692d865a52148c02719520ed48f080bb0c06002c6878edf0cce5ab474c86650a9a00dc0148a0f0a1e53e428485e92c16157ca4a85c30106151403991d3038607d4148804f0552560c19382d5047a0e1c292c7db04b248f4a7192672b761eec3b18845050e4a04915899c8a1332a43018667027e478405d800b2d5a142422b85248a1332a43018667027e478405d800b1dbe5ab43328037123e232c2928bf30a12474c02785eb259a1512292d24101322ecc9294509ae1a2fcc190961120a6474a24fc92529be39142f4852f115e0ca44144483806e249444a800b09c213942658a0f0c060fe422293b1123a544443286650cda4a7c09f832926b6314c8f9951f25f5118e02691e4863f00dc492800b0c065ad48568685253e1a04194852f1aa10a9e1538d50860308a495e428b87a219b213fc0370016180c5df8dd1028219b4136c5e92e2d096e518947d1139027631c913a804f002c01b80290d661ad4013801110ce027480c80c704da4a7c12d831d01822494458425b801600dc01386b30d6a004404e8867203209b4880866f09ca1a44507825b2c4d09b627093f91c5a5d9409b8073063a1f3c7ce425b804e031c01b800b0d661ad400888670d2200a430196ad0cde4a7c18e80c11fca22ca115c04d04e900a63c78028813b009c01b800b013a1e5476f80c7253e0304116409d806e1acc35a80270022219c00586031dbe031c5b1929f0caa188c05c80c1063a3dcc4668d870f1e08c40f785271165009e35a86b3006e283c00580270996139426c809d00ca314c00991f326b601043b181ef01350276005802709c2136427286b50d661a4401b8a0f10ce020429b93ff045619bc342929f063a07d414580c1298a027408488b322fe3ce429a91e52c4d08ae35986b50016138426c80810a6e4ffc80c84e5006e283c30193f92d5a3cfc0358f5d22825d94a289177069e14c40f895530765009e35a86b3006e002c68780272ed6019400980412ed228244d889b303de00a42a285eb00e6120c115422d84021c92115c6b30d6a026c0058b63248200dc5078c530d22180c9ad877f2976494c1c98cfd0cde08b20f7c85f0f1e1d5a013cd0f006e002c013971310465022013cd0f0d6a002c5b181bb0d2200dc50780270cde4a7c18e91012c4e24942268c58804f343c35a800b16c606ec01b91e1004e2494191844d093e0d1424e4027a3c202ec68786b500162d8c0dd8f3f0d2200dc507850f0c0618f4013956f0a9a0634a5d806b098e02020c6c73b26d648f412c91f10fca1b5469c92cb0f762b9c55e83bd151d009e05d845729f2197401388cd07020e141a282f507ad009e9b594e3247a09647e080270efa1d8c933409d88b608ac180406b919a116cad5403780d6002c301803709ca138404e827f04b609b43fe818d08c607bc2848087027a0c7c33396d50cde185c8b38963009d14260088f0710de142494f41ef801600dc27284e104b601ac04e826d08c621c40f788c310f5118e3e7882a84db005c301868308c609b212dc00b006e139404e827f09c2136403586030a4a1d1c488825b105a244ca72807f063e1bd491d829303ea0784a3182051a1a2264a1f8b3a922700dc04e89110016139403584d909c21d1c292827f0996559a12dc037013a2444035800b09b213843a3852504fe139426586032ace539403f831f031a1bd4036829303ea2e541a6835303c2518c30d825b22cd2446035800b09b213843a3852509ca180c04290db10e20204a05882b05a60b44a2883530c3a199a3a3c00b0c061a0c4f3946122d65ab45bf8a39019e48ec330c3530b830d3c0f883b2813b002c01b84e109ca01ac30186b30d6a027400b80c7002221c413687470b8237847b980b90cc204dc0398fa90f9f0b4c1688daa8b834a7c32980c11f5109b6063800b0d062814a30916b1bc206fcb0f8b7e813b1ad4359800b006e138426c84e5099601ac04e89112ace01ac005803709b2138448886b50d66139430188710102502c37a86bb247609b441582cd05a60b442e08905122649e4b5687cf06a606ec24e8da49223180c3419461203a28e448286ba83df07bcac595a88ffb436c4d7427f80161384272806b0c06232c13f8eab0dda21a45be94870ff922a63be8ade8ffb01e45e291190eb91dde59c8ac315b250ec5378b0e8df72aec37d8af88e7b2b1437d8b108a4b180c48888a8863f1ff4ad4426d8d6a1acc37a801310e23c2a059d7591621027635a86b311961bb443485330e7a3c6c292831e806f01ac005809d04da19bc94f86810d0609fc5b180370032031c059818d0eee03044b1899110de14224c8c5ef0a1a0b624b1c0c703f633246d58a2107c2563244ed12f160d0306030925c8167180c86d89111bfd00de0058b6300d6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xde2f084f113d212f4366402993a218cc31b893109fa0a1441985af0f71009e3c9977c80171ebc58f87811681000e01b802710b2002c014813d0d0a4a7c7708003124a05a2001c13d253e00dc01388590d0a3b848199685022e000c005967d141e180c0b0814300fe55c406380b9033a247c46194470fa614446d5414382c2002c01b802710b200a409e929f0d0a3b840a1866f022e283c04c8c531876433a0b0c00b006e009c42c8029027a4a7c3428ee1028640ccb428117000659f4a7289af03ee5da4020861d0c32151a0a1c5e90ada2a0a09ec1170006002c01b8029004e59f442c860316fa199c18d92ad01365ab474c813d124a22949bd8c1f123a494cb3c8417088a53ac19b90ce827b180c0138003006e216418d811716fa002cb5692411e0e004c9628041141e314c4d98031136200a404c8399027a06cc0a190cf21024b2c87a90770cf64cac5c890d88287180c00596ad004e000c01b811716fa4b14333967d152604e416a80bb03ed045e001800b006e00a4013967d10b2283c301808521b622548b68117028619bc342929f1dc206f40b09685150e5a3c36886e70cb6020406380b901e62d8c4d184cb212a4bf4a85870303c634446d54143800600dc013885922da225486d8085001659f430192c50cce523cb5690ad0c42096c09b81650cc2020208bc0850112232c75586ed1789000e00580370052009c42c86910d661ad40018925022e5dac0088013136226cc0a18685253e3b840b4c3291161050e01b800b0052045c42c88a524a64ab404d967d0c065ab492083931ad639dc45f85fb0bfa13ec3168ba716e6105c216966b219d045e01b8925001659f442c8603064611340c688b70d0a3e6c8f085310c41000e35a86b30d22002c01b8029004e2164507860300065dac9568cf918a6004c04c97691ed604f492080cd0c7205a408b413d80265da4956809b073235dc0d986cd0ba2151494984cb09ca4d6c95287db11aa3e74181847a8007009c01b822d004e436c0058037005259f442c8a0f0c065ab40018c6b031a033c68786210a62148c45788b71c961f6c17783b312860d3c74b909480071ad4301800b2d5a06fc01390db05ae1a4401b80292cfa21643d38a0f1106143c31e890d120a1aec12c84cb09ca1364040809f018e3ca45b486210da214c412d814d027a04dc1f0866b01721f0c0688f7327163e747a08303070e4bf47e086fb0e7a58fc136827f00062b0cbb78b0e8007530c38182bb0ff234544ab897d13b2000c55e863709f6356a001d4c3000624e42fd814284ff2c5c5658a6f15c109b69528dbb1675096e7708073063a3e7212cc6030d76436c00586251dbe5d7cab7974714c908b694f8653150d06367708073063a22c20b0cee11419050e27c855a827b04dc83f4027806e283c00586030052009c09e8895124a050c27284d909c2120c9bd849f0cca19b4342929f065214bc15381611bf612720a1c027006e04f44928895001600a43018d0f16c6050c337929f0d020ca4203852f031a3544227849d093206940c783ab0cda013c1e885450ba21b3a0c6c407088a2e24611849c8287009c01b813d124a002c5b18d0f112a00a430186650cce3a640a1831f2266217c0c6937b225106362f58595259a22e42a2832b009d050e0058b63006e249444a844507ea04fc65093b1123a1274a64804f10ca22846b9413d804e002c01b80290c060634342929f0d02050c27284d90c3a07dc09e88cd29760304a7e822d10be537c43286f715625194b77422d919a00dc005860322da247c45994ed0bd2354209ec027031a1a1494f86810016050c26c861d03ee00dc50784e50cde096c013818d0d0a4a7c340800b0286136430e81f7006e283c0148603027a217ca6f886710ca19b40b089a317b2425209ec18d253e002c0a1861d006e00a409e85e9018253f4459413d804e0634342929f0d02002c0a184d90c3a07dc01b80290c0636b4116808529da4e7409e818f00fe247c4d181f506ea4d841a9422d8c061364bc1861d0d024a7c34281bd1aa24794060831d0a6a22ca0fbc0370016474c19292dd2ef22e241a781fb03ea05040de83b3007600f48f24143831a4a7c342800b006e00a40a188230459050e0fb800b16c60634340929f0d0a009c01b80290c06096446694bb0286217c43388651aa2117448d889f1b3615042a28619009e07ec5104143919a1a0434280370016180c8b6891f08ba35440a18d87018e4af4180836d2d75050e34286031c0617a45b18681253e35240a1949107a209b40fa85450c3228840274259806e283c0fb800b16c60634337825a83ef002c5b1818d0d024a7c3378027006e00a450791d3064a2e2462f827f052207dc43282588523389c1164259a3a6317c33781f70bd2096496e80c1059222ca12cc66f017618642a5804f2b060c9c1c388b30fb6235c12c41f78a6e0054955418d804e002c01b80290c06199433396ad031a13947228087011207dc9ff86210a720a4415294ab1b46117ca599141297607641a942a5a7fe3914043800b09c2139401b88cd054a0ecc1a78e7d22810a967228089010e0a9409b94b303e25142152c073028607ec19380171c550a469ff86030cce002cb5686651c8a01f42e1808929be138427288cb054a35649d492bd29560db470441f78c06002cb5680270cca) (ReplayFast.packedGroup 6 0x315c68d8417105a1d5c3c7879129fe59e45018c6b949e233c1c24a039a36315c175869d11a600440098015136626c40188de5191239cc4f6809918d60aa43fd81e711b2235ca9b82b51482280a635cff31cea43c4832908512bd31660708bb50e6e1cd441d9014985f3944583833715e92996532973310c63952610c7e321e5305e1d5921e97e72314067925a88e7102c409847297cf154c42187b497b31df49404bd587565a5a5e3c00315d62c345978b2d10b2229254dca9b00062aca5e2c69d0d262bdc0018aea977f06c40a8847a976f2a0c0018a7a8d1f01b43474bb196a21a5c5984ba99a022c4a5ccd2c319f12da658b8b6915e92e267c78b5096fb17145044b77918e1824305972504463f72501c66f159619cc56096391752280a5b4cb51286a32025b2cae7251a2bd25acc3dd07ae06649004ab1882e0f5c54bd0471ed24c42547caff1abe2c1a544cf9515e92a1e630950f06d12a0e7b38b5094f72ca459887e5165929de575842516192996b998c8494c302241964a5d82d6063c0de4a598d2e2baa52bd58300e529463f89316946308040394a1583aa3f72508c8132811283e33a962a941b01849b14a09833e1ae226dc50109b61512500c073186e3a3a1d8c63914020ec40268c2e8d731ae400186be940318e41d880cd2532188cb56859d1991279e00180c29387140c2f28544935f3764597499f83e2088413b4963860a106c874476b83c62f7436887028cb31dac32c4949869e49fc06782d100e52446674889711e11c4610d8993132e24d403b85fb0d3613dc318425d8bf237d20e3c9091216068a014c02900062d445a68b4910624de459d88ad28ee29f431e8a891cc6169ca0d87b71ac223e48e382e3142100a612e80291672000c5a78b47133e1a0c3888af314f22aaca1981c70efa2b7c4d790e32e1a110494440298c06097434186650a9a000c0148af715e25ca4576402984ba00a4488869d133e1c4459b87751b26270a488cef30053000c5408ab316962cf43ba87dd1aba51d426595f723c602ec01492c71222143c31c8acd0d3e0e4c06d91b301fa1b147318893106a09149cf49118d065a2a014c003167a2d2c3ba825d133e1c444b180288e23000c49642ad840a1d5a12ec71112220ab412e8b4c922705f40bd83648e231a440018913055a24444f3894884bb1a0c301840b04ba23c446186e90e222eec6d588e693cf1a444f3911492930ab4488846b0d2228040018b45207a1da45a586db15ee2acc52386830c062a94397959b0e6228244a48b2707265ab4566494980062bdc5a58b450db640f45528769129128263b48db30bc2483c85286cd1b9605645c7494980062d1457b8ea915662a0452394d50a1e4314272806309f618e48f18bb5159a5b7c05d894901f92806156891113cf1b9412ec6830c06102c12e88f120324fe461b871b06a604e4ab742ad8d22000ca6382ad0d22000cb0793d516ae1a440018b4515ee258e81e8b3d15662a0452390fb09f613e4a3a93271d5258f45da89c7126218ca156c91112c62ce4156877d15be000c5a786911e9626be87188fb082e0eac6528f0f25110ab65798a7915562d1c0018b4f0d061a440e3c6d5000618f48718f6511ee39cca16884710921f6c5b787011e9e26644cd91c70f76071c156828692c71a4400189630d22244439389af13873d8c23586830006438c6b0942d166e1f6c52b8e731ac22a9c53a8a3b20b62dbc4e195f709961bfc45d91af2099270e553905b14ea38045fb89c30c7655cc563850f0bf613f473b49c394ea03dc31c97231fce29ea4d7c69100062d2c59e802980062bdc34186031276132c8f18029072609060668acc805302ec49d90bd13d6132c6ae87dd15ee2a0452392b10a1e134c12080cd138e2c2456680db005109060f18af72a6e329456696210756036c73b80fd0c5a090457149a38086147a4c8d03b16c9258e52887751ac22cf2488c003125a2444b588b4c92231a44001891112272d446b08b489223000cb5948a98dce4572450c8071e4a22c244fc2010e3d22764658e2e91330054a34425999f2019412c489590e245b237bceab08b61bda43dc7eb0fda255a433c8cd08aa246a415c0150022004c504481795a60e6c55e47fda58e399444647cf8f2a17b23e1c81711651dfe37287890ea51d1e3d287528e7b088c9034525875e09ca1b5c3371d52018c49885251716085c21580e106d514e641d853884df2494137473b83b608ca37dc6f329751bde4668eab10d21bb422e807a83ef00540fb46b592ae345449c852501c244fa359c8cb10be249448b465d919a11749e980112dcd196e3788e088cab46f46e345f185860a822adc1ff075e0d322a5c30f0fc6223a29cc217264d14de11493e28a6b03ac6c4452f8fc60c34447452592be2e2c0708a248a130cdc7e644c79606106457844bdaa7a2bb224fc7810f062b52241c1b3157d0f4614387ba86eb1bc4111971a864b0c944548b38864b1e0c892431b86362ce43bd8b22863f1b947be431b8eea3c1216ac63506be1cd2153c69f06950a961bf8db707090a46852965884ff018c854426d89f213ec08b8bb50c65096e372934484b3305cb3c422d90764c9a0fbc01100262eda0c6c8e7013105a601a897882c3034463f4143927227e209ec3d5163e1dec59a41178bfa22fc1c685f12831)) (q (ReplayFast.packedGroup 6 0x53fa015c065002600540088041145a4d6c6a3809b04b2494c0ff8a39005602644d989b111521e5c3cc801d29fe34c432c9240915309649298a2d26b607fc51c8013002a0044454802b013226cc01d89b100ca09dc13a83af0606490423c81a701b6338410b83689a8f1e34372875884b3011c9df823d04b128e602393bf0056026411e80150026004451c4a2d808e4efc0158099047a00540098011145a28e61c68a38945b011c9df8003153a351c6298e95005602644548d4718a6011c9df8003153a4c140088013002a08f402089b3136200c403287f91a261f943f789571a2a2e4441589a7128628b404d86d31aa20f9c46a89ed1c6e357c19c96749abf1b4c4fa898b03d2402c38188c106762e2c25284a70e6a1cbc32282170b7221426a8c475062a287416f87309a930b341984d478056004c0088015007633e46a383e11a9249041d780cd2e8a04526a4c02b013222a48a94d479a8e00ac6a883311a9202640098011002a007402393bf19be1be44548003047a26cc01d89b100ca23c43ed90e110563b6473d88251aba4cf42bc81e313da34c413895c124820e1c92981b32416318423b8d0907ca4ed26a8cd490056004c0088047277e000c038806d03f61044a3081451a625704870915f2ef5352602393bf00062a7473481fb082234c4ae0924104ba494a6a3c04727be4efa51cc259149d22a620b8047277e000c015823d002a004c00888a9148a28e47808259919a096251cc015002600446928c47147205140b38d969153011c9df802b19f2019445496c11e0122a60158099008e4efc00184171c6e108421188a91a4b004c0089693028a01b41ff8eae915300ac04c8047277e000c54e85f9002600540088041136626c401880651286026c5f7895f11520f841f683ef07b2345409086770c9a160446b48a98022004c00a802b0132011c9df8003153a26cc4d888db11b219e433b87db1a2a43b43fd889926b61e5c4544d058bf21a9c0c18631095a1562670cba701b622fc19d8339154218d266dccdb0ead011e479802b01321a74aba8d1b008e00540098011136600c467c8065190223ec52784170852109c1c2837d1e62233c1d486b901364904ae19055106e06cc415895f21361b349b789e10bc64ddc670404798a61a7404c8015002600446408047149d00ae01593bf0d3a005400980111a4a27b41fa8d0500564efc47383ab11f6105c7cc81bb093632844944d2580564efc6928cd524a5341601593bf002200540098d2524a654dc6824d2580564efc00a8013002232f4ae24d0d96fe23c20f7d03f152a1b2a015c06500062a74009801500220104015809b128607bc00e8d0d1a23239c5224d0d8ce607da0f7c32b03de24943c8885f2bf5340600a801300220cdc61489ec805733a4a7f8cf900ca00ac68083b124813406929800304ba2a72674c00319c300bc54e4cdf80260054008804100ca1d7c3ba876926b6026c37288cb0eb128a61d593fa94031e44514470988960df22a1c0712de51036272804100fe020c040803b081a1e5440985470a8a18e42f58c2d24820264a30866f0d062e1c54e440d8106020403f84e514021b9437387090cde1a0c734868b153a207c2a186930c7249046bb8099081a23ac491957d277d1c2650086e5118e230c2728041010600ec82f86250c72337c2f785450e12518266fc03d00fe020c040803b007e207447888e71b2e46ec1a483452ef609c49414a01810601fc04084e5007a337c670806f00e2207450090750e461e6404d89e72cf22a744738d970d2602644f6957514d623c45278343119a4a0a670ccdf010601fc04084e5003a01044d9803b136217bc2a185450c721d7c3c587992482026c4f39679153a15c46f38dd917de13e406a80d915322e3441588090e465bac5ee4cdf89ca39a440f837a99b31e2c3ab4cd3802a00440098a4f0dce2a740208cf900ca309c47b8417105a0df48cd809b106e226440087d1097215c4391806f028a0d0c1ec4647953a17e49df8697076a1e9c0088013002a26cc4d88031008201947098647105a19c46278c271bde379c175818716de266c53f8a4f2336026c36984f91182156405381828c8f4efc54e8e13184e0bac34b8011002600544d98031207e1b2c0be8b6f12fe37bc2fc8fbb0c91177e36486cb24ea2dbc2ef897f13363eec2ac8646945b005400980110eea28b444c4cb380da0a548b44ca7924e3c0a647c8c3101a3d52501c5fb21a927be5bd83f5028a473c0378163194215c496e8d5510021f4235fcd1b105a1a7402392531ce623cc0088013002a26cc4d880310082019446887270eae34f49208d6b01b60e4c73b88bf0bf617f41b385b716de25a449a89d7041213f44f78a030f1a4d6a023c8f319f2005400980650022321462b8417083e0df41c289ed0746230c46792410d7e026c34e8d1b106e21046bb882d113220ac0238f20990b00540098011197a5342501c77b002600540088a03191e26cc4d880311ce6321433d867d16de01dc5c889fd0ff6236415c82b517be27a4940884e940720fcaf38a02991f212c8da8a038136280c44c4c859ce6004c00a801113de26cc4d880311b7e33f446b88db207e226441582bd0ff2280c04d95e72dba2dbc92b809917221a4434b90f513b627b45ea8a92940723cc00880150026010467c80650d7e) (ReplayFast.packedGroup 6 0xe146928f00824701ec9df8013002a004409193df1489048e032807b277e004c00a80110082050c04d88cb10be1dfc4fd894300062a7498e882a80f7050c04d8013002a004467c806504b201ea061c7eb11ad01ee62b809901860fd400a818d18a6004c008841729a2494c21a86bf031a314c03d882d11ee1a440088013002a105ca689253086e10d404c80c307ea0ed44798143013600acb3c8041136626c4018806502461bb442b875916f60f5c00e875f052a42ec3578b6f137a0a941f88b910fea2362152c011029a2a4c0a24123905a0044009801529a20ed40a1809b005659e402089b3136220ac43e8123232e1d7c3c4878f13f653fc69c8cfd25021b5492c815f03ce4722091c82b0286026c00a80130022231c3728d252b7627ea03dc0110026005420b94d10132030c1fa83b5031a314c0a1809b008226cc4d880650eae1d7c152807b27d21b4409186ed13f60f5c1508d3919fa0aa40af8f5f23910a9600980150022105ca689253086a026406183f5031a1afc62940c3802a004c00889ed18ae105c21780c2831b00540098011031a00440328013002a33e40a1809b04b3315c20b842518d5050e0a193bf0d3a09640a195f484b30054008801304b20a9401d809902864efc20f89ed108223d4415830b19a6191c4fd430b80ca0054008801304b2293c152841719f200ec04c8143277e107c4f6838511862104415882d106e2264b97941500de59aa152c14318ae4efa12cc02b2cf200ec04c83970ee2050c9df8211084a0da48d288bd0c5e3202061d4d1149d00ee01596790ee2050c9df8015002600444d989b10062030c1c88211054a00ec45e833706760ce46c789ed109a54dc92082591272380421b80d706d10966061803b005659e41088771117a13e439a403b805659e40a193bf01860e4401d8015002600444d989b100622304a75843504b10a96648884b0b6a1cda12cd1ed22f2415470040c3802a00440098a4f02864efc2358c84807717f42fd803b02864efc39380c311f6234420b94cc818700acb3c877102864efc00a8013002226cc4d886b111764154061403b917600acb3c877102864efc00a8013002226cc4d890550bfa17ec01d86b1018718a428d403b8286004400980150bf2276c2fd85fd277e00acb3c905504b220ac45d89b31362364c47d8899054a53fcb3e803b1ce239cc4f6969d149d00ee00a801300221c9c0a185f913b6030c9df89b1136600acb3c8771117641542fe85fb11f60a94a7f841711ee213412c882b0bea00c467c8e01153224e401d863924820e6caac8c25149d00ee020803b0a8e5d9c26589fb03ca41b2152c77109ea39e439a8187153109660a193bf005659e43b88de90c52442a0a1c003153a17e40a14047805659e467c8015002601940088397008e02620a1c0150026004412c89fb0da6103462988c111e600acb3c89b100620c2ca7d906d10f20a943698771072208446c7833b0672197c63b85b7094a050c428430b802a004c008825913f61b4c001840d18a6230401581e3054a0d5c236932d07c20c2a236c0150022004c19b89ed000634041fa9328854b38dc152440d802a004c008825913f600acb3c877111ce026420687db21c22f7c41581e329de2264490935329e23192206c727081a177c009802b19f2233494183a3248201941c284172cf2004400a88e701320e5c23688992d1a353a2efc02b2cf2004400a801311ce02649298a6b13da1004996446d805659e467c801300ca23341c29283082e0e8c9ab9240881b0054009801104b227ec015967911ce026436980030ee21c9c020803b03c63554101906d0e0201c420884cb0ae2353c00e879f0fba17bc41585450faa53fc416921084b3000c54e88f3005659e400a8013002226cc4d8803104b2314c15283b51c6e10342368925003a3c84a2e8de71bb217e45f7820b01c61a4c27c883b0bbd11b61528e3706ae00ac04c865907c211b4238c1e3265911b61f7802b2cf208441c8877118e6000c54e8015002600444d989b10062091c1248311060a11b423894eb117a3c846c787351d2a1b3c2db92ff0a2e56f232cc003002a004c008830b9e42236a152c003153a00acb3c8015002600444d989b1006201944f68659149e23345f788a90cee19e44f78099072e0f9c15284170cba11d423b830b07460c1468a9241034e257a4f7ccf918fd22a600a8011002633e463f96808cb30054008801313da000c54e802b2cf226cc4d8803107220844630842b085a0cdc5f7944b1e2d10360018a9d005659e43b88015002600444d989b1006238dc1c88211081a196400e85f9041620b441d88a9082e53ac1b488bd06720cecb2496b8841708441c887710e6222f41b38363030e1b7439b820b1c0a036c0708aa11716441c86448a98d72247232cc6e700060054008880110b21f4c3e885710b1e4fcc22289ee881b00acb3c8e3704220d5c12c8c5300061dc441586db2b3630fc39a85b7081a19642228d248cb30f8401580150026004401d8cf9265a0804a3f91cf248a0d3c1d991e52ac110360018a9d002a004c00889b3136200c446d88d90cee19e43f68b9116de0d2e2fc86a90695096600a80130022103467494fe808f0e1c1c88709149d00ae516935b008e4efc0018a9d03fe0964929802b1186232c698809b248217e406d8dfd18c6))) (q (q (ReplayFast.packedGroup 6 0x292e0648a4a8907120c5854dfb865a22ca6f0c0c907460d3a655ccab11e1375e0e281ea99c7338cb794dd38b9a1ae2197c49b09420bc41974dd18b92067c0084dc780361bc47ee40bd8e261892050c0ff0202028405e4dbd90b621740084dbb8ec220e4b3b888c9b6f1b4c36c821a8137021c04d4dab918e36a63e985c70fad36963e987d90b2a15c26d1c9171232393c0d080109b0f08146ba4d838c6218d43498f2e9b030e9463a4d7f8b3a188a6bdd21116311196043808908c900ae18887851c661f6c015446787ba0f5c0cc84669ae7415c7dd4d6988b2115c0084d6596322d3c00ac5e10029357e1ec964f02ce01ca062c0c500fd354e35195909aa330ac5a14d47979206ea60ec6091839349614e83dc9a23213421888f89a031b747fe403b889e113401d4cf98c0e181403f88c7095f13942574ce98a0213642a04ce18e3e1c7410084e700e5337e5668831158d334e00882332c0d3326168820293db1e344f64c858dda21a428d8942949f293c594458f8dda16547dc858e98d749245194c6388860f5a436c86b10da00425fed02d05ee2fe6221801084cb09942504a93959a0e4c57b4a7f8c16182403f4a5795e60e4c5644a4f8eea2cba4f6c6e5243d02061d580830b3e16542d089ed0102102c1a681f100fe1bbc30287c925611eb62fc850886432ca45968d5d165d0206041859f0b4227b4707859507561f6c04083e107ea0c8400d822303e21bc41a88d3103c228a441087c1149e2314301923f0eaa1e4c0288271091e11fc00687ac949f2e84ab788c9119e1eb251cc52d0ead28a63c8832b04e527b606386070c490c8604083f507c2020c2cf8e0f0b4216541d5807f0dde18143e484c906421414066834900a223fc4f68791233d27b63ed8821174255bc3d648ff919e4eec9d647ad91b2290c5578a7d169a2cec57a8b3116a24a148df87ac81030eac1a7834d018e07c447f807f80fe020247fc6050106167c1d5924b0b2a1bbc3e485a10c76187a473c5f90c691efe51f8aab16722cbc5798a790f59020e1d58f9926f6295a040c083010200422c7c7bf0ea50c861d5834f199201842cf862481cf18ec313403f807e1f6c4018ee116a2039c58492cb16320eac7cc40e7807e215c4018b511dc21f6c3768e95166604e40738b511d2a2ccc115866f0c0619aa115c8d716a1039e3e39412807f00fc4158af70f22215c376928b115e22c458c8303071a039c5a88321137a08aa190c8e7163108ae42b8791007e22c4193807310562bdc9458b19071a0c8418188af0dda1f442dd8df9002204c4b1b8417033a064c23c81b3159a0ebc0648eb881cf215c3c8803f11620c9c45786ed0fa2163c5148072807f1bb44f6880310ae1f443c8822b1bf222cc01f806f22d65184a78817104c20d3a01fc9ed1006215c3c886ed0fa208ac6fc88b3064e0c0c9c5882b15ee249c58c838d0fa601cca0a85930aca15845998fab0d6e23c428380110bf20f8450082230e9200fc52483cf08f606940d180e72c4108ae4158af713da249c58c838d10061bb442b87d30f2228a451c8acd009a293c1938cb305862c2454b88ff0455293e40187d100e650542c8858f16663eac2a28a458bf22fe251cc8030fa628e447882c5282a09745994a3990061f442c98073196628b66918b08945301b420989fb9cd223c24f7c06f22d657ca4f6c92b13da3b843c8832b13b6033c66449ed93da081419588570f2222cc4ed882b15ee1bb43e885bb20f20ec4566839301b60da41b38dd9082e0cdc5999667161127b619588570f2222cc4ed8a010b7a17b42948a2893b7215c3768805116626f62c787d09367033c0ba49b1a2c618d2473caf71f4e2c22454ce9702e922666988acc90fb033c3124863810a0a7c1fc8443093920ae46782290f22196240fc86310c200423d6ce730bf21a9c6138def061629fc5b747378dda218449288cb113a30142e2960726e62f2a35fc5031ef5196637691348c8f1bb47c0462f85820cba314d0e50cca427c35c91c50b3e522a2efcb110ee22b4a2ebc339067624e42aa81828b6b0754119458587425a5c7348d968a672c640018b0c8603116c22e83010021146e3a487d888db1e64666440d8f5a19121f8d29f24bd0c2e47b82eb11f50a967098af684b3117400841f7a30e24642e6891a831b39a430993468247167c30f409b8112119a04ccac51682354c58f407b8c3e18842cf875a80cb100499f9288808f100447588ed17fa30dc40f816729e207e4a3f40419fba13043ac402b9afe4104812401583661b3a009c41111d500460088013002a010401596790286026c03d93bf1196048c00e8cdf008e4d6c3728533279a20b43c594ff00ca484404c4065802600540088d110063011c9ad81430136005403d93bf1196004400980410dca4f343c594ff0a6620b4091801d19be000c54e8065128620ac0159679136626c40188cf90fbe07dc9ae88d902be16142eb90bb274e359c5c8830701322dbc2fc86a90c66038c06c8a4f24820e9c384404780f64efc0098011002a000c54e80410286026c03289431056011c98e8c52808f00acb3c8013002a004402081430136019403d93bf128620ac091801d0fba1b5466f80470e02079c4d8803111ce02641888e851c6620d432a8013002a004402081430136019403d93bf1286232c0018cf9082e) (ReplayFast.packedGroup 6 0x52629f8a7e818f18140a4407f818e01fa09ac13500fd04ee09d807e817f02fc03f4141828201fa05bc0b700fd0526303807e816302c403f40b5816a01fa04fc09f00fd006600c8148828b00640a240f1803203c200bc0170291262600b81448297005c0a540ef802e03ba07ac01701e9225656d8ac5163e2d0463e8b1084db2d341368ae088c72b84ac28b24874f0e548c9426d98fa2c920dccacb15c24a845924119901204645658171166217e44008b4d16861da45578a7d148645ec0a687db18a206e44978b170ffe0e646bb867117622fbc6ec8d6b01b22bd47de88cd1b5e223a0dcc80902e23144400811915962cc42fc8bb11bb235ac0688c7f15e904664048801169a05c4598917b18a20e9c13681b90bf22d0c5578a431bce2fbc6ec956b09f203445da8769155e29f452180cb0c72139423191e50232189c5708043070e19bc105824b11121b22136c3a706ae20240b88c51166217e45a18aaf148645ec58b838d1bce55ac1368c2f019618e42728f2b0c4e181c302806102ce349403f43a790122bd44008809074e24bc3ed917b02e231445d88989119a2cc42fc86e701962254416891908aa117435c85c5149a1f640eb94b8912b2d345a18769256a223487d85d12ad613ac31c84e50f3215021d3c80910022d0c4f888cd089622541d3939b19090e9e44a844b119a0e9c3738d5110de17242e288fd0fb223241bf860703b601fa6a8c8cd190b0e9c72c48958112021435c889498a31a4c5984bb1976235424f9c8f713e652d260ed73716a11ffe58b81b315951f1eac395b10c6633fc06d8abe8edb3bec57d460b9e523d0c03f458b8eda38ca28dc697165505c60b8800322f6202c373851b0b163c44467860b0c1201fc0fc822f28ae53c493c81e107461f1c3e092f704b611941c2458b9012000c400959702e220348bd87db11b2235c1f0866f17e6162a28dc51b000605c440688d10b171b9c301858b1e521ffa28dc51b183930ae8bd866f0c06343c067871b17b6188228dc171101a45ec3ed86e711b20f84301929f0b16343c5f984e51d1642c428d9750983b000c40481712a2929e65a894dd11f1146e2b6886b0a365c6a4f8d43518551ffe5dd807e826f04dc03f47bf83f207822c5c6030ade137c1f84171a2f604e4406880b23a6162c69287c702e219b460e860b00fd05c6406858b0f8245ec09c880b23a63494b5280031dc60044a4981712dc217246588e9f2ca653c42da87170eae23422c5c6e71eae595a0b8c6e70006524c8d88cb1101645ec8e9966b1dda05c41a7837101350076205801d036e033c6868b4711022d3c1a6858b0ebe1ffc5978697184e23dcabe8417108e376c3df8c3719c11efe62887be8fff3434469860311e20b4461b956d0052314421f956e8b17102c0db80cf003a0d340f188bd11e21f6c61b870116710076205834d03c606dc46988bf117a29e451f866f00ca2c1419b833f067a2bcc3458e690d0634f4ac180c728de0aa41648201165e2b7c00e8c231672128c491877d12722d3c380870313e21a5c2c592b90ffd314659c8b570efa3a1c56f406582e239a434180c705860192626c64f21421562555c40b18a223ac0b882d116fe48da539c6931e3650ca4d7c6ed14e63212074c63901d125e684d929c81d311ac5918f2501d225e45a689af00063ce24d7c0f7155628fc59789af0d263fd43398e9501c639d446d86cb057a3ed24bcc97912463ce24bcd5370e8e2c1466a8b4e8e8f033444083ad26c645f473441618722082c8f48fd701c622ec45e9179209e3b5470040e9964603dc5558a79147e03a45a0934112f103a657980e9169e000c0b089ae81d31a744678c4d01a203a447b86371e623a3c41684eb0e8d3cc6372869d119e23dc3198637135e20b42fa84eb0ea6426447d8d591d16105c6128eaf81d603a47574f259e4a3cc45a78f4115e632f496b4f4d89d613742644f4b82ae057c3654f419e623ce6a198b4f1bca54dc5824f319e4a2c8c23580f7155628fc0018b2f0bf21a4c7988b4d0ce63ce479a8e9511b619244d786cb057a3eec4be90f09e7f02049594f39a2962bca79ac6730d2617e473a88db054e3fd436583e91f693cc6491808126c53c965919341168203dc5558a79147e25e60178b2f00062d3ca19876f19fe434c31b88bb0bfa324439a8c5706162ed40c389789e4318143458e69102255dc1498dab0ae13c6e0018b2e9e1f0334a5c4a91a1ca2a4490c87d09e1723b4346901a9e0f03446f74f05938e273c4b9895f1716017c5eb86990c02428a781c0cd231d3c060d886cc9bb7376c7474edf903e1d5a611c4a10932064c6114eaf96ea01fa748cb1915c63f645934e8f8dde1bc403f42fb85f608e2742d705159921c643788710021154e2a9933483ef1bb40068869113a068435c81f7149a17246ac4e7da28a57a273dc38106fe3cfc00b82349cb33964008465da8ca1972732c8030fa539762fc8aea9cab17e45994e5195aa33fc56d4e4f961a107c57e40b9817201fa726c7570ea6077411940ed889e127201ec0ed00790bbe17e82ef1161392e200921707ba02c40b180649c7f246c22780109c6f0214b724e2f8f2a5b32247c8b3091e22ba716cadd0fca2b626afc5a100c2357a715cdd31231389e5918b212b6e3c22702c41b083a0f8c9d24e038dda32b26ffc125078d)) (q (ReplayFast.packedGroup 6 0xcb416582c12e1e0f7420b8141184e29ea249c8d31e66124c5418003124a29ec196867305820b2c8a8947c8927234c4798c571256105c2498f54835303ac0d488d31e661404467878f1e6e2a3e42f8d1d150506a679980eb0f1e06a4547881f2e7a004266dc82d1c252a3e799878f1aae234c6c4839f19b61d840bb88d31c36025c716947d11aa1abc5418003181629ea357d47d0b1a235499788d3151e32e420f86af260a36b623a830510ed336e20b845d06da336c5414d8991a63ccc3c78d571d3a233c1c08417034211740cc8a83184e29ec53f8dac80f3207c03c8756835303ac0d484eb1d3a233c4698de714f6000c5418c57082e36220d4c4eb01d6234c70d80971c5a3dbc6f394c314f6000c541869d1cea18dc31881a91f8200d405488bb0bf61fec3fc877d00d2017caf887029d3b3a7427580d111a618d42fc8a7b0c6e000c34e8a829d3b3ccc3c788cf1aae3a7401e8f37105a217c4698d1b15053a76799878f1c36233c40f8f7b0eae36bc1b9865a9c3f12244594e1b8fb63ccc1d0852984524b0c3c78e8726fe0674008881f05e208940138529116537de33986971cea0c2c365910f10ed36d659a87e5167d259e59b87ed153e28cc3398dd90bf21b2c0bd90f111b619244be896720ba3eec07283e71e6906a659b87eb0fda2a7c5198f331106234c73a805f1a2a27940d485e30b52319c6f38bb683532a7c5368b3711a61b243668673035229ec0018a8323de346a667c44f276129f640f8031064622c2514c3391bed21ee0f88a288a2b1a7447d830b207e3fcc82c8e7510ed040e19588b2805b1a747e08e751fe6040c81f802c8207234c79988830d3a040c53d86030b1a19bc7e088f70a1e19f40168c67108e13c459b877b1b6900b647b830b11f63ccc44188d310ee39c48878fd3086e061c3668a890c6e39e428b851514fa2cdc5198b0f166a2bfc3f6887b172200b460189a7225638b253ec7e50ff628ecafc487788fe2cdc3fd96f888ff1fb43f296f682073f0447b830b0bf2387c629910923fa25a44ff884f0ce64ae204bd4770fb60e1c7be8877012e38b41c88a891c36233c789881f08fe3094af5837f01a2004411795030a0a3cdc0818925150637bc53d810914f9040e04b8e2d07222a247be847f28ee21dc70d88cf1e260e1caf58011103e30941bf822f2a06141479b80d102060f849bd85e70aba333c6188a82999f1f6c46d8def0cde59c453d447f8fb651dc43b8e1b1efa025c71683911512233c789881f2776333c23f8387249511fe9bd847f2c2d333e43b8f7d070e333a70dcf7d012e38b41c88a8910ee0e1c97e8f6b28ee3a74492844b18fe0dfc081840726323c3a081c49b0932040c1948e1a9d3b025c97e8a83070e3df443b8e2d07222a247b58f0f2496078c1f084071d3a4c6430183831e0e29ea7b5c8c5119a2a0c787924b03c60f8474ec0cd1c8e236c33796ad0c4a3a74a274d218fca1fec5538e8f167d314e35892f281d72c843f28b1c812f2b8404b83911511025e5a488771efa0e1ca3b87db012e24945418cbd286a570c47b8b43105a233c1c0837f01a208bc6f786372a062cc406684eb1e6e0424b5d4097870e3df443b8b491ed62a0c04b89011f0e03ac62995eb294e34827c3c90124ca516c4678b43206e0df2480c4470892004204bcf6b012e49947c38a8328ee2d247c789009f0f51dc04b85e91ed62a0c3ed80d11f0e3d9445789e71bde29ea7c7c087103e570c5a14901a8ee17a4541838716921f6c7b288af1686529c4f38a7b0d4e24dc102890106f93e1e4168d209ed721dc0018c7f014629ea04bc877012e3e1c7b58b509f0f3df41c38097119e32f41bf822f019a382270dd31906a9025e5a183871efa21dc59d8b2515c213d4787924b019a078c203931920da132cb5d8a7b0bf2386c04b8b5090ef574c7168877072e2c3a43bce2d0fca21da7bed62f1c5a0e6c7b7cac70fca2b0a7b5d47716762d247758b07000629ec2fc850915123da60518c7e9ecf249442f88af0b7e1aca7b2c78f0bd222ba775c92510be111477542ef9196217c3c49023124a0c7c17785b49ec71a5c6f24f5da5220e7c21f8c7516f63d5e7ab819713113d5eae7819702893d564618380975f1b243658587175d05ce41c8885215605ca2cec59d09d13d465ff837e9e831e344f34f3990963022798c7910656381e6fc88b28d5b1ab47034f2b9bd61d4a794c00d089607da077c19d01dd3c9635d807e9e43487c67a927b1e371ba403f4a0d9e162834801472b917a1cac1b34d038d06516468147fda09e1ff2776c5b91dd93bee2f08b9b11264b1c776c2df12bd31261958925089631fc7768c4903224e8a776c44b074a1262764cf8703f2031a757c6d517053a3e8f595e71725398e41f842711f1396674d8b049c771dec9404dbb8d46443c3654d2b81460e023bcc997043519563bc83111a5646f432a895f14a238ca6d7c6ef0de2508a6c5d17b19c1354653386e30f6d321603f862498fb02048ae4c59818e23225f3c5e116992ed6b1f96149763038c62c41178bf6045a5bac8f31c75225645e91788ee71dcc44a4aaf8da636ea53eca7f1d5d0fc630183f084d7066c1354a4d8eea398a4d7c869135d1ebe36d8be68ec304ecb9c46479d921eba0a4c1491e41182642b86468a731d8429c46078c122dd229fc8691b15) (q (ReplayFast.packedGroup 6 0x374018810307aa234c075802d1c8e2a0c79c803102060f5446980eb1cea2a0c084802d1c8e58fc6688d210062040c0758095812a23ea093c02d1c8e00c408183d511a603acb1f8cd1024e1f940d480dd15060b5c73a88fb012a348216bc03102060f5446980eb024e037454195e70fca06a4553802d1c8e58fc2358cd11e661f6c34b86a314f634844f3867d035e43d446d86cf02b6174416b882d11660cac716809717a10b5eb1f872f11f2145c64684388517391c6688d5700e906a6018802d1c8e234c79c84f30baa2a0c39780030b723d4c364412791a6040c075803107aa04245418d5719a200b4723807482132cdc3f68a9f006200b47238cd11aae3ce4a218937221637a45f88e1305ce13bc8a489d521ea306a081c0dd11a62a0c2878031005a391c6688d571e66220c34e81031cea4d941858d1b1f8221dca21910f0ff6440c366410391a60374541869d00621d8cb1940dd805a391c6688d5711a601d60018a7b00ab1a4c33988db057a17e43198f4b0d964234460864902f6029c68a83bf180100c66da802d805a4cbc46981a9151200c46448a82806300c41da88d3005a4cbc6ab8003119629ec33988db211a0af41f786930bf237643658649000235ca018c8d303522a24016932f071a51f406e8673176d00b64698f33005a217c541882d006206a454488d300aa29ec5bc88f9151e105c77b402d806200b479987db11a601d45418003124a333c53d8d89115d01d6469807514f600c408180dd08863bda081c031010e00b446981a915123ccc3ed809707260cac7b788b3076237e42f685992b7e2ddc84f407591a606a454480558d2e19cc73a903f051500c60168d571e661f6c469805514f601d45418103006216946fb41039e66207c3ed802d11a601d4541805514f60c8c45985d11f9501d64928f6714f901560d4800300aa01d454740dd91a606a45448a8f066e10bc39391ad06e901d64698a8319aa2a2202ac0030fb63ccc016881f11a606a45448055088200c42d2807501d617a470f8f6480ab000c3ed8f33005a207c46981a915120fd45bd83d70272015404485a500ea03ac96185e902062d4a03ac8d315061a7428a867d0515015600886b906460a34b8688b30b3201ca016c8d300aa000c541869d11a606a4544875f1e661e3c3c88e2d012e00b402a80031506049c3ed810900ea355c47b88fb1bca10dc54780dd0fda1f9442396f7029a0fd45bd83d7027e3554018860702821bc444d80730bce157c94f85a281bb234c0d48a8900aa000c541875f1e661e4471680970f1e00b447d843711ee049c393888314ea2a9c06e80310b4a33ba06ec05511a6000c54181a91512379454780751ded015679988d30f1e03ac23581a9151229ec234805515063bac5478fc105ad0156234802d089a00440bb88d314f63ccc3c88e2d0f1e03ac0d48a891aae0c2c47b8de5151e015443b908501b9015602a867911b605443258649096216cc3d4855914ea4142234c8d314f601d42348f32824f46b421a833711f2049c547444d91a629ec03a8f33089a11a6348869727622a0a226c8d31e661e3c0758a7b0ce642342d2846b03522a2473a828b15063bac54782d7a3be259c79a87e514750a2e6ab8e73092501d679988d300ea3bac65e8a82824f03ac10682df0496011406ed5371edd01d620b8f330f2238b44698097005a06a4544872711062a3c19b828b14ea2a9c03a8c61041a03749928a8281bb2cdc3fd84171aae234c001844f14f600c42d296f907d637fa03acb370ff628ec547841711a62a246ab817708d2000c53d812700ea0cdc1e383cd18c20d9446a83eb039a03740c4864b0c9212c4004428b91a62a245478337082e355c1458a830006113c53d80310b4a0b5c0938365078e0f340c488d50f62192a16bc7e5153e28cc53687ed066e3ffc630820d041211fc7e383eb078d0a2e19b841711e611a40bb912118b646b41f5847e805b234c7998791012e06a454487271aae220c16b802d082e11042268a8318b62a3c19b91ed10ee01541f5912105150dd662d88fb1aae3ccc44186a310ee015487a8375051500b64698e1b005a2a0a70dcf3311a61f6c00193b12aa629ec6c4c6910ba23e8a547cb0306eb1f9457f428b94ea4c92016c8d31e661e4404b878f005a03aa0d4cf330fb6234c0d4850f06ea2a3c541828b141636226d6c4172b7237ba505c79114160cac35786ef1cdd0a2e4698a8f150606a41458d89812e00b26abc7f90fd62cda145ca8f06ea06a42878f330fb61e4450586af0dde39bc1458506951f0dd479988d3000629ec6ab84170896117422d8455002216945478deb0d5d2a3e99785f911a638b404b8a8f28fa1aa446a863302f611da6abcd570d22234c0018a7b06ea233c79988a5265e19cc6bb8f6f074634aa6abc8d3000629ec1ba8f33276232a4339947c951f4cbca3e930511aa16346d646af8f2208a43ab4493861621da1bac8d3151e3cca145d32f11a60dd4799886101122a0c4678fd30516282cb8d87531c5a08bc28286ae85174cbc469837501121bc4377828b0d5e38b2145c6ef0de2231c799886111a608a43ab85c927520344ae78def051629ea1bacf3310c2233c469809707320dd45058f6f0dde540c9d441a9919e3ccc3ed80eb0f1e386c74e81a9011221847b286bf0bd2124c45946af8d5e) (ReplayFast.packedGroup 6 0xfc433281730b923a7c14b4113967a1e143378b890c06187c0888b270c7222640158b4f1136320c6158a6d11521654089823d009e270c0b9d09f0d721992089cb3d18fa2b8a088cb3d0f0a19bc5c486030c3e47845a8867b0cfa24a4015846b169e2acc52387810bc227a45b882df105a226c0b9807111b20f8415a8b8f12ae08f44e584d5008a2b340898111065d05ce5a7878116a22cf433786030c3e27a42f091e10cf619f42508c2b147a05ca250c303169e1e0459e8b511566291c4548f4111b22b8c1f082b512ae272c26a8045159a044c08884a091531c74b8188268f0b24a40158b4f099608ac5c48e8b09be139c2728b270f0217845b885190f0a226e37286e714d91e162db84eb105a1e045a889e905be19ec33e846b1566291c540817314da23643ab8753056a08144678b8f1a2a2bdc1c8895f0c5a0a9a0b9c78116a227a418186030cde30acb5087d3238a075c1618bfd00e63e6c09b8ceb0d2232740d288a880572d3c58c878500562c9c0b9889b167a139459e8b511d2a2ccc44c88d70cde47843018b631a1e02ec23f8acd176623243908d8b15ee233c0ff8b4b168a53bc571489b969e1e14015817316a23a54599889b1b7e2c645a886030cf619f433784cb0eea2c9c5598a4716c62b343128399036602ec76b810112ae25344e5804b09a638cc36090bc91372d4474a8b330eea1be45598a470dfe3d6c67b87070db22d140f188d91b7e0f840af82b90cf6180c9da8e03021d05ce015878516a22d3ca5f8b510fde2cf43738b2702e62c6244cc78b13cd05ce5a887ef167a1fdc3fa87db1566291c54084e520ea31046418723168a2b8c3af89e703c60e5c1888b331712236c1f7824702e6083c8ad85d921721a645d7402b8f0a2d445a78899167a226c3ed94bf0dce00acb508b89172d00ae37387db0f02178458c81e303fe08045718397062235ec0158247105a0ba45668205131e2d443fb87df0fea2acc5238a8116662e246d981730d321a54898498f819a1b9c28787d1253e15b48f094a909963a2c28c875709ea2d1244dc899167a1e145a787810a1e3a445a88e9516663d040ff889b075e2374666927b0dd202fa44dc899167a1e145a787810a1e3a440ff8b511d2a2ccc7a089e906062c645598a4715020144566827504f606cc44d82050742333c33e867b15ee4b1c7de818903164ba244cc785169e1e045a88e9b1666143c58c85e10fde2dc47ed89e906120c3c44c86030bb522663f787811276146437f8cf70e0e16dc36c885503d2263c4ff47859c5a2c9c5a7892d0f0a1be43c096b1141a2ccc5a594750fba35742688e9103c6226458c8b4f164e27a41878ab3148e2a040d9889b199e19d434c8efb1a291e1658c8b3d198a3c1c78d903d1d9210dc312847f019e1e1461b8dc915c53c6e59e85e1168a1b949c6802b159a34be76484371a5d3c1e21b84e728cd3c0e0678c369c5b24b47168b3d1def3b2427284370c4a11fc0678c37188a23ba716d6b3163224b450686f928ea2d2c5a787751666143c5268e2d0e4e3eac6f389eb217a3a7627e8feb09a538b65a586d5169e1f745598a4715022d145368f61187e0ddc80f8bcd0a96223c25382b11a123c1270fc6d91f5929362ec883314992e5e7d58db291d323a49998f0a91d32e5c4744e1b8d92176400486449bff2e2446d8b509bef233caf595db070136d60ab815b0201362605f86229af3006c37a8ca29ae71a0c4784d65818e1864ab780b1230215ca0f9c1f303fa01cc09b95a89aaf1a5c5974d2195922c546918af299df144404484b88a8f13ac2a34ce5819a492c31184e123a533460668532999f32745a7439583660e5407f4cab8c160a745ca8d2499471f4c3eb85c70ae132361eb845308a2004261ec0710b425bca5b8cb9b169d036606c80d516e11e163c28d7a98470224a544c1b8112021435c974298030c049d64bb78dca45725d5c07f069d2e0637886ef00fe196a5bbcb13164200545634b538dde1bc403f4aa798ea01f49e44a9f89d63b3a547cb2f10622cb2544ce6900c20b346114a83966a2cdc4178b3894fb09745744a75961a19cc58b4a6da07a2d124b3cb43169a20bc5a44937a9ba2d0a44dcd65164d21de42b87d28fcb1be47c68763007e2d123d8c7b12d4a199c33585c500211ec609f8baa8c0f309c5a745d58f2633922e9c427202516e6356895f23de44b2299c351040230f41a74515911a224c15982df171d13be349869d0a6512c635286a91c0111a623484379cd2104421b44699d9211a461b80cf0826496a234c4691af211fc9c84493a542328cac2447f8dd63c6a234cec91af2189221bce69040210dc1a9444d89be1c8a21bce6904021a3461b861d086d02f602380bd1cd223841008cab06a610de39183351e3502f67648d97186e20740678bf325ba02f446443758d2a19c42e986c886472b3c57493dd15cd0bfe0fe827485af2d348fb8b48851720ecad941a9816e34ea093c2ff2a51042627a89471fae2ada018c5f90d520364319402d91a600b4018828b150501d61d78f02806300c403a932f25a2355c82a8fd32cb621da081c67d11b503ae39a82e90e5d03761d1924a80eb00b47238cd11aae234c03a80dd01d616e40938f6f0062234c0168d5715064514af386a310ee43d4a9b8a8e81d700b4723803102060f545c080ea81bb))))) (q (q (q (ReplayFast.packedGroup 6 0xd483e4e8b806a22a48374941806a250249ac035126924e601a8938971700d45c54b6f806a22a45b74e01806a22a4700495f915200d44af4969806a22a44b44959806a22a44ac4077806a22a403b4945915225124adc8a912b5017e454805e92af22a44ab4b9191522e4268ac8a91a292a664548a989ccb00d44548ea696e722a45b94e5595b63afc56f4e2d87ea318a1a0c03506812586bc6900115b106664b085931af1052e0cc814a9c531c045768a33166a2b640b08b1c81df0e0c077837e82c322a401a84f502c1386e42c8e649c1700bc5924dffab3a2d122a0c79b0a8137263ec85c51b4900a65a28b3d0da600a252cc8f71c2629645bc8afc9b633f7c5834d898ee22d026b2d38100e533366b28ccc9af702fc1a7462f85da18ba6b2c0cd075a18e40db8d3d26f6138431180c7272a189c03088c706a254dc2c98bdd0cde17d41f08d7b066e35926bdc8c111b622b2533c8bf0d3a315c1ae86328f7b22a401a833b067222f41058a670f7935961f083f511b62c1a687c40b22e234320f7c035061639d40f74ceb878a0f340a89072999f0fd42208ec2999b331457a8ccd0cde19ccb56860315d533366628af511b60f8469e4cc5881634f2615c7db1d292ff60168e949737249c542878918323bf447783291cd12e5e3c08b9a9727233c789881f00ad2e261d58c1109c70eac3cb81ff065609ec93d937b081220545e987250dd20d4427180bf00a12a0640a8ee694d32e5414e9446806b00d453441fda0c207f47344039915219cc74a88db0c8a192415e858102a2491a01ac0350072000c7058a8094d329a42fc910896e3231c37586e91b112d8e19c96d6956708a49d683a127522ffc6d7834e928f2b0c4a38aec953711641eb829507b239a40988b7f1b2d295614e8295027604c42b28072947b02140438c8d08cd279e3ec858f0fa527460388748938b036c1b38369117e062c6b540219152008486e804a806722a40108033172501064638040938710dc31284e722d60d4a4d8c47f0c49263e1fd8c951abe23aa4c2c13500e522a67e086930d3a2a6a44fc3a10f323c8244dc86111fd226669881f1018d21de20594548fcb19bc3674785919a38a236ec4d90c3d1b064678c588c5319bc2edc02d11ad147e376880110ed1456066926289ab1bb43ae93b90705133e5a894a7138912ae31284cb0ed512a63f28775169d129e373889e8943469c36543f1875632920b8c6e702e222646414297852e19e433b895a852f236c46b83ef0ff2256a133d2a516890996265862684831b9ca96423f8faa1f4413e88c31b620f12115c6ed10ed07ce3c8928a836b12a425541af9e8601fa0c2c00f002105fe57b839115c5044e50780d517690176552821106ce0da419b8ea680532d3c37c811100562e0c0f1805d029a044c205812f159a06bc3658fab0d0600a2097c3ad2d3d044e0a681e30df219bc33a8b330053234c20594551a1a00a202ecb4f0eea2e0c0f186ff005611ac5598a471502044c02e85790b12133c2c1901f13d61b3c44992c702fe0b7c54a8e0100ee26ac18981e5073608fc49c945715ee0cec069c0d306cd044e5a787751706078c37f81110056102ca2a8af7022612a42528d3d1361044e0f1840b28aa2bdc3ba8ab3148e2a04089838707560eb45718acd03ce01a44ab833b01a6272c1b384d3047e27a2089c1e30816515457b877508d62acc5238a8106aa02ec0668113159a255c4e584d30bc2145403480d32541044e20581e305520acc0f38e69111e2b8c4788081075629b41aa80cf1a1904465a88b4f02221fbc3ba81131d2a2ccc301812f0bb61bfa097c11316a22d3c08887ef1d2a2ccc30186f90da21b4c36a8dbf168a2d2c33786292561044e5a88b4f02221fbc0158e951666180c3ba8ab3148e2a042878113117622f436c86d30dae36fc46c866f0cfa19ecb568acd036a1c1c74484cb138e273c312897d232a017c05d80d507d202b43198185025d06d615c93b51a2a01a44e880d5291a18d2089c50f0fde3a5459986030eea11ac5598a4715023af437f84cb16c62b346df88d90cde19f433d82b90c4a34544ab81130176272c1cd81e509a624c485e808b258e1b044af83071125044e33d89570a2a272c3608a5482232d445a78b3d022252fc08986e70fb6320c44c9075168a2e245998b51148e3eac72a8e750c921fdc3ef87f500aa1b7436f905d1c3505ce253855882272c9c5a785e10f0200ac494811116a252fc08984cb0a3e2cf43fb87f50fb611ac5598a4702e623546d986cf0d2205fc0ab8945130a06d40228ae309be139c7d586e703e65a820b9cb51022252fc5a78b271bfe2cf4015892902263a2c2f087810996147c37387db02e601148ae8ae282e700ac56686e7075a362c204924a82272c9c2f08781167a1b9c5a887f70fea1f6c5598a47022619bc5c4867d12ae1c748f089cb1e82135457180450481044e59385e10f022cf43738b5108d62acc5238db30d9e06940bf88db07c2055c4ab8945139626140da8b3d148e135438e8723008a2b8c1338264822308ac59e8785005619bc5c4860323c2187c0888b271132044c14b8c2b02e622a441386e90dd60b4c1638d6501620f7214bc60323c21c7436886e90dd61b9c0588b4b286e19aa0b9c071167a1e143378b890c06187c0888b270c72226401585950b36) (ReplayFast.packedGroup 6 0x508a3b2c95f1fd51bf64a087788b17246c48b88650075146eacd8aa0831317d43698bfb18261e9c46284f519fe37f43b28c7701d61a447d584ef031220b428d891f12d2477420b89ff125e214406381c30292178428c84cd17622e6c1cb87b30b151816952837713d6134c81a89c685e72c541c68af283773edc0dd88e110122dfc4078d0f019e039c27486050f9506ee3d8840b183228146168d7311e235e4734843703760b0c1478877047604bc02889bf05e6571c28d8a5885e72c9c5a78acd167a00a4571904b0bc21bf481241bb881623c43458e690d1a28143d88d731af230b469e808310fe06eca62926303c60bcc65186d1154a412cae3851b8a36355a825cb27168a2b345718af704225612552ca59168a2b8c5528af685e730b4502840b11e235e43468e691a7a21fc0dd92630d16020c21b8d730f621bcc3e9882d14b22d1459e8ae3262a2bda0ddc07f0de61f4c3eb949d0b8e06ec00895c905e60d1c24b487f881623c46bc8a051f6e30b424281b700fe1bcc3e987d728e621fa3d8c40b140a3edc61687b1209650b4734829526de392c2428065036d412e7db880916fe203c7cc80cf0106121490b8d5525111ec63418d0d02721ec260ccc2d0ebe306418d451b906e146a681c40b010223c218cd4330eea0c621d2c3a504524f1260cca050dce2024825871d09ce137c60c8d031946424c1618e68a1d31a34632470d8d1639a434193370e1a44da5b8c4e516e250226bcc68b1cd21a0c1498d78a1c30ea4525d503070501d602683af149601d286ec317203f256c4d5497792ee3802782c5030bd2152213cc82f15165c5480f888f1e0a0ac213bc277059209e286dc53515d529a637a8a68a1b319f4454483d907a2dba86ac9311a293b167628b8ea19f20b48e142f185e257ea866c089010a1ae25cdce011806086216ac8bf05a928463728a11173528563728a150e3d4326ad184e701052e6e4098b9a8aa70a0c1408552a18f1a4c56046698d2219a47d550c583aa03ba5fbcbf71c01430e12c890b121a173a4ecc9d91a2942ee3ee8b0ea17300c40894291836206ac14841fd8f321a3461b81fca16f031c312418d831a031a858c08910ca37ea347c0710d1d42b63738d8aa15707c451050a9875e4812850c4552eda31c284ec07f0c414266376909899a3033484e8cd0a13f033478883a3213b4e54063509990d61f62847c089010a5d42846cdf10171422677e8cac866b189c3118e69066a031a08dc0cd075e18e402696ad2532046a841c6ef0f914206345881909c259ca83fc99b16dd3bf646780c7045e010266bc0cd075e335a530d6f31dfa29842f6507d918a41e4063501389ce404a17fc2cd05fd41e61118dc68f8701b43e182c917a541be0e1807ea0d7233c3aa50658c7a3144ab58de710be13ac3bf50618f2e3c861d08f20a0bf28c4a2b505b90be1dfa12cc45b04b13a061108e80a0b31c8c866872486f7033c23f837b00e5415e46392f9018d414e0ff879920c141463c08c9d206e27a2826c0cb02e9411e12e8aeca08300c41cc81b31f4611e481ece0508f540de0d58fa2a06b257c06fc0df1715005600a8b38a06718e4313502d9fde2b62813c399072e2b0c44c8ad8a03b1bd43eb501ba97623347aa891f070a0e843a58234a02f4a2457e50158dd21bac05f4537919e14da540c1ff07422a0493f5013902a1c92805c1f107e1099e1338b3ca01300b446c4e7d9cfa2cd2082c10b020a188a800cb3d281a2d127ffc4a300fd3ff641d96469ff308145b9809f1b870a746e14ff7924a112c48e4feb8fda1fac68a4fe58c9e192c7a0867512ad1ec630187b0825b06c40d5812d1a29263e4918445131d225645e83910416225476a8e009fc75ae431a4fdd852601ca6bfc8c5252a54dc0668d7f250d3f666aa87d29faf24e47004fd1965633fc58d4fc786920d1413d4b6397163452454c95f1a290e3e06d838f06d100d601a8b62852f22a414b4fc59152491a089c8a90225017601a88a900b93ed64548fb4896300d445484b081b300d445480d8975f00d44548bae8b7300d445485b8851700d4454828a9e0b00d44548f048aa722a401a85529ddb22a401a8eec8cab22a401a8654887300d445484389d1f22a401a8e8e8baf22a401a85d69c0b00d47024a51915229426a9c0351152354a105c0351152082a7e0c8a9006a44c2682c8a9006a34125d8c8a9006a2ec2388c03511521c427dec8a92769045e454811686d700d4454836a8d6b00d445486b4806f22a401a803684ff00d4454827e852300d445482909f5b22a4a0c4169915205a2498c03512613ea601a88a92cb12ed64548bb4971f22a45c74fa7915240227d1c03511523ef27cdc8a9006a5a627cac8a92391365645480351b29024e01a80929ab700d46ad4f8f915200d4b2e4f87915200d49924f6f915200d4a034f6b806a22a47e34f67806a46527b2c035115247ba718c8a91c613d864548035223d3d4e45492ec9c8322a401a8e409a2f22a468b4183806a22a40c14f41806a402a79cc8a9006a462279bc03524ad01a601a88a900d1286645480351431019e454803500cd225601a889493ab22a44ea4f35915243c2799c8a921f12a864548aa09e3722a48a44f07806a413277dc03511524222773c8a9006a3f42761c0351152419254ac03515293a9e01a90b89d23)) (q (ReplayFast.packedGroup 6 0x28bc1a68353070e02ec0668ac10366040407d847d02ee035c9228c7115d511f675380331ebe1b3a02ecebf16661b4c1f08a2f161a3af40f18377155e218c560945515d60e4c02e8afd1e660cdc23e895e80bb2b04586945515d60e4c1f88c2906a62b5c92281771e5e0172431c1e30f930f84097478b8cde35da3a6c1b3158110ee2168f17041620e444a43fd968a000c59543739652000c59e4171887625644e0416d82da1394707416d8f16139462181f902e21e2c3728c8302da2004411881320823fec31c87db09ca033c312866f00c2059c1a78387076634bc8af88d715ea2b2c06d8af51b622d420b8c8cf0dca4104464416d8f161b948208c8302da30dc27283fd1cd221f20b6c78b0dca41047fd8639009e1f2427283fd1886320c0fc91251742362c405874d1252033c312806102da059c1a780b906e61d540b888cf0c5e0ecc43180f286e70dcc9f09389093a0eca3e4d04109ca1e2c3728c8309b61f242dd93aea24b1e2c2728c4303f241041fe86e5190648dcb6586252e0e1f2403f41718f161b9482084e5190605c43a687570a0636923a6c86b11924ebc3a68544a0831e2c82050c78c0617d4318863501b6431a890c0c71e210de61bc8bfea13b0f84969504189ca031c0fc8c42895f1bac2574f2b818e187c31084e1018a01ca77bc0c7213936ee6dd903f087107be6dd81ee98fb1b9463e8cd726d5307e23f872293b70cac4ed808286470cac24c8c1f2516064c40f4307860e0c8c31c8e5d978a2bc47958d5195e6000c72e8aeb15e235447638af49aa32bcc55c800315d6376406a80311bce143c57888f3143e3bdc4918ae726d206cc6bb866f0cea19c473386cd1f46410423c847b07c223c43ed843d106a0b8cb8a8d510f7110f603b843c9def2bcc0018aeb1bce37642878af1143e44844608ef715da5ba46ae8a4d039224ec25289eb0c0a3a72890caf10daa3bdc5764f2b9e56000c5758bc51cba287c206c6730c8a153c206428191820cfc140505ba09e23f641a8b6e86470c8c31d4765a8021d92191c30715e203dc5e280031cba2ba45758dd91bce56c427584f111960c8c56788fd15e6217c3bf8aed263a3cae9ef8af491fb3fd450f87810bc2429c64e817b1e56029c0528fcd0c9e2bb42a693cb11fa027a795c0e502d225d441a8dcb17210c8e574800315d63fd48698dd906462bb436a931d11822bd405393df15e6357485380688647232c574800315d6379c27884eb1e560c8c82d8af286472ba43c3823d143e0c8c2f090a7193a20d4610817b11513cae0018aeb143e103457a84b392461d1a206c6731d2a103402a4307860e2b3c2598639178a386e0018aeb1cba379cad884eb1286088c620c0c7174112ce259863a90ff19cc6d944b39e562bbc55c8307159e000c2878e5d178a31040018aeb143e1b9c37a86f315da027c6f3803117de283c27c84b3140a2b9c9b481b31aee426c337887e98832f140018e5d15722bac50f8dd91bce00c45f78a0f01aa13e48908a0515ce4da40d98cb5213619bc6208aed10ff386c4788d4b07c221fc5794e1b8da61d8c50f87db10062f7c5798d271769310670d8c40a243379c5e2850f15ea12cc74a8aed0fb63102795c307159e000c57588cb10d21bb431d87931e55447e3698fcea2331f6c8bd89e791b2033c8ba430793ce2bb41838859047a1b9c40087d30e7641d4577940915d2000c0178aeaa0eb232c18f430793ce2bb40018aeb1c36000c57589e715da2bcc18386e7047a2f140018e5d15d6379cad884eb119621a488c93e6860f1e0c373823d143e18e42728ab91f2e2f140188dd91bce283c06a8e1b20ea1c8c57781e317de13e454c824704920c1c18680f91d4e1b3270dc7db10123a5457a49e7847a287c70d8af3223e281457389e70c722ae41d98bc51fd206cc9ab8d7707c21b34702866f1a1a2b94478806f1291279e70d823d0df2000c5758ae90f4a279c0178aee93cf000c46588690dda3c7439d89e6a23f386c579800315d63a6c57a4e1b80062bac72e8e1b0a1e18e455c8bc51bb2360c06a93df0967287c57a86731d2a19143fc84b300a9386e0018e5d10b208f45758bc51bce56c427586ed12861cec70d87d318562bd288cc73b0fa509e654587af0aaa09e2748ce750d92235c46d8e910b0e3d4a715c8bb0da24b82697c8cb10be0c7c9f08233219a4ec25b8c63916e12ee62738d2e90cb2334715826888af586c9ec43cf88b2115c0088865100644645dc85c5079e1f5288cc80311861f4c1e7c3cf11d544565f6885f18621abc2e48258902f194440b510995ae000c57151078846244c23b4bb78f1a2eda881c07d07b5113e227826ea2030b7423d502b873640aa87ccd9111ee212c77388faa1e740541a8421d843a300c4ab4bd3819240545e950f18ec6344c9058bdea09741544238b3e818719ec061472d8e5a39da81ac6ad0d56257a6efcac32bb22bb232dd71d25dd0bee37886ef017e196a11cc7d31bbe22d2095c6a7189e343c324897f025508de11b823905f60bf47d24fb79ed60d02608cc112b5a383a6b9c3eb1dcd0a0646087b50f6e0cf42aa854f05022d8a6abc13b07b1343e356830b16dd328e1108dc2983325a44f24c1392be59ba552ccf525051cee17a873a94b3075411a49bf88aa3e921cac045072925060b28f5690ff3e8c23d47799f22) (q (ReplayFast.packedGroup 6 0x408c3c4877f04023f546fd465d89b62bf432e8b2f10be2fb47fb907516622c3459483e71a724b2c59687db0dee250c2e1853e8cbb19743c28b0c8cbb232c7cf8387072e0e646c5935f0cba2b5c56088730a0a43840f88f0e9f3f136c57e888311963cac48f845b0a0a09647cf86ed113a250c3e687550a06170c29f87d91012238c28895c10f49141646586ef27a614143ae4f9f89b62bf44658f2b123e105c29b8ac107460e0c06895030de2356427586350bea24f229bc88303664d5c23b8ad707c214dcae081e306413cae4658a2f105a21cc43a825900224eb429a8ad71582456c9ab8e051fd1136e465974308aa219c654887310be004426d8e35070a065c638848d080224ba26dcca92e8621cc008885f165e11547558b2d105a232c1028229045e1d0c56b96930ec21e0c0cb8381070e30945868d6709b61f7459444db8f06456c6ba93dd0ba2010c26d8b1a9dfb069c06b80fa9dd3031c0fc86e520fa3bf4390932d1da7139c8e94ebda3a6139c39181f9069242da75bc04501413a4e20083a12b8225240f1880f06411b7606386dd1e5525764ae81b49cbf08bc62c4e23818e1b7477b4de39636434c5178b2b1fa239e43b784f5192222ec2fe80d10e6a081454c837d07422b5a5d8d0d309ea43ec31b8839176136c60638aa29b170e341cb8aeb275a2b5a4a0cc8d12820f7a6a2cd931655295647b8b3293b31dc49fe86db26ca378c5f88de9031610e24c2c2e30aad1b8614d829514aa00442b08fb31309155e3db87b90dc215fc2d889d90aad26f62cd89bc97f311045fc4d2f819a3cba684caeb15823cbc7698d6a98ab0cac7744c398ff22e4260fc7870ee21df458d8b2b02da2ca2608cea30c150b6e44182db149d21f620b84ffa75a087216dc7830f022b5c58d83ab18210ade0f88ad684932e2456b421d873e11ac7cc821d158221f47878d3d19a207e482f83e10c72031c62a421d873e3e6456b84ff1636307c0f1821d26f6417c039928f1652355416881f5017630e403f421d847e2b5c27f8b1b0f0e011460f81e3049208143c281031666290416d80f706ae11ac5178579043a07e406382b718ab236c33784e725610ade181846b07c20ad40c88f95172216947388b6e843b15e403882db03c628bc594820303860adc46c8bdf056a087215bc2b70fde4372081cdb50205307e0228787047e0e7c517834d194a0d44a2b83e115fa02ec2bc88d911b64a8408087db01a21b1c3618c7f204a2ccc26588fb11ee105c8428f551f361c8c59444ff873e13fc1a6835128ae0f8427088d911b61f6c3378c5500fe307c3ed8b29005a1fbc2b29673165d31563ed839f194a2bf487a94570af203dc5178c550f0a03bc5998fab1186233c3918b2b21f22ca262ac1c30fb628bc102822f03ba2cac3918b290ff6396c3698d1512ae13e44988d45127113fe07b839f09fe4a3c1f0937b11b613843378625118a431406344ff83c60e7c56b834909fe51bc0ea81f90af21e145948b3317b22cb465e8b33145e3a8c1bf8afd119e43d45958fab21f113fe1a480f7073e3e6403f8d0908fe417c1008e2f09fe24040c89399271202147c8837c89ff13fc62a4d0989b2031c0f180f715ae2ca41018bd905922cb4379819109fe3a4a0c8c39f1202125c6a38191010a516c1be88cf14b130e63be839f047e01147118bd9040a2cb437980fd01a20df4480856b0fad2abe1a888950c42075446280ee912b031c61c8ef6862707c41a480c70c4108fe11f8ad707360e5c1c88aeb062621f65948b0d158228bca9b80cd1a7a3c3ca4d8afd26f607542bc878516663eac73a8d911ce20c2c7614313847e2b5c1cb8b0d07362b041c3831307c24dec06684e7272a031c8c14313847e2b5c1c88aeb07360374560423f847a28bc44a8b1b06262bac1c68393161a2b0466b9537019a2ca457e887d165e0cac61b802d047e2abc46d423f8fb654dc57e833711aa3354599892510b208fc6fc88b4986f033446c8aaf87c252824dcc1e32cf6189243ed0f50ef617843f78dbf21de448c4f4867b05be2e3a189c895163608f451789b9165e1e045578ac1073221f45868afd010643d4877857912b626ac1898b291e421e348648b2b1cbe2cb2189c5e10fde448c4f482df06252abe1c38cd724963adc59449b9912a2c6c1c3906116521dec9918b2d10562cac36989b9161a0e6456080cd249634c444c83e103c61c0c265918293732abc23590611652225458d877b070e4c8c596882b16561b4c92c8357047a28bc07b953724960e7457e83e1137243d446c87fb12892abe1c3889516364184594877b18922ccc5578afd07ea10fc7cf8b7b031e351a44ac38702362b041cc8393161a2bac44f8b29112a2cbc6248b33186e2cac3b18aaf15fa0fd421f8ce587b23a647cf4c37810214a2557c387145e4c8c87a8d91165a39c44158b2b13831b4c9b28e8e912b046c5608399161a0e4c57580830af2227c594850f145e220c44a8afd149e1fbc6df867d21de23644ab83e1139657040f18e8882370ec403ac63900ea046a44ac38710fa2b0431c889919c921f61c3839907262c345758e9f194a10fc7438b2903c621e4595446d83fe43cc2364863a1b62b0223ecd311e5d0dde684833906c505e60bc8fbc80bb1da4369870103c601741f38afd07da0fbc75f8b330da60f843b48377155e) (ReplayFast.packedGroup 6 0x96a13fca05161a0adc08b82931cd20dac57e81991652032c5958143141a248459786d30ec6070c51786bb2736247c2fa9349105a1f045fd8177264e09fc4788aeb07c214d4af08ac11fd22e6a15bc38710ca0e5c5758ad7119a254a08bc36b15fa066459480cb1656050c5068a05161a1b4c37a801b145e0adc48188cd1b4a2bac2d283371ca6045c46042b78da61d8c37a8a2f0d76247c2fa882d10e22fec4608063264e05dc19f820515320adc0f0436b853a4a220ccc14301962cac37a836b03322bf40ca81f908be2cc42409119165e1c7c1378cc11f262c3456b88cd14d62baa22fc80908bd120659891190e46132c2728e151635066637a829d1d46432c0b2917b03323af21b5cb3306d62bf468e8fa486d72ccc065836b1662046422fcd7903f2518427389a886d70ed40658b2b0dea28bc0fc8e7120aa34444af8f33165e2004660872315ae139c7f08aeb28ae393c62b42999b223a3a0cac0cb16561d7c60f87630c8e2b5c2578b288287050c75190cb0336052e0b289888287050c416869101962cac0e18afd029606545978299121221c41b58a0d16610dae0bb8769145e3ccc031893117160dac31980d510c50a662e6949d0d790656416869110b229520a5c82d0d22243c52a414381962cac37a81c300363e946e481d70286065459886b7029624143e885c50ae2164c14c8b31047e231457e86b7029623343e88aeb0b8a15c419b84b9137a1c8c95888af16521e6c55a8ad68533231457e8691145e2cbc79986b7126223347e886332d5a3cba0cac6b7120a28320a1c6f5003637240eb8fa501962cac0a185c50fa21adc48c814b03272dfc4718f4882971f6c57e8b3111b20f841f3834d161a0eb41cf83ab15822bacbb18ad682871bd400d8dc90532076c7d28afd0d22032c5958143033e0e14575814b1bca2cca0a5cfa515fa1bd400d8dc903b60a640658b2b0286067c1c28aeb066e066c0ca817703ae24640a587d10972064a12dcac11a622b5a0c9c0cb16561bd435d87230bea3ebc594414b95fa0cdc0658b2b038628bc3ed814b166208fc46c8be307d60fa435d88d70bea19ec35a414b8dea23240a48b7f11c626ca065c6f500361c24465886901963aac0068dc903b60a4c4a187552c0e292c283825b295e14fc7a2852b09b6189c470949881971c2443488cb0dea006c27f84170e120db4575886911961bd444e8ba1019613ac5258bcf26ea1d547a2814b125e1214240924b218d052e37a870910d22e8420b889d0196292c3ec8299179e052c29f84eb06da2bac502814916fe238c22f90c703264132525c70910d2232c37a801b0b863ee46d285070972164c0ed875509b614ac31340cb8e120db457588690dea250c102822303aa076c56b87d30fb20e442ca8c6115fa032c96e4709966632f438448e9870617d48608d6c90cb0e341c98391161a2b0456b840b03e204ba384cb330e122bac4328b3111d2245666a8afc91d33e9414e88e910ae475449648658e4e1e9c517853715fa3e9475193511ce620b442b83e10d4223e459788d911b610d43fa87f721b11c2637a8a5b01a232b42fa90c10c6514de19b842f047e28bc6f286a30d4246b46a98f8689b71bd400d88cb06da21a426d8eab0d2237240ed875d09d634bc31b44db90d2232c37a801b09b613fe6e481a103b6581c9a444db882e032c57e836d15d6136c58680cd1a462b0226dc89d06da2bac0658afd066e248c598823f019a2e9c56040cb90d2232c37a801b1f4a2f3c14e8417088a51e42e18dc90fa62c34637971d1286228c1118b2f125e2b5c9ab8b7f01962b021cacb29165a00b47a7436d89b613fc57e845511960db459686ed10d23e94305436d89fe2bf422a93ad15ae307c586836d072a2cc429b892f0e122ca469c8bd907c2078c771932918e11c2646586e5119205b43c48ee88a6f13fc57e845511960e545988919186220b49d58b2e89ff232c1b68395166208fc1da84db161a4b2c27f8417121a41dc7948ac1213e29ea27fc39511960db426d90cd275a37ec3788a5b045e581c50444db872a2cc422584fe872b0db41ca8b0d0896248c432819518950e561b688cb219a14dc26d839515fa0e140cf8dd12726250c6ac875d2d261bbcae7439589b614dc1b688cb219a1a4439393df165e4eb49218f2b06fe0e1456b8f1117420e8c0688dd114121e0c59494f5165a2b043198637072a16946bb893b1ebe17ec74e44db89b60db43488a2f04522b5c38483a3158206cc48a93df165e0c449ab903d0d99245638483a3158206cc1148ad7040a14dc26d88d306da1a445178733165e1e0c18883a7213611ec6938f4b1a2d1cce4908c308e1308bc114865d818e24f47888b808a6f136c1b688cb082e115412c8915121a4f7c2e48f29165e356429b8ac107461414102822915ae3fbc3c1831107c24c7c12345059196141452544db91960db41c384db15ae08a432e8b0d0732362c5608259122a17242828d5921c1197622589230e12067c43244db872e0e6c5868ac10896248c789886486db19741148ad706da08fc1cb8b311bba2c321b6c65d04522b5c10284db15fa232c7cf8ddd17da2c34597878306223cac48f8247082e0db40f187331fdd3e7e598865d046208bc11484db15fa08746fdcb3111962c3496587db018e2e845968a7b0fbe05b4597885f150a)))) (q (q (ReplayFast.packedGroup 6 0x335459984371101072e0848b31008e30b44918b2f1de62cca084c6f9145e08fc0618109047a0eac74f81ff15fa0cdc87a827f1406256c4c681ed02e21b8c14281d306a2085423f8f3f165505c687a827f1a2a0cdc498836a821308fc0618357145e2b5c0848b1b199a3cbc0e58a2902e22bf419b8a0306d5072e45f836702da0844595417186ae042458d8ccd1e5e2b0456b823f054e360c6b58a251f5611148e6827d0e7605c45018bf5227e2fdc27e417189d62c6c517833b0f7a20b466c851b1655042656b87a7047e072c14182b702e222f4533833705de2ccc57e81f9040211148e695370542042460d8b2a82e30a9c11f80c306ae11ac5178a0306d62bf4a9b8ac11b063cbc6b58ba709e244fc34e817086d70a9c87a827f0d690ade0618a2f117e17ec2fe8931126a0adca9b8afd21ea09fc68a42b7847e0d5c5608f2f174e011489f908720e22dba141c3570672082437181d306ce0a141b541cb95ae08fc1ab81e305de0adc10481cb06ce0a0c1b5cf2f2a6e2bf215bc3350df228bc15b81eb1262261a19ac7ed26e10bbe1ab833715fa0fd48a3835315823cbc9e042b783c608fc0618a2f14062fd459582b70fb61f7c8118b2e856f0a9c46b88d90cfa0ae435a428399aa2ccc19b8a0315ae08fc1ab8a2f1e2e230459585fd05060f840978ac11e5e2e9c0228367210e0824143c9351edd0a0e46c8ecb0fb60bbc597427f8fda43aa12dc75f163601443c3877b15ae2ca41d5832b1b3909263af8ccd16361e1c3bd8ad71652138ca0281ff17a5066659581990ed22cba0cccb2b0ec61dc40cac2491651050e2058ca68117032c59681c3145e17d40a18b31047e066458682830cfa19ec12d86330c6209fc46c83e107da34544ab897313160adc9658b2925a6065405d80cd050e2b0419a808b12bd0cd62d7904f0f710ade51786d51182029c5c584a51e9e1c1460f81e8832b06645868143166208fc065827f11b20f842fa8a2f03862cb4141825b0c66065446392d303f2185406680cf0e461c8479788230ebe0db45978ffd165509fe51781c301962cb40a18b31047e0664586828304b623142fa88c700361f6c53d87df165e50247e887891429096e34d869f04b609fa141c1431662032c46385db11ae236c3ed83e125a607e430a872284ff19f433d86c325d634544b9895f04fe235414184791dda2f5c2ab428385d6261213fd101249d096e87a83e718764b2c927867b0fda106c5c88e8a833306540a18b31019623145968a2f03321a4434d869f04b62bf413f8b2f124a1acc2c58b2a84ff43d479990ef19e21f7c4af88350506155a12dc0cb165a23140a18b31032a0664348823f088a3d748e6953707ea5bfc57581d715820d4c49280bb165e46cc3618cf0833317d431980d1032a032c2fa8b2d18fe2bac79780cd075a54dc9ca8afd0a122ca20cac1431662032c46285f5118e2cb45178b332182346c62b95c318a6066473a86330c6220b420b8b2b1eca03442758feb14b61d7446c8f2f03aa1f220a1c5f501962cb40a18b33218206546168199ab8623ec3198b2b082e29dc0688a5a832b3bcc59741438bea032c0a18b0d185a248c0ca819916520c840a481e310ee2baa0ccc1990c26183430883348333248c2074195822e32520a1c5f5118e032c59693df165e3b245948a4f06421f74526893b03c6050c595836d15d605240c4d21702f302ec0668bb315810526596850915f9050e4178c3f196e08143d589dd03c1045e346870c8197032c0a18179022e066450640cb82f205240a18a05161a045c20b80cb1656065422f900327be2ca459786d303122c6c12d8ac126ae454c56b83e103e2064c478425b961a18e444c80cd15ae189c7f784cb07c21c0c06e84708333241c35d4179966208fc0a18117082e032c59581990bea096c59486d302f2230457e833715d6112c58683e720ee11dc9278ac1034a18cc7e8863907460344791425b966208fc0a18117082e09fc57e825b089607e47878b0d20ee2b0213fc8c50dea006c14e9479088a21bc6d58dc9122e200449741998286045c37a819916521c3c12d8afd053a51e45dd886f179e323c3e9859500e61f6c067909d11b1096e575823f022e105c0658b2b066e53ac1b281f908fa2b5a0ccc23f0286045c20b80cb16561bd4369817915fa52ec57583371e2e0d9456b8f2f03e234c20bcc0cb16561d8c11f8143022e105c37a81c3145e0a74a3c8455088a21bc58687d3260a43c43ed88d711b22f7c33d83e102f1050e08b841718ae2cca08bc0cb165628bc0cc8b29022e2cc40a18b3320aa096c57e8d911ce243d4747425b96663eac9a8414384b6066459480cb16561d8c08b8b310da6006c51788cd15d6050c7d2882d10e22164993872f00c605dc59784fb17d63fe20a1c25b119a2bac0cc8b2901962cac08b8b310da6050c0e18a2f15fa0cdc78b88c115ae24c40f88d311e662b045978d2304de2c3212dc1991652032c59581171662050c12d891f10b22cbc02ec7ef00ba236212dc1991652032c5958117166228bc59991eb20aa1aec8608c5726a23e6c57e4117822e3eac12d81171666032c37a827f165e200c606427f9a8a2cca12dc1171666032c595829d15fa096c5868c2d165e20dc917425b9f922cca08bc0cb16562814586836b15fa0adc08b81d704fe23345758a6b1a46) (ReplayFast.packedGroup 6 0x3441d988cd29761154b77408b8116031a054cb3301521b44369893d165502a637c8b3327be293c01d8b0d01520e341cb839915d62b5c12d8ac081531be459993df149e2cbc01d8b0d01522bac46694bb03122bf408f83a104b62b040d98283069a28841f081b5243a11da141c6f9149e078c0ec81fb0e060c8473484cb1e86321212dcf0f019a078c0fd87031cd234fa08fc03b161a28bc56b821d15823c3c06683a3023d087618881b326ae3fa41f08e0511261b3c3ed8d4283130db446693df0802454463881891aaa485c9228a9b04d50626749858481532ccc9ef8b2f01520ce419b833b15fa062420b835d036a485c75681e31cd24a6c5c141b580762c3405d80cd244a2b020c4c40106ae4f7c597803b161a1be45278a2f03122e0c37f81e32416485c99680bb019a08f456081e9036604044c3898d1716253c266804a831310049ef8b2f00762c3451787db0fe61f7410e8d97165a2cac7348a9b0a720a5462f8e4b153a07ec2d2865515ad02a659993df165e00ec58686f9149e28bc0c487db0fba2cb406580a915fa08746cb8b2b1cd20a549b78e4b082e07ec5d28ad681531f6c46084191ca633ec054825b0e0606d4141847708f20f8444587e511e10a0e3f887f3036204b452883cd039a2e2a12dccfb01520344729841903c6071414184a31716294412d81b12d110a0e03f8353208602e212dc0a90bf624c4071862b126a29445b785d91e01062659993df165e00ec58688c10df2293c5178b830dfe078c0da818915fa106467d920b06ee02a45c58987138e07a43158fdb049327ac269418980760624586421d8fba2e8459642178dd211320f6c919177a2e720e5c8591242200c6a783cf12324cdc20288c3177a3e020ccc8c10e5618d20b8c8591242246448e88b51186586c4de85ec82933a9c7da86cc8287248c92a88cb18de38fa098c6e1231904261858dba80bb18e436e403b88d6050c598823f029205c4595819900ba0ed401d8b2f2a6e042456b8aeb04222b045178f2f01a6082c4e28e64821300ec597805d02e22cac0a18b3102122cb486481cb07e1034e5d38369117a22fc19c833b05aa085c1538aa08077042459680d310b200ea069c05d07ea05c40cc8b2b02862cc411f814915d604245968a2f166639cc82a819516de38040659537158200ec416885b1b7a3aa45fc8b7b1d3204ec65084a315ae24d401a821101a500ee0848b2d0196017401d88c302625cbc0f68ee11002033c0e941ed87ea230c3e887d30b7615ac370807f16f651341a74195886a31b202ec171165605245758afd00ba2cbc0f68b331ce641540ca41ed80ba2cbc492814915d62bf419b803b118605c45958143166208fc0848b2d019607b469e8ac11e5e2e9c1b384170422315456b41ed90b210249bd8407172a3b844de8b6680bb05245758afd066e050c0b88b2b166208fc0848b2d145e017459490c915ae10ec5d2403b82862cc401d8b2f02122cb40b88b2b00ba2ca437380cb0c15072e0f18879165100ee01d81ca83a70fd41a9834f0756080a098c3f502122cb45fc8ea3239a2dec14d86e1153a04ec09886f31f0106560b88b2b02862cc40a48aeb145e43d47f082990329072e59981711656050c598823f02922bac7d58d1b19aa2bf4a9b8ac10e5a342201dc1711656050c598823f02922bac0848b2d145e301442c892515fa246419b841700762f8c2d28fac82e304245968171165e215c0e588cb1746249439b93851539072e0848b2d02e22cbc42b86ed0e4e050c598814915d611ac5178b330a6e2bf41fa8fab18ae3a449a884172a6e19bc8e68b7b0c161b8474c8f810fa232840378bf3019e332496e417182e2042459680cb188105c60848b2d0196031c44186ed0e4e050c598823f02922bac2358a2f16663bd48da8e730a6e25a457e89d72a6e2b047d58c571e5e346c6b58d091d2239dc20b882d0bf6081433784fd239a2dec75d850f0dc24ac43e88715152105260a18b3102e205220bbccbd275905261cf835702862cc42358a2f165605245998fab18ae41546c98e910616105c10e8b2f0cf62e245948f9b15fa10e41fa953702ee351c650414982862cc4595835702122cb42358bc7119a032c10e8f43219201fc5948beb1441050e0e58149166604245968143165e3eac6c98b2b1c06233c2fa863301a232fa0e5c109165a2bac0a48b330f6224520a4c109140a2cb2084c10903320b6c5978c2d02120664598814902e30db4599887d18ad0526084819905b62cbc124825b02da04240cc82db165e09247978b31047e1d7c594877d1a722b5c1f083ab0102376c191892516663eac62b8d1b1d76081468441098f4e11ac517810916520524598823f0bb634e49408335018619f41f081e3025e3e54a2a8f2f15d60cdc5018367038a05c20a4c10916521b543d3840b029221dc0f183210e02249c3ed8d4f11de2ccc7d5866f18ae1b2c20b81a518950526205810916521e9c5178aeb185a2cbc1908ef3149a078c5998881124623ac734874715120b1c79783870756392c56b8afd0292079419b85fb0bfa0a1c1b2410982122bac0e58b3303a62cc443b9263124611cc55541d382122bac0e58b330f0a08141b68b2b171a074c59741cb82122bac3d381cb1662346c54781d3a0c208720e5cef32b862cbc5088b2a8213042459881cb15fa)) (q (ReplayFast.packedGroup 6 0x233c3728f508a6f031c6ec82212a5513fe20584e3886e23b2241cf6b0905136e001803a895f5ddc58741c7838e21c2242c1b1206d120e7f286710c9512067b38a5088fb1edc2a987b481af0cdc06b836688e708247eb44719c2e2c8222fc4ef1622386458541d783ae17c213ccea904f1113612e8abc88771b2436585e10905103e2528034880b385c58e41238b42048a1f9c61f1e5a16842c987d0879f15c425c85930c490ef68e98948872b3b6c039436b8de61f1409a83dc866b11fc16f42bf867e1b5415f83e5076e0ef41df83750f760dac3ee8479060a0cd21bac5550a9e2d8a1b5c64f0d86193219ac6d506d60cd21b6c6d5057e06cc4b1847707ca0cd47a088c1077e0cfc1b5c9390aaa193c32686990d2a3d7c45443358daa27e44ab83750fce153c42987b4864758b43eb87d308ce171c6464321906a591a18ac6c91e023d7c68a43039aaa4542177d0451f810b7e31289c309ce1c6ca3042db9f4a3a344008ebd0fa21b841ec42b797224aba10cc76910723c620dac2051285065e36486310b522eba0c4c8010dce1f4ca0487d11bf24fca054c6f513a5011e10c81cd000e255201dc03b161a062456081b3073202a45178fd3036a109c0238b3118d204c697580cb92be0adc045ce7521363452023c03b015206d453b84170312032c57e9017188e0b6c47b882d00fa011c46188cf165637a441b8b2d165e4d440984047882e032c57e8c47202e100401d80a914ee23cc0cb838507423acc17a8235008e2d4c0458cac808f311c90b8ead1aaa0a8402386e50dc2463449642db8d3a02a20cbc34f0702065c92241b580762c340548fd303122b0406588fb11f2316c16d81b516610b6e01d8b0d03660e640548a2f249e0fb423c82df056f3e3c11fd2ff1c8506d601d8b0d03660e64469847908ee0b7c77682b5134a26ec4f083f300b6056c0af86cf1112178c5e88314831300ec0c480a914ee315a0c4c0cb15fa0e8c0da96bf03122cc404580dd019a139c1f09182836b032c57e8179036a2b5c594877d0746032c57e80a91662033434e93231c124d4459641b5874602a401d8b0d1fa6046c34e88fb082e3a1c6f1418981962bf40bcc40101b9032e01d8b0d1f9202a205ec41f249a32e2054cb3301522ca40bc808b017a11fca5d40bd817a2cc401d8b0d01522ca4599817906da2cac0658c3b011619bc33d90f5119a08fc5178cf50c4a2b5c27284df183e2c6c0c48ac107464e54a819282831306cc83b8963008a4bac20e910d1151032e57e80cb158205e4599845501522ca405e8b31119a00ec586808b2976090c23f86251d5a19bc46d8d7707c21a448a18eb0819705e4599845501522ca405e8b31119a08fc06583a307c2474c1c088db01a219bc0da808b1c7105e60bc8aeb017a2cc411f803b161a28bc1f388d9025a163461d417995d600ec586817901522ca405e8b3101162ccc57e8aa3165606241f091d311b6139c4ca418981162bac01d8a2f069e0d4c0ff8ad703120eca121c47f0e2631ea0c4c161163618e485f40bd81522ca405e8afd031245ac1218283918e10dc27389b084b71bac37288c3202a540c1d18aa4848702a459480bd15fa06248b5857907c22ccc01d8b0d145e090c5608399025a2bac76494ba848702a459480bd15fa06245dc916a825b0cdc20c8cfb078a0f1c23b847505560294096418996660624560855b15ae00ec58680dd15d629ac59588cb0dca3b2446441899be62cbc01d8b0d03122b5c0ff95c11a462baa0c4c03b161a06cc51793571fd2105c20c8e0515d61b348ad88cd219d02f60548b29080202f208fc2111f81032e46683a308aa37846388f57070102a637c808b0152032c08f8ad70efa090c066825b07c206241a98b2b03c6080c836868f1a7d096e12180cd011602a4598811f15ae1be45998a2f11b6236433787db14f61fbcb568625165e2c6c87288590a7e1f545958d5502c23c3c575424380762c3404580a9166208fc08f8ad701961be45998a2f158206cc975825b11b623647f48a6f08ee19bc33e867b0fb629ec5978303060a255c5c8885912de028402282431636388c7ce86251d1601fc37d8d0884b700ec586808b01522cc411f811f15ae06cc975877d019628bc1f083ef03122cac369825b0cde19ec46a895717be1bfc4e581e305060d4c7ff84d284b706cc9758dbf1aee5984367895700be16ac4b789e51d6e178a08fc08b01522cc411f803b161a28bc08f8b2b0ec61b4c12d8dbf19fa235c46d88df0ff20f841f789571a2a017c4b789f513ca0a1456081b31aee028436784a10b56145c143c0eb10a231e2142c0cd2941096e04580a91662047c595803b161a08f411f866f0cfa19ec12d84cb0506189405d80cd158206cc08092eb0041096e95287ef0ff6096a141c50f01162f8212dca2f0cfa19ec5c889a70ec600ec58686d3047a08fc952870311aa078c6838d310e99047e04580a916622ccc465811f0ef6062659988cb011602a459886f9173e24f42ed839516a6350208fc23d047e022c37c803b161a28bc58d811b158206cc9758b9f0bb619f433d8957004225bc05040cb8df22ccc0658c1f0ec6293c56b8b2b0de21cf2065c6f9011602a40658a7b165a070c598823f166600ec5868a2f11ae030c337867d26463d3c94092cb11b2132c15c8afd0c4a3ef406681b5047a) (q (ReplayFast.packedGroup 6 0xbde51b8b43166a19cc2fc869311ae236c3fd87f907de345402a864920ba3d9a16dcef70b3a188a14dcb430ce65a0a137cd77159630ec55d41f78cb61d4a0edc0c510b21bb43e988cb03ee076c30541f7818a14fc3768cc30353445c4a140c582c611ac0018807018a07dc46581a91146163c32c8749179507de0628ee1029a1f6c0e5816308d602dc001803b03ee09bc74a8b07167631445a18acb009617e43b186d3254a35dc5708bdf118219c419f8287a17a01a2137c003007602dc0e587db018a3b840fb8e95029a2c1c59d8c5116864a942fc87630da62f7c46081e3067e376485e956b13d6034403483a301922b8475c816b06a907de74a8b070bf209ba0d0c8c11a022e943008b8b233103164028ee1018a1bd48e9836a818b3b840a687db0396058c05b8003007603140d08e9514862cec6288af516864a942fc838d0da61d8c7f18bdf118213e40e4833b171637644f5835d21e234520d0c859119a26fc30540c590b2000c01d88cb183606843a984eb018a35a448f86911d99031642c80031196306c0d0858f179e1d4c2758ee100765d0409a80c7018a02e406888e68343232c42c8791114616bc48b8da3123206842e28bcf19a5058e0e5816283db43349c341cb900624840e58859201a23ac801916b03da164c82441a9919607da0b1c163016e2c3c0d4800314ea2c5c1da803b144e13bc143416382c606a2143ce951cea0a1c46d42419d2a1fe402a416390b23014461972f088a3e9405b8c2903a617340b18ee0835306a405b8003007609045118b0715fe1a4c74a8e7518160a1e3fc8f528483000c01d85f903ba216445280b7000600ec1378693048109be5a18af51cd62cea120c859000600ec33986491c56302c1df88c083bb249442c88cb0d661cdc9c286b88353220c05b81a91622000c57c8b170076302c58b83e9000629d405b8b0f144e00ec74a87db0ff214fc2a681dd066e090445d8fce8483387c32688c10dae3daa0eec00300762b9c70185f509de19120d4c00314ea2c5c587803b0bf21d8c3698af9144e000c01d88f30f4e236c46b83eb07d21fe44608e1f1a2a0cfc1df89f5171619342568551050d05c6075885082971b5c36c86b4823b13d47f140f5866e447a05bc0f5023a02dc14d8859100202a437387d10296116400885bb27e6241c62c414b81ea02dc42c880101521b9c3e886e107b2474c2c982da823b02dc42c880101521b9c3e886e1185103d60d486e710b220043e880b7000604743ca8df901ea14443918591029609bc4929127289a3e64039414b8dce216440087d1000602dc07a85110e4612e408e87950f1206a42a6803b27b21a4c12040f58dce216440087d1000602dc08e879501ea18ec0d4808905ee0bb425c891f02e223141f9411d90021b9c08e40f58dce216440087d1016e000c07a8795023b1c7c67790ae81eb1b9c42c88010fa202dc6fc80f511660bb4288871e81eb1b9c42c88010fa237e40d480b70f2e014c0a5826f124a2294aa9844f224e513445a8511053e121c39180f5023a186c08a414b90b21b9c40087d1029637e42a680b727e624840ee8241800600ec8d18231800600ec2fc86732ad507760018693007506a6373885910021f4405b80030b8a433425c8d288297232c3bf87890cb502de400824080d702dc22a88cd0006052c04281dd070a01ac17a823107ae0f7c0d48165028907760a580030112115417c89408297000c0a580d10c19052e30a8455119a0e1405b800303ba20841e981db02960f7c0cd8ca9112e219a1e9c8cd03ba11541c08385046a3b641e983d711920d1491891d283bb233422a8385016e123446481dd2d2608d439f86ef0e961d840588ca9255a16fc2fb8eeb2e1e22ca246c8cd08aa0e1410280b7000600ec1e9823503b6052c1ef819b195220b472392fd0e622ff45a143d388aa09ae52d80c6816f11544668613070a09ac759915118e20bd476c81d707a608d4372893d0e4612ec05b43d38c26185217ec6db00a909ae22a88cd0c260e1413581db05ea0f4cb49426b919a1154309838105fa191c16988270b3e09ac2468343188509ae0018455119a0bf41ef826b029605940a280b1016e191c16988270b3e5bd4312464785fa184c3238655091b233422a8381070a1d0c2d7848d0b8d195630982fd08aa23343238d7d07be0e041c2800304d6052c11a808924721234497464788aa2334309838107420bf422a83df119a184c1c286470caa09ac5c286b91951195622a88cd0c260e0437283430e3d191e22a88cd0006021c044814b046a21cc372973519510bf622a83df02ca184c411861505f917666e785a285fb233422a83850caa191c17e85d88cab233422a83df070a000c37581d50296066c7c9871e8c8f233411a885f0efe1e2465485c927b64ab230ac8cd25b50be617c85d88c270344001860d9bb200ea2f8c0d10bdb1a442f1c0031bda00ea2ecd0cd1951052e1eb814b07bd17363e986e10fa1171e4978918801b24bc00645af919a486a2d5c96913fd16561cc8acc8b171ffc4bc404b847a220c5658b170732000c01d85f90ffe31446bb86750ce2399c6f386cd09d6156c5a18cff0bc6278c4f2896d12a2012c050455b90be1aba2abc003007619143248e4725fa230461a8555162635dc5634555815615542a78fb68aa70a1499645398452) (ReplayFast.packedGroup 6 0xe1c27b85f9064a530c06388d30d26376406880b90242145c5d48add16262b1c35e909b265608745078d168a2f0c9446987dd0fc61f843248b0f15862b643bb8675043a345a27bd4c3168e2ce458a8a73159217e46f387e90fce06cc50789450d9a399c4b882b70a2e0282262c04b05973b24788426b8d2610ea025c303119a13140258c3112362464a3b88731e222824135404baee6105c225825910e631bc2e485bf1ab2448443987270fb651dc45a855b065a012c16580dc898b0c0c03588cd09b6131412c84f70a32427ca3b802d16760f7c5a48b07148622b459287e90fce379c7e785f90d2613b419f833d1716428c68a451989ee116c225841700d61c9c02585191e2114765db87892d8e42c228cc7db0a32031c11881f926c24d3a05ac0ef016a0e0a28cc22f018d13de22584170e4e1b9417d804b805a2b2c5218b1700d62c1c5a4947711062cec26d88f30bf2012c7be926515c2387c1b642fb8de21bbc1d1950326fe0bea262c30300d6233426d84c50dca1bbc3789477005a2cec04f8883124a217c5a48b0714861fa43f3891f0bf21a4c70f90a30bda18c41ba848300be034427b90d313ca0e041d1858a898b0c0c4668e5f0989118e2318aca898b4eb403587db119a232492180c7123e3e1442f9477224a08c40fc905926c24d32181c7db0a7e21a4376800306c216bc22a85cd188e0c0a1b0c6ed10d21f4c29f88cd09b62324262836104b21bdc2b889d124850d86376853f119a5cb43054303925e1f345be8c7e81bf17e44c3898b12be12c431990bd01bd03962d485f909fa275c4bd830301c90c562f08f0120a220cc5cb40918ce20242148c7e30fc206c41488b9111f90c163c08c9d035636cc33785e11e02136c7fa88f31bce13c401b8fa91f820bac3d94169860a05a20b9c58303561b1c3628b6f0c8a266c0b94249907620e43b1828b12be272412492a50fe6221418a41a186c223043008d010ec60d8c10a8b8b138e06845ef87030fe2294426981b10cea2f0a0d0c363042a482c0d044f3918217e426d44858db6210c604411d8ede0472019c5e122b622344488309006613cc29c86991c02253428c84850366435cb4345198d9e4bfc048c6751f4500ce2f088910612372c8ad851d0a32435c0488c9d0d9e1a6434a8675006514e62f086cd1fea1212206c5f908190bee37282fa88a31e3c36e88cf07060dfc961836f033a1b943778daf00224f1c1a784510a5214e440c94808dbb233c378822f1ea114e61d0882b0a7214a48be80731052104c55940958d6202520a5c8bb0295175e19b85d68d7f4daca7146bda6ce437a35bd36b23e10b5645e82d48cdb1e34336463d919a42820efc07103bd173605485cc85bf3b2416f4379924244521b7c36f06f1096e374825a803318f400c40178c7a005a35ac63d1311051631e81448aef18f42bb45758c7a15d22b8c63d0ae1051e31e81468cd718f435b403b8cd600ea333c667007505060a0803a826f04dc01d46538ca600ea2b4c56900751a06340803a8d0b1a1401d46898d1200ea099c133007504e609c803a827f04fc01d46638cc600ea341c6830075158e2b1803a8d0f1a1c01d456d8ada00ea2afc55f007515be2b7803a8acf159c01d46b394fe00ea301c6030075052e45e814a8baf22fc2eb46af8036285234dc08914c902be9b580ae8d1f19cc61d44579242115a336cf2118f919963cd89da8cb70fa46b9465591c22a2226ac8cf09a9191e3c78b928c2b3e3469b42df886e0b7a309c787205518361cd8bd087170e2c77e45f7875a35fa2eac795150117162528e9c8b3b1e1c812458f98c628f206ccb6101b115ee2cc8c3c8aa700947de455180e25de2223c4471b9912e63c78f04894f1b9479f448d8f2630021d2c793074909a64928268808323140204487873e516a236c6e51701113e1d0899e87e7233c6e243df90c21afa180c79306010f561d0921e87a71bb4ba643cf875e11b21b5c29d0dc109de42f907484df203425342318dd61efa01fc003007d03160688dec809b01343c980c4844b199401d41db8f264dfc06282251731072e336803a82c71dbc27a90fb20d2212c4268976818b08a42ea827721223a1a05bc7690e6102769738b4c80cf06cc1cc86cd244e11ea001c1db018a072c0b180b710b2000c01d87a704621bcc91487d10a9a12fc1378673000611ac01d888314862d0c7058067077e1e6c04e426f8006347c01d4231800600ec05b81cb02c6076c17b80c510b2220c137836b019a226408d82851a620f541f081e30462236c7054231800619bc11886251f7e132c603436b800600ec42c81cb016e058c06281db05ee220c137846b06d619cc1df436989f22a845b9842106d10efe001803b0bf231440258a7086d70dac628962486d71a4c6bb8a1715860906369824086ab17e4181d05d0c9109be001803b05ee1e9c97e8c3504de19cc033417189f205c4031406797de17e459d8ae10cea19c46f38dd90da60e5c27c88c1014e286403381871a263e9a137d2fd186a000c01d82f704de2cec6288ae10d961b4c2fc8de717f63764b0986c9072e06c4322864909f202942bd8a1884df11ac001803b11b60f841aa826f015201fc909830306a509be349826e85b7031c03f82da86ab033406e85531aaa1f4c3ea88c70dea0f3c10185610d1e0be631296ad09d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c641cb8ae28f73231447447b389c240ca334c79917720c941ac8f0f019a0e1c70481d90d16078c0bc806f0f4a1b743d986252976132c2c8802b125a1d1c50680171c8e19a43818c9916691ece1ac8799177203341c38e090f4a1b741928f0f00e24c646aa81e300de2314301837f082e309c01582590f662dfc6d547b39c8e00243809027283d1e661ac838722d603741a7834d019e01cc0fd88168f17033c632474b918a1d2a3b3c8cd0e9652ea3a6c34f27ae18923a5c0c7113203be11080ee8bc7158c03f4359a6d61d341c3874b06b21d4c3b385e316311dfe20890a88ec3178470b86cd0cde069431281150996268a1acc76126d62d743a683870e96046c07b84690ece2c3c58c8a2715ce2c2c57c84db27be038c07083591f9e17e41798f072146260c64e4767a6d62d743a6811b08d20e3457b8ae9143e136c9ef8e1b1fea0bcc8fd96e906291d869b583870e961d4e4798a9711f61d36277838d17891d2e200924a8e8f180c34196ad125a4ac49b1859f28cd1d0e369883918111cfe0c592f08e7b08bc07747398d322dba39bc4d921051cce87286248b2715b411245778b2615da17fc0cf176e1e3470784e709be01cc03f822305fd09ce13882730f360142398d35500fd1cbe37a86f317551cb69aa80c68e4b159c3eb45cd8b9a2dea391c3f50d5e003c5fc8011027e0f62390c1390e1a3e0c0a0470f9e621f42386c56f0de61f42378c6f11c491c2e2b395ee8e131bcc0a083dc87a71abc2b390d1007608940cd83d28e0b15b45fc46fb907e20f237bcef51ce620f447b46af8dda21ac35746e391ee281c36446d98dfe1c1c36c82b90aa50f4e008934907a51b862f08b97112620fc6df867d0cf62e3c15a88d889332fe424c46bd90ea5e1a0f7c6970ce607ba357c56d0fa109162fc8e130616314c939904f17ed03f63d3823d064a143c7798b3d022200aca3a87dd1aba102c52684cb03c634f4a2a8acd1f2e2bdc07e89eb0b8a39da07ed0c10d26036c3418625017646cc07e86c5048a224a34ac63919a1044e349811283fb1e642728b5f0d2a07f467c83348d2b1e6467c84e520a62d7c23f862501825bd2344ca6d169d1a1e5fc83d88cff0504333463387465afa2f6c30b0b71172e2a485cb25250c76160831d08cd14763cb851c8b7b16d43ab45a99c5e5b1c9f74169976e1b944658789204609dc42f871d03f24f84119877f02d25ccc45985211fe112260b68a850f1214e42d483f9204616f42218441103e16d476f93971cde122445745bd8f12408c76885390dca0f6409a8ce08b530fe481187890dca10fc467908f0d5e075c1ed813b026a207cba880730efe16f43e1455b84fa473229cc6e909be1c72299c603195914760ff8cc104861c92262c689098914660a080b88a2f050401d4513842e01fa286c6971d21141682b9061009e0e7c374847f0e164a3c299848f0c7615142e5850c89ef153411244c58d0e01ca24fc3dd2d4a075a241c08503ae163a22dcb6f13361b545e08955000e12b488587390ece2e6a22bcf6511f10db6112955b00750c0680c8e452bca199a165c59128c10996866866684ab06c40d588a8839f100449f4125a146049433f4063805a018c9ef8b3a80c700b43ed80630596073c9ef8b4900d6233426d80dd1e1e033416781e304ca09a43c289251e264c6412a8dd3251509968c88e0b267218e41324063805a018c165c763039f4f7c5a14063805a30d403181879ed2136a031c06327be2b2a031c8830fb6136c3498dd91bce03540c387e70fd2073c5a180631621073e3498a0f1a2a17e401784fb09f22fd46ad88451716073c993418796922c4c031c78b1a9500260098e470fb6136c5ab947717d20b2c22b85f90d26116c0048387074237646f394c300c61f743f987f106020db459f8ac7030e399c27c811280c7379c6ec869316ae391c5418b37166a2b0c03187e30fc213ec85c445b874600265ab8e47119a136c6ec80d100020e0c1c0820504b211542d2800915064012004cde71bb21a4c2fc87dd0fe61fc44608b3f1606029c27c8e1f2146002424144578fb651dc5f482cb00262d5c46684db168e28fc5398b41167217e43f387e906f20e8c6f38dd909f203441c18381040a115461f8b050f52387c2414379959211ac1cc84f686db2ea43ee830383662b22180c7dd158e4d5c56e42cb962a42ec589416990e605a43bf42bf893e2b7c3c38b2282d317242de93b10a39012e349845680270c0c39387db06ae136c479804b0a2e105c225825908b611542d2801306f22d1c51f8b1514e62c142fc82cb16721b543f487e708ae2c8c180832515be23041cb833f067a0afc1b690311bb205a423a44578daa17e44608e1f067e428c869837509050de628b83030096233412c887308ba116c22587270fb6136c1bc8a3b1626115c5db933b0d262b7459083970609115e22a8b0304b221cc2258b131476105c39384db166e1dd43f987f10bf21a4c8518dd91bce2e4406884eb12964ea46ac8add072e4d5c1828ac700920e8c6c3850486f3136c1bc80a327510de63ee85170896105c2628b0f15b24d5c56185132059004e1bc892108ae004c196451780960c0c3ed88cd0a2e1bc4117978506fe490c0c68f8511e2365c1a1936103c1145e02587db060613145f493ad0e66233426d80c711921bbc17d846d16a6) (ReplayFast.packedGroup 6 0x416734868d141a24b44088d7900fe041404386f30c3a0634341866f0d26053c701850b099215348d1414f8d0619ac734868d141a24b408281c1086e0cf407884610032068a082c6f31b7a3e048b4856b051e004200ac041086e053c9ef8015019a39a43bf80dd0d1617cc0c6868d0d0619bc13a840511965e140668105249510169988e172c45041649e8d6f0dde0414160c17b017109d62a88ead24fa35a422c890b121a05142bb8deb0b9d00560208437029e4f7c18d818d0cde09d4160800929f20d4c0f1870115862c3c00a8b1c858309d4020814f27be10dc0c686830cde14b416043359ca606860d08cfa858318ec3e4862316ee4ef42024275808210dc0a793df1cd20aa40c686830cde08ec1ab8e1129762d4c22f8275260217e43498e1f0aad09d673481170c7a317c11a423b80824f7c02886830cde08ec13587c884774f7c21b818d0d1a39a4341811718be019403f8335265a1e7411d827505820f74944819388b205120a7c041086e39a4341866f029e033406e8193152e153e613835596962cf457b87ad1611064e2a8817b8242326a0a7c0411cd210dc341866f032638444b0814f099618741a981e3196a2ea499c84ae829f01040c6810d008210dc734819305520634341866f028e530c1ab85c508be1a4c36585f91bb22ea40bd8fcd06aa1914324854f0aaa053c4a28e1f24c117164678b5311910c761a981f5063914b621b868b1cd2045c2964193808210dc3458e6903261874274801b063b0c741a9452da5ba0c760fd921283270104341831d013218ec028818d0c46064c12c431d8d2617e43e34259952e309c29681cf84ba2bda0c9cb53031a23248748e69022e0c74032807f265a1e4413a87510e9e381c26440998f8a00aa020c0991a1a424c47880cf0976073c26d8099212623c440187db141a096495885f5018e064c44c81d503c61e94020845f0d26379c4d68e5126822c7c7ed8b1084b3026484988f10fb6200c18d8147039e31ac26d87a70996096422f92a5163e2c445a086930609117e58e802f1669096684988f1243212dc8728259135d073e04c817991e2200c4968a0c813305e447881cf01ba4f7c2348051119a1f6c26d85c50bea031c3f1879d08be113c3498de72dda394404c94ef26811f8e063801b118e422411787a5074202d22e2cd6329750a063208280839f073c0bc88f10fb64f7c234831b09b6171406687e5256223140638899268e24fc3d2931903c6371c3f147e58b3e023a2e2c7db063631ac25d87c901761adc35f834109964ac42fa87fd0d26379c3e396ed13d6428c3938fcd0b8a0cdc8288ae686830c6c7a786932dd9073e0bc88f10fb64f7c234831b028e0d0414281cf04b2078c3f1ce471c510d0618d87db09b612ec05d86bf068253e493892b086830c6c63583b50bea031c0e18dd90d265bb436a8f4f0e02230485e81e3014e2e2c9968341130e08f48ef835d1e1a482c55e47e18d2e532a0f3c1e70e011f0e65c903911ed1e2e3f087e282f323c43e188ed02f2037425d878b12591f8e5898a1316291f863538c271972550c5098b048faf512470947cd919e5e123e4cd2116091f1635395088f873c0c16f44e395ee28b4566417980de23b447887db02f22cf45938b4b0daa1dec38081e30f8505e603788f111da24b463280cf0976228c3ed8179118a031c7a4889903c607544b08dc71c8e1c04760417980de23c4476892d18ca033c25d881b02f112ee31d84ba80df138c037892c8f8724b47a48c648f7b3c943124799819a1eca3a6c7d92e5a15c2141d16b1d9220742738283188a189217ac63d22a2115475982f51db112ee073862109764862251cd0d019e19821acc56706d906fe29f886903ed04d67a18f2506a501ee2008d9715363434408880f077a06fc06783b302ea4b740f880c7026a3dfc03d433d900635e450688e51cd254d4996806524250cd690b833196a624f212cc8cb019a4f7c0e7828503be4c643d28dc7040505e606692950c4a486400d89ef04065812037c813086e3b24a3082df066a23c4037807106923e220a3c38706b21e64037868b028e205c0e0823d0e960cc426d93df119a52ec368833502f209c40778b5300fe143c2518f4326ce002412f845504b211742d28f91070608143a68399144e2c545878af9162216447e7833d09de18123a6cb5715922e34989425f919a0e047c8825f033e247a296cc2715990cc629683308b0b36f4951452d828e205c3cc868b00de0d6420085850a5723b4632892c86630e1c1ac8147102e1e64345874b02f209c4270861f00de070403887bd082e1d341be93d11eaa088403f87c32102132449683310a5614b47e388ec8f8701bc2b1855d003219ac0d180108e9b01bc0688d330e9a0db42af8a090ccd1f06743937f16a61e4c1b747bd8f7a0e643dfc4ef11f62c623decc5715991d362c883990cd32aec65d8acc8b2313bc6f642718e961a2c028863b2562225409184e7044207c4077844f04e2233c3ce88ab26c505e63a687ca828f1e64345806f06b20e1c78780cd02f20374334874b03e218942c884dd2a0602e452e811504a643841be88cd2a1a11940a386b9044919a63cc868b019a1ecc1ac8f0f03c62ee40bc8071070e4c644b0866927be20643dc8625099616443de87bf161e4ce43b58b128f7f0e5c7e48ad08f7b)) (q (ReplayFast.packedGroup 6 0x15343ea918d0586230c09a401980f610dc73480190639010e12e8aba8033008403d8a0d11c235e434681c1086e1a2c7348683002a051c05d861900fe1bcc04793df2d56027c05a80190de603c4a6186bf0f9202cc35b81c70da61f4425f8f3b008602bc2268337066902d654d88711965027e37988cb10d2140467491690eba1e4c39d408f804201ec50688e11af2053c03f407b804223c468690930fb6203c40180cf00de01ec4668353069e3d0c0f183a1064a3554664915118d6023c04c89ad15862c3c59c8ad9043a2bfa04ccb1116822c0456d821d1589023e37a84db10d21d3203dc06f0042343406788f110061f6c8498015028e01ec25180991c46189418384cb06a62e840f18b570e0e28cc56184bd166a036c069406f82f20082032d72d2131008600a814700ca136c9ef84690042033406e8639023624fc0f1806f0cde39a40c682a903ea53e431184cb09b2027c192870314662c3c59b8aed16722b64a1d85f919361a4c1238bbf0c8a08241ba406f819a1e6404788f08043019423493df09b60084037800906a60d3c0f183a1064a02d4337818d29f21c045618b87161d02d6032846927be01bc010834f07420c941a981e3001223b447881df1992209498c81d90b3e189c05a8e4701bf1c04b6d40b5919a136c78e890b0146296a037c02100ca11a49ef8015051e0264478806f0c49026633080c680df138418e8824804301942348015004239a4345818d0c3a186403793df1c2252ec0278b53034501be03280211cd20aa40c680bb08d24f7c26d80150a1e051c72e83311c8e2d5ca6186bf089a094404c87010dfe02d40f1810f00dd02d63e480b31ffa20bc13c406f9cd20aa433780cf022e01bc03f40998fba0de2037c4db0e021bfc037841708b20ddc0a281e907ba263413e89cd05621eea037c17b07b1008603288f10fb611a49ef801500de0bd404c8e4716ae02d4027879f2db61bfc01084cb0c1e45ba010c06527be1f6c03782f5013211a45ab8c6b1c8e136c37f8021157a2c542778b110b222b4c018821913d642f4531811280431f6c032846900de0bd404c8e4727be2d5c0a386ff09962334464879f009e136c00a8021104a166c6f5854480432d5c3cf83570176143c154802120de391c5ab86ff18d6136c06f84db0bf21a4c2ab40df8ce219d402f89cf09a612946f3402180e20aa402784db0a1e006c6c285d10bde3db404380890b7e06cc7c8901b0d9e1b3408084170ce219d45399357004102d647882f5013223b49ef83a1233a1cc43b388252ada130c12f859b218502664668b532976031c00d822f016a0d1c0f082c7054643349af406f80ca1f6c05d846927be02641d983250d7e01bc7238f1e80df2d4c04c804f00ca11a49ef8015265a24f4168860f00de2094275859b1e790266032801508d239749ef850f028e08f404c80bb0fb6136c7238b5718d61afc380844d04a2037c3e480b30d6e2e3419b81a081bf136c05d8e4716ae1f6c635844d04a21bfc08284171ad20ddc2d2920b03d226344e682b10f761ed417280de820b1f6c05d928907b209f416381210eb615e422682510f76326c3208a29020909465d98ac6820b19d42a982b31a4e1b1c0d98893159102664658b530f2624f4063806f04463bba037d0c71cb9019600a8065019a037431c8285127e01bc6aa81e301321a0c0c686230996030461381048183105c9448a968133019400a893f03c6033403782851aaa18e406e96ad0c4e180c26581051562309a032c0991cd21a0c337801500ca0304a7e830124fa24b416d95650f1e309c70988f50dc504165a58b3d1f1a4ce204cc01500ca0cf404c806f11da23c408289112cbe1f6c453881b04a20d4c1a781e30742332498c81d9080a132c8358e4725fa099c38086932bf9101602786250a8a43045224251880a188431284d90a460d4c1a783b303e209443ab88d11a75101606385c11e910cf600a806500de180c47688f1020a1884312892d0fb6228c44b84cb09b2148c1a981e3047604e409b81f103aa1d5c72392fd04ce1c04af6423b8076406433341a38f3e42d2032c01500ca01bc0d1866f0d0639a4345818d0c3a1864708804f04760c0419e95650f1e151c767433d834619bc34182db06032c645c38acc85b717e461386a7082e192409083d8847742d42e2879e8347033c082c301013324b44764065820a19bc3418065152e1a4c61381a280cb041434180990c3218740c6868b0cde005408b806500fe4cb43cd823b11a2232426185410ba246e2082c0cf020a2a5c16d830198ca23c216dcc57005508ee67487370bd215d2082c52b1b2d0106301836d0602187a00ac041020a4f7c00a8e69047603343bf80dd031a1a0c3378ba1080a0104734823b127e0b0c082801510220334341866f1536154443881210faa15342fc864c8477041400a80411cd220446bc8437047623347a1863b05b508ee11d8041086e0a3e18e8e688477010408280151cd220446bc818d00fe1bcca5d823a820b01047348015141a0aa421b868b0d1a1a0c3378147125a041406680dd04ea2a5c6138a47164e2c6459e8af716121a4c2fc9613066e3fd4851814b1f9d09d69b782950aa2163c04d81450ae21612082c015008204147348811086e0634345863b0c4635bc872953317ba0d4a082c015020a01020d1d6d30d95) (q (ReplayFast.packedGroup 6 0x548b5868b050600243cc801727be0c6c20083e100321e9c025808f09b61a4c0108419143e2ba401783048097051c00a83e122d61a2c14180090f32005c9ef831b08ee11d42008019101e1e9c26d8579036206ac6f3802100963fbc184830f00ce5bdc2788b1c80cf136c6f384eb1bb21a4c2fc80cd1c3e019c9588627118a226418380010eda31840708bb10e21019e26590e50ed626bc46e8e50809713acba581b52681008626d869314462c145728afb17620c1200cc79909b6033400c84bd011e131c49d84cb2562189c2fa83071f9a0d746ec40198f320c6c23b847509b615e43498dd91bce06c40d5804b004228cc58e8b39166e13c400c402189b617e42bc8067118a226400095a5066e230401083c480cf4a54183833729f22302025c1ab0636288c5828b0315fe2bec526801985220c5200bc01522d61a2c004879901ee0a0c2088401002e2c6457c8b0b09de315c7388cd51cfe058c20b8f0f07462c4446793ad2635005e00a916b0d1600243cc80cd0506104420083e1028e005c78783a300962834407892d0032019c20b80a31eaa0e045ee88c50e65019e6138477164e06940178dd9168a03444158b5a8097051c00a916b0d160a0c0048799002e3c3c0f183a30af21004033804b082e1a4c2fc8dd901a20e0446787e1168a33fc593404b984e291c59e8b09164e2d2c025877b0daa5992033c009002e0e8c787801522d61a2c3cc80cd0826100430187470c4a2064165823b044a297469990cd1cc204541be825300a5005e00a916b0d160a0c2bc841108020f840a38a97002e28344968019184e11d45238b3d15ee2c2419b9107078a17e4349812511820086155814a8033203c34586030ace089401d90cd033636f49c34017802a100454b916b0d160a0c2a7801522d61a2c00480cd0af210041f081470c061d1c3128819059608943488e7f148e2bdc0968b0880130054010801927be136c8b5868b050615e42008017144e2c3c55e8af909de2c543ba85f91c3e428c6f38dd900620024407836116221b4c5f7802f09f2044c3f986048013136c0188b0f0bf2387c58a8775144e002458987fd0daa24ec23e90bd106a036200bc0150042006420981c1119a4f7c26d916b0d160a0c200806709c201bc506880f1e861ef41b088c7018e030400b8de71bb213ac06882d9038e26f2037c015004200648b5868b05064f7c03380b300de143c26d8357001202440be846f060612bc5d481b31126223c49d8dd90d8a1b1c4178de7217a0392048c147002a45ac00c84db00ce01bca61850f0af20f8423d82dd0bf21cfc3498cb51cce1b340488c1281670c942468b5680df00541f0916b0d160a0c00c93df00424b9403384e1119a15e40a38fef00de3d0c3de88c7016603061d08766815f17e446080998392154a033c0150042006446693df09b645ac345828308020f840a3831b0c762254a6180670f4a1ddc05784170182203c37a81bf013200bc55f8b231fd22b52060c8cd09b600241a084cb01ce0d1469540af815e3fbc059d153156d019e1d08270803300548b5868b050610040698019144e2c3c58c8abd15f213bc6138433086217e470f8c4f16de379c6ec80d501b23c1c25680fb11810066069801522d60064287868b050615e420083e1028e030433480670f4e2834059892d1612220c20d90310bf21a4c0d98e6718261b32033c067167a2c245a5802b0daa17e484086931182153407dc3c30c9d019e70995650f1620b447a878f1032019a069c01522d6006427080210d160a0c20083e1028e180c31280bb068a0db42b3856300fe070c3e680d3163203c658995c31621034e06984172986559459e8acd16122d2c1fe841b206206cc3b180fb01a203541be8aa1040a55ea069c4772aca5b42062c7e903cd0066010801522d61a2c2bc840107c2051c31d88950386006406287a701a62c2c58c8abd15f213bc61384310bf2376462790d301b1034e060866901a602ce70980b30b6e3b3a062c0f11632031461340f18386030433480c501a72c24593841b0d26379c6ec90d309e20362062c4171c26559447a80c514b503066a6866880331a2c301801906b21882059c429084e107c5b7899b1bde0354682409f89e21a947664021802a45ac34582830af210041f081470042136c9ef80b50166544c04781b3298611ec04f8bc51aee17e40188e67012102d62268ae681674b94a61847508ee0c3c0d981ab036212bc55c8dd902962a1c2fc96b6815f4b9458a409f8832010a037d4c300dd023ea428b0480df11d423b830f06122ea42578a4d04a901062718b18804300542008a9707c2315c58c91531599006630180410c41005600a8019019a18e41a9806f004219bc734818d03ea188c26c84db00f7376406882c08043008400c80cd05be0054142806f27be0c94479835303c618e406e87a7028e5ab447886270bea1f6c2658707161e2bb459c8ad928760a9c6b38247209e0ba408f406f80320a1401080cd05be0d4c6aa80dd141a030403786831cd21a3434588e1125a09d41158c2716a900660108a0d002a01ec734868b031a10dc47080191c22380c027808f27be2334a5d879f026a0b0c057809f05b2185c2a4409f9b36170c04f40af8bde324c04fc86f0fa9023e03d8021031a39a450688e10d0619bc49683010bf21a9c7098645105a) (ReplayFast.packedGroup 6 0xc9426d8c6b02ca17e434987c71bb2428c6a880db1551050e00481bb073e2fa44408e6905a20b340c6840b124649540a188cb2f0a40bc6698b5306a50926004801d075606ee0048be9110212cc32a402994fa2afa00ec469003a2d3c59e8029001221dc0f1839f24c6102c06e80cf1aba2d2c3978b7f1a1a39a48ce82c301fb0b246d481908053007459e824915c62d3c3ba8009081606ec341860311e21f6c01487271a7a2b3414a80fd16960ba44dc8352852b2b8c5a78b270bc22f842ce4249803a06ec004840b0d06340c47887db005106ee00e8af704920974566417b8ffa05ec44740d982da18ea00ec469003902b612e8af0803b0024056851501b22ce40568009073e00740dd8295168e3f342fa8a732afa0b1e2368cac852b0364056800910ee06ec1cf801d24c6102c59c82dd16821b4c46085f905d106ee056800910ee07c42058e1101b2078c9318b3905ea2d044d687db13f50366004840b015a03740dd914f037602b4004887703c60c0c056800910ee078c0dd82951aaa0b1c180832524c602ec1cf840b119e357451d8ac715ba1a7424988fb2e4646d41858e71082e3bec4af95eb1b420e0406c9399045e4f1c35981910ad21cda14ac1bb229e02b4004887703e206ec0f19263052a0c0e6ae8ebf167d0c066ae8b02852b233c9d693a911fe08a420b8daf19ba508a0ddc0ad001221dc205829503760c0416e8e0c86030a540dd80ad001221dc93181f105ea383214ac0ad0a2a002212fc9011bed06ee3ba80ad001221dc931840b04be06ec16e8c35222639c48da8b6f052a0ba6004840b019e1a0c68642dd873e0b7448081912bd64e6216ec6ed1aaa36a40328cc88377097c1da8775001202b4931839f10ee07c417a8c35222639c48da8b6f052a002420581bb05ba1cc212fc0ad001221dc0f1840b04be355416382e9160226b441b87db1c261a0c47842e9815a002443b8d55058e0ba455d42c7801210fc8ea425f801221dc0f19263081638440f882f5058e2c0441b8e13135a1f6c12f42f5a75a4ea4224877885d346d462b80ad06ae0024235869d061610e401882e78c06380a16ec6030d0613642b782d986da189214ad113236a39c44af87751c261a5c41b80d9158902b60568249998a00220baca95193902b616c80ad13220a4416c80ad21c646d434b82dd15e22b94784824913363bea056c2d905220b6405680b395da335457f40ad85ba02cc16c8ae5236a39c48898b6f12be2ae450f8009064a102c7858bc501b21a0c30188f11a1a1f6c067834f0c4a125426581750dfe0a5409088bb117a419c06a80ac81b3283c2fc8dd914a2387c06a80d9217a0a5216ec0b31f2e0b6477a8c57236a39cc2178b6f14462b4455d869d1cee35ac31685fb0bfa0b7216cc0b31f2e0b1c16c8af3168e2b2456f8e73147e315c21a8a7311ee39dc6b5884705cb18b42fd85fd08e50b66163800905b22bb416f8af085b30b1c16c914e85bf3c2441884170ab62f3216cc0b3058e002416c8c57082e2dec8e68d5523a2033c16f86910d2e43043418a4904490b7e7cb8d6114762b1cab98e770bf617f431686f705bb082449a42d995ba3584418972912761f748da8697172e1eaa165caf304ba2b22163c7b100110b060188438856715bc0e541b78b26199c09f8010816702cc0db82ab8d3a438a0dbc1b70d060aaa158cf73017104063018100836f02cc0db42ab8012102c1d5872f0e5a340c46886bb0c1506de0048e13184e23d4ae38d030d16020a059c00907f60eac3d88bd507e2402c39681b71cd202cc24f848300fe3e64681814528920a8e6198224852b3c1c37f429195e629ccad0428f85ce184a0d1d1ed1bca2de47ef86fb01c218ac0d142838d4e438a13cc4ff001109d634c89130d9505ee76a8fc0825305ec24f4117866e045c1c483c702521bf2138ca972a49097e26288f0818b1b5406242558dba1aca129cd2d15d9011e4ea807708b626644cd899705c2476c023425181b64ba2124c93b238e5ca2115c02b2ac63bcc53987c31609087601590391a35039639f843d05d6039210cc763158507a614a832283cf158c2d141e1a35a3e1a0efc791047107661c68af683932ba43bd8aec838f11e496a847683831bb4467879304523d42055caa116de02ac4cd8c4c837b159c2d141b58d4e17b20d8cfa314a2223a0d5c29d1aad06962d5884e83473c1c46041a18dca1e341ea417d806a38020bcc6b30cfd05be5878b37167a2ce495b8aec82cb2c045818ad128ba2b920a7c9731a29051e3c69078824b00bc59341178836446a087c6d3006620ec2f0810f0e86045a08fc5c30ae1045e12a86cf0d9a19d45c88738822718c427c82490e7e06ac64f410f8fe224ca082c1b10cea32d2080c56f0e6d03ee00284ad0305039e872836c81cb0b9c80040d38ce25982059d56d2859028e37985650fa102462b3803b011f1c8409f8dbc80df1e44033c2230ead01361d4804c809705bc0b280218c4a439401d40198c06439c11240178c0605bc0b2801584761892004c01522d61044209868b05060024066801709b6006478783a3014623341c0838308ba4c640de8253022900660a3801522d61a2c14180090f32005c9ef831b09b603dc2bc84010032289c57c8b0b162a13bc57385f91bce17848518c9d066e244c2788a951f6a3b546e54019828e)))) (q (q (ReplayFast.packedGroup 6 0x46b435088a882af4bf461a902916022b945848ad115fe220c0ca8a35258239cc82a8e8f12be19f44f088db07c20fbc0ab815b15f234f455d860d094102f61f380bd18750cd68148af91602288c5728b0915fe1b4c3b195cb26ca39cc747814d0cfa236c2ed83e11dc20cd434cc3ab0e5e0d34041856717b91a3620b8da0811730d45808b0915fe2aec68c91eb1dae41547e981b31f1e257c045450d8ce614322e8c68d25fa30d41cf868b005a391c2ed868711b22cd459e8b3707d60fa49b2867b0ba11a3657c8b0116122b444ec8b030d171aec7a1807f29351a1e9918b3f1696572c31846839622289c5878af916321d8c33fcd910c6119865a78a4715ee38c4584459d9cc6198227bc6770cf234547b595a68067152401943f787ee3b72123c69109ed0576219923282b30c3402282471b6a236c0ac815d0c190a3e56486070bf21a9c01882f5189e19fa123d1b5008a16741238b910df62dbc47c9111051d091e35882468cff0c2c21c467595920bd4579430d8fee0c3446c82b9148117768878a5e8b3b1fd42ee88d70b121672335ced5238114ce37285328cd346d45b790f71721198693683031151195664d8dd91f7632d2327c8cd1b0201f4638464d9cb22bfa320c68109ce159c4de85a28c7b04442a684a311ed025625183c3012a0de20b1c69d15f6025604a81628c6343d473889c08c572cfc51d8af11642058456e45c5808a1712206c6930819015e40f80568b7b05b43c485392046141c2de461d82c22bda30bcfe10801184e580876f15f5183e2268c2680af233c02b44f791ae1ed433784f68c0b2c849508ac68bef1dc43b78ad48be7215c176427984f217be7f592bf1a2917b6339869703de008c74845e193b22ada0e5c08f039615b434345d19dce2fc22e7c4050b9e031c86093508b9f0624416885d11ee23e43488697082e06dc048808f24d5171e342807283031a745118b0115a223dc47d830b19220604373880128122bec04a81610871171633987651d29042634b86730212309a2e1c82d031117061e184a31bd210422d8c215051116ae13f80c31721166e342868100e516465b08a16827704ec05c4395ae5e0e52174c43f07ad077e42b86ed001e1f441748df903bd118e3398c9a80130024231409d801202721dfc009077d163e0048e0a85ef002417b429b80120a6a2c5c0092ad101ae004806a8b0b00242e3400d801200322bbc0090b1515d600489f08ae30024b7d456f801229a22b5c0090bed156e00490648aaf0024b18411180120442267c009099d025e00480968aab00248d4454f801251122a6c009126d152600489668a8f0024548426d801209b20dcc009037115060048a788a5b00245f3452b80121ffa291c00916d114560048c1c8a1700245b244ff801222b2271c00928a5131e004942a898b002495a44c380124de225fc0092d9512f6004919089670024a2344af8012322a251c0092869125600494a688fb0024ab5447b8012533a23ac009283511ce004947688d3002484a44618012563a22dc00925091136004954688930024a4044378012499221ac009185d10a60048f14882b002441344138012290a208c0091691102e0048928880b0024495440180122bd21fec009162d0fee004892e87f3002456543d580122d321e1c00916850ea60048b5086f300245924375801210521b3c00916750d8e004882086c30024570435d80122c1a1acc7fb18710d1e47b930311ad0d06301808f06820d16382803a8683024404783f907b10b7634b82dc867b015474a40918d02201404843358d2e39d2198c05f221e02544f2929c865b314c71e431d8c5a396a0e3c7631a3247ac36995cb063a443c2149305203e071a18ec7630da64d9468c89c100ee0fbc4d596a311b50c5619d833915410b061608c26861f34541ba897307a10c1600485f91bea2b2a0f9c85f124a07ca171c2e31d8a223a171c95b13fa3b545c78eb510a90b5e0048b3b11062d24a0d82d72e52358478482e30b6215f40c5907e848b309c34b85f9048a379a181c7f5257d0c0657682f58d4e477a0c2c6af03090ba617488ae84731f6c01686ed10ae1f4c3e882ed0f1e37e4b53823885db1f4c45088b105da0cb2174cdf90fa10b7674a86730fb61b8a161c5f90d4e384c6278c5306160692122c0fb048909e62fc82c30e7e309a10dcdbf0fde23640af8ef50eea1b8433d8e73043609e415c89c91d110b366df87ef11b2057c77a877524da19dc1668b9104361ab413c42cd9b7e19dc77a87ef0eea0ae415a92811706223c45d88bd0dae47b413c8e0113363c1c60185591b6e0d8c1b388f51f85086e5c88f9513260cdc2178207235a0ddc10d41e1885e47b40f042c3852a0aee7b28e12852b17e46138e1318a647f417581a484f32dbc37d8c672245023e09c8ee1011d092646b866f02f1091e83888fa81331c0c95282bb013106ee46788570dda06ec54f8f7a8377233c3c78659045e1acc7014179844a15bc0bc40d786561e446734093866e08449938ba527fa035c4218f6f012624d40f282468287050c59e418d8d42211c47b41659c8e39f200eccd515d900260048c2d0039009e45b80270bd200420a1caed1ec62bfa00ec249001200745f487db110219bc491846b04f228142598e6903760aa41cf8143131e391c0b28adf16822bcc78b8b0482cb) (ReplayFast.packedGroup 6 0xbf605e829b09b5017605680bd0006017405e84db0536530c1af868f05fa2c4a1afcb0305fb3a5406182fc80bb0174056853d017a136c14d835f19ae1716017962286bf233412d83a327da0c1e1d18f0f01ba03340fc85552506031c11ac62509be540a02ec53d015a02f400184db053601743398c0b1d2a17e43498dd90a16395c5fa864506be1ea461f405d8f2a096c1d18e2f2d8e49ec6b284bd00b902b605680bd0006136c11a8771146e103459f42358a7a2e2405e800309b6286c2068adc815b02b405e8003167e28dc20684da815b0c1c29e80bd000608d4a6180bd09b616c420680ac8b631034563404380862b92242c48527fa17122d5d4c316062aec57d8ad10186302c74a804502063d4a11ac9251712000c1cf88cd08961e1471b82051cf608d47fb927b105a1e546cf4307875a14f45c480bd0006136c2d88ccd19a20c1c31586db16da16aa2d8cb890f0a09a48668a591e1d16ae5728afb0bf204722d4c925073e233422587851e1e081471b8c3f105a39ec7fb453d883e02f223ecaff0857572c7ca441f800607b6016812d9d2a136a05ec0bd03da055a05ec12d022207b405e81ed025a27cc75f8a72825b07b4096841f168a2c2458c842b15ee2a5c19b8d0b29d62b3466b8ae288572c2458c83e7148e41845718771187619f4965903108562d2c9fe85ab17ca2dba215c7db0cfa19ec58c8a47080a220c37c87a70dce06247e29409105a4bac59386c321f9107e0f680bd025a07b42028d1b105a21040c4956283db07b41d4841f085610ce1e18e1d07a910ae0f6812d17120d841d4835d0786185c0f683a9083e1a5c09685050bf211f220fc1ed0c7a04b40f6835d07862e241b083a9079a185a0f6c1ed022207b40968b8915c6107c5848b4508562bdc19b85f9148e082c46087291bcd10ae0f68b45025a107c2828124883f107c0f68110883f07b4584812d083e2e245a28ae315ee084419b8a4729d610ac21691cb01c2365478b43bb9ec60cba18ecda719c107b618e81ed08d6315c21784310bda0eea218cbc52b8d0eee18e840b03da04b4036905f18ae10c4219860309ce1a04958907b2986079c3ed917b11b255f41f583e90cd229ca0f3c4e70c061a04312847f0c3e320c199853d03ce01fa18ec1ed025a0c742358c27085e0eec2c9ca1f0a190eee7098c2711ea0e7c7cc882320be15e427390570a0a4ac433788db07c20eec06e864b298616cc32d4505873e3e6482f84e710460fbca0485eb0a09163627384df0e32054a27dc82319c214e4375847f1dee18943898bda895723e45bc8ee704fe2bc218ec41f11a204b45c48d1b06e6210418e862b0dce128630188c8863b107c1b9812d171207b466694c3063a1b9c85944398b46178c312441f879a04b21f7c39f0f2a096c2d443cd873e180c7cc882320be139c3408625256211fca0443cb9b122b7a19ac5f7163e1e1c56d432f943e3d84579406d873e01b42048bc92a920cba18ecd1121ea39c482a8b6f12fe26642d595d506390cb63028adc863b53dc5679073066e10bc10383cd211616c20f6c12d03032c04235869d1b262c145c4818082a701fca62412d82a604b40abc35d07520ff42518cb8825b055c0a98b09025a2c620cac33f171504b659e8b450ec61b4cae592cb18763d7c33783e7148e302c09690f52062180c1ac8d1512ea065483b924f159a41a4b5684f5164d06564be86d308363a2c5b784fb17f631dc31b88bf126241cc0f6415782a6055c59a8b0f15fe28ccaaa8c15187606549658bf11a2616347e2415782a6055c05ecb01017a2c420abc7630da6572c61a863102ad065620f930482af054c3b186d32b9630d457c8fd32cb627020a9c15307860d741d483670da6055caaf840082af054c1b383c30ec61b4c1d4936501570d741d48e71078634441cf8f9906ce1d8c369841309461704ae1809d11ee3b8441681570bf23b3c4608e1f09f202aa0abc39f07de4dec04194570e5e3f620a9c19502a602cc59e4153832a055c5a28a4716122bdc3698763066e3c5c4608ae32b9617f42fc85fb063a08544988939130e26747788bdf25021f6c01687f90d3234541f088db02a636320abc46b032a055c7098c2711ea5674529832c83db07341e54157832a11ac0ab833503da0dce34e8dfe83db36443b18a530c6106560ca81ed167a11ac3538a33065b19cc74841ed873e3e640ca846b0c0628cc57f8b3d166a1a7468d882d10962134a2194d71dc239d47488e710cde19ecb7b82a900e6159c0f68224832b06541b98b4508d617b4196875f16ae4bf409e832b010617ac2bc869d1a3639d44168d911ce20c2c4598a8d100a412a196c39f26462cfc7388d911f3228dc34e8d1b21ea4b0462b830b1a2a2a3420b8669065a16dc5a089310c6e3b840e180d107de0df47aa808324050dce1b98763186a1b4c07ec39f26462d2c7cc81111dc24b0419e83ef26f6020ca2b807301ba1cbc6aa80fc87df180c340856706da12ac1a84373832a1d8c61a867e8663105c48088fb0d22164a0cac35708d640a45808b0911061b4c3b191eb2b96579c9b28a230d3a315c73a83310871056e2658f5a82af4bf461a815702b62d1457b837315c618543698337258243d451a8d8f174a2e442db8f6e82b74bf461a815b166a2b647f08aec82b7364433f8aef1bfe4b0487a8e71066e)) (q (ReplayFast.packedGroup 6 0x6c41418ccd09b60c5e16582b39d2a1fbc8238ac285231e4c46586ed10d21bc43054283891a1e14117839f0cb906c6019816d0522333414181b10fb6044c0198081064a31ac1b2845f0ce90a46019811303620d8c18b83a484ab0e7c12a8f10850706c4089846b006605b430183631c06333405941b185660ee4089803302da00b40d8829105060d92148c8cf073e0fcc06388c91d2e376a0d8c03302da0ee4089846b036202ce088842d05221dd405941b18c060acc019816d0772044c1cf83f3090e526ca44807f07c21cdca2a85690361121e47f80830abe13842f286810b45117e7b08468865f143408842b388be0acc1dc8113006605b41b2867508d20cbc7b085911fbd0d965238b09167a2d3c5668af70bf236fc18180db066e477c31a8679227e0d948778f1a88d32aec17a8ae488bf0acc01983b908d6044c0b683d301060c94216c1110522530c00e88d711b2057c2168abb0d3a2b9457f92c11ad622ec23e442da98643bc8898e710cd1007669a87ef00390f4e30186ed00e21a041e942b387720e920cfc39f119e1abc48084871b4257ac03e822f00221acc01e819f05650e9601986ed074a233c089846b02da0f7c1df43f3919e1cf21efc111298614321dfc6030d150ee60898033062e33321d6cd350fde3d8459e4317875a097c28188cf1e260ec40b68d3d1e1e0f84203931909aa5222164c6e52d8d08ee09b823a855b08a41d0845084ff2c0c5688aff0efa4c8a089c113000600cc0b681ec8413217c45241138412044c54b803302da09c413f802d25961efa13fc209022600cc0b68a97045a315c01f422d84e21014019827f045a2c6213fc0331cfe13bc116c2392595044e104840500661e3c441850f02da08b408994c304d651f401688d91cae057c15692cb07d22c64277827e855b2c2457c869d15fe3b5c13fcd1b0cf60c2c4238d5a84d7233c3c786ed10ae20ac32c901107e608bc28093b7018e01fc29385210c4508b60b6811b019a0e8c36e8e08841300cc3c7816d045a3334a61826b05020ab406d83372bb22e9c89f8b3d085a43d410485db005a2d2c33d88d90daa09fc1dc8b910f6e1eec2d98b6e841343d48e5820510ae00fc254875729ee4b0427582090c6a24c445d95cb1a290ab6019816d045a3334a61878f04d60a0423588830a1e1c9c57b8aed178a364468d92c121ea0c2c6ad8b91108e31a42db8993134e3dc431b83170cca03e4567877d1fd90a065668cd5157109ae5848abb0d3a2b9447b8d6b1cee20b427582ad0c5908b60b6878f03760f849bd88d90bd61f6c0168857091d06ee087878f073e1b74467816d1566376ca2a83df0363080c1648190822700cca61816d159a2aec5618e711b224b0487a81bb1a3634547b28ac6821f0bec32340f5919a04641df40bd89f22a8454c822c80bb0e840774043943e2bc4a93882f1d9633c436d8a8b07d60a02019c04301ea02f402e835d07f2043c29583fd09b6044c13483c307aa1da420984db119a06c41b083a1113e14dc1bc8cb1006506c62098fe926ae105c702915b219e1b32089c0bd00860f0c26d858f008602f402e835d01ea0fe408783fd07860f543b484db06ce034c36984130a1e17e46ec86931bce04145f784f90062387c06a8113171606c2087c4db030e09a2021c10f01ea017405e84db0ce6010c13595cc808702f426d867308be043c02e84e500863a54aeb88cd0fb60efa22fc10f00ba02f4225c2fd09b50efe82b8cb0821f02f40c38043817a136c33980f500ba3a5460582bd0086530c16587f50bf21a4c6f38c9b00aa1914ac384ad0dbe3daa07ac0bd09b603d41e1810f053701842c7410f81ea0a6c1fe83c300ba0f543b48413017a136c1b383bf06f214b4679810e877f136c066811b08d223341d18f0f1c120754a958dd8853703d41e1805d082602f414d8cd700c20d843d183790a7a0584200429b81ea0f0c05e84db0b1e03341d683b1199a2334225878529363c3c84b8a5881eb02f426d80f5077e117c2f1829b09b601a42e245e3877e018627280cd0c7242fc31380c720ae0184969445f80ba117c07a87a3075a0efc05e84db0b5349ec74a8c0b0fb60f8429c8d7a8a7b0eb493d80c7119a096c464445f875a1a541dfc0bd00ba03d426d82fd015a33343c28c7f06bf0334676949a85fb19cc9c140f599ae017408d80bd015a136a049c093163902b622f8093005e3a6c5a040939d362c8a031c0f50801017602e8093017a000c20883c309b602b41b0877100c64ff42c7852b07f2220c28785f90d2600c47338c190aed018e056809300ba11a403180ad012602f4034c8cd060d018e056809300ba0ff405e846906ce0d841e1800309b6018c2fc86931bb2041495289ad2b1242f44f580a700d102b602e80ad01260efc05e40ad80ba0f0c05e84db0236163a049c05d078602f41ae809306f200bc26d409389b602b41fc80930a0a09a612e840081270f0c05683f908d6000c20884131106136c1b3876304d20d8406282fd0802142430085ff01250bf6492839f0f0a38dc52c85a884d3136c6248305080102b66668c7f0be209a202ec0ad06be017405e84db016a19cc61d804280bb01743af853d05fa3c8419a42fd815a017429e889f017a136c17e877115a21a3c569435f80ba02b429e80bd09b60a6c3b786731d2a1f6c5b896630c25) (q (ReplayFast.packedGroup 6 0x136c205860300da417c34088950c4a033406c41b18c061b9438f871d0a72338410081f909ce06c20dfc60307a64dec0df81c90b1a2eec9698745019e3f7411841c98c063be41bd85c70c4906fe30186e50e3e14e4670826f03f206c603f86852c6a1f2a0b3cae30f0e2c9a079c7890dca305a043c04100662a149bd8789059201cc06792d3251e129c372801d010e232c49282770d3608ca043c033003a0104542937b0f120b2403980cf25a6031c37280870fb6235c3378bf31191021e0ca8a8526f61e241648073019e4b4c94784a72c6a06c43c48539018e0b245428073019e18ec140862102ce02e40798087010a16f4416825d054906c62348b08832b2a149bd8789059201cc06792d3018e1a141a78d990c4101be3c482c910ae147c81090af0e9214446118756808301bc26d804117f905765908ac71d6e2b720a1c08103e501be020802d003a01bc18d94890286118472b8fa1200e389a0a1c06f003a0104a4483e10066044434e8c5721c6105c96b8142814b0c6c0168b37168e1b84590406f80de0104016801d02ba02940378883008200b400e80330e4e235c33c8c6b11b2395c0ca92cb07d22c2c13c8b18832b2c2457c81b507da17ba052c06f008200b400e88d91cae176c052946b022719bc3018be11e9d029605283e70225057605292cb02272c2c3bd8b0e80df00740378961032a11ac4418041005a00cc39388d70cf219dc63580d711b20f841f481431a2a0d540ae82bb02250656441806f003a2584020802d18d611ac01988d911ae035c1f0815f07d2050c69e8195167a2d2c57b91091eb64a04284858903ca43520cac041005a235c0198727022606546ef4143919e03740a141a59136282a037c041005a23641f08d3d00dd06561f4815f0daa3d7c738818d1a2a3d94255411382262bc20a1c961073e515494781e30176050c9408b1d15b2124c561414396422b1c2498adc81af00b463585db11b2057c5818aff0daa3d7c23e406f803a0144020803307561e4419580d727f609ec10281e300de2cf45938e3b169501be020801d00de029410381c8814b2bec3bd8afe80df01bc1038af125022bb2037cb0325022bfa020c195006621a446581430dda007402087a50eaa07dc9ba8ba0808300740a1831b006602940ca81a5040621a4479806f270619dc33c86ed0f4e1c9c11e80c1036250fc02092cb21de2b9c19b82e2836300740a1831b006602940ca81a500de4e0c33b867915f234d457f90ed0bf21ff4572834b1c81069643493830dda2ce47d08013008106560a180a5032a09645844195803a050c037803306361e9c393819504063d840ee4195852a2c8a0a1c0a5000601bc3d3801d0286291c5848b19167a2c9c61d83e7259617e43fd8e1f032a1b5c26684ed21a618fc25a41958cf219dc68a819509ed050e03788830f4e00cc39380fd984e384c17585ed0ce63f4c81f81a4814b029400e81430f4a00cc37680fd119621a40df875503ee151c9ba84290b424ac207ec01d014a0c6c03787a7036203f410183ad11b20f841138d3d06c9089e00e831b04060eb446c83e11a7a117a101cc0f18d5077674d8afe8363029400e81430f4a00cc235806f0f4e1c9c467839f0dba526c05d80cd29860c4c18183ad11ae236433c83e1069a078c10182a91f2a3d840d8414380660294037814303ba0c5c44c8ba083bb00cc0a1823d014a01bc3d380fd02220eec019872714462bfc1668ae48287020446788ff088e020c43580710ac21f54288829f1e1e017207ec0330e4e2d3c1138b04814b029401981dd08d601bc0a185ed1d2a19cc3498e752582291c5848af70ff6477c365833704ea3ed2052c01d0066067c4b081dd08d601bc2f68e950ce61a4c5238b3d164e1fec6f68f3501fa326c0528f6683632c9c5718493159901be00e803300de06c49c1866f09b61bb43018e03045a332c41685472561096658c8b4f27ca2cf2116c661163106c626d806f003a0c6c0d887db11b20f8423580330c0634f4701842c83470cdc0d1422782262bca0d8c03309b601bc11381b1105a346c0884227806604de1e9808282671c343e885670fa604cc03984b3052602c41a941338e1a04cca05813680df0964037803309b6180c701822c80df00cc00e88570c0601bc7708807019e1a1431292192eba12dc3a48a0080df215c37687d10fa61c3488b806f140201fc11384030e91096600e803303c3215c0cf81b11dc2033c3429171097506c637683d30fa61c346aa94c5019e3f7403f419f90ae1bb4040870e82270cdc0f040b3873e067c357825e803b00cc0b6801c80831f6c69a88d50fde1f4ca428af304fa0cdc1e2401d822606c4225811303620bf400e804102360c94a1f948907c2395c8a6893e80831184a448ccb295a1f2200ec1b105fa2a5c089801d0082046c192943f0c0e1fbc63588d9184e142c5848e31163101060d882fd04b1007601982fd022606c43018101003a50fc9c1866f2d5a0ecc3e480410fde39fc46c869107c20894333932d069e159cb9880b0803b0bf408981b102361f2402082710166007496543a5892223620e0c3a103810bf608981b105fa0e92189c2c3169d076e1d087930f823a1c51093a90452070455984652e5606740ed855514720c4a1d2c113036200cc3018e03045506c60d8828382da00ca0d8c0330226) (ReplayFast.packedGroup 6 0x45e465878d176e07fc35e8d490a49038623580b308020cdc1bc83d50f02136c37284a706c2038420883d50bf2104c296825d0d26429c153866b18423fd40a440e188020de41ea878109b617e447987270f4e06a43ed852d1bce0a9c5cb866b09e23f02059c37907aa0684009818706c23f6c1fe40778002016400b8033003a232c26d85f90ab50166141801c80932edc0408132803b005c26d800106ba104c019872706ce0074200833700920f5426180590bf23f3c70f84ff0dae01dc1fe84350b1633ec102811701c2250c1f28f67127213ac52891b709623b3203bc4c309b60de42fc83d508d6379c296825d0d26429c15384f10cd605d202cc00106ce01241ea84c306ba00cc00b801d08020cdc26d88f308261c9c2fc88c109fe1b54148836100b20ff42c58cfb1fde0c4407180e107ca12040bd40598802136c6668304809300041ae8033002e00742008337000613fc279401d802600741bc804907aa061c1fe80591fb60d8202cc4db0bf2232c1d08229275a4ea422e80d1272618d4275875d233636bc26381e306a101261b3801d06f21dec26d85f91c3e004c47984130e4e220c001841109fe3d3c7e7870109a2133419f81e3126a24e478789f707f2012410483fd2416255c1f281ad08ed01261e087b705d6413c429401d80260d5c1b384db11e6104c393850f091a0d8421b85f91c3e00741ea818707fa13141888e33009211e42fc86931bce1b1c32493eb0c8901262d68311083a106c03b8e011f82265c4a686d51fda230402483b71fd1007626d85f9091a10dc1b0801306ce000c20884ff04123d3c460870107fa0cfc349810513d60a1a00bc00106ba0ea400b83d5003a116c6138401075246d48898e711e12081c7ef895900ee26044d08058803b00041d48033003a183c037c8cf00de0ea200ec0010066005c1ea83a9003a113478482e70821007600e8001002e0f541d48033073e068c20b8f09082202cc807825483470ea446783d51b4208bc3598e031de6104202cc33719d6073414482af00b23a0a00ec001075200740e48033119e007400083a90c1e01be6d68c26803b000400b83d506ce0ea41ae8413003a068c200401d8002005c1ea83a905ae0b9c019401780020ea4019801d0f12074400b81c900661b948444017803a0744019806f0f120b24542860300e6033c342862509be08ec00b92d283a30a0c00ec0010752007422681be8393116c613401d80020ea4019801d025e06fe1d4815d894623ea097c41708b64b5c467839f1b42309411780d106be382405d81b8808334547738456803b00041d48033003a02040208c2708b60e7c087802980520fcc06340418c0600041ae8033005233542004029873e0b1a00ec00107520d74019801d0d2e00a46f2840080530e7c087852908da0fcc360401d8752007420084a31bc90076301839f090e0b1a000c1c9037e00cc09788cb09b600a402086e5003a1f6c0098bb70352549c0ae94c10916106419b83e718764c1484583c5078e33ec6308643000228744608d1512e607420dfc033008204bc0df81c9825a04ba0dfc7db002605a20d8c40519c62982099c1a1176e383c66b84bf0b3e014403982ff05a635c2097c12f02663a520a9c78d03fe279c8564133826604bc0148153003a04cc09780290056302c1f088d501ba573434b843a82a72a5c613822c826704bc74a803300822a143c482c9003a00a43ed8bb7080a2982097c133025e054a0acc15915b9054e014822a826704bc3018029008200cc7018a97045a04cc3ed917b019e1a14312871b242904ce01986030082380c01486e5003a2edc1e986af0392137c47c8e7f0a0e20b434887d30e761d5c38c932d02660b1425e8666825f180c0198041003a1e24164806f150a01cc06786850c4a137c11d81f925a64bd481140f996462b7c564960915e503a633a8b4e810f1894310871917b500a60a98c2b02a63a540df8153003a021c0208033094e0afc23586e50df2004c0d495270ce6302c1f082bd02ba00a40e181f9025e530c2d583eb066e255c13a898b03d61a4c07c4029810e00cc00e80410dca129c0df80130352054c0d880c70b1a00a431180e90c7505763fa87eb168d03e615e895b13561b2c364815d1f6a3f9c89f80f90fbe441456f40e98ce603a47638470805300cc00e808702a606fc0098673019a00a470b82ca835314fc43487d30e7606a20dfc153010e11ac0df80f703bb07bc08841bf810e11ac1ef41b182a6021c020803308d61b9438f8ce103f2102469e94c3065e01046d8803282bb3cdc3648ea71645054e00e8087008200cc25382bf08d6136c301811103ba235c46c866f07c2057c0d881530e2a1c5c312812f28aa033c8bd90e30d4619ec36186a102ba0fa415a8b0513d22bea0aed4c302b9054e0d88087003a010401984a703ba235c46c815f07c219bc26d811108d6054c0fc92d3188604bca2a80cf0b3e530c856841503ee438a0a9c1bf0b3e137c38d8152837f180c95841b1810e00740208033094e077446b88d902be0f8433784db022211ac0df81b103e607e419992d3025e515427380cf2986438c03981f78d4619ec36186a1055205764ab8d151f2a25bc4af84ab109205720f9c6030b1a4ac20eec4db02221f6c0df81b103ba07e419984e7298a51bc15541dd89b604442c682ab01b3))))) (q (q (q (ReplayFast.packedGroup 6 0x274a148e71014a43d488990ef0cd2325c515409d81b2139cb1a406d8036007400083870082016420581110f46315c0c0842f0862096c06e806d25ea338202cc01b003a00041c380410f4a033402c810f0aea02741e1405980360074000838700820afc08887a5019a016404e942921ea39c40528203222643bc33440a594e6447204ec6dd2935016607b801b08d600740ee8111205202cc66a95808083033466680610c7234f4787856b26f6101c98c87b306fe1a047bb81108053039c000401d800200743368029003a006c088823d08d6000404e81630082020402c81368083006c0208990813b00040148ccd00f2007400d811108d6016404e90e300361a74088409d810204da02cc1ef0726164a020c01b02224b0418d847301ae438c63590f51b2239c43508041014900a600d801d02ee044200ec01b0222007434e95c6803b007400d840b00020e1c01480592a9201b49bd863b19ea1d2c23f84e702460c7202cc01d0052006c0058051022211ac3ce844f186a346c31d869d0a9a3a443378895010500a644f801b022211ac000838716ae30d4014869d2afa0274748866f0e96020c270856705b100a634b850d0139007611e801d19ae006c08880e102c5007666b835700360ec407b811108d602540f780588037000400d81a30052006c0008f97199a05fc087801d00020e1c07987890b520652079c46b0002045c0f08097039100a600e8001070e00a400d812f02c6073431d80f3033e00b474a80830d0222520e8c6850c41073600d801d01e604bc0b1819f0399058e0b183a8839b00b40e4ce971a7906fe2cc8597256104be00e801b00020e1c6668079005203cc0408665005a020c06385eb09c23a543408438821f0d841c88400811721842f388b280f310041c983f88053088c43d401b803a0004014838700f2205c84f800100520e1c00e8079102e033406e8f0f1c1211242aa801b045e11443dc84e9256101e63c882ad04524eb49d4846517fe067403c82fb1f6100a600e8001011600a41d48087070e097c430808905f6037478783e126f6144446c8c0b150a157c3ec80968053007400083871f3200a4542905e805300740458001005206b4251810f025e23ea014c08b070e00a404583871f32233c12f8f13019a0374787949b07c23554117972d07064fd404b88d8811708a447f92c3011506b61b0839b07f10696099846b070e045c99183bf271e2b72045c0810349007600e808b0002068e3a981a283530ff41c684008347076458c419195860e64587417b8b2a2c620abcac507322c42045c01d0002022c0ab817587fa0e5c1b04157803a022c05541498fa21f4c17685670ada1f3c9f940ab8002205c1c380cd01ba3c3c167855506ea2f240558061060e4e5402988c5022b08d408a40ab8002205c06e8f0f0aaa1124066838725fa00cc704860300360be2045c01d02ae02ac00e800120c200cc09e811b0d060e6410c8ac4806700cc9d980dc806700043418399011600cc56640ab803a0004830804b0d060e645668fc91575012e00083870e9601d406e8f0f089215540fd804b00e5007600e83c3075200040a483f9072610041cd8361171241540554149803a0ea40a4816388b606fa0a4c357003a052407b80950751052666683ef076233341d486391a7a3c3c251856b080e4c6434688fa82672b641cd8ac2813f2b141c98aee80ef2d1459e876304ce132c03b93231695021e571839b159900762358001013e00740bf8117013e007409980011f2e0e1c30180cd06a208042cd8087069e102427d4133800205fc7cb8ccd066a0dcca1480e1186a0e4433f8aec803b027c11e8b89003a333409e80e1164e30d45a28b0915ee2cf427a90f5066e1b4c39a88c12b96496410a90d4803b000400e80e795760e4c57240e186e64154235800101ee333409e8c3501c243d46888e7112be2a544da823f073a3b0c19b842f21150386000869d02c62bec47d835b1cf1027e2358001013e03840738505022e2c9c0178b44822f07bc286839b1435039e97e8c350d2619cc74a850d0d922d1459e858701c71b4c19e40e1813e2e240708b45148e090459e40e1813e2e24195846b05ba14343af8c34813f027c07083cd15c600041cd80b3159903861e68001013e038497e8c3508d60e1c30185d11f32230c071868101ce391c13f80330d0e0e6c56c40e79dc2159c5ee836d06a1038e4618f990c064deca2b8073069e355419482d103ea064403f8da90ad2176c337836c81c3027c059c46b0002180c2e880dd1e1e230c1f0937b1aaa23643ed8725012d027e5c4835700020e1c0598b45167a2c24369876321ea572c04f8a47047a11ac07b83b1073a2c9c4db9259172102ce5c48001070e016404fc74b01061a0404f863b2562039c557409f81061a043a5832b09c21894059834904e6088404f807e81671d2c041868109c21894398809f8ac60db203bcee103790166000838707621d2c06e8f0f01060f8420381f10d02236495887db005a439426e90d10662540c4618c24803b2a4c87a8e7100660e4c5778a1f003a2bb2019ce7121ea2b1450b8ac3003b415414c40178f2a3a82000c00106ba104c019801709b6007402c837900ee0f540598401013e03841fe84350b16348c67d820507f2038c08b836106220e2410691bd07c6257c68a86711c2d) (ReplayFast.packedGroup 6 0x1b401480170d2e0a6c1e186e50f120b2403181b1102a18cc28a88fa802f000402b806d0052005c055809b0dca1e2416481b08137000402b806d005200bc1b0801706f21e1c05583a901ee026c1ab8094813710141d4851508f623e4373882d029100be014800100ae01b4031802f0dca1e2416481b10fb63a54055402f80c6026c593805700da2b8c5238b450c3a026c5a28063164e000402b8633102a00bc049409b80ae02cc37287892d8e026c031806d005230ac0d840bf8dce08dcb64860a8167026c02b8029080a02cc05285c31c2502ce000825b0c66205406e83e11b9e3af204dc0630002015c036802901361b943c496c7036202ae400882307fe04e406492d322bd026e02b80290002026c46880a5009a1acc65840a581e2135c62b84251789026e00080570c662054049c63304b603743408ebc80db0ebc0ff90f327d9018e0308056802f10141e7806310021b9c026808f002e052435980bf211a36f2031c40500c61e541e7806d118e1ba437590150282154405c947f1be2474cb9d857b04c901b63ca8e2f2d8e474c039813901924b4ca3f406384b638bc31940578126015c0148063075201b406683a901ee0d5c1d18f0f1c12075404a8c57119e388202bc00100d20334014809300c60ea434b8c270a2a0e8c02b85c126a2382204bcae700be2c4a049c097012600a420280010136027e33988d70bb61f6c0ef409b80c6024c3d08029012e027420280010ce6236c1f0893f1aaa0f5c2338b5901360bc204ec0cd07463c3c06e8e091aaa0f840ea88db11b21ee433787db005a1894872901c812f0004031809312c200a420280cd0c06025c04f92b1013a132c8728239044a00ec46b8691011e3d6cb0e81132c31027e33786850d02176c039808f0aa102763d08603019a101495888d121ca2324112803b1ade48c40cd86b90b7e150a04bc0cd00020e8c06e8e0907c2013480440938052220c000850f0126291c59e8b19258201a4339869311be46e42fc81050c8a169c15b409380c6024c04b850f00020ed404e8727184e384c7e582eb18ce091204ec02901ee4bf461a8c271c260bac47a8e952c3a19cc0f785f91dae065a02bc78f119e0bec02b4097800203741f091d31b9e1e62049c0690001017e36a88d702be00041da92491e9e3d7cae5805f12b63e544ef89a1084a3204663857d06ee21241e8405780ae114c29a4069819a180c31c96ad0c461a1434084d900e64b740fa81410aa1018e03483a900520ff403183af01ee046c61384170a2a1094743809480d3018c1d793b32495018e03183a9005201a4036c51502b901a608d83a901ee0d5c04a83af0f223a1c9d482fb06dd0136047804c80c70ebc000889924960f848e980912011014e0f88ca2809b0a7469286f523a62014392403380020ed45938ad5163e27645904029aa6e000200ec203147d006e7af815f0855004e19583f518521114492951e800300041c3801d0026205c9b5804d003a006c01980628037004c00e800107fa0e641fc401380020074029817516ba00a400d806901ba004c74b405399ae00a60148053000200740ba801d00c7112c00d4053800200a400d8003012e00740968174805300a4000801d0352018c179943f0fde014a031c01b000600a4000801d035200b4029c001003a06a4096801a8053046c00e801b11323c3c06e84490aaa4ac46b780c0803b000400e80290036061c7cb404382da1412014c01d0036136c00080291ed2043a014c01b0002033426d83870ce6124446d401d803a0004029866d19ae43245c481fd000201e452b8029013e006c26d804307263dd2029c01d00360004029814300c6295c03694e080c7006c0298143003a11ac26d8001070e03dc1d880cd11320c6c03183d506f2376434980d10ec1018e00d84db0c9a024c031869310fd018e00d84db147e2bcc539867321ea3a5460585f9196a0a9c7f982bd1f69014e00e800100a62d5c031809f00f2295ca7086d30fde000403c838700b101b6000807900363a6c26d406380a6006c26d83b1015a163c1e14059a6422362029c01d0036136c019835d06ce018c1e14033883e006a00ec1870037000400e803316ba205c1c380cd1e1e0374167855506ea05ac00d8061272a014c06381148037000400e8033102e2d74066817500360e1c704806d0f4a0162036c001003a00cc5ae881701ba3c3c167837502d615540668175070e18e46e086270a76016636e80aa809b07fc67a889f2a9212bc10b80cf00a201fc74083748067000400e803326d60e1c3a5817b0036012c11493ad2752076c20b8465119e06740778f9100fe141c47d8a21069e135434884490aaa15cc3c58224809705ecabf83991d0900ce000801d0346007400d803305f6233c0268229275a4ea423281270eba141ca5484c11e1e03742aa810680670d5c07b801d0036335c08d831b00560254019804a80831da49d0401d80b200041c3801d00823e5c7cc905f09ce06b4043846b00da045c3018681256101b602c816d0002006c00e8041010e0e1c7cb8f9920be06b4235811703ce45ecae84059803a0004020801b1f2e021c02c88cf064a06940d64059ae0a0e6c72a4041803a006c0008387019a01649ca80c70082043c2ba8f11078501060008387003a006c0208059019a0d441009395022203dc23581dd00da)) (q (ReplayFast.packedGroup 6 0x2b0c1808b3c80f7391c3408563044a1a4402c8b352c662cf203ac00107ea0eac80580370e6200847a1801f025a234200fc00107560fc41fa800d087e4f2403e801f049e3a6424b40699c8e2cf459b9443068d015646b866f22ad012e5878253166d0086016800d00421fd43fb87ef158628cc59a804b09b617e40188bef00aa0644587806315da251c06d872b09f2066419c833b176a2a84184915480c7220c00083a1018238d422a88cd0da208142c2882d016d015626d85f9000200341fa83ab2016020c6148445006e193c8e6872d0e5e1cc44a3836b1e99012e3f78b3511065b8a010c02d0042136c0018a3f16822ce401cc7f901c500de5ea81d2804308f40068001076a008401b8ac9147e2d0459c96fd051e0e640e340378042003401c80370322055c3fc86d300960e6450b80548073008401687a7047a003461a803700c200e4025806315ee2b348ef80db0bf21a9435481990c6a0ce419d836880c7071c06c404b801a2c6455e82f5009501861618b448073008401b8357009630d401680010f4e08f400683b500722cf456685f90ff61fe4369829717de00c446089fd01ca05c4982835912ae02645b789cb09a613d40754039847a071c2fc86a70071012e0068001076a2c6455e8b0f16221aac68c82c0806f00b400095350fb600341fa83ab2016020c0e9872d0e5e1cc40d784dd0aca028c26488d11cda3392014ce991941008601687db047a0034000801716822ce4b7e8021009628fc0e38b148043180c1fa83ab2016020c5ea81d30e5e1a04398870b2c5a06dc26e8f78802f180c000800d2a6a024404791d3010601cc1ec80cf0d0a545a006c01700420f5400684c3011a1e0c0318360801b005c01083d500520ff40068069006e0f0c03183611c660184296837880d3003401080010fb601d401b83c30dca2a8c06680c720ae184475e92d2806f008401b8361001a01a4200841302c2026a03ac07500d201ea01bccd7001b005c01083d500520ff401b836100d206a4209840106ce00342628e330b5a0c4429184db0bf2024c1e188cb012a3fbc1f08479127e078c3838eaf208a05ca04ac4db11e620b420b84210846247c7e08e010d221b542eb88c0812700840348029002e06a401b8361001a0f541fe8e33098a16b41b38401082608445ef8093156a31dc0f28423067602f2049c01700420f545318cf70b06024a006c021006e0d84014801700d206a41b3840107aa0ff420984730fe21fcc04984170a2a1084211800d07861b4c1088d8f18ee20e427c817d1569024e014802107fa005c1ea8311082600041da8fef237a345a01bc021012601d41d78029002e0f541fe84130002492c08d91d31bce0de42bc8693020a00da049c075002e008403480010fb611cc03d809301ae0f0a049c075004217e4034836708021b4c08e811b06f101ee010840100520ff490483a880eb00a4010806908020ff426d83a909463202034c07500d2005c01083d500520ff466b806106c23f6c1bc4069802e00841b3807507aa3c3c03481e309fe2e0a03ac7db00ea096c00b802107aa000406e809300c23af41bc8693254d01d600b847300d300041d180210052005c06680dd07fe01a405683a900ea382466d856e80eb00841d48357005203dc03a807b012901a600083570042005c01480f709b60b9c034809500550366353961c81af232c37688690152182a059d305115102b60358455119a14d44388584811b005c5ab800b079e010602083ca80db1ab42ce4063875e27b2010c0211d2a00a400b806d011a00840668063015a236c1f092d3018e2a8c0158c271c263f2c44291f8815b19cc010408d80423a540008029002e018c03680ad00421f6c23986ed001e19cc46d83e1127e355404684668043033403180010c06008437280c90c4a02cc273871b25b90326340868514624b72059c603019a18843128ebd09be492c969810b0a310086014801700da02b4000806909b6180c0668063004204fc05588d911ae0f84337893f0c4a35548728467219a0892010c5510b36180c01040ad80c6005c00083af13da226414283e123a630dc46d84730cde19cc0558567027e00ea055c7db030a11ca03dc2fb113232b2031c029002e01b403180ab015a005c03087a3019a19cc74a88db0fb60f8429c92d3018e01ea056c029002e01b40558b57003a00041da86731d2a326c32a88db0d2617e40a88981057a19142c089448157136c04ec02b18ae47e475f943880c7033400b80290002335c61b94a100ea226469881f10fb611cc8e980ad037e159c3408063037901b606e83e100da302c00080dd23a6033426d868100d2180c31284e7013901b600080dd23a60f8478780cd002e07fc61b90ab113211cc46d866f0ce618942b3806389ba145a017c6f50e11005e0318001005e01b400b800300d602ac1e182770f12306c0b485b5102a2f4c96e40ab802e136c03185f90d2600bc67f809b80c20de2031c01709b60004001867311b60f84094893e805f000400b800300d6136c014802f08260ff41b38411080213fc2fc88c114520cec6f382a7020a13ac02b83c31196217c60d80630d260d9c2098361086e3934062878f06f2434c7fa8b6280c7033442f8075113234c41428791127a474c3ab9231037e093c45940578ec6146a017c41f002f00bc1d4800100ae) (q (ReplayFast.packedGroup 6 0xecc9968d5516b20c8c3ec8567077901a63768001001a333c39181b70ae21a447718dd31f1623ec7938db8800f0014173800d000200ec11e801b001e180c37687270222007446b88d90cde0f84034952f000e143c958863b0a8e0064771886c800f23641f688d702be4b044ab86d920c6001a034c00d26d62c3c573821b162900ee0408722801f1bb430182e70fb602ac391800f027e00ec340868523a607a4039403b836e00ec62e856729b500965698b0f004a2c4a00dc069005a235c3398001000a01a4016801b001a026446c83e111ae19bc00a83b3069e02ec04586bf264602545a540158c06233c656978516a61bbc0a08014815306d4161409f801a2c6455e82f515cd026604c806917f9026630180050f2208f4034802d0036026446c83e11566176c045866f0136056c95840998c0608f4034802d0036001415688d918d6022c04d8b3d01322d2a04dc02d18d60254a97809991ae3d3c36a8589000d02566448af08117006c006936b00d200b458c8097161d01a6002801b00d200e40008405013e01d63768001001a1e3c13585f30766026a034c01b007200143d388830e4e20ac01f800d26d603f201cc001002e025200dc01b005a3a5400d8005004200342ed866f009e00041fa860300f600e420b8bf90882016c31d92b10032132c348943080b71e3c96184b90bd2140c2da93070a8900e60008005004201ec301800d0bb619bc01683f516f647346aa873b06a602ec01492b1099600e4aab81132a9500e60068ac715e2036c1964029827e1e3c9618edf28f614040a04025818a3e52010c00107ea00343c88083065602040458bf900520f6200dc001000a1bb442b801b0fb6235c3378e950681006eb9785cd01522fe40e980cf0729001600280210002006c01c802d1c8e01aca4483e1004a4cb40f180de8073006c000800509b600840068c35004a00e446b88d90cee19e41f0806903c635548a883d700b62bb420b8ac315b22cd4587821104a1016e0068001076a016c1f6895713962f7c744850f0ee501a69968455119a3a8c063813480b72b4c5888a351f2900e6010800d004a205c61a801b000a136c01c8ac315b22cd45878b39287643b4181803117de4554b7b89570426083c4c581eb074d00e60028c350036136c3fc87ef01c62d02012c021001a006c000800509b601ec18b401b800a000c0168021001a00040358f9711b20f8461a84db11ae19e433b8e47003611ac1f683b3265a2e4402c834f03c62b0c56c8b35166e2bb405d865f0f5e0e2c5b7401b805a00840068001000a01ac7cb88d9186a136c46b86790cee0ed400d8f9515b22cd4576821118e5001605680391c8e00b4010800d00020ed402d806900ea235c46c87010cee19e41f083ed03c6009468a895706a61bfc4e580bb01322b8c5a28acd169607949fe8f41061e562400280a72542134a04cc099036a2cfa056c0010072391c0168021001a0ed4301805b11ae2364337815f186a01d41f6809d0dfe1c0402c8f5f09960ecc4ab895b25620d5c4e580070a1e0794269800512b90276723802d166a2cf459b9443048e37a203ac01b161d016e0008039004211ac03d8165003730d4723802d00020ed446b801b11b101360af8f948073013400680391d0a1e9c010809d102e01d461a803100b62b8c59e8b452dfa2d3c1888a3525520c0c14591551721016e01885f900020ed46138def0d4e3b3c627842701aa343c07d81831336156402d867702550276026800d00723a140008021076a11ac03d9581186a03a417a803115c62d1410582111cca0e3a026c0390042003461a8001005e205c026402f8c060fd403d88d1094204d46aa802e809b01d40068e85005606cc7e992eb18d2032c9688e63168100e644180010f4e008402680950072018204dc8050779026635689c0807330d4000867311ae236c1f082db00722cf204ac6030122023c8e983dd07b23554996834d06e204d2026c021000201ec66783f511a23d0c04a8dbd0022013446b87db0152031c03f81351c12074c6aa83f70faa16eca26404d800201ec4688673009902561fa8e2d088606aa026c0011e860fd40068603011e01340e58f250561024e2868ae280f70fd41748d5528a901d6abf8b1880ab00c4550402180aa136c03a8021047a0034000807b1c8e01ac46b86770cf223640468ac3166a2c3c59b803117de0fb4b7b959b15d901ee02a84db00ea008411e800d0002000c03d88d70cee19e40498ac316722cd4587803121da3ff45f796f68127003461a84db26d6235c33c867701261b4c5628b4116222bbc01890ed0295024e26d88d7011b19e433b87012b9602ba03dc0030742014c0608455119a1bcc1c08585007a21c202ac075004208f403d808d1c8e235c46c815f00963d7cae587010aa6070c063805480972cd40258b3c80ab30d446b8e470cf6001ca978b3c800f235c46c815f001a572c36c870100aa255c2a9863b1396001c28784d2811b01ec01083a11c8e016459a8b3d2b862cda03dc075004201ec46b88d90cde0f843398001013a180c1d080531c220d3c3978179019e1cc4771807309ba3de435c407b802e008474a407580020fd41d5900b07e23e6401b873100ea01ec26d8c29088a05148e6808503ad01ee00683ab00020fd439680212016020c01b873100ea01ec723801f00b2) (ReplayFast.packedGroup 6 0x23c0488b3f0d3a06342e980c31fa606cc73a92eb15190246047800d2986022a047c00d158a570c563407180e2080493f408ba5a241540d98fd3026101860ff87970a3a404cb22403b800a0004657803b000a1e9c0198883000201ec03088010dce50242028189105a384c092407b8c06023c04884050312536c2298dbc80d3173c0004033800a000474f846b001a530c02b802f00c600cc02ec50d039d00ce000800508d63a7c02b8063005e0034a6185050126017401940638c060f3446884a1048611fc02fc0c90c490176022800d298614340818b45090a2d2a02bc00500ab000474f803b008f000466783f5001a51541cf843f2792296403e837c8077234405f402f801a00041da8acd158a1784563401f88220ea4ae183c2800b00141b3800d07f2104c000801f07aa00bc1fe803b008e136c02f841108e601ac23a8321080217e48ef80db1f9a12c42078634808f00ec002801f07aa00bc1d48047082211cc2a78f09012e1312023c005075200ec00f83d506ce00341fc802f07fa104c00080650802145455680db06720cec47c8c271ce622f445f86350df6003c49a84a50dfd00ee0028367003e00bc31e84db07861b4c1ea800d07f20ff41cc841301a600ec1b085f91bce04146ec803117de13e446080a7143100ee26d800d07f2018c134402f801a00141fc8001005e00ec023808b00ae09a2023c01f000a0ea401d802f001a0fe4709854f00ba104201dc00100760014017800d07f2011c03d8268808f00041fa800d07f2193c134403b800a00bc00f8433075100be002801f005e136c1d4860300020fd41ea840b05ae00ec3918069197a357a017c3c309b600041fa800d0816150420b91cd16f63a6424e849b075618ba00fc005001a0fe4000801f00aa00bc0358268805f003400283f9005e0ff402a80470e4e007c208836700020ed41d486ad01320d842fc86a7184e477c6f68ecd1f9a313c1858d0f082e145406880a712d203ec467838512ca275c27e820503ca143c00440998752309c04bc417275a1452017c055008e001400683f900023bac01083a9005e015e03d800080ab011c002801f00aa136c00680010a56148c25186cb0cde005202ac005001a011c00f8021035a0d8400e840109b6104400283a9001a0fe47398413094606346b5830b05ca39da023c005003e104400683f900020f0c023805507fa0e6404b806b080200141b3800d07f2104c2fc80db03320ce416a833b0062015a04bc005012d015602380050786007c208800d07f2104c00083f5013201ac2228925080231541b085f901b65624105863506720cec42280548133011c002801f012f0ea424a8e12808f00141e1801f09fe10441b38001076a136c1d48495012e0ff466388f7281a3464267936517e2062c0234097800a007c26d83a9092a00041e18367012e0d8403d940d0422100204bc00107ea001400f84db0752125430183ab2016020c1a7868100fe158c151401f801a00141fc80030752001c00f805d80ca00be17a8400803f001c002800307520d9c1e186d3003e0ff468c9365206a278400183c3000e220c1d4800d0d2e15dc287858e803f001400b800100f61004006800700060ea417a83f8802f000c0009535003e402c0e988d1035d001e00180010072005c301834107ea00bc0e586850ca61822002c001000e001402e808d80be07b2045c3f507561cb46ed893c80bf232c26d86ed01ae21a430585711f4a32ac22c86b480bb107c003402587ea1acc14e8d251d46198c84c8bf8803b00041fa800d119e0e7c553401b8dda07c41118f46800f006c0028001076a001c016805f00ba007423580250132235ca448b3d148e2d2c33c86770daa10aa012c8cf0115007602e805f000e00b400d80050e4e003400083b511ae522433c8677003a00941f68b911a2a02345718acd16962d3c6b385f90062416a046c06d0151022e006800107ea0e7ca2a843f18ea355488140819aaa473202ec05f000e00b400d8005047a017404088d70f8a05bc5a586d5011902060028007005a017402f801b001a00041da846b0756020c2bc88d9003a176c07486791f2a4b6481d8cdf26462d2c17a8af080bb003400083a1119e4ea49d6805d08a63e4403f83a480bf001c00d800d0102022ca4483e100be0ecc0b7834f264602ec5638b1317662bc202fc00700360034040808b1f2e044400e9489005a4b7c23588d70002025c16f805f15e5025e0af800d00020ed4578867b0d3a3e54ab988bb2b95022e000802d000a375400a4081800a001c00d8363000208f402c808102de00ac006802d26d65224301809b012d020630183f50756402c04180370d022254398861b0ac6168c39b81be80b3180c1d08015195a376c34091d2800f006c0028727001a00041da87a7000e020404580651f2e026446b8ae3167a291c5668b4f15ee19e433b85f911b21ff401880ab1f2a052c23583b300b102ae15c82ef25b1019600086ed001a233c305829d045e0fcc0328dc30686323204cc01b001a03a474d83011585022e00d80050e4e003400083b52dfa0c4c3fa87ef0fee04cc561926d05ea384c018883f110e5bdc8aa82c08103001c3d3801b000a1c9c00681110626309c20b93ad0565001e00080050dda006c1738603001e001c46b866f11b20f84040840b00d20442040c001001a)))) (q (q (ReplayFast.packedGroup 6 0x13c1fc84db0bf2036cba9863506f213ac3ca96c28063003401983f90002002426d800504d21b9c07a8ed30089009601983c30002002400284451d3e00948e683610c5e00c4208806b0a921b6c6c7840080670004004803500d600cc006804726d600ec26d4047800200140308049000a00048e984e707c2011c46d88c708fe2652024c001000a0024035800d076601c426d8d71265a033c0fc8049093e064c058404989b60f5c1ec82a1016202140a24047800a00041f091d311b6139c40a8e2f0cde415c958404588aa23346084035806600240018001000a1b9c26d800d07f600d49b5803b859602d4a6190ed060648d44a2898100020ed43398654806b115446688670b5e182c438819b219500ce00080091852048423184da8063111461483f50dce3a8c30580310b9a21c4481818f01d900c637383f51d46182c8bd8d5f17e5009600489250006000422291cd18520014006801d9d320fd424e948306523ac40eb8353019e3e22004c01d075200341fc8413000a00240b68379004a100403c803107fa00cc28a83d51dea316c01d8e0101b62ab489e803480630074006802500f21004002800902da0de41d483f90826000474f8361008a00ac1ea8ef50bba00c4208854f1ac214bc85290ff12be345406d837907f20d8402280ff02aa06e2018c0011d3e05b400683f905ea036c3018723037218ec8bd80bb03a100ae0008e9f07ea05b40068789150a00c41648073019e122496983530e36031c0864025803a0014004816d06f200341d483f90df20684299806506c206b42088045004a0ff42e985b9130e00ac1ea854f04da152c6eb8d748057009400e800900ca10440068005034206b4000853307520ff42e985b912d605b41bc83f906c201143c48a850592474c039814d019e02841a981e3049a11bc6134025803a0024002806f0a65002600e863d001200741e180250822007475283a8804b002400e8001000a01841b083c3075200341fc84130dce0464a0485570d4e3ce2004c01d0012148c0008005001200741d4807b0b810026004801d0c79002600e800500023a7c1b083c3004a100410884e30786000474f8361080208441fa800d0dce046411b94092d9200240f1851306a50096012801d000a00041fa83a9087e4a4494788231c2611fc41685cd0929009600280630001007600e8387000a003400080250056011c4f68f97102e01940364047803a0e1c002800d0002012400e802b004a001400680011d3e021c7cb80470fad00ae002800d0002013474f802b0a663e5a026c387000a00340008049902e4dac0ff8cf52a9249fc23f83e109ce321a015c001070e00341fa8e9f194a3e5c21f93c905d2011c03e950103ad009600e8005001a00041da8061010e3e5c40b865106ae04241e6401d811e0074012800d000a00aca6186f902da0254024804d246a01a45668ae3169e2c9c18892cf060643b4022824b038a255c4c581ea80d348d400694c300d202445a3404d801a00041da8b13157a2b4c585804d162902560b686e5001a00043c48061150a00cc16491d300e6233c067835303c6024c5668ae3164e5614102831f0eb2207c7368bac81271e241648a8500e6053444187270a1a0b0c048c1b50bde3fac724408f803a009400694c3011e0242026c3031d9633c4186804c812310345a5408f88d617b400e406d894e0fd4467839f087e4a44947945500e231d4af581f92732508c150849707b6063c0a2401d803a01b4002802b0a6600cc088406d803a00ac00280250a6600cc02bd509043a29cc5e292b7012900ce00680010f12018454282c90766474c03980cf069d00760158005003a05b40ca8110803b00ac002801d094e11ac012800d298605b430181952e4600cc0068ef302b22b1a019c00d0c7629cc07c91591d2100960158033004a00345668065039d0096002802b004a015a034c00d298648d40364033800a00ac0198057001a530c032809f246a01a4074806da1da01b202bc0010dca003403284a100ae0ecc038808f07fe033c6b8408f8dca45ec85680730e82190202bc1530fb62eda019c02b004a11ac2f640258002001401287230fb6202c8bd88d7011e04e433783448063129c372851f0f12200442b873b215e1c8c3e887571dca2dac08f402b806600acae8802b006600041da8a47168a52fc5a58b4f0d12235c46c8b8d2e2a2a2c96c815f05c215fc0a7402b805600cc002800d0002015c5238b45159a2bdc5a788d11962036c2fa8091033218d45128031117a0ce419d84f915422dcc41d80b680af00ac019800500022344658809100ae1a9c5ba40918d665b2414e8237043e024474f91d308cd0246373880b0e49023e8e98090805700cc088803300565742045c6810ac60892015c033000a023c045802a81230f641eb81392ca1022e002808f006655fc0458a3716823f4c73190ed0d3a39d4334408b80660014047957f001a530c75f800d01162b22047c0011d3e011a01dc00d034e108c1c5847707c202ec6b84033807600cc002800d0002018404780a5148e2d145668ae316962bdc9fe82110cae55ec4e28314811f0d5c0478001000a018401d8033110600345238b45159a2b8c5a58b1917ca4ff400083b50366030c9758091008a13d408183c911510246048869f087a02ca048ce751ab5023e01d803301e2) (ReplayFast.packedGroup 5 0x1fc05c8f730491004e0008061083e004c00e80190bb5007633980128033220c00487270f4e0b0c01f4013801600e42ed800b0002002401c8059005a19bc00e88d907c20024000800b0c0600e402c8013027e207c002875f001a101431d8019219a1ae42e48eff08ce019c19382a0803b002c3018009000a1d7c000840511b20f84009813f103e0074310834f06a618942988261116d0076301800900022d4c06784a1003a07ec0f880730282158c39b401d8012000409f881f000a1d7c1a680290ea2095c0134013ad4a0f6462e866680170084004c0050002002400583c30ed21dc41ea806106c1002e0058005003a003400080130082000c03584db00121d7c01193b31ae1007600980050082000c00080091852111449291cd001a0074000400b804a0014005800900023a7c00f81fc804b0004030800880270024002800100260f0c1d487690ee21dbc1ea836106f23a7c65785d5092a145447c401380120014009801f004a002c0fe8040804b004c00f8009000a1d7c006800100c2205c19a85df09ca530c01180250ce61a4c6bb85b0804b180c02f4023819e11fc4118ce0803f0024002875f001a000437390ad07fe033c6b88f21008242cc19a401380120014006800108d63a7c02083350086018c02a8f97005e008c02e4009801200141b38763078500260028b57083e0024009801f000a04f45ab800125fa0e84b4b8013005a002446c83e1069e033c03985eb0af2176c0af866f2b8207c403f874b093e120c0a2808b00ee027434886b901e23f4c18587630b4a3b5c546401f800a012c3b18a37168a2cfc58884d70ba64b0476b8f8e802700145ab8007002600240068005016a0bdc3b1801781b22cf2009c00516ae4bf409e8009000254d43af83a100a61d2c20280132b820d3c067807f1dc201cc26c80a30aca17ac2d188b90c32098c2e54013800a1d7c00091d309c220142f588af1b7a004c03f803d0275004e00091d307c215942ec4009800a4bf45ab8001002e004c00f800516ae4bf400b8001027a0eac7cc8bd52016031c009800d010617ac0e9807f0bb619bc01683f107ea51fc2418e99028a32840458f5900ed0016006803307f200240028001004a2a8c465816d018e00c41bc814703f201ac1b0840101b600d41d993c106a100d6004800500020094551800d00660fe4018806b0802036c06388cb02da051c1b0837907ea4f0496940319546031c0fc80d71016590c8bd4025806600c40128549000200240358401001a0fe41e1841309b600142fc80db041637f41b081fd06f100960028001004a00c4030804923a6139c01983c3001201ac2008361001a)) (q (ReplayFast.packedGroup 4 0x2a1401191d3069e004401583b2802300340008009000e0014007816d057e2a148e9875f00464b4c1a78387018e2a8c0b394c3012614ca003c00f000a0c9420f8011000e2ff2008c00f0022001c01680051f1a00240008013002a23641f0932d1aaa2ac462b4013800e18a2008c007001e00147c68961064a00340278009000211ac1fa81bb1f2e176c2f6866f0022004c09f80190112016a00cc00900022fe4040947a80270014192800107ea258400481bb001a013c5bd96a500b62fe2008c6030002388c00881d30c4a154426c81408023180c0008009000a1d7c5a980cf0c3601fc841850127e215a40398bf916f6473409f828d0021001e0078005064a25840048f8d001a01940038f970bda11ac2028074801f005c009800f00120234000400f801e005e00081ff00122edc707859f25ba00340b6805105fd003e0078013000a003400b8019003605bc3ba80e88037004c0028009275a105c18c88fb0221006600b80050012000402c816f0eea015c5a74017800a0c6c004875f00020fd480583ab07e2020c01b80c71bb601fc20585010e6e4fc42ae82630931003e0048013000a0c6c0e0800d001e00640748775002d006600080090036031c041803709c201fc2b29082801f0004004801b018e004c002831b0382003400781010282) (q (ReplayFast.packedGroup 2 0x41ea84c30f06005c1b04001800e0004004800300d61004006830509b50026005800700120014000816d00c20de43c383608017002c0048007000a10dc1b3877b06f20ab4291400b80160014004800700023a7c1b0878702da0de2005c007000a002c21b4007800e003c00480050ebe0034000816d057e) (ReplayFast.packedGroup 0 0x5000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h43 h48 h58 h59 h60 h61 h64 h89 h90 h106 h107 h112 h122 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u57 := Z2912
  have u121 := Z2913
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z889 90),Z3854,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u90 Z1514 90),(R u57 Z2083 57)⟩,⟨⟨(R u71 Z309 71),Z2858,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3977,Z1013,Z1013⟩,Z1617,(R u106 Z2360 106)⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R (R Z3237 u59 59) u61 61) u191 191),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1158,Z4084,Z1158,Z1158⟩,Z1775,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z697 7),Z3446,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1371 u89 89),(R u6 Z1915 6),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2800,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z3910,Z926,Z926⟩,Z1539,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨(R u1 Z370 1),Z2895,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,(R u48 Z2390 48)⟩,⟨⟨Z580,Z3292,Z580,Z580⟩,⟨Z1196,Z4108,Z1196,Z1196⟩,Z1826,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3524,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u90 Z1403 90),(R u70 Z1951 70),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2817,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z3932,Z954,Z954⟩,Z1562,Z2281⟩,⟨⟨(R u106 Z451 106),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1086 70),Z4023,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),(R u48 Z2437 48)⟩,⟨⟨Z625,Z3325,Z625,Z625⟩,⟨(R Z1237 u26 26),Z4154,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1846,Z2625⟩,⟨⟨(R Z791 u112 112),Z3610,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1439,(R u71 Z1994 71),Z2730⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2838,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z3953,Z988,Z988⟩,Z1582,Z2317⟩,⟨⟨(R u43 Z490 43),Z3198,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u106 Z1730 106),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3384,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1339,Z1881,Z2648⟩,⟨⟨(R Z840 u89 89),Z3689,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1481,(R u48 Z2028 48),Z2756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3896,Z900,Z900⟩,(R u90 Z1519 90),(R u121 Z2107 121)⟩,⟨⟨(R u71 Z313 71),Z2869,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3982,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1622,Z2365⟩,⟨⟨Z562,Z3245,Z562,Z562⟩,⟨Z1172,Z4089,Z1172,Z1172⟩,(R Z1796 u107 107),Z2568⟩,⟨⟨(R u7 Z704 7),Z3489,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1380,(R u6 Z1923 6),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2804,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z3914,Z933,Z933⟩,Z1544,(R u43 Z2181 43)⟩,⟨⟨(R u1 Z383 1),Z2902,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4006,Z1057,Z1057⟩,(R u1 Z1649 1),(R u43 Z2395 43)⟩,⟨⟨Z599,(R (R Z3311 u112 112) u124 124),Z599,Z599⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,Z1832,Z2606⟩,⟨⟨(R u48 Z746 48),Z3547,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1409,(R u7 Z1965 7),Z2703⟩⟩,⟨⟨⟨Z163,Z2821,Z163,Z163⟩,⟨(R Z975 u148 148),Z3938,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1566,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u90 Z459 90),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1095 70),Z4028,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z631 u69 69),Z3351,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u90 Z1312 90),Z4160,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1850,Z2632⟩,⟨⟨(R u1 Z800 1),Z3633,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2002 71),Z2738⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2843,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z3961,Z993,Z993⟩,Z1586,(R Z2326 u125 125)⟩,⟨⟨Z503,(R (R Z3205 u122 122) u125 125),Z503,Z503⟩,⟨(R u7 Z1129 7),Z4065,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1742,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z670 70),Z3390,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1347 u59 59) u155 155),Z1889,(R u60 Z2652 60)⟩,⟨⟨(R Z866 u26 26),Z3746,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1490,Z2043,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2788,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3900,Z907,Z907⟩,(R u90 Z1525 90),(R u106 Z2148 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3988,Z1035,Z1035⟩,Z1629,Z2382⟩,⟨⟨Z566,Z3255,Z566,Z566⟩,⟨Z1181,Z4096,Z1181,Z1181⟩,Z1800,Z2574⟩,⟨⟨(R u71 Z717 71),Z3498,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1384 60),(R u70 Z1938 70),Z2680⟩⟩,⟨⟨⟨Z88,Z2808,Z88,Z88⟩,⟨Z942,Z3922,Z942,Z942⟩,Z1549,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),Z2907,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4012,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1658 1),(R u43 Z2401 43)⟩,⟨⟨Z609,Z3317,Z609,Z609⟩,⟨Z1213,Z4138,Z1213,Z1213⟩,Z1836,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u48 Z755 48),Z3559,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1418,(R u7 Z1973 7),Z2710⟩⟩,⟨⟨⟨Z189,Z2830,Z189,Z189⟩,⟨Z979,Z3942,Z979,Z979⟩,Z1571,Z2303⟩,⟨⟨Z474,(R (R Z3050 u107 107) u124 124),Z474,Z474⟩,⟨(R u70 Z1102 70),Z4034,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,Z2488⟩,⟨⟨(R u6 Z641 6),Z3359,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4167,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,Z1863,Z2640⟩,⟨⟨(R u1 Z811 1),Z3642,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1457,Z2011,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2847,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3967,Z998,Z998⟩,Z1601,(R u48 Z2331 48)⟩,⟨⟨(R Z524 u107 107),(R (R Z3209 u122 122) u125 125),(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u71 Z1144 71),Z4072,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u43 Z1751 43),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z677 70),Z3417,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1355,(R Z1900 u69 69),(R u60 Z2656 60)⟩,⟨⟨(R u90 Z873 90),Z3813,(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1502 u26 26),(R Z2062 u112 112),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3904,Z919,Z919⟩,Z1535,(R u106 Z2156 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2890,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z3992,Z1043,Z1043⟩,Z1635,(R u48 Z2386 48)⟩,⟨⟨Z576,(R Z3259 u125 125),Z576,Z576⟩,⟨Z1190,Z4101,Z1190,Z1190⟩,(R (R Z1820 u44 44) u164 164),Z2583⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1394 60),(R u70 Z1946 70),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2812,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z949,Z3928,Z949,Z949⟩,Z1555,(R u106 Z2264 106)⟩,⟨⟨(R Z417 u89 89),Z2911,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,⟨(R u57 Z1231 57),Z4149,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1840,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z777,Z3585,Z777,Z777⟩,Z1430,(R u7 Z1978 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2834,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3949,Z984,Z984⟩,Z1576,Z2309⟩,⟨⟨(R u43 Z481 43),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1113 7),Z4041,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u106 Z1721 106),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3376,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1325,(R Z1875 u5 5),Z2644⟩,⟨⟨(R u65 Z828 65),Z3661,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2019 48),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2854,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3971,Z1002,Z1002⟩,(R (R Z1612 u64 64) u160 160),Z2339⟩,⟨⟨Z532,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z532,Z532⟩,⟨(R u71 Z1152 71),Z4077,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u43 Z1760 43),Z2541⟩,⟨⟨(R u7 Z688 7),Z3427,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1365,Z1905,Z2660⟩,⟨⟨(R u90 Z880 90),Z3821,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1510,(R u57 (R u43 Z2076 43) 57),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2781,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3866,Z894,Z894⟩,Z1516,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u71 Z310 71),Z2859,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3978,Z1019,Z1019⟩,Z1618,(R u106 Z2361 106)⟩,⟨⟨Z554,Z3242,Z554,Z554⟩,⟨Z1163,Z4085,Z1163,Z1163⟩,Z1778,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3470,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1372 u89 89),(R u6 Z1918 6),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2801,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z3911,Z928,Z928⟩,Z1540,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨(R u1 Z373 1),Z2896,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z4003,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,(R u48 Z2392 48)⟩,⟨⟨Z581,Z3294,Z581,Z581⟩,⟨Z1198,Z4109,Z1198,Z1198⟩,Z1827,(R Z2592 u122 122)⟩,⟨⟨Z735,Z3525,Z735,Z735⟩,(R u90 Z1404 90),Z1952,(R Z2698 u124 124)⟩⟩,⟨⟨⟨Z141,Z2818,Z141,Z141⟩,⟨Z957,Z3935,Z957,Z957⟩,Z1563,Z2283⟩,⟨⟨(R u90 Z453 90),(R u121 Z2936 121),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),(R u48 Z2439 48)⟩,⟨⟨(R Z627 u69 69),Z3326,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u90 Z1306 90),Z4156,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1847,Z2627⟩,⟨⟨Z792,Z3611,Z792,Z792⟩,Z1440,(R u71 Z1997 71),Z2732⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2839,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z3954,Z989,Z989⟩,Z1583,Z2320⟩,⟨⟨(R u43 Z493 43),Z3199,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3385,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1344 u59 59) u155 155),Z1883,(R u60 Z2649 60)⟩,⟨⟨Z845,Z3690,Z845,Z845⟩,Z1483,Z2034,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2785,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3897,Z902,Z902⟩,(R u90 Z1520 90),(R u121 Z2109 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z3985,Z1031,Z1031⟩,Z1623,(R u106 Z2372 106)⟩,⟨⟨Z563,Z3246,Z563,Z563⟩,⟨Z1174,Z4090,Z1174,Z1174⟩,(R Z1797 u107 107),Z2570⟩,⟨⟨(R u7 Z706 7),Z3491,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1381,(R u6 Z1924 6),Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z3915,Z935,Z935⟩,Z1545,(R u43 Z2183 43)⟩,⟨⟨(R u1 Z385 1),Z2903,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z4007,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨(R Z601 u5 5),(R (R Z3313 u112 112) u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,Z1833,Z2610⟩,⟨⟨(R u48 Z749 48),Z3550,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u90 Z1412 90),(R u7 Z1967 7),Z2704⟩⟩,⟨⟨⟨Z164,Z2823,Z164,Z164⟩,⟨(R Z976 u148 148),Z3939,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1567,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u106 Z460 106),(R u121 Z3036 121),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1097 70),Z4030,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z632 u69 69),Z3352,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u90 (R Z1316 u89 89) 90),Z4161,(R u90 (R Z1316 u89 89) 90),(R u90 (R Z1316 u89 89) 90)⟩,Z1851,Z2633⟩,⟨⟨(R u1 Z802 1),Z3635,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2003 71),Z2739⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2844,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z994,Z3962,Z994,Z994⟩,Z1587,(R Z2327 u125 125)⟩,⟨⟨Z506,(R (R Z3206 u122 122) u125 125),Z506,Z506⟩,⟨(R u7 Z1130 7),Z4068,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z673 70),Z3412,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1348 u59 59) u155 155),Z1890,Z2653⟩,⟨⟨(R Z870 u26 26),Z3749,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1491,Z2049,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2790,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3901,Z911,Z911⟩,(R u90 Z1526 90),(R u106 Z2150 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3989,Z1037,Z1037⟩,Z1631,(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨Z569,Z3256,Z569,Z569⟩,⟨Z1184,Z4097,Z1184,Z1184⟩,Z1803,Z2577⟩,⟨⟨(R u71 Z720 71),Z3500,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 Z1385 60),(R u70 Z1940 70),Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2809,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3925,Z945,Z945⟩,Z1550,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z2908,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4013,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,⟨Z1214,Z4139,Z1214,Z1214⟩,Z1837,(R Z2617 u179 179)⟩,⟨⟨(R u48 Z758 48),Z3560,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1426 u124 124),(R u7 Z1974 7),Z2712⟩⟩,⟨⟨⟨Z190,Z2831,Z190,Z190⟩,⟨Z980,Z3944,Z980,Z980⟩,Z1572,Z2304⟩,⟨⟨Z477,Z3158,Z477,Z477⟩,⟨(R u70 Z1103 70),Z4035,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1715 u42 42),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3372,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z1866,Z2641⟩,⟨⟨(R Z814 u145 145),Z3644,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1462,(R u48 Z2013 48),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2849,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3968,Z999,Z999⟩,(R Z1608 u160 160),(R u48 Z2332 48)⟩,⟨⟨(R Z525 u107 107),Z3211,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1146 71),Z4073,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z679 70),Z3422,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1356,(R Z1901 u69 69),Z2657⟩,⟨⟨Z875,Z3817,Z875,Z875⟩,(R Z1506 u26 26),(R Z2063 u112 112),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3905,Z921,Z921⟩,Z1536,(R u106 Z2158 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2891,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3997,Z1045,Z1045⟩,Z1636,(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨Z577,(R Z3260 u125 125),Z577,Z577⟩,⟨Z1191,Z4104,Z1191,Z1191⟩,(R (R Z1823 u44 44) u164 164),Z2586⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u60 Z1395 60),(R u70 Z1947 70),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2813,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3929,Z950,Z950⟩,Z1558,(R (R (R Z2274 u107 107) u112 112) u124 124)⟩,⟨⟨Z421,(R u57 Z2926 57),Z421,Z421⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1675 65),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z618,Z3322,Z618,Z618⟩,⟨(R u57 Z1232 57),Z4151,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,Z2621⟩,⟨⟨(R Z787 u112 112),Z3598,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1431,(R u71 Z1988 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2835,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z3950,Z985,Z985⟩,Z1578,Z2311⟩,⟨⟨(R u43 Z484 43),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u7 Z1116 7),Z4042,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3378,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1328,(R Z1876 u5 5),Z2645⟩,⟨⟨(R u65 Z830 65),Z3663,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),(R u48 Z2022 48),Z2753⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2855,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3972,Z1003,Z1003⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2343 48)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u43 Z1763 43),Z2557⟩,⟨⟨(R u7 Z691 7),Z3430,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1366,(R u6 Z1909 6),(R u60 Z2661 60)⟩,⟨⟨(R u90 Z882 90),Z3823,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1511,(R u57 (R u43 Z2078 43) 57),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3868,Z898,Z898⟩,Z1517,(R u121 (R u106 Z2098 106) 121)⟩,⟨⟨(R u71 Z311 71),Z2862,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3980,Z1022,Z1022⟩,Z1620,(R u106 Z2362 106)⟩,⟨⟨Z556,Z3243,Z556,Z556⟩,⟨Z1168,Z4086,Z1168,Z1168⟩,Z1784,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3472,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1374 u89 89),(R u6 Z1920 6),Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2802,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z3912,Z929,Z929⟩,Z1541,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u1 Z379 1),Z2898,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z4004,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),(R u43 Z2393 43)⟩,⟨⟨Z590,Z3299,Z590,Z590⟩,⟨Z1200,Z4111,Z1200,Z1200⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨Z739,Z3545,Z739,Z739⟩,Z1406,Z1958,(R Z2699 u124 124)⟩⟩,⟨⟨⟨Z161,Z2819,Z161,Z161⟩,⟨Z963,Z3936,Z963,Z963⟩,Z1564,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u106 Z454 106),(R u121 Z2937 121),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1684 65),(R u48 Z2444 48)⟩,⟨⟨(R Z628 u69 69),Z3327,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1307 90),Z4157,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1848,Z2629⟩,⟨⟨(R u1 Z795 1),Z3613,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1999 71),Z2733⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2840,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z3955,Z990,Z990⟩,Z1584,(R Z2323 u125 125)⟩,⟨⟨Z495,Z3200,Z495,Z495⟩,⟨(R u7 Z1126 7),Z4063,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u106 Z1733 106),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z667 70),Z3386,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1345 u59 59) u155 155),Z1884,Z2650⟩,⟨⟨Z849,Z3696,Z849,Z849⟩,Z1484,Z2038,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3898,Z903,Z903⟩,Z1522,(R u106 Z2144 106)⟩,⟨⟨Z315,(R (R Z2880 u64 64) u184 184),Z315,Z315⟩,⟨Z1032,Z3986,Z1032,Z1032⟩,Z1626,(R u106 Z2374 106)⟩,⟨⟨Z564,Z3247,Z564,Z564⟩,⟨Z1176,Z4093,Z1176,Z1176⟩,(R Z1798 u107 107),Z2571⟩,⟨⟨(R Z709 u143 143),Z3495,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u60 Z1382 60),(R u6 Z1925 6),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3916,Z937,Z937⟩,Z1546,(R u43 Z2185 43)⟩,⟨⟨(R Z391 u137 137),Z2904,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z4008,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨(R Z602 u5 5),(R (R Z3315 u112 112) u124 124),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1210,Z4135,Z1210,Z1210⟩,Z1834,Z2613⟩,⟨⟨Z751,Z3553,Z751,Z751⟩,(R u90 Z1413 90),(R u7 Z1968 7),Z2706⟩⟩,⟨⟨⟨Z187,Z2824,Z187,Z187⟩,⟨(R Z977 u148 148),Z3940,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1569,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R u121 Z3038 121),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u70 Z1099 70),Z4031,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z633,Z3353,Z633,Z633⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4163,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,Z1852,Z2637⟩,⟨⟨(R u1 Z804 1),Z3639,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2004 71),Z2742⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2845,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3965,Z995,Z995⟩,Z1589,(R Z2328 u125 125)⟩,⟨⟨Z512,(R (R Z3207 u122 122) u125 125),Z512,Z512⟩,⟨(R u71 Z1139 71),Z4070,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u43 Z1748 43),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z674 70),Z3413,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1353,Z1892,Z2654⟩,⟨⟨(R Z871 u26 26),Z3756,(R Z871 u26 26),(R Z871 u26 26)⟩,Z1496,(R Z2059 u112 112),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2791,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3902,Z913,Z913⟩,Z1531,(R u106 Z2152 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2886,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z3990,Z1039,Z1039⟩,Z1632,(R u48 Z2384 48)⟩,⟨⟨Z574,Z3257,Z574,Z574⟩,⟨Z1186,Z4098,Z1186,Z1186⟩,Z1805,Z2579⟩,⟨⟨(R u71 Z721 71),Z3501,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1392,(R u70 Z1941 70),Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2810,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3926,Z947,Z947⟩,Z1552,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z409 65),Z2909,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1071 6),Z4014,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1661 u161 161),Z2424⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,⟨Z1215,Z4147,Z1215,Z1215⟩,Z1838,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z760,Z3581,Z760,Z760⟩,Z1428,(R u7 Z1976 7),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2832,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z3945,Z981,Z981⟩,Z1573,Z2306⟩,⟨⟨(R u43 Z478 43),Z3178,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,(R Z1718 u42 42),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3373,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u90 Z1321 90) u122 122),Z1869,Z2642⟩,⟨⟨(R u65 Z821 65),Z3645,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,(R u48 Z2016 48),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2850,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3969,Z1000,Z1000⟩,(R (R Z1609 u64 64) u160 160),(R u48 Z2333 48)⟩,⟨⟨(R Z526 u107 107),Z3231,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u71 Z1148 71),Z4075,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u43 Z1754 43),(R u121 Z2532 121)⟩,⟨⟨Z682,Z3424,Z682,Z682⟩,Z1357,(R Z1902 u69 69),(R u60 Z2658 60)⟩,⟨⟨(R u90 Z876 90),Z3818,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u90 Z1508 90),Z2064,Z2767⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2796,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3906,Z924,Z924⟩,Z1537,(R u106 Z2161 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2892,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3998,Z1048,Z1048⟩,Z1637,(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨Z578,(R Z3261 u125 125),Z578,Z578⟩,⟨Z1193,Z4106,Z1193,Z1193⟩,(R (R Z1824 u44 44) u164 164),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1396 u26 26),(R u70 Z1949 70),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2814,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3930,Z951,Z951⟩,Z1560,Z2276⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R u57 Z2927 57),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),(R Z2432 u112 112)⟩,⟨⟨Z619,Z3323,Z619,Z619⟩,⟨(R u57 Z1234 57),Z4152,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1842,Z2623⟩,⟨⟨(R Z789 u112 112),Z3599,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1433,(R u71 Z1991 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2836,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3951,Z986,Z986⟩,Z1579,Z2313⟩,⟨⟨Z486,(R (R (R Z3183 u58 58) u61 61) u190 190),Z486,Z486⟩,⟨(R u7 Z1118 7),Z4043,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u106 Z1724 106),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3380,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1334,Z1879,Z2646⟩,⟨⟨(R u65 Z834 65),Z3665,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1479 u89 89) u125 125),Z2023,Z2754⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2856,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3975,Z1004,Z1004⟩,Z1614,(R u48 Z2345 48)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1769,Z2560⟩,⟨⟨(R u7 Z694 7),Z3441,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1369 u89 89),(R u6 Z1912 6),(R u60 Z2662 60)⟩,⟨⟨Z884,Z3824,Z884,Z884⟩,(R u90 Z1512 90),(R u57 (R u43 Z2080 43) 57),Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z3895,Z899,Z899⟩,(R u90 Z1518 90),(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u71 Z312 71),Z2863,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3981,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1621,Z2363⟩,⟨⟨Z557,Z3244,Z557,Z557⟩,⟨Z1170,Z4088,Z1170,Z1170⟩,(R Z1794 u107 107),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3488,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1375,(R u6 Z1921 6),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2803,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3913,Z931,Z931⟩,Z1543,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨(R u1 Z382 1),Z2899,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z4005,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),(R u43 Z2394 43)⟩,⟨⟨Z596,Z3305,Z596,Z596⟩,⟨Z1202,Z4112,Z1202,Z1202⟩,Z1830,Z2594⟩,⟨⟨Z745,Z3546,Z745,Z745⟩,Z1407,(R u7 Z1962 7),Z2700⟩⟩,⟨⟨⟨Z162,Z2820,Z162,Z162⟩,⟨(R Z973 u148 148),Z3937,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1565,(R Z2298 u173 173)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R u121 Z2942 121),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1093 70),Z4027,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),(R u48 Z2450 48)⟩,⟨⟨(R Z630 u69 69),Z3328,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u90 Z1309 90),Z4158,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1849,Z2630⟩,⟨⟨(R u1 Z798 1),Z3632,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2000 71),Z2736⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2841,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z3956,Z992,Z992⟩,Z1585,(R Z2325 u125 125)⟩,⟨⟨Z501,Z3204,Z501,Z501⟩,⟨(R u7 Z1127 7),Z4064,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u106 Z1736 106),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z668 70),Z3388,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1346 u59 59) u155 155),Z1886,Z2651⟩,⟨⟨Z858,Z3742,Z858,Z858⟩,Z1485,Z2040,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3899,Z905,Z905⟩,Z1523,(R u106 Z2147 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z2881 u64 64) u184 184),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3987,Z1034,Z1034⟩,Z1628,(R Z2379 u112 112)⟩,⟨⟨Z565,Z3254,Z565,Z565⟩,⟨Z1178,Z4095,Z1178,Z1178⟩,Z1799,Z2573⟩,⟨⟨(R u71 Z714 71),Z3496,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1383,(R u70 Z1935 70),Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2807,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3921,Z939,Z939⟩,Z1547,(R u43 Z2188 43)⟩,⟨⟨(R u65 Z396 65),Z2906,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4011,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1655 1),(R u43 Z2399 43)⟩,⟨⟨(R Z604 u5 5),(R (R Z3316 u112 112) u124 124),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1212,Z4136,Z1212,Z1212⟩,Z1835,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u48 Z752 48),Z3555,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u90 Z1415 90),(R u7 Z1971 7),Z2707⟩⟩,⟨⟨⟨Z188,Z2829,Z188,Z188⟩,⟨Z978,Z3941,Z978,Z978⟩,Z1570,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R u121 Z3040 121),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u70 Z1100 70),Z4033,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1699,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3357,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4164,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,Z1860,Z2638⟩,⟨⟨(R u1 Z806 1),Z3641,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1456,Z2005,Z2745⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2846,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3966,Z996,Z996⟩,Z1595,Z2329⟩,⟨⟨(R Z522 u107 107),(R Z3208 u125 125),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1142 71),Z4071,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z676 70),Z3415,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1354,Z1895,(R u60 Z2655 60)⟩,⟨⟨Z872,Z3811,Z872,Z872⟩,Z1497,(R Z2061 u112 112),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3903,Z916,Z916⟩,Z1534,(R u106 Z2154 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2887,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3991,Z1041,Z1041⟩,Z1634,(R u48 Z2385 48)⟩,⟨⟨Z575,(R Z3258 u125 125),Z575,Z575⟩,⟨Z1187,Z4100,Z1187,Z1187⟩,Z1806,Z2580⟩,⟨⟨(R u71 Z723 71),Z3505,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 Z1393 60),(R u70 Z1944 70),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2811,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z3927,Z948,Z948⟩,Z1553,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z412 65),Z2910,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4015,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z613,Z3320,Z613,Z613⟩,⟨(R u57 Z1229 57),Z4148,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1839,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z771,Z3582,Z771,Z771⟩,Z1429,(R u7 Z1977 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2833,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z982,Z3946,Z982,Z982⟩,Z1575,Z2307⟩,⟨⟨Z480,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z480,Z480⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,Z1720,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3375,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1322,(R Z1874 u5 5),Z2643⟩,⟨⟨(R u65 Z824 65),Z3651,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1476 u89 89) u125 125),Z2017,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2853,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3970,Z1001,Z1001⟩,(R (R Z1610 u64 64) u160 160),Z2337⟩,⟨⟨Z527,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z527,Z527⟩,⟨(R u71 Z1150 71),Z4076,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u43 Z1757 43),Z2537⟩,⟨⟨Z686,Z3425,Z686,Z686⟩,Z1358,(R Z1903 u69 69),Z2659⟩,⟨⟨Z878,Z3820,Z878,Z878⟩,Z1509,(R u43 Z2075 43),Z2768⟩⟩⟩,⟨⟨⟨⟨Z35,Z2797,Z35,Z35⟩,⟨Z925,Z3909,Z925,Z925⟩,Z1538,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨Z368,Z2893,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨Z579,(R Z3263 u125 125),Z579,Z579⟩,⟨Z1194,Z4107,Z1194,Z1194⟩,(R (R Z1825 u44 44) u164 164),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3522,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u90 Z1402 90),(R u70 Z1950 70),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2815,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3931,Z952,Z952⟩,Z1561,Z2278⟩,⟨⟨(R u90 Z450 90),(R u57 Z2928 57),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R Z1079 u150 150),Z4020,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1679 65),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z622,Z3324,Z622,Z622⟩,⟨(R u57 Z1235 57),Z4153,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1845,Z2624⟩,⟨⟨(R Z790 u112 112),Z3602,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1434,(R u71 Z1993 71),Z2729⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z3952,Z987,Z987⟩,Z1581,Z2315⟩,⟨⟨(R u43 Z487 43),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u106 Z1727 106),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3382,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1336,Z1880,Z2647⟩,⟨⟨(R u65 Z837 65),Z3670,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2025 48),Z2755⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2857,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1009,Z3976,Z1009,Z1009⟩,Z1615,(R Z2354 u42 42)⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1773,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z695 7),Z3443,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1370 u89 89),(R u6 Z1914 6),Z2663⟩,⟨⟨(R u90 Z886 90),Z3825,(R u90 Z886 90),(R u90 Z886 90)⟩,(R u90 Z1513 90),(R u57 Z2081 57),Z2777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
