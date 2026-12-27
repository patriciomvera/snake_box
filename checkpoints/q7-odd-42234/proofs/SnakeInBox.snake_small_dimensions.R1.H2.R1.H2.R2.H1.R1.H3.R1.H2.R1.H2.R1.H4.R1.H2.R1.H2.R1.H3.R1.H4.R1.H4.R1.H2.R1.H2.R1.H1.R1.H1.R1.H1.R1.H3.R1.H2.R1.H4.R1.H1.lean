import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16712130791) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 3506553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16980091067) (lf 69825364451415)) (node (node (lf 1695903) (lf 17249067249) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 12214255623) (lf 129205167038635) (lf 129205167038635)) (lf 1153024871049330848) (lf 130307497435301)) (node (node (lf 2214797333) (lf 3309861) (lf 2214797333) (lf 2214797333)) (node (lf 16174686377) (lf 131951596797976) (lf 16174686377) (lf 16174686377)) (lf 981897982156300482) (lf 9150666052579048063144)) (node (node (lf 10671579287) (lf 3178833) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (lf 6107586579) (lf 132507192058031))) (node (node (node (lf 172037) (lf 140754200363192) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 3506559) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148511) (lf 1144037465621479582)) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 16107044871) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 13208364209916567142438)) (node (node (lf 50031738724379) (lf 3457327) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 139649252048936) (lf 12282388643) (lf 12282388643)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 15100813471) (lf 3391835) (lf 15100813471) (lf 15100813471)) (node (lf 136901614297241) (lf 15705358438) (lf 136901614297241) (lf 136901614297241)) (lf 5839151127) (lf 62129856946225))) (node (node (node (lf 9739988966106397196292) (lf 17181941948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174565) (lf 12214902838) (lf 31338833174565) (lf 31338833174565)) (lf 17114325167) (lf 140752589553824)) (node (node (lf 29139004465171) (lf 3195149) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 12482723857) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 9076870067985174806694)) (node (node (lf 981871590655615122) (lf 3522871) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 123157516910646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 139104127639757)) (node (node (lf 11208532131) (lf 3391845) (lf 11208532131) (lf 11208532131)) (lf 34638576115739) (lf 1794139) (lf 132507192074417))) (node (node (node (lf 385041) (lf 140204310388927) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 16107217008) (lf 128105521160357) (lf 128105521160357)) (lf 17248542905) (lf 15772442787)) (node (node (lf 47830433718291) (lf 3227925) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 16643981329) (lf 16040583343) (lf 16040583343)) (lf 127557309087880) (lf 136905372803303)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835849238) (lf 138550948364346) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448525) (lf 69826572574823)) (node (node (lf 55528894308389) (lf 3408241) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844155546) (lf 68725987057755) (lf 9445818463007429755056)))) (node (node (node (node (lf 286739) (lf 16577781943) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 69825364418639)) (node (node (lf 139273) (lf 17249050873) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 704519) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 1062975421309026468)) (node (node (lf 84122774184073) (lf 3309863) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 98967321215016) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 130307900334251)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119897) (lf 126458870415456) (lf 66524279119897) (lf 66524279119897)) (lf 1728659) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 8523833435) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 1089543) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 6510338141)) (node (node (lf 82814444134824463330082835) (lf 3293443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 13758931139) (lf 131407277777095)) (node (node (lf 10404224882845128286226) (lf 3309873) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1695823) (lf 68727060930605)) (node (node (lf 15100813465) (lf 3277149) (lf 15100813465) (lf 15100813465)) (node (lf 101716973658265) (lf 139653412798566) (lf 101716973658265) (lf 101716973658265)) (lf 52232641470535) (lf 13577312605488510992464))) (node (node (node (lf 368657) (lf 69826438225983) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 1089622) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 6778806307)) (node (node (lf 99516071190675) (lf 3326221) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 14630469649) (lf 7449468967) (lf 7449468967)) (lf 15503843527) (lf 57731273498665)) (node (node (lf 1946378261) (lf 3440955) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 131953610063926) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 132507057823917)) (node (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (lf 94905178124557991190806554) (lf 104576584825608357357961290) (lf 132507057856721))) (node (node (node (lf 647175) (lf 1153061708850118846) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12685090977) (lf 59930430971941)) (node (node (lf 47832447049751) (lf 3490073) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 17046683665) (lf 62125695672361) (lf 62125695672361)) (lf 50032947060803) (lf 136904835915945)) (node (node (lf 4228128799) (lf 3195205) (lf 4228128799) (lf 4228128799)) (node (lf 135801968320663) (lf 15301640278) (lf 135801968320663) (lf 135801968320663)) (lf 16174948559) (lf 69826572574767)) (node (node (lf 88255274414894044026257412) (lf 3359091) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 33539064504365) (lf 68725987057741) (lf 811091)))) (node (node (node (node (lf 1204359) (lf 206716307046456) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 3473789) (lf 56628003282983) (lf 56628003282983)) (lf 16980091061) (lf 140202833862875)) (node (node (lf 1187977) (lf 141303956250849) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 15033171975) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 61029942616103)) (node (node (lf 6789122479188201341064) (lf 3457321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 119858042454056) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 131407411765419)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974313) (lf 138553498501216) (lf 101717107974313) (lf 101717107974313)) (lf 1720516) (lf 140203773452495))) (node (node (node (lf 73735) (lf 68726792364093) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 1187973) (lf 127005875364007) (lf 127005875364007)) (lf 11732696719070832476190) (lf 12986944728738600452128)) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 135805726941351)) (node (node (lf 102814874558611) (lf 3424565) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834789) (lf 15704948788) (lf 33538661834789) (lf 33538661834789)) (lf 7449747535) (lf 13429788191944442740780)) (node (node (lf 2885984291) (lf 3375457) (lf 2885984291) (lf 2885984291)) (node (lf 16711622825) (lf 17047568510) (lf 16711622825) (lf 16711622825)) (lf 8120967255) (lf 13577312605488242360368))) (node (node (node (lf 630813) (lf 1720444884026638398) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 15033475168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 15504023779)) (node (node (lf 12147925139) (lf 3260687) (lf 12147925139) (lf 12147925139)) (node (lf 11879702695) (lf 15301640209) (lf 11879702695) (lf 11879702695)) (lf 15638077639) (lf 66528037642341)) (node (node (lf 4093911069) (lf 3195197) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 12482953274) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 139104127590573)) (node (node (lf 15235113123) (lf 3506535) (lf 15235113123) (lf 15235113123)) (lf 103916399648923) (lf 104576584825607806998102042) (lf 132507057660081))) (node (node (node (lf 9961593105864873607174) (lf 141304359002361) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 17248526497) (lf 13134550210374361710628)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318524526761) (lf 100065759117336) (lf 97318524526761) (lf 97318524526761)) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 6375596059) (lf 3211591) (lf 6375596059) (lf 6375596059)) (node (lf 9076626847213796245654) (lf 16643981398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 132506252353741) (lf 13503584177088541343790)) (node (node (lf 99517413499043) (lf 3506547) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 12839492374438441746460) (lf 2023651)))) (node (node (node (node (lf 1597587) (lf 140754200477928) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 3383707) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971869) (lf 140202699612367)) (node (node (lf 1204243) (lf 9482770506747171700960) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 61029808136231)) (node (node (lf 828750302635278472) (lf 3244331) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550840499) (lf 15704850472) (lf 12550840499) (lf 12550840499)) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 10805829789) (lf 3277145) (lf 10805829789) (lf 10805829789)) (node (lf 12416639129) (lf 131956697071716) (lf 12416639129) (lf 12416639129)) (lf 14094467220) (lf 9372026984762097385646))) (node (node (node (lf 1122439) (lf 14020088513050138345532) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 11275378728) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 17114325179) (lf 123709957996704)) (node (node (lf 14161240211) (lf 3178761) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 1876165) (lf 9076870068535266394278)) (node (node (lf 120407194820755) (lf 3359031) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 139650057355316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731143) (lf 132507057873069)) (node (node (lf 3422871587) (lf 3490145) (lf 3422871587) (lf 3422871587)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 189124053827670) (lf 132507192107217))) (node (node (node (lf 1679517) (lf 141304358953151) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 15436128358) (lf 128104447402149) (lf 128104447402149)) (lf 12819341473) (lf 15772475619)) (node (node (lf 12147990677) (lf 3490067) (lf 12147990677) (lf 12147990677)) (node (lf 12819226795) (lf 1916945) (lf 12819226795) (lf 12819226795)) (lf 127557309087940) (lf 132506789404901)) (node (node (lf 10805813403) (lf 3211583) (lf 10805813403) (lf 10805813403)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 9298240007368015970476)) (node (node (lf 55528088969251) (lf 3285391) (lf 55528088969251) (lf 55528088969251)) (lf 105015911211163) (lf 122060489179290) (lf 9445818464107210014896))) (node (node (node (lf 1302663) (lf 141304358969585) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 11274616839) (lf 102816082665643) (lf 102816082665643)) (lf 1153025970829459632) (lf 128108474425541)) (node (node (lf 819742003801809030) (lf 3359011) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16174686383) (lf 123155503644696) (lf 16174686383) (lf 16174686383)) (lf 120410416439491) (lf 16712081641)) (node (node (lf 10805829787) (lf 3195211) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813353) (lf 125358956118106) (lf 31339772813353) (lf 31339772813353)) (lf 6107619411) (lf 132507192090831)) (node (node (lf 125905692598437) (lf 3408249) (lf 125905692598437) (lf 125905692598437)) (lf 11658900734477227884572) (lf 69825498701911) (lf 1859763))))) (node (node (node (node (node (lf 155655) (lf 16712130743) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 3539321) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665325) (lf 52232909938719)) (node (node (lf 1695919) (lf 17249067233) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 12214919222) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 1062977070778040516)) (node (node (lf 1677893641) (lf 3162407) (lf 1677893641) (lf 1677893641)) (node (lf 8855234388183685070992) (lf 136349643374616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (lf 12470404365078690807826) (lf 140203907735759))) (node (node (node (lf 303109) (lf 8523849851) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 3539327) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705591) (lf 1144037465621381278)) (node (node (lf 1812127763) (lf 3227907) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 13208364209366475784230)) (node (node (lf 50029859659795) (lf 3178801) (lf 50029859659795) (lf 50029859659795)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 10805813401) (lf 3440987) (lf 10805813401) (lf 10805813401)) (node (lf 12416622761) (lf 131956831289446) (lf 12416622761) (lf 12416622761)) (lf 6376054855) (lf 62129856913457))) (node (node (node (lf 11342651529) (lf 16980476092) (lf 11342651529) (lf 11342651529)) (node (lf 31339370061863) (lf 12482723845) (lf 31339370061863) (lf 31339370061863)) (lf 17114325151) (lf 1859683)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 12483436602) (lf 4228243499) (lf 4228243499)) (lf 12027664488512300269574) (lf 1908841)) (node (node (lf 981886983952621714) (lf 3277113) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973740181) (lf 125356540198966) (lf 101716973740181) (lf 101716973740181)) (lf 14966989007) (lf 139104127639725)) (node (node (lf 11476967587) (lf 3424613) (lf 11476967587) (lf 11476967587)) (lf 94905178124558541550665770) (lf 52233044189211) (lf 141303419363537))) (node (node (node (lf 647185) (lf 140204310257855) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 16643981317) (lf 128104447385737) (lf 128104447385737)) (lf 12819243169) (lf 8634112179769926238370)) (node (node (lf 30238650343447) (lf 3277077) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 16644186232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127557309071496) (lf 16175145191)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579116744491030) (lf 139650460008506) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123709085573325) (lf 62129856897103)) (node (node (lf 55528894341157) (lf 3441009) (lf 55528894341157) (lf 55528894341157)) (lf 846779546229620890) (lf 53332555816989) (lf 1007715)))) (node (node (node (node (lf 548883) (lf 1144050661371723958) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 3391869) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 69825364418591)) (node (node (lf 270353) (lf 141304224686305) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 1106006) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 3375401) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 100066832859176) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 130307900137643)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (node (lf 66524279021593) (lf 15705309280) (lf 66524279021593) (lf 66524279021593)) (lf 14698569923) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 8523833403) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 139269) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 53332690051153)) (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 1614019) (lf 131407277777063)) (node (node (lf 10404368998033204142098) (lf 3277107) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 68726792429645)) (node (node (lf 8264866511433774596240) (lf 3342685) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614280873) (lf 16108044400) (lf 136901614280873) (lf 136901614280873)) (lf 52232641470487) (lf 13577312605488510992432))) (node (node (node (lf 630801) (lf 1720444884832075870) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 14630469637) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 6913024067)) (node (node (lf 10268876947) (lf 3162383) (lf 10268876947) (lf 10268876947)) (node (lf 7449600047) (lf 14630920282) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 66528037642343)) (node (node (lf 4093878299) (lf 3506491) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 136351656640566) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 139104396091597)) (node (node (lf 12013854883) (lf 3408231) (lf 12013854883) (lf 12013854883)) (lf 105016045559979) (lf 104576584825608357357961242) (lf 132507057856689))) (node (node (node (lf 385055) (lf 1153061708849987774) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 17046683653) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248526521) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215841098488869093392) (lf 17046839422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 50033081278531) (lf 15638257833)) (node (node (lf 6375612447) (lf 3227973) (lf 6375612447) (lf 6375612447)) (node (lf 7010591510958326464662) (lf 15435874390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 3391859) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 68725987057693) (lf 811059)))) (node (node (node (node (lf 1335431) (lf 141303956300009) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 3506557) (lf 56628540153895) (lf 56628540153895)) (lf 16980091053) (lf 123710025195679)) (node (node (lf 1319057) (lf 17249018097) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 15033491552) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 61029808365639)) (node (node (lf 720660063086346376) (lf 3522857) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405331) (lf 123156577386536) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 129207851638955)) (node (node (lf 53328528777241) (lf 3539287) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974297) (lf 139653010145376) (lf 101717107974297) (lf 101717107974297)) (lf 14094467220) (lf 140203773452463))) (node (node (node (lf 188423) (lf 1711436586065690716) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 10200743941) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819325111) (lf 123710025113761)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 15369543875) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3473717) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 131953475846196) (lf 33538661834773) (lf 33538661834773)) (lf 5302214727) (lf 132507057873125)) (node (node (lf 3422855203) (lf 3408225) (lf 3422855203) (lf 3422855203)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (lf 6510272537) (lf 13577312604388730732592))) (node (node (node (lf 630829) (lf 14093884496544365527102) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371806279240076607646) (lf 15772459235)) (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 15302008932) (lf 12819243183) (lf 12819243183)) (lf 14027382921) (lf 62129454227497)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 8338730055520019054755) (lf 3539303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399583387) (lf 122610245001371) (lf 141303419314385))) (node (node (node (lf 1302673) (lf 141304359002353) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 1187975) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12416589985) (lf 13134568224772871192612)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702701) (lf 102264782405656) (lf 11879702701) (lf 11879702701)) (lf 129206509478091) (lf 16712016101)) (node (node (lf 4228112407) (lf 3227975) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651826838) (lf 16912449622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175079633) (lf 13503584176538181550126)) (node (node (lf 125905692565667) (lf 3539315) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810925) (lf 1826911) (lf 2023635)))) (node (node (node (node (lf 1597603) (lf 1153058410315186360) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 3408255) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298010295745849426076) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 14161600707) (lf 13208364209916567371846)) (node (node (lf 828750302635262088) (lf 3260715) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170915) (lf 131952670539816) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 123705863954589) (lf 3293529) (lf 123705863954589) (lf 123705863954589)) (node (lf 16711622839) (lf 136354743648356) (lf 16711622839) (lf 16711622839)) (lf 1605780) (lf 9372022478413690945710))) (node (node (node (lf 1237127) (lf 141304224653501) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 12080021509) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819292335) (lf 140752589668512)) (node (node (lf 7748434236364146507923) (lf 3211529) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 15369609413) (lf 8781695141208057757862)) (node (node (lf 120409073901723) (lf 3408183) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 102266795671606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 139104127639781)) (node (node (lf 6644097059) (lf 3514795) (lf 6644097059) (lf 6644097059)) (node (lf 34638710399027) (lf 139654620758136) (lf 34638710399027) (lf 34638710399027)) (lf 189122443132952) (lf 132507192107185))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 1916933) (lf 128104984289447) (lf 128104984289447)) (lf 17248542909) (lf 15504007363)) (node (node (lf 6641530511650192507012) (lf 3522835) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 1917073) (lf 16040452267) (lf 16040452267)) (lf 114362498449544) (lf 136904835916005)) (node (node (lf 10537361557) (lf 3244351) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 15704997946) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62128917192781) (lf 9298226494919463764140)) (node (node (lf 55528894275619) (lf 3309935) (lf 55528894275619) (lf 55528894275619)) (lf 102816351084699) (lf 120410617757850) (lf 8892402629997261095088))) (node (node (node (lf 1433735) (lf 141304358969569) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 11275395112) (lf 129204361732267) (lf 129204361732267)) (lf 1153025970829459616) (lf 130307766132933)) (node (node (lf 819742003734659206) (lf 3391779) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879686313) (lf 125354526933016) (lf 11879686313) (lf 11879686313)) (lf 129206509461699) (lf 136905372803241)) (node (node (lf 10805829783) (lf 3244363) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813337) (lf 126458467762266) (lf 31339772813337) (lf 31339772813337)) (lf 5839151171) (lf 132507192090799)) (node (node (lf 125906229469349) (lf 3424633) (lf 125906229469349) (lf 125906229469349)) (lf 12685107381) (lf 69825498701903) (lf 1728691))))) (node (node (node (node (node (lf 286727) (lf 17114783975) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 3187075) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 141304224751857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 1062977070778040484)) (node (node (lf 3825410069) (lf 3211559) (lf 3825410069) (lf 3825410069)) (node (lf 1466419) (lf 138548666662936) (lf 1466419) (lf 1466419)) (lf 1679437) (lf 131407546245291)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (node (lf 31339638497305) (lf 139652607492186) (lf 31339638497305) (lf 31339638497305)) (lf 1794259) (lf 140203907735727))) (node (node (node (lf 565253) (lf 8389615707) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 57349) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 1144036915530023070)) (node (node (lf 3422773267) (lf 3260675) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 128108608643239)) (node (node (lf 50031738740763) (lf 3211569) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 123705863938201) (lf 3490139) (lf 123705863938201) (lf 123705863938201)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (lf 6376054807) (lf 62129722695761))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 12483338298) (lf 31339370061861) (lf 31339370061861)) (lf 105015911309487) (lf 6913040483)) (node (node (lf 10182728842672787832836) (lf 3260685) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449468971) (lf 704529) (lf 7449468971) (lf 7449468971)) (lf 12027736546106338197510) (lf 62129454243941)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 126456051843126) (lf 103916265447589) (lf 103916265447589)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 12013838499) (lf 3457381) (lf 12013838499) (lf 12013838499)) (lf 94905178124558541550665754) (lf 51133398278171) (lf 132507191877809))) (node (node (node (lf 253959) (lf 140203773386943) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248542897) (lf 1876069)) (node (node (lf 47832447000599) (lf 3211543) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 16912449553) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 132506789404841)) (node (node (lf 846764701413228692) (lf 3490115) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 101717107859607) (lf 14630469718) (lf 101717107859607) (lf 101717107859607)) (lf 132505178595533) (lf 62129856897071)) (node (node (lf 88253503491431971867082756) (lf 3457393) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855786745484361882) (lf 68725718605901) (lf 1007699)))) (node (node (node (node (lf 548899) (lf 2039929) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 3416479) (lf 56627600613411) (lf 56627600613411)) (lf 12685058221) (lf 105784551419033653416149022)) (node (node (lf 401425) (lf 17249050865) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 14630469639) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 1892455)) (node (node (lf 88520954912905) (lf 3408169) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 102265856147496) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 131407411962059)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11511308765289750265880) (lf 131956428636256) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14698569875) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 8255135803) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 1187845) (lf 127005338427555) (lf 127005338427555)) (lf 11732412989545260630046) (lf 6510321745)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 15369543875) (lf 135805324288167)) (node (node (lf 102815008792731) (lf 3375413) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286643) (lf 125356405981236) (lf 33538930286643) (lf 33538930286643)) (lf 5436465223) (lf 68726792429613)) (node (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (node (lf 136901614280857) (lf 16644915320) (lf 136901614280857) (lf 136901614280857)) (lf 47834326425623) (lf 111225344864161882050265136))) (node (node (node (lf 368645) (lf 1720444884832075838) (lf 368645) (lf 368645)) (node (lf 89464347790445215167578120) (lf 14630821978) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866527) (lf 6913024035)) (node (node (lf 99516339626131) (lf 3211535) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 15033171985) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1035941177349128326) (lf 62129454243881)) (node (node (lf 6241361947) (lf 3522875) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 138550679928886) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 139104396091565)) (node (node (lf 15235080355) (lf 3424615) (lf 15235080355) (lf 15235080355)) (lf 105016045559963) (lf 104576584825608357357895706) (lf 141303419347153))) (node (node (node (lf 647199) (lf 1153061708313116862) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 17046741118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12685025441) (lf 13134568226422340206660)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124826914795126800) (lf 92369177608216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1486230763086635074) (lf 136905372803301)) (node (node (lf 2080595991) (lf 3342661) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925158) (lf 1917014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101206733) (lf 69826438291503)) (node (node (lf 99517145063587) (lf 3424627) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 12839366271999406604316) (lf 679987)))) (node (node (node (node (lf 1597575) (lf 136905775456441) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 3539325) (lf 56628540137507) (lf 56628540137507)) (lf 16980091037) (lf 140202833862863)) (node (node (lf 1450129) (lf 17249018081) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 61029808365607)) (node (node (lf 828750302635278484) (lf 3162411) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 92484965266054652776169490) (lf 125355600674856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241755205) (lf 1071986469458690250)) (node (node (lf 10625473221738958618640) (lf 3178841) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136901614297269) (lf 126459138850916) (lf 136901614297269) (lf 136901614297269)) (lf 1720468) (lf 8855513644349823500462))) (node (node (node (lf 319495) (lf 1711436586065690684) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 10201636888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325103) (lf 141302345490593)) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 11274616849) (lf 15906349229) (lf 15906349229)) (lf 1679557) (lf 135805189808295)) (node (node (lf 120409073885339) (lf 3506485) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 136351522422836) (lf 33538930286629) (lf 33538930286629)) (lf 7449731147) (lf 139104396091627)) (node (node (lf 6644080675) (lf 3440993) (lf 6644080675) (lf 6644080675)) (node (lf 136901614182553) (lf 138554572243056) (lf 136901614182553) (lf 136901614182553)) (lf 8120885273) (lf 132507192107241))) (node (node (node (lf 9887797121271134814212) (lf 141304358953199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 15301910628) (lf 97318121824421) (lf 97318121824421)) (lf 12819341497) (lf 15369789635)) (node (node (lf 10537345173) (lf 3326223) (lf 10537345173) (lf 10537345173)) (node (lf 16040468655) (lf 15435874321) (lf 16040468655) (lf 16040468655)) (lf 15638077637) (lf 66527500738601)) (node (node (lf 6241361941) (lf 3309885) (lf 6241361941) (lf 6241361941)) (node (lf 34638441930775) (lf 123157785346106) (lf 34638441930775) (lf 34638441930775)) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 1351717) (lf 3309933) (lf 1351717) (lf 1351717)) (lf 105015911276715) (lf 122060489244874) (lf 141303419314353))) (node (node (node (lf 1433745) (lf 141304359002337) (lf 1433745) (lf 1433745)) (node (lf 1342104577880981547) (lf 10200743943) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 17248428193) (lf 13134568226422339960868)) (node (node (lf 100615985488019) (lf 3211553) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702697) (lf 10201251864) (lf 11879702697) (lf 11879702697)) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 6375596055) (lf 3342663) (lf 6375596055) (lf 6375596055)) (node (lf 9076653868811560468630) (lf 17046683734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8855446076609906966672) (lf 132507192090855)) (node (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810909) (lf 53332690034775) (lf 2023603)))) (node (node (node (node (lf 873787397950718084) (lf 140754200477880) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 3441023) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 1144037465621479630)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 1916935) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 13208364209916567371814)) (node (node (lf 1269787) (lf 3309867) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 136350717116456) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 1071985919098699946)) (node (node (lf 10805829785) (lf 3342681) (lf 10805829785) (lf 10805829785)) (node (lf 101717107875993) (lf 138553766936676) (lf 101717107875993) (lf 101717107875993)) (lf 6376054867) (lf 1974385))) (node (node (node (lf 1368199) (lf 17181941996) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 12080685108) (lf 1384489) (lf 1384489)) (lf 12819292319) (lf 1153045214564843680)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 12214255633) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 120409073868947) (lf 3424567) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 12214517814) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 100949364644900102929465414) (lf 130307900350669)) (node (node (lf 6644129827) (lf 3195235) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399019) (lf 139654889193596) (lf 34638710399019) (lf 34638710399019)) (lf 189124053745688) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 141304358887615) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 1917061) (lf 128105521160359) (lf 128105521160359)) (lf 12819308721) (lf 15504007331)) (node (node (lf 1237015) (lf 3178773) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 16107044881) (lf 12819226791) (lf 12819226791)) (lf 1044949476048404616) (lf 15638257893)) (node (node (lf 12684861595) (lf 3277119) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 131953878499386) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12396644407632502292496) (lf 9298240007367613317292)) (node (node (lf 29140078370853) (lf 3342703) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844221098) (lf 999919527894007962) (lf 9445818464107209818288))) (node (node (node (lf 1695879) (lf 17249067257) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 12080021511) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970829394080) (lf 130307766132901)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 126454038577176) (lf 132503030833321) (lf 132503030833321)) (lf 129207314800843) (lf 16175145129)) (node (node (lf 12819112095) (lf 3342667) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136309) (lf 15705260122) (lf 66524279136309) (lf 66524279136309)) (lf 5839151123) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (lf 12685107373) (lf 69825498701855) (lf 135255098540210))))) (node (node (node (node (node (lf 548871) (lf 17114783927) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 3219847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 69825364451359)) (node (node (lf 1187857) (lf 141304224751841) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 12483354682) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 1044961022799544484)) (node (node (lf 84626873552489231146975240) (lf 3227943) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691421747) (lf 139648178307096) (lf 3691421747) (lf 3691421747)) (lf 5436448843) (lf 130307900334283)) (node (node (lf 12819095703) (lf 3227987) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119913) (lf 125359358771296) (lf 66524279119913) (lf 66524279119913)) (lf 1728707) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 8389615675) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 1105925) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 1843297)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 1459208065340948484) (lf 135805726957799)) (node (node (lf 50031738707987) (lf 3244337) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 12080300084) (lf 12550824083) (lf 12550824083)) (lf 1062963875027697860) (lf 68727060930637)) (node (node (lf 15100813469) (lf 3195229) (lf 15100813469) (lf 15100813469)) (node (lf 16711622837) (lf 138553901154406) (lf 16711622837) (lf 16711622837)) (lf 5839052823) (lf 62129722499121))) (node (node (node (lf 237585) (lf 2089087) (lf 237585) (lf 237585)) (node (lf 57728185999397) (lf 704517) (lf 57728185999397) (lf 57728185999397)) (lf 105015911309471) (lf 6778806339)) (node (node (lf 86321931657363) (lf 3293453) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 1187926) (lf 4228243495) (lf 4228243495)) (lf 15503777987) (lf 66527500755045)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 15704965174) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 15235063971) (lf 3539301) (lf 15235063971) (lf 15235063971)) (lf 94905178115550791936065562) (lf 52232909905947) (lf 141303419347177))) (node (node (node (lf 385031) (lf 1153061708850118878) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 16912449541) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248542881) (lf 59930162520101)) (node (node (lf 47832446984211) (lf 3277079) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 16912621692) (lf 62125695688745) (lf 62125695688745)) (lf 50033081294923) (lf 16712016103)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (node (lf 135802505322647) (lf 15033172054) (lf 135802505322647) (lf 135802505322647)) (lf 15101206735) (lf 69826572574799)) (node (node (lf 88255274378863047984037892) (lf 3482023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1548349) (lf 68725718605853) (lf 1007667)))) (node (node (node (node (lf 9518817198302440767492) (lf 8121032761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 3441021) (lf 30239724216359) (lf 30239724216359)) (lf 12685058205) (lf 123710025195727)) (node (node (lf 663569) (lf 17249050849) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 14630838362) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 61029942616163)) (node (node (lf 101715094446217) (lf 3424553) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873587) (lf 11274993704) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 131407411962027)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (node (lf 12416639157) (lf 136354475212896) (lf 12416639157) (lf 12416639157)) (lf 14161584277) (lf 140203773485231))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 1089553) (lf 127005875298467) (lf 127005875298467)) (lf 11732696719070832541726) (lf 6510321697)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 13758931139) (lf 131407143526567)) (node (node (lf 120407194837147) (lf 3391797) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 126455917625396) (lf 31339638579237) (lf 31339638579237)) (lf 6376005711) (lf 13429734148748914294828)) (node (node (lf 2617548835) (lf 3342687) (lf 2617548835) (lf 2617548835)) (node (lf 12416524441) (lf 16913350780) (lf 12416524441) (lf 12416524441)) (lf 12617996332616565440534) (lf 13577312605488510795824))) (node (node (node (lf 368669) (lf 1720444884831944766) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 15033171973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833775) (lf 13060754226330580041762)) (node (node (lf 10537312403) (lf 3244303) (lf 10537312403) (lf 10537312403)) (node (lf 11879702699) (lf 15033573472) (lf 11879702699) (lf 11879702699)) (lf 15637995717) (lf 66527500754985)) (node (node (lf 2214830101) (lf 3178813) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 139650191573046) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 139104127590605)) (node (node (lf 12013887651) (lf 3457383) (lf 12013887651) (lf 12013887651)) (lf 103916399648939) (lf 104576584816600607743361050) (lf 141303419347121))) (node (node (node (lf 647215) (lf 1148553160883421374) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248526513) (lf 13134568226422340206628)) (node (node (lf 87421443301523) (lf 3244315) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124826914660876304) (lf 98966247473176) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 113813212455107) (lf 16175145189)) (node (node (lf 4228112411) (lf 3162439) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651925142) (lf 16107044950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16174948557) (lf 13503521126143398363182)) (node (node (lf 125905424130211) (lf 3473779) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 12839492372788972978204) (lf 1666398938913718322)))) (node (node (node (node (lf 1335443) (lf 141303956185273) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 3359103) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971885) (lf 140202833862815)) (node (node (lf 1712273) (lf 17248952545) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 56631493189671)) (node (node (lf 828746454143238280) (lf 3195179) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282405043) (lf 126455112319016) (lf 12282405043) (lf 12282405043)) (lf 7315497029) (lf 1071986469458690218)) (node (node (lf 88521357631641) (lf 3227993) (lf 88521357631641) (lf 88521357631641)) (node (lf 12416639145) (lf 15705342052) (lf 12416639145) (lf 12416639145)) (lf 14094467220) (lf 9372026984762365821102))) (node (node (node (lf 581639) (lf 1711436586065559612) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 11274616837) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819325087) (lf 140752589668560)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 11275477032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369609413) (lf 9076870068535266394310)) (node (node (lf 102815008776339) (lf 3522869) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 138550545711156) (lf 33538930286613) (lf 33538930286613)) (lf 6375989319) (lf 132507057873101)) (node (node (lf 2886000675) (lf 3473761) (lf 2886000675) (lf 2886000675)) (node (lf 9150418326558640242840) (lf 139654083887216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8120967193) (lf 141303419363565))) (node (node (node (lf 1417373) (lf 141304358953183) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 15435874309) (lf 101716168335525) (lf 101716168335525)) (lf 12819341489) (lf 15369789603)) (node (node (lf 12147957909) (lf 3391763) (lf 12147957909) (lf 12147957909)) (node (lf 11745452199) (lf 15436226662) (lf 11745452199) (lf 11745452199)) (lf 15637979273) (lf 66528037642281)) (node (node (lf 6241624093) (lf 3162431) (lf 6241624093) (lf 6241624093)) (node (lf 31339772698647) (lf 125356808634426) (lf 31339772698647) (lf 31339772698647)) (lf 53331750412365) (lf 8855504637150434525356)) (node (node (lf 29139809902627) (lf 3211631) (lf 29139809902627) (lf 29139809902627)) (lf 105015911276699) (lf 122060489244826) (lf 9445818464107210014928))) (node (node (node (lf 1695889) (lf 17249067261) (lf 1695889) (lf 1695889)) (node (lf 1342104577746755618) (lf 10201653272) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 855787295642878112) (lf 130307766132963)) (node (node (lf 711652314142883974) (lf 3277089) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030849705) (lf 119856968712216) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 15638241449)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (lf 1728595) (lf 140203907735787)) (node (node (lf 99517413531813) (lf 3375481) (lf 99517413531813) (lf 99517413531813)) (lf 11658617006051033448476) (lf 69825498701915) (lf 1859795)))) (node (node (node (node (lf 73733) (lf 136905708339384) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3473791) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 1008928926708908190)) (node (node (lf 3422724115) (lf 3195139) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 1917063) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 13208337187768711561254)) (node (node (lf 50029859676187) (lf 3522861) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 138549740404776) (lf 12550856883) (lf 12550856883)) (lf 15906480331) (lf 1941613)) (node (node (lf 123705863954585) (lf 3359067) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297257) (lf 139653278580836) (lf 136901614297257) (lf 136901614297257)) (lf 5839151175) (lf 62129856946281))) (node (node (node (lf 1630343) (lf 140754468831420) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 12214255621) (lf 26940786663461) (lf 26940786663461)) (lf 17114325175) (lf 1153045214564843680)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 12215001142) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 9076870068535266164902)) (node (node (lf 837756402579759250) (lf 3473719) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 119858981978166) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448523) (lf 130307900350637)) (node (node (lf 87650737709102135901454371) (lf 3375461) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638710399003) (lf 189124053827608) (lf 132507192074449))) (node (node (node (lf 253969) (lf 141304358756543) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 12819308705) (lf 15772442819)) (node (node (lf 30238247673875) (lf 3195157) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 16107315312) (lf 16040452263) (lf 16040452263)) (lf 127556637982856) (lf 128108608659625)) (node (node (lf 10805813397) (lf 3309887) (lf 10805813397) (lf 10805813397)) (node (lf 11437233557518980268054) (lf 136351925076026) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 12396716465226540220432) (lf 1957999)) (node (node (lf 55528357437477) (lf 3375473) (lf 55528357437477) (lf 55528357437477)) (lf 855787295844221082) (lf 53332555817037) (lf 9445818464106941382832))) (node (node (node (lf 1433759) (lf 141304358904033) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 12080701492) (lf 129204227498147) (lf 129204227498147)) (lf 1153025970560958624) (lf 128108474179749)) (node (node (lf 13745439023113) (lf 3227941) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 15704719384) (lf 16174686381) (lf 16174686381)) (lf 129207314768067) (lf 16712016041)) (node (node (lf 14966595743) (lf 3457359) (lf 14966595743) (lf 14966595743)) (node (lf 31339772715033) (lf 131956025983066) (lf 31339772715033) (lf 31339772715033)) (lf 6107586627) (lf 132507192058063)) (node (node (lf 6641602578041397330052) (lf 3473785) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685107357) (lf 52232909938767) (lf 17114800375))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32ee257859099731d4402e4cb7867a24b445b8a17109532d63be8868996720dc658c9f9141728345054caf912a2062656c5f3109d32ae43c881899532fe44964ca788722fba457c9c10d3a22bc4e54ca58bee213a651c317071e0dba650c5730c7d31e663c8910993f0c042404c9d8b0a175a64dc8b5126d3266209805c992f27e4506892f0679325645789c10ce1324e444881c98ef21f44448c7699230eac40f4c8f985e24ca646c3a303f6099a645c84d191327dc643ca19142d32163908a52990731644fb4c818f6231fe4fd89fd13c5229e453812a98fb178441b4c7b8c8a19c263cc9e713fd31de535882314cd241e4fa890698eb0e6c40d4c738786251645b894498e321dc41e4c6f861231b60118021067931ae1cd881c98d31bbc633c4b909c5319636d881898c71cec41f4c37874e224c40d497393ea25ca450c071119a228448b8272923730dc49748a791e2229c48d827298c30c5c401839506e1317e448881898bb276448d4c5b86120fb419c4c599432272262bc7f30b293156322866e98a71ffc43d881c98a3103402e4c4f8d0e1a14292874900b9311e2a78c46989b0a2438e4c4b8eea1c72624c8010ff9311e1708084988b1ffc43c88669887147c154805c8e131c245c54c418a3e176a61fc51f107930f63fd83d10bad30ee32b87fc9873270461bca0d13f130d61ad869d127e273e4f389ce981b0ce4605c1d50d111c266068b9118161c243858c198802210a606cc0b05122a4c528882516ee303460c4c3387be062c2eb4c198e12302c1438289159e2a4c5288823104a2e4c5bb84ff18320074607c13d0bad300e21b83de8e13302c1448a9314a2303c38487fb181a2ddc4148b93180630c621c83de985f22cc4e24c2d81ca0d72614c21306b5300e5288a9318160a2438480b90b0e0072384cc0b050e2b3c5498a510e1230a45c9882310522e445bb813b027a04d40428c0317e630ae38a85510ba930a66058287159e2a4c6148b91104a2ddc60c85d49853303c42cc87710811c266058c0f185217745bb8829172620945c8870907be1fd4421870510dd1c261ea884110b2210c38487fc9853303c2ed8b77105220945c98b911852217c4204c299816176c5bb88251722303c4148b93185221dc60d4c298e0a216c41f4c1b87be1fd44344c0f98160a1c1448acf152629441e98c0f172610045c8882516ee30342ee8c198c3618640424c17900a304e32c87fc98231bfc40c4bff801e078c5ff4c0f98160f4c1448a9314a220a45bb85db181b16342c5801c9817303460787f71822302c5c988290bb62dda605cc11181a303c3fc83e307ca1fdc5678a9314a211342258c0b010a1c646138b91104a2ddc30c85dc9823303460787f907c60f945678a9314a230445c9844d0896021427984fd182d303e6068acf152629446078b931852302c38e8c1307c60f84192832718320072609ca93159e303c5c98c2918161c7438b8c0d14a2309c60d8b91104a2ddc27e80850896304c1f24c29981e2e4c6068acf1526294422683e107ca1fec1928327003a306c38d8c27172220945bb861b0bb9309e2058bf298372b3c52884ff09ea305e5bb88251722102c204805c981f30345678a9314a2208c4148b9116ee303c27f8c1107c6304e1928327003930464118b9108163042607c71b17e6102c1f187fb0bb530365678a9314a230340ae8c13027604f46018c1518162e4c4118c1117222fcc6074c158e2e1c7415a851f00b9304e6098c0d981a04f41938b7707ba20a421c8b92981b2b3c5498a511806306c09d8135181a007419283dd182a1c5c38e8bf309fa2e440428823182d306e5288a9316ee20a45c98c1b003a0c94611c43907b9306e611814102b62ddc4128b9118362e3c5288a931806309c1ee8c1518321c72613c7e30ff60c7c18c884316822cac38f87350e760df45c68b870da22f4c4fc88af138219b4612c4a30b31308e5bb882517222944567812d18432fcc4214c1f817a165a60dca511526300c60f8325003a306c606cacf1526294409d8135180a13fc5f9871d1722208c6064c1f94a22a4c6018acf07ba060c60a87170e3a147c60c801d183604d427e805d010a0acc60ec2dd03a5306e5bb8829104a2e4c5c88871108130665678a9309fe13ec5bb80851052305e2258b92982b060c5678a9314a20b84042878d0a962e4c607882310522e445bb813517e5304e5bb882508022e42608cacf14a2208c4148b9116ee102427b805c981f2b3c5498a510e361c6432f8661003a04f409b8b77105230365c98c0b8f1e1e340424c09919a301e02a88c19142230244dc89b001d301632f84ff0e35300e32f8661003930060078bff80aa226c50288be97fb281444d4bfb86b627dc5fcca1912712fde368866e97eb232c502898097e71d0c3a0805c97e313f430c85d497df0c641fd83de97db1fe43fa8bd497d7108c4264be989f212825f3c215042e2f960078071113e281c4664be3919a01c25f0c83317bf22c45074bdd8fde2f4c4f48a1913ed2f6e24b84930e292f661ce811897af1b2c4084bd584521af25e9c6d110212f463618bcf89721a1a5e6c1ed06992f2e06b859697932cbc3658b32978f12e42c84bc597862e6c5d286c517652f0e5e18b950d962e625e1c6c70da22e8a5e0cb690b622e1a5dfc029015a056c09f807300b9) (q (ReplayFast.packedGroup 6 0x287c3d88db993ce27926dbc6531b6b1bbc6824db38ca207ec36f868695b71cec56d48cf919e01c26d8c6d90d0522fe02a88bf12ef28144bb84ec9b5f21dc69549b9937626e26d6c9f917ad36ae390866c9b531c7c3424da7812602442da8ab301ae0e9408d4da5904e0fb441b4c67812e02446334da3889221a25fec5b1159d23ce0078bfd11e536863b0884a913b2f4c390889c9a9f19146a74d9f98b228226cecc9b0671285e50b8d9b9432277a6ccc7990e29365e18c83de9b2b025c04886c30daa138c25c8ad29b27349441b4d919066363e692884a9b1b22744084c4d8cc231326c5c3070671362618f83dc9b0f10744344c25817a30926c2c0d1069d360e33187fc9983078462a4939998224e26c0c1e10ce135fe38783e49afb08fc3d54d7b8e3e19b26bcc6c30de61bfc5698ab70c8a35de109869c9aeb0d6c6b9ca1d127b27f449e4d71943a27364fe89cc9adf196438a4663802e00643314d6d83c20d026b5c1e118f533964018ce49ad326244fb4d67817205026b2c1c70ff932a6654835c9ac7163409f4d6187362afa6afcc390cdd357611786c09ab708bc35e4d5990e620f26abc6630ff935562fc884a97bf2f7c4e14d53872a0c5c1a44ac3883a108c23e8401158535462bd889a9a9f084c34f489f940e227a604cc0900e13536183835c9a97030c19d4be18dd61ada4fdc8bf00a922765f089fa9137227444d4d49883a0f9c23e4d47887e11fa6a2c0710ede234c4d689da9a8728144bb436583820d941a6474d911a1d326a0c397045209b264cc415193134fe29185210d0534f63c08d3b845a1ae269cc39706d934de69b874f107934de65c883c9a6b069c31d4d338f021f7a697c83d0e9e1d446974d318ca21a1a3a6c83d0e9a1d2c697c05d082a2102696c7830ad21f7a695c43f10d534a61d78d278352046266bc411069532de26486b698ef1fdc2cb4a278dc61ae249bc9ff102122d649b88b5102127162568686916f12e42cd48b18efa1ae21abc42319e50966531825911620ddc1ab881d0ffe29ac41588231486299c459c401108122c612c87e714c633c4519802300420d5c68687ff14d620ac4118a4314ce0d6451d833d126622cc4e283b3196e20821acc40710810d5e12c8c7714c50966531825906ae0d644588803147e0d543ff8a6b1002295c52385a50df232dc52f89bf0ec222dc50b885291630ddc40e435986ee20821abc25906ee298c011802119ae0d643f887f5100620043ff8813147e291c52b8a6b060e0d5c1aa8379146e22544448893149e299c52f8cf30ec2285c50e88b7116224b44e6833f07ce0fb45218a5719e228cc06e8a270b4e1a84362804314a6296c08c84b908ce11d434383dd04da07bc143823a86b30ddc06e80230042349c444887d1126299c5358a5f06b228fc6618a4306120fb419f89331166271465b435986f20d6451b4d2786ee207a692cc871411335e6788a33147622bc12c837714c6291c44a887d1126293c5358cd714bd32de36186f30dce348a12cca63196e096451d8cf11466008c01083b31a4a200c4008a3f14ae0c1c19e89331166271441086c31a0e1bcc5294d2599e228cc686c3b3103933563bb8c44996f298c5238cb7112a293a65bccd504b228ec43e889314d6297c2fc8cb719af17e466b881e996f008c0108803100228fc52b83070ec232da66bc6c30de61b9c5298d0d14ad335667883b31465330650c89be931b27f44c6425999e228cc12c8cd6931328644c44259948e21f45358895149e17e46788a33075a03744578cd3103e28dc12c86e71982335451f4cd7875a20744108803100228fc52b86ff19ae3302457c0d718ad0d6636186f50dd234945298a5706b219143b088af1a0d33b662c89be99831b0c37986e719da3302691cd2314ad349636186f50dd2294c52b8d070ec2271442688b3143d33b652b8ced14a5348e6838a529a4301c42168d1f91a227644ae4951940e254268ec6530ff9338e2978ce29a370e8c6624c9f8746327a45ac8b5140526be18c83fb069123564d788ad80e222b446a4d199006207268bc3ed078934363b08d071a1a212a630c5790bea172a485c7f90e2d0966361887d14d60e6c4018023003e328c6308317083a116c104884f0692285c12c88b7146e242c1274d15860e0cf2678ccf1148d33b66768d069a271d1c02e4d1188222102489c8b51225343e3b5884a921f27f44874d0d990e26fa685cd01106d3426496833c9a0f00940118c7a9a0b12e43414cdf8e96337a681c807087e328a680cbdf126133fe3b08cfd8c8a1a6a67dc6450d3d33e632287610d8a1a72661c433198533de11486b899eb0c7c22483de99e717e44274cf181ca28fc2da85b314c6293c677c89518d7200c6354ced93822432675c79110cd33a616e808499cf1b8440c4ce5872a2072671c5311095253e4a783f89983008c00f86c30dfe3302670c3a7103924be506892e938328344e04cdf8e9a0172474c9bb11d1322e5eb87611915337637c881899b712d42c84cd9916227ea475ca0511d5335e1098a3699ab084c52b4cd38dfe3242668c84f0a762132466c07102562334476ca0711d9333e39086c518a9333642582cb0859332e23583de999332244274cc78ece212a662c30108fd330e18f836e9983093c51b4cbf93fe273c34e49119166244265ec4fd0bb9) (ReplayFast.packedGroup 6 0x27ae541801c93d32aac00e49e7952600724eccaa7003926f6557801c93772a7c00e49ad94fe00724d3ca770039269654d801c93432a5c00e499f94f600724cdca870039265e547801c932329cc00e496194e2007203dc07b003901e603c801c807f00fc00e403d807a007201cc039003900be017801c80fb01f400e403b8076007202ac96100a9003e4b0800e80e326b403848a9935a22a24c3c9ad133523164ec88c49157276445548a593b222922c1c9f50b05228e4fa88a292ff27d44cb48ff93ea23fa470c9f511c122f64fa88bc8c9f281c3274979940e269a4b2ca0712f1245e503891691bf281c46f4957940a255a48aca051229240e502890291b727f446d4963941a27aa0dfca0d037d02a650680a8929b28344d04947941a251a46cca1911b1234e50c88d2925728644cf42a192c60a82468c96311a124864b1894c891f26ec24748c99376232248fc9bb134923ee4dd89908a7b279c29e42cd93ce0b323f7c9f30fdd23e64f887ee91b727b43f748d993d21fba46bc9ef0fdd193e4de864e8b07261c2c1453d92fe14f2247c965091d0c564958314859b248416642a1923e0a820dfc8fb037d234e47c81be8153235c05448d191b602a2464c8d9015101c64698070918b2344038405591920152461c8c300a922ae4628054801f22ac00748a99152003a452c8a5001d228e451800e9d431b2c53086c30d9e2c6c0fd84b90d0e1fdc32a8aa30cae007406885989b3f1b146cf4d1f8ec2347a676c64519d92f9e01a8be69b0702dc6c14e078c8a381a1b2c32106c90d5e41583569ca30ed47284cb5900a32d2707c6dd1c1d385e1908e169d37202474d4e1b9012386a702c3991c0933063648cc09a7b197469e4d35911e34d2076c03301d90bb604682ec9897196462542ef811a0bba0cac08b0329031601080c497d720ac5f542eb811a0baa0f4c02303d1079601181e483cf008c0f340eb806603aa10dc0350435086601a8218843b00d410e44c3806e130a262c0370989129e01284a68abb023c2ae4041803e01022afc08f0abd3a7e411884c9c9f0a947274e539112394a74ec3a7135d38ce1d18e329b5f201c6d744cd807e13322bac0970ae9036e01480da860702541814045807201120d5c0930355311e01f8c4681ef00ec07b40f9807603e211cc03d047108ce01e823281f700ec07d42078056081a11bc03d046d08ee01e823a846b00f411a420580560812100c02b0401080e015820283ff00ac0ff4e31812638c26fac51d1be93a6e18f8e1a9d3313f42ea4e9791261bec4104e95912a3a4e1d88e509d2306a43204e8f942e2132746c4fd0e293a2e2a885430fbd3a263ec85450fc13a1e27e86590f121c52742c6e9103d3a0e02184e09d0313f42a94e7f86f630b273ec043023539ee38286849cf31c2c2ed493193fa24c273bc15908f539d63ff88689ce712dc3454e718d86207a737c18507bd39b639b873900b939ae14083dc9197232c0384e6985520a32733c5eb1ccb0fd441b4e6385960b241ad4e618856397e2fe884e9cbb030c1fa833a93cb055419d48c780aa26b446349b793ca279c4db4e219c421ea272dc1a708f939664118834913f227c00748c185d6015446089249217242c1ee496b93ea25aa72bc2bd05760d6a72ac3e707b925a650389689ca7100441f4e518dfe2082727c1c30409393602181109c9714c43d94e49839607241ee4e47942e1eaa722c0430231390e41285e11065390637b881e9c7f200440f4e3d8c6a11da71dc2150c9a1a7271cc56d0c71347e3b1876500e2347c2184bf58abe2fd40384e3785120f7271ac31907b938ce0fd89ae9c6305e40ac81aa9c5f010c6944e2d8df6206a6cdc721106927266cd89c89c571bfc40f4e29912e389e2b987de9c4b15bc3ed4e238f56388641a8e1f94162782689c4b70d051d561f283dd02ba30523a4c7491a251d4e3a9805b0ea9360e05c8d8292df28144b74e1d8cde19d432384a69c3708a41b64e19861e108c1e24e17845e0dd270ac05900ae1d5a709c5851082384664e85d5056a057461f805c9c1f19441b9c4c90d790dae1b987f506d533de4048cf69c1b10ac305884e9ab719744048d5a9bb71f9c3f58ddb1099359e18f87fd07ba0f8c2238d669c17246c19c4e0988d6116c1b64e078d8e2044641869e9c0b10f4079836e93d727ac3f74c35842630d2674c03d19d1380e3c2844b10d1380617b87850fbd37fe376868a9bfb0c241838b3a9bef07846fb8cc09bf72a9c0424df98c8a2e82465ca05119537de64783389beb124c2814ced8d3633b43364df38052058c66f4df1805200b42cc4def887221ba473c07101d623444ec88e69bdb0c2419c4deb88920dd2655c7ff195537a637c8dcc9aab208c6aa4de7904620ca6f2c6c50cd90d1e1a386869bc70f6c3fe4de18f0e219a4e1c9fd1385376e6ed8a1e9bbf21f440e4ddd9126339a6c0c6450d9236026cfc8230e4233fc6cf88329283258c4a04ddb939e1a6a6ecc71307c9375e1cb84809bab0c5c3fe4dd3863e1ff26e8c3af08ed373e0f0833c9b9b025c0488a7300ee138427184ab09993586644884a95870254049841d1586358423f4ce79002339a561c09501262b0a6e5c8010dce20626e4c6c519fe35c44274dc790023716373881e9b87088c35c4dc1883a0db26dfc6f318cd36f664488109b77))) (q (q (ReplayFast.packedGroup 6 0x3e967d08a1c9f2b105464c8c3f0a4a176c7ca85989f4716146f88f3a9f4324c47cfc33b1f3302f42ca4ec5946a3b145de8f991f3b17e45b94f9b98d62d327cccb1f135731ac5a68dcb1ede2e9a2f7c055135617ba762c3b91d8a2bac7094f97858a2332708c8411c2220f2762c30907723b147094f8d8a9237d2762c84107ce2b1c7628c9d158604746798f8d0789384e420883d056a16146f88e131f26058c02e8c3f0bb63e560568ec89f2716142ca4f918c9619345f24f8f8eea1ada7c6c92114453e2e36d86ed17121d845c64f89870e3d061848f409f0f0c8c3fe4f85991e0cf27c1c819103a31ac1d98afb15e21b6c7b78afc9f0323cc0ca4f7f8b02228a7bec1e10c8a30927bdcad5153230227bcc1e1184b27044978671184a0cf27bbc57f12c53dd6108820d17c935866b088109ee71a1c3418f71856607fa7a0c3e903ba0ce2536c25304a206bc10e48bf8b0215fc0928be48a0f236c2e485cb0c96141c2958121117d28d65368f0b1e4e3d0451a8b37163e2ef43798dcb18ea2e9c5a68f6f9d86108c1bc82131edb35cc7844a35946a3cba7b5c6ed0d0928d651a8f1e9ed331ac59e4a358b6628d43798f678766208263ac80318e93d96211835c9ec7258c7b0ca1b10953d7e5d58adf14c23c927aeca5915ae3c945d04f5b97763d665c98f578b622dd27aac0d50b353d4e328868294db29b47a78b9c9ea30b9c3d84f4f94aa3d365698f4b9e4a2e5a536ca6d1e833d047a4cb911e8f2ee47a2c5b116e53d067a08f1f94923c7a7a1c427084a302277fc3871dfd3d0679785b11e6f29945718f339e4a2eb2536cf0b14da29245b98f1f958e3c945b6481b96de200c1cd881b16d529b65368a4d15962e0c7928b7c90371b8440d4a6d9e4e15e45368b37177a0c246358dcb169a3c7c5d34a6d8af229b459585b315de372c59786451e7e2ce47938b231e6e0c3c78d4a6d8af23cbc2d98a6d06123c9c6358f37143a3ccc46d4f379e4e3cdc4274f2f94a22b3c7974f3f90060e8440e4f339e66343451a4f3d824e300279dcab71e4a2c62799c6450fe620046f88ad71e6528d657f8ab3146a3c9279cc8e1118529b65368aeb1e4a2ec279bc4231e633cc45a34f3581461742799cf251bf13cc65208abf1e493cbe7928b8a932f2b2c00a80110026265a4bbc97712cd3cb63228b7b0f0e2df2795c30912c53ca63ff886a9e273c4c0944f27905620b45c24f25907a210420a8bf29e47193426248e7884a239a790c32104693c7e3228f1d9d863c6e4b18a1a9e33065445588f69e2f19144b14f1591ea0652788c6471e213c4e4768be29e2319245f24f0f9e1e0e041c38b229e1f2c241be8b0a9e1b20ac4148b529e173c2c7868b770c022d9a786c5f70bf22d92785cb9316ea17d45c24f09861e0d6a783c27b0e313c165c785e117013c0e2a1854d09c13c0614487549dff20445e086d51dfb2c4c77dc5b1161d3be62ad855918113bde06c840f06953bd677a8b0b07162bc277ac38307022bb2779c7f30926176a778c18502813bbe5c985e117093bb65cf86d516413bae0bf81aa9dd31d2402e8ee789761a22772c2db05be074a771c22d0d813b865a58b5f1d862eea76fc2891cda1c5a76ece6d0e293b6e04185491db31c74503828a9daf1b8c35b4ed58a9a15242504ed3831203e2768c54d09993b3e4128b7c9d9b2e2c2f08b7c9d973b0c5a34ec9830a04fa763c65d0cb63afa762c07700e6188a755ceab17553b0e211884e9a9f2e7c5908ba91a9e2d3a760c5510f3201fc31146218cc20c6c3fe461d8c42020430e4ebf80fa01e43114ebd904e208c5b14ebb8b0e197c3fe4eb9831203da75bc4b509b53ad625584da95272a7c5494eb3831203ea758c65b0d6d3abe36986d717353ab61a5835106360802755c721172d050e06a859502ca16240a14bbf8b0a194c25984ff0b321c5450385db0e7a2efa754cb1d16be2cd45458b9a99ff2a5c67f87211d4f2e1c2f08b789d4b2d0c5188b229d472bdc0728b3e9c9f2d942f08b66953f2a7c70bcb670b6a2be2557c65f0cc200724fecaab13fa2abc4194df7805a12cc5434d37863a16243fe4cff952e2abe41a83ed165617845944aab904a209c5a94aa786060abc551c2a30e2d2a7e2d885b715e92a6e4f385b113d912be24984af14e528a600b831d14512a5e4138da510661c845964a93971e2dc42d98b02951f2cac59385b116692a2e1f688270e4228c46808834950f0ca401d803d06d52a0e2ed8a7300b204fa53fc03f007a1b0253dc9630d3e29de2d6835e94e71c54503875c94e32d2c4ec81c906d929a63448a0583862812522c6d71021073e32987170d0a073c5024a3183c2316a514c0d114330d341a582b1040127f64fe8b53104a20ca506c6f3103d281e38a82a90e39281615281fe93fb2d542f08b5293eb077c62a49b78c6226dc3d949f38d9237da4f8c88f1a6d27be3628cfe803b298400e49ed949227b24f5ca4113d527a653489e893cf29444f349d994ca27624deca6d137926ee52e89ba935b28f44d649a7946a269a4d2ca591349268652a89a0933f28e44cf499b948a266a4cbca4d132d26464048e1692c328c44c84039945e2582013c027007100be514802e810b00ac7274045804e0112020c0890062010200ac0150109004e009808480230044042401d954600724f6ca8b0039) (ReplayFast.packedGroup 6 0xc241f68fbf1f2e213c50e8a1b1262282c4a38ded067636941e283c3052206c404e85e9118e22ac48e88f1203e04aa7cbcfbf14f22ad418483ed0bfa17ec80e8a0f141224c44a28c8706760f141e1884d013a3e5a453c30907da0ee475e88a706ee0de41c38385204a213c50e8a1b1262251c1e283c3141609c408e858506120fb41dc8ebd1b4a399c41a85e9052640a440e8c6b0b2a16443f887f510023bcc57880bd019632742ed833f13d640ae2a481d50c46074c03f8238a05316145318ae1118623845e38b9b03c20cfc04e80c4a04f004c4ec50258bf23da408348a78b0a170418483ed1f7e229c811c30907da40747d2884ea043231c8104ca984b231b46548a3e9f7f0c241f68fbea0433fc448e901ea007170418483ed2006229e5078a09126225146438ded1e820cec1e283c3109a213c0eb809d058a17f445350038b820c241f68da5106a17a46399003203a213c50e8a1b1262251c6368ded078a0f0c4fd81d71fe2245480fc06b04e540763148da49f7f399c5078a09126225147df501b9cce340472e50198bf617f418483ed202e283c5048931128a321c19d83c50786213405f8f96a02f17ec2fe830907da369441a85e918e6301c4638be313aa405c4268a1d143624c44a38ff10789405e18483ed058a1da41e1872f129224c45184c73861231ca79ccf390189007e211801f16163bec808cc6b163909060d8829104e5007e21183b9146a3af400f8377070a40447fb881d18d620844008b45167a09042fc8a09190e1be442587611691090636185f908462af451f8585084a109c18483ed1b4a399c2f48595017a405c4258a1d1262273419f81dd0482301c35084c117c5405e3b090158df22d22808ca3507723af400f8385070e0c241f690112027283c498900f8b0a2f1c8078b9aa00f231480388e300120312808c4231696041c2c28ae1154a298c212842706120fb41dc8da51cce20d42f4871f178e2e6c5d681e10e5a1c8460388ab13f62ecc5f188e3122a404450e8a1b1262251c19f80c50012027476250119096343c3af8ba510121b8c32c87d90d721c5c16882ff045e0a2a807c1e1201b3e6419f4fef83ba0cfa474c58515c629945cd8f930ca62efc06a80cb0b221c5c4ec84bb04fe0172083c5f916e1007e2118557003e31ac55e401f8aae041c00f468f95022a54317c39b0533200c506410787da0c24498833b017a108c2c2859718d612e4752401f8b8225245078a1d1fde3694499892d126a18a4317891111d21a3c2d9801f15120a6200fc021003e33c408342999096108c2e082991a1e1d9c40dc81b20191a3e211868f08463fdc42585c10532343c3b38c6b201b2d246738b449ffb075c1394299884a109c4628be311e20a627fbca811e7e29d2347ca331e7e28fa14ccda50bd20fb441a8e67084e0c2460381dd05261cb414c83c70256029c004800b11b2193c347869504953fbe507830918da3ff22abc55715c22fd62d88ac48aaf0fb41848ff7141e24c419d80bd1bda075c5188f41142626e45048c87128a336421284270b823fbc40885b10aae1b5c02885eb029e05241e38a89201a18c46718bf4a01b17ec450500b89721a2a7f7cb9b0b0a3c5625c85968aaf16c454483ed141e24c46f681d706120cec7a08c6d142626e45048c87128a109421385570bd23fba2abc5b7084a109c2ab8c0711ea2f8c0ca85fb19c618c22abc5b7084a109c18483ed2012401c2ab86311f7a3c52804c425084e0c241f685fb200f3ef45f14ff786120fb48018ff712620cec802c0bd1f25400e1f68ae11f5e16145e38ad09fdf3fc47f74ff79fee400607e8a929ffb25246d285e91cce1094213830907da37b47a08ff103ae3fbe4638fef078d3fde7fb8fff1ffa16c45314fff8b622a927feca1d1aaa1d7c2fc8da50bd20fb441a8e67084a108c21383b90b6216145a58bad178e2e6c75481e114621cb44998c07122222ec4928be300820bb4687825304922e9436182091012196435c4ffb9bda3d047fcc1d718013fde1f68b710b0a3ebc7facbc716d13fce25985909fe30c247a0833b11560274478812a9b530c241f687690eda0b145c68b8b17120f0c32c86e1129224844988a151bda28c441a81d51b522e1a7f7c91d04e531ce7a0829318e624b27f6cc6b15e13b1613983c6946b0ee451a8ec51576384c59b4f95907a21042c28f951c213fae40086c09fd317e45934fe796661d845974f2f8c92191c44f4ec59d8a3cbc5c84fe585ca11fa7f1c5f91b413f8632986849edb1d841098f6d10993f7e0e4828a91cf109c4734fdd91b226fc3374fdb985e19ba7eccbf317593f5e044808d04a53f5615f82c904953f4e1f388409fa3196438b4fcf8e762db27e6c3b307362bc27e5c6f310313f263d587a905ce3be27e3c5f9161d3f16330827f0e2d3d3668c8b0a9d8b28d41dc8ec510562bac7098bbc9d8b28d47628f4d1e8d3f0e0bf847c9f830054008803c9f7f0cec0a483c49ee31a1c34181c11ee13ef6476891704e60f1c04e812a9f6b19443998fb49f770b943d94fb98ca61cfc3444fb78ca23ed636c86849f6733cc5b94fb18e46156c3d44fa3832a18c27a6cfa315b60e1c79b4adb9f4621041f3883d0b0a37c479b8faf1e9a2b6c6974f4d8b0a37c47a64faf83c21b547d6c8b51bd93eae0b185949f5327047d3c1e10ce9)) (q (ReplayFast.packedGroup 6 0x253419f80c50016049c827c4ed0ba13fd640486590b0a41143fe832306423fd453f5045901219642c287fd0baa0c8c19084ff14fd18767a2861d1df53fd676d84ff0c4623de0c285da8c3b413c47b8ff50c393e8e77c8fa29feb0e1c36b881113f224bc18485850b62165405e833d03c23fd247bd045003d06560ca88c511ed413e825801f209e16dc822838720a21b5c40889f9140224bc4a689b91f122fd4637882b10961d843b3875f109e10942139025118a23dc2d88ac716da2dac5b28a490cb241540a285e302422fcc2e684e50e29415677c8c07032a177c318505382b602b406d504f870e0c241dc904f208941467ff8a88a08b16c4822504f8dae20444fc892f1841412e2fc904b16e1413664c8842a09717e45b985f9003e2c3c1c390471022412636b9044a08f17cc18483b913f224bc7858c218b0a37c42c88595193a175405e815b015a04fc249851d0676020403983e71842140a822c88d16dd404618490109ffb3ff41e350438e76210a808c3eb13c93da613981b7049d352e18483eb1a953c8e1e382710e2d28d6582888d1601007e00f8a3507723af459c8b2b16123c8c7b48a1d143624f4808503b87de20d414983c29ea31da47a85025884e10945f15011a02216cc593501195de3cfc68683b316462c9c4008821061e108c597821306c616844b186f30c8a2cb27b4c01f146a0ee475e8b391e462cac7f48ec318d62c8a7b2c72d13e93d5e1878f649e47007c5474bfb8d9e084c5fd88109e23283c504892b0b96172409383c10a6a3c4446d481b9576004400a80131359073e0e787fc82db3c24591401f946a007c40d816c89d313a42e448e790221b0c3679021175105b6590816d16423bbc6d28a0f12622e4c18483ed067628c405e8b9f1eae2eec4738da9960e29c62d98b7491cf29c478a481b803e0ee451a8ebd10360ddc4738b13162240bc2118b0b1dfa346458e48e79036007c51a8379070e0e144738da907723af48178f231701239e40d8385070e0de46d4881b070a0de41bb801f06120ee451a8ebd11ce3c8c2f08da5141e31ac7b4881d104215e440088db168a1bcc3228b429e472cfc79f8af691cf206c1bc8387070a28d400f9025084a109c18483b91d7a2e047828a63154a2b846d28a0f141226344958c8710962dc42bc88db0b92172c29a848d024e2f8c46788e7113e25cc79185ae9037007c51a83b91d7a206c5898b11205e108c5858efd2021206e00f8309146a0fb41dc8ebd10362ddc81d9043125a326c4a28c87142a0f1442785c31b49410e81d903d07da0ee475e8ded1e8228c40ea81d7170e41145bb8acd149e2a4418483ed07723af44fe8da50e3e14642f388c31e162d9c4278579143a286c46d89470c860f1434281270db6228c3258b88a07b2ddc18483ed07723af45c78faf170e41146d29043125a251481e50459412321c785884ea0870fb4184833b017a37b40ea83b913fa369438f903f10221b0c820c5950fee1a1281fc9f913ee251c81ecc87078a170c427503b87723af42118b4118d640661f683b9171e3ebc5c390191936285450189fd10221c7c36186cf171240e63288d04a0330fb45c78faf170e37b40ea9019141e336440886c30d9e2e24810c4b91a6140661f68f41171e3ebc5bb8425084e2b345278a91077227f46d285190bce301c4638be313aa181439786d70ece358280bc9471f2d206e00f83b9146a3af440d8fbf205e292c5468ac920662e0480c892d1936321c50a9017109d40668178ac9151a292c7df830907da0ee46f68f4103ae40e457b9019109e286c505894713fa36941e283c30a32408281cd02f207228246438cf316c940e68118a718fe6343240dc42314e2206c64d8a151b4a178481c481b94e21094211842706120fb46368ded1e820cec51881d7207617842fb8da5141e2824509892b190e26e481e901b017e16cc080868f0c62023c6718ef917c6206c44f857f0a0d40f605e8a3118d63e0c75287f31e2940ee211903998d62cfa538c423083a0c241f690350bc236945078a09126233644958c871bda0cec51881d5017a40dc5cd9001169617dc425875f16060e6478a87f70aee1fcc3fd85890b0e172453884e50e3a2eb281bc8110b621b0c81b87f7179e3bfa81bcf1516d140d65c090338b622d92818c6c30d0940be2f085f71b4a34944274f9f89da25f402a8a6f001d007e00f8b211f3e05b61bc8387070a2d3c5dd8f3f160d028e0b680a302553e7e00f8a35164216148148bbb07da3e7c4998c2f0b22128c5e38dcb173e36045d4502d8c8a1b24338502b82de3fc2814c3ed1f5e2f1c5cf4f9f86123e7a7cbc09d078e3d361618272803f17041dc8a351d7a007c58985851e9a23341bc8387070a36a67cb8b40919b2b345278a9106120fb44538b8f18e6283c5048931128a321c19d83c5109a213c6688149013a36a40b888cc98e70c241f68da5106a14646398ef3029a05541e2833b126225227a6c42316823d341c383851f2f2e3c79f8af89e9b108c5a088a718d62e3a779c5ed115626a2453c3ed1f5e2f1c5c3401f8b820c2451a83ed07723af400f88a71f2e0ddc7e3884f143a286c4988947078a0f0c08e82711df62c747798aed06f63d32779c585103a16542c887f10fea20044018ef3017a032c64e85db133e40ac19f501f8026267a7cbca37156a) (ReplayFast.packedGroup 6 0x31ec5ce4a83841e04042f7801f1706155c58283b311262ed42fb882b1d8636544254557977e287450d893d070a20ac1848557084637c22abcb4d0aae200c7388dc5141a352c5d38b9d0aee2a0a5dfc893176a17dc4158ec310962d342ab8bbe98f715e4541c64511b528d62bb8c2491eb15042ba4101841e0c2400f81010bde28d450e8a1b143e270c49e89cd1b72224c6e78b05076623d45a6837906b6084c6e38ba691eb2ed44158309100639c47ce8c7b150623d4121ca67155237145068ba7173a19146e48fb119f2258c33884850486083425387b112ce15644b7889b0afa130a541c80315062ed263dc8031ce216141848c7a9b9f161418483851b9e2d346f8c35d01ca2dca6e7c803073639c46a5c38518f737145068ba71efa2e7251ac82b1f6517be1078889003d0406107801f084e108c2128a35143a287c51089c3126236e44dc810106ee22245a6889310062ed47388dcf1f3a23d41bb8585061217bc1f5833f017a165c2518dc5141a2e9c63d8b9c91eb0ddc76345ef86ee352c5338ae5155217bc47a4d4b85d21eac3928df091eb0e145338ae515520ddc7d188f5180e3ec46f845ef8b0a17042f78595017a063e18483e91fdd040600f820f146a28844dc8a1f1b72286c4a38a1d1262108c4448b4d1126155c4018bb51ce23e742118b4d10062b945548425084e10742e0882b0202373c6a5818f07d637b4763c1e11be328345ce418f9e820c246368ef91f461ec431888f505ca063c23b83e7067637b40eb8fbc9a973d041848c6d202217be2f78fc882032b945548f41061231b42128427083a352c77c8dcf0f623f2417285ef0c62063c080847707ce0cea6e7c4231b2b2d345dfc80315071d846e28ba6946b108c41583b9146a17e44448b72946b212c3af8585112622245da8b4d0ec2200c5d78ba70cb21ff4191832113d223de5df84ff1506177e47b85d48aaf0e6c4448b4c841f177c107801f105e2b845528a63171e22644158309020e155c5c08f05205e369421384251412321c5b8884b0af22364788864317362eb4453c4b90dde187639986828aaf177c1078b1d0aae0fb450e89310612403a2abc5df163a083c1f683090aae404c6d245578bbe2c74107855706f22e3c083882b109e2d2c1f683090bd217ac8098585178e2e6c5708aa514c620ac41a8bad0e5a301c8128d0f174a202432c90588aaf2b845528a63171e2c741f6882b0612155c5c08f050bee40bc6d28a0f141224c44958c8718b60cec518884b03ae02f45cd8f150aee23642e485cb091a14d4093889f2049177e10785df16260e1c30e882b203240f230ec3870b0a229a2efc5df070e3bea2efc20f07da20ac2ef8a1d143624c466c8a0b18b6204441a81d50cd21b0c38f861d20162c5230ec20f0bbe286c5058da50bc218722efc5df1df923ce6798b0e8e6332c46d245df841e177c2fb861da066155e41585571f7e20ac2ab90028bbf0fb47d7882b0612213c2ab90350bc23694507893119b2316c19d81d5017a40da107c01f0c3a287466c820f17222c4c5c7838710221b5c4468b8c8a0f16347c3420fa096187450f8db9143a24c4184801f146a365458e8bb9170240041078ba5111a2ecc28386cd0ec20fa40ee82e9067e1eac05e8725116e2e6a283cae1154a298c5dc8a1f1b72286c4a6894710562ecc366876111e6258c2f18507175a1914326864b0bbe2e6c4fd88c72086226c4ea873107ce049c7e48427078923ce2bc8b708a0f28844dc8a1b129a287441589630bc6172c283864d0c96049c0928f810c61083e00f888d20022c7400f8bb316e22c0c5c08a1b10560c242bc89630c86083c1bc8b4b101223cc82c420f9056286c4a68b810af2178c581830912c62b845528a63143a24c47a08dcf0b12161c47989d9169606b410745e38bc6415a479c3b91be1083e2bc8a211372286c4a68a1d127a287c415842306b60d7410785a701ce03a477c8ec70bbe17247d1848d11e53b1e60389fb17c6226c3b384eb0a7937c62c4858713b21fec3f98ae314ca0e64702822f1c120db4421846702863f626e7c309143a24c46e74d959e8a3bec30e8a1d19b2007c1c388110b62412251acf470b0a187450e89310612007c51a8b1d1b2a2d2c1bc8dce9b2b007c30e8a35163a22345d990011606161450e89c31b2a2e943668d6b8b222f1c2518d6b1735373e2ca8bc7017a373c5cd4d9590122b8c2c28df11b2a16542c890590baa411406584ab0cba01f46fa4d95901237c42ca905901963b1a2f7c5190bdd29462118c2c946b3bec50e8cd90b6e16146f88309070e3e8440883e70daa1b5c2ca8591108628d406a84b91b2a337c5cc461d8c3a2e445c78a511e162e445898585070e2f1c8238efea08b16142ea904509ee1c0c8264ff586423b8633087fc98770c8461d4a51971e2c4c1c38a51159a293c548882b003e0ee4761884f10962d0421384250ebe22345c686d70ece1d844088b8b204a233c5c489f913ee25cc497894d13123e248008ff516ee2d9c2bc8ee12022415e09085ca9dc315e446f8309180e415c19d83bf0a17172c28585d08c3b20ac00f83b92096213c425841d0c3a2ee4770888d17661d845d68ba50cb220248008b03073241643fd85890b0e0db411789d8a0b31ff42c88323064212ac4ec5057818a002c04d9055898a16ba828c309125e)))) (q (q (q (ReplayFast.packedGroup 6 0x9cc44d806f0c962e2436d868503aa316c1c2905098f715743d74a838c122d9a0cac8c7123a0fb4184819491e7007c10781011112108c5a0839b171a2e445898a8311e5317639387a89507053c42484231682200c20e83ed10560c241dc8a8315f20a642ca8f0b017a2efc41a8e23141e24c419d8245067d2efe3908b8b13fa2e1a541c4231682200c1c28a8b150523ce107801f020222242118b410736200c5c68b9107da20ac4798a1b141620d43908a83941a2e1a4fec6530b0a16542c887fd01960c846fb48f388462d04401882b10961d846e28b88828f334442681d702e20b144504101828e0404107801f13fa23cc4498b1a94d314742ed48f3905640bc4798b110b0a28dc55a83ed0612287450d89311416251c6d28e67106a0f141e1903b0bd21c7c390811d04e2230c4558b19162a23fc47886530e2e32742ed854b14d204ac004809d03ce0cfa534c1670c4527f60a3820f003e224c0808fc71636108c585839b10060fb441589fd1b4a2824643884b0ec2371c58b49fd9636108c5858425084e107453c8a37156a20bc41583b90bd217ac2f08b110b0a23dc50d8a1f141636e441a87290e423d0c77c88c716322c543b389290ca60bac3fe87b106460c846fb86c31ee523de2c28b1b1472212c3af876116322c5c32c87fd06460c8447b8a868d1f34046d242479a020cea0cacc5b20563ff20a7c5851e15051e1078101003e051c7858893048e06540a785f90bf617f42fb83ed10560c245628a890c5236945078a091262251464383c5078621343b48071118a2474478818f0256013c0a4827303ae0cfa0c7c009013a063c13941958bf216141dc841d08463f345b78a89032a369450789c30d1e1c7c39089998b0a2cf45b68b691006194c3fe8323064227b46fb8a6918091a3e2fc8b3d1006371c5068b6b19822da22dec2e90e521eaa262c02100460cfa14cc6c30d9a39c440f41958bf2291c31585eb0bd22b1442485fb204a3d0c0ca8ec6848f17f42fb889307da20ac18483852036053c123901d141e282449889450676316c7a083c5078602fc0eb812b11e23174643884d0ed209ca123c385151620ac184901b07da108c3148da5141e282449889450676316c7a081d70d1e17e42fb882b158a40220cac2e90e5224cc6dc87ae829f17e45b7414782020fb4107882b0612007c1dc814f048e2a0c5df8147143a286c49e8a0b128e369473389fd19fe17a42f0872914962b244fd88eb032a0f140518299098a2cfa0cac5e108460a6459f41478202053c0a3803700662a342f08a891b4a15e4507898d0b5d051e541882b10961d843b3884f084a109c761820f0202053c00f8247177e0fb440683091b2a283c5048a131262251449589b91c9e31ec77f88c5204a266448b89650b7a051c0ca45bd8c62156c2de857911b6172424684ec9dff023c04586309c9f178463d4d9590560ee46d28e6713fa17a42f0872914962b247a14bbf90563f341d98423205e2bda541c01f041e04040a7824711262a845808b7f076617846d28a09190e3652123c893070a091c5458bbf1506286c5058da50b66393a541c38510560c2480d884f1d86212c3b08e711505373e2f08da4977f0fb441583090772205c1cd8bbf143a286c4988a0b0676316c4fe8cff017a075438f9040977f20ac7618ecb167e2d0c32985e11b4a283c4988c5b03aa2f3a123c82b06120e1480d8b7f0bc240bc6d2842314122d24643880307362a0c425414f841e007c449810107da20ac2c28bbf029e287450d8a1f1262282c4a38db91b4a399c41a85e91dfe1c8478a82470c5b2f1c54a424790560fb441a87290e3e36942f48e670b0a0c246e790230786165405e833f048e09147a387610c593d1e2c28595017a0cfc0eb80231e8a18b631687b09e8b09c43af876904e624744638ad91fa22b526e7c82b07da20d43948e67084a108c213858507da0c242ca80bd06760cfc01182451df2091c3d887670ec2373a77cc08f1df13c5641583771f9a108c8114eff8612297c56e8595017a063c19f8efb918e07846f8c9d50e5d053e449882b1d86212c7e68df115422a043b088031b8a2a620a3c04f0612053c0a38ffd067d3b1e2f48595148e02f40c78c069ce320044018b449be320ac7618fcd112636542e0884f10961d9c3b08c7a9b9f170463dc425084e0fb441583091b8e2d1452b8ad5100640944658a0d12d239c45ca81e10e4231ec5078a09138624c44a28e1d0cde0cfc02980510c923ef26cacd9516dd37263f486709b2b20ac7618b491006207c3618add14be213c2128427061237145068ba31732343c0f08645204a232c4b48c7b141e270c46d8cc10ce215ec6a5c72b094d31ee1f68da51cce20d42f4872d13f52efe2c2810107da0c241c28fa5041e040400f88930b6620ac7618b3d1056212c1c2884f0612406c401839b150737145068bbf15422a0a5dfca8b0ec22e52541c3ed10560c2452f8add17462e6468789f3204a1cac3968c068203040400f820f11122c7a51ac3b31b8d17be1048cf88aaf3f0419180f506dd13161bc835c8487122c26241019506287c6dc8a1d139a270c50d820f020217bc00f8b830aae2c141d98893176a17dc4158309177e371c5d38f6f0d9a2d344018a0d173a078432288db0ec2090c51a4bbf970620ac2118b4d100637145068b73174e) (ReplayFast.packedGroup 6 0x2e6418489ab867602f445b48d5803e27c446a89ab163d29560d4863a9473221c2cd85950c821fcc26a88189357221c51c8f3a91ab27c400f88d5135529263008b6e91ab23545da8b730c022e0c304860b112a29245ce8a6715ca2aa4415830918d62d34211837914aa24b45fc8c8706ba318c7a54a5583c20c24802833c949320ac6358c65169a2e9c21183791ed9235652c889518d63e1c1bc889518d620347c08a55112a29345b68a491e49183646a860c9f0f2934520ca411e4a2d1a52aca4d0be60c247c3842319523e2c50e893114aa21040f083e71bd93e2e21186090c1620ac1848c6314aa0784369884107ce37b4499892d12222fe47eb8e2306ba3d2e5f185ab01ce3cbc46c4a5594aa3d2a7c3ca4d148220f442086370a4632627c0c895005729340154f5f8c022db252cc8951ebd26ae4f8801f14b2225441589aa98cb20046324f698e7620f252cc8951056372c5268c6b14b23c945d08f6f168d29664158a591ede2902799c84b0ec22e824f8c9f1163e007c58c888f14722adc7924e4f985e235a711c031006a2a5467fc1e1049d32e6047808d0f61318e415842518431da44264a618e9e32e252ecfd703c22b42016c1a9073211ea015c02b14ba34ba015cc630ca61cec015802d0d1100a6014802d0b35293604980970c8127c667f8e2314c227c45328ae31e662ee24f8c82b003e0e1c36b8a4513f227fc4fb892f128e24446438e4f003e29341c38f691e9e17cc69a8a49158e27c2526c5f30c022932565c8cb117322e40204a4d870e29144fc892f06120ee46108637149a2b2c2b68c99108129865da8a6116dd3b1e45d89250082094e129824f05760bb2530ca6115be0ee43008f9516fd388e67f882b003e3b1c7c08aa915ca2ee471183870dae27fc4fb8911190e213c761884b083a109c2128b4d0ec21d9c46788bd120e05b4582804103520e647f28a6c9f033e0479b4abb80de157455d4f8190560e1c7c04c6398c610544f84f81948a27dc643884b0ebe1d847becf5d1e8e3d3c7b4cfd31f5d3d1e25c8bc70ca21b746988f730fe6070435c4ec79ebe2ed23a8c4b92072166c3a7875101aa017267fc01f1d8e33fa0a3c3c5028e0f0a78acfaf17322dbc300818f16fd3bfe2da8b6e9d8f20ac4478bb9176a388c36b89f913fe27dc49789471222321c727ce4f19a221343b4816d16e63e241c38ae5155217cc41583090c1618044678be3170622f448b8041031e32745ce811d03c23da41e44e4f9b7205b45b98423169a2c141cc81a91092107436b83870be618045c1818f0c722e742aa8faf0f620f9c172847699ff20ac67f8e4f109d33fe67f8e4f943a33644478e2397722ed46fbc387148933fe415884b0ebe10942118427083a0c244478aa915ca2ee45da8b4d070e1b5c3b0876710222ebc5d388cf13f227fc32c8809117a241c497891102da2c1402081a9073229b4172847707ce3ebc19d8b9d017a1b7408a86b90d6e03c411784c713d105b62da8b72803f007c67f889302d9239e40086e1103d05b64738b3916563fa40b64abb8ed20b9c6fb4a3d8aae16f44fd85e90e4e20ca2dec5eb07e220da0b6c8e716722c245958e2319fe05b4599455787de07a6394883482db20ac55c8a7d1476155c4278a1d143e270c487893d139a36e40b68abb0b7a393c591830f147a2cbc6e282131afa1a8434e8f0906c6122c1bf8b2701d2039c26088a9113e240445d8be303d20104173824c947b0c3c6e3837707660d7451e8aee9c9f2aec2ab882b109e287449e816d143e36e44e689c310060e6c6e38b2f1c9e35f667c87211afa315255dc82b0aae213c50e893d0d9a2cbc4008ec706ee0ecc1cd8aef16460c3c1ae8a3d81ca2c9a0b6c75f0ec22cc4597865910021b9c35c82091b8e0ddc1cd816c8aaf20ac55c8a7d1476107421384231646200c1cd8ec70aae212c50d8a1f141636e42de8a3d0bd63f243908e4e947b283454b455790062aec51e875f0ec22cc459786590dce1ae435b822f0462131c264855700793b1e3698e4f941a2cb2711c8e7003e2cdc4448cfe9bef36ec4264dc58c9a083434e4d9592d2301c0ef8e1c99ff239c54748f38dba40e2473c01f0772040459088f31d7a0fb44738bbb19fe0ddc1bc8b4f1126200c5db8d95173e1c8441a8a0f138633046e28ba89b2b2c844738bbb19fe0de45a7880306ee283267fcb2111ce2eec67f8b9f1516224c5db4cff99fe326c50a8da5031e3bba67fcb2111ce2eec62d81d507da0c2419d80bd177d31de4dc8630977f1bcc25c8c770d0d239e1f683871f5e2e7c5df8da5141e24c466c8c5b03aa239a5dfc3871dde161481448f38202007c5de888911e52a0e2ad85170f5123ce0808f5a81db026c07648cd8c8a2ea2107c2bd04a1063e2c28bc68203007c10788930202007c107888917222c4c5c688f307da2b345278a9110560c2467f85f3029e23341bb838506f22be45a08a831006207c14c8f0b16ce182c5df8a0f1412270c4988945190e0f141e1884d0ed23e2c5f18b87122e0784390818f1e5e19ba5dfc3ed077220d45df8595087a032c06a813f1939233667f814f105623342e08f0a99ff0fb45668a4f152220ac184884f143a286c4988a0b128e369441a903b078a0f0c38f87270e42053477988c3118e01545c58b8713f6049c2e288e1123a25f432988db037a)) (q (ReplayFast.packedGroup 6 0x27ec4e6882b0612189c2748ef30d9a1d846e2853c853320ac02f806100c6065456888951ede31947bd406792620c241f6833b013a316c0eb814d098a24f44158627118e301c48e898304e601ac033806f0ed20b9c1608ff11ff63c242e288db0c9639c465786c30aba1ec2081c72f053220ac5048c8710961d9c3b08a111b72040c1c284250846109c1f684e90da61c842df848b011e02343d9448b941e270c36981e10cde191c3f48fa712620c2419f84c5141224ac4a28be30916237c4b28f1114b2145482745bf912a3fda245c9c30da6078433786471f4e24c4184833f098a2f8c4b48f2f0182401c02984a68533040c1bb842508460fb441583091b4a20d42ab87270e4223a451181950916179c7b688c713f61d9c48e884b053213a450e8a1b139a251c6e28273078e14f609385c5113613ae32588da8917108c41583ed106a1c8439385571b4a040c2128427032a288c474837710560c243138ef302aa053414c84e90ec2212c50e8a1b126227344a3833f1b8a0f1c24588a089d339c41c2882b112a3e0a245c1d7070a203441583090c4e1d9c4258a1b128e0f1c139891d130e16fa081c4250846109c1f6882b061223a451181950206283c5048931128a24ac6438c5b06763d0442581d70ece2f8c48b8273078e052404e8c071f7a227c2f288bf09d106566778abc820720ac1f688350e4e36942ab8423144623a421283090f423d0c45588c3118e1d9c4718907123a212c50e8a1b143e243c498894718b60cec0ca81d7202e228c062857f09d6236c245864b0a7a08743d287a702060942511ccef147d23a66778a808f431094211842710560c24808814d126624b44888945190e0f1c42587610ece1e843cf8a2304e6247448c88e900e1288e0eb81b704951cbe1f6882b0612297c56e8a6d109e287450d8a0b128e369441a903b078a1cbc4eac37914451cbe0a68519118e27544988a310e5d29b62118a2399de2d224f8c2ad0605193e46a801f0c9e27c45368df11d8a27c453685f307da20ac1848b81144628244a283c5023a3272511cb8107da20ac41a87211e75170e303860507da20ac1848da50aae170c2f285e7078a301c4908be31446318a6f8c9f114da37c45b8860113e229b41c28b031d5228446dc81a9109217cc5c086390aaa063c5cd8eaf1e2b1c843d44ea995c22a9453183ed1056369441a85570e423cec78a4df193e229b45708aa514c620ac1dc8ea91be2326c50a8da50aae063c78acb810c0a3db26f8ca6d07da37c4762c60116e137c6184833b017a2aee7c98b8094db0fb44158309070e1b5c52289f913fe27dc505892f128e36e46438da5106a155c262833918c6404438f872703ae29b41e1884d0ec23d12536d01106120fb4262882b109232e44fd8195122a170c76249f197660e1c1f68f1492ff1464398c8c71be1193e46a83ed10560c2400f862713e2193c398884f143a286c4988cd91416251c6d288350aae0f0c1e2871f0e4e25fc0a6830907da131441583b918b629140ea81d715c23aa45d68c0713f6194c4c189150d0a09cc3618aba8e631cc44bfc38716e11cc63988a1d19b229145b847318e6220ac4258ac516e21d9c3b08f41061231b4212842307da20ac36b8a4513f227fc50589111b4a20d480887270f42230c7a188e9920e00c4536464f803e23544f883ed10560c24313864f070e0e141bc8a63154a2b84474884f143a286c50589471b4a20d42ab83c3078a1c9c0a68c0713f62394779898d0af2049409388db01d606f42d7848b113523a63278387070a2c0c5708aa514c60fb441583b912fe24b464d8c87142a212c6d288350aae1d7c3b38bad0e3e1c847b688e9170125fe3278387070a2b845528a6307da20ac18486271e962e042bc897f143a286c46d8a0b128e190c6d288350aae17942f3871f0e4227ec4558b9b122a238c7c3833f018a00247cb4f8783aa3e0625c868892ff1094213882b10961d9c467897f0b7d3db62f285e71e853d2e1c3900e9e77063c5cd464f8e62193a791ca09125617226b4c92114291cc61f6882b06120ee44968c9b128a321c50a8a03109e212c6d288350aae29143af8767175a1c7c3938a63154a2b8475486531e860534791464f87da20ac18483b918da0cec05e8f930c9e213c50e8a1b19b2282c4a38a451b4a20d41e183c5154a2b847548b812022179438f8271024e17142ca859b175a3fec46d87f70b0e12ec325871b0e2e2e943c485008c9f0c241f6833b017a0ee43278a1d19b2291445b8ea88c9f10942118c5b03ae3d0418483ed06762a2c415884b0ec21d9c79d87310af2193c482821d1e96409401b8033154a16bc6b48a449e9702240468ae112971b5c5228c7904a1193e46f891704e629641e389491296236c48f864f091a174252cc12702420312398cc5b03ae3d0418483ed06762e0452c8a4520221cc279dc82b10961d9c212842718b6075c7a0830907da0cec6368e5d017e29642bc8f3b141e282466c892b148a2a9457088cf1e86228c2f284e89e770c2472e87670ec20fb47a08c6d151620ac6d288350bca1c7c79d8a9515a23d0a79dcf41084a109c1848c6d11e63dea52cc425084e20ac5c08a8d1592291481289f9128e3ef24f8cbb3070e0fb47d78b9913e20e1c415892d1936321c501884b10221d7c3678f47174527c61c383ed1f5e) (ReplayFast.packedGroup 6 0xbfc4088ba500ba35ac75b85871da1237e014838507da0c24518833b017a3e4c2ca87f70c4a15442a48edd172d23562b5863691a720243fe47a7912e29342b986ef09c219043f087d70f4e153c0d082f905fe004c0ff43bd803e03ac44b8a4d07791e9e7db87e10fae1a1417c854f0ca61e6a016c0eb003e00b43d3889108463e6a45fd02d1143128c2c847a7912229342118c6b14811e9625d8db08f4318045b4479f91b234223a2c1a90e5f15cc320464f8ae219022ddc88b107911b62368640839f142c7a1402d81d600b45328ae30e9a2ee2016c0eb003e00b40e7453d8ae218da016c387005a3ebc2dd85c30a7900b61c38423083a0f9c01681e10daa20444fc8195061224bc19e80bd1f262e0c2e1c60116e500b61f3819515ce2e741de802c839f03ac0e78a2f010e1d3457245bf8e8a21122dcc9f91021073e075801f039e108c20e80eb003e0ee42dc85bb169a225c2df8b0503520e6423f82ad08360354320863b1f2604542b580f30c4916fe1c38faf173a2b9c1dec0fd077916ee4458029149a1d322dcc423083a16e40ca802d969a2c1444b802c8b7303f41c38faf032a2b9c5ce83bd808a0ef2245c2ff0fb90ef62b98c68839f0e1c18483e70b7216ec0e78cd910221b3c36a83bd032a122a1dec3bd174e1dd45d745bb870e299c636888b19362114501874510221b5452945b9832a2aa21dec88b108a1d147a741cf905628744258387039e204436786d50ebe122c4458f5d1e8e3d3a0e7c82b143a212c4d183bd077e0fa41f58425084e1e7418489f913ee24bc0e785b9204a3d0c45689dd0a161fa42c0857f113e075c4698f750edd16e64158a1d10961d7c4d183bf0ed614d42e885771f320e1c184833d03c2122c1c3888b1ef9073e1f381cf13f224bc1f3838706120cf40f0853d1116211456d874516f114f65c1818f1739073e05e81ce89172e9c7a38b9c839f3e4c5c1819591162102075c01f11aa019c58d80eb032906f648d833a832b29e451b8ab507da20ac1848627032a2c740de87a11436318c4268cd10ebe1d8458c8b171002073c5078a09126225141e183c502e201c448e824118b60ddc14cc8951039073e400865914f228dc55a83ed105620d42e1871f0e422c4458a85850db6073a0deca37156a0fb44158309109e287450d89311416251c6d288350aae0f0c1e2814d0e4e1c8477988ab118e1714471890111b606f40f38c5b067e041452c4195946e2ad41f6882b0612189c0ca884f0be60a645048945078a04745878601193a2c4214cca79146e2ad41f6882b106a170c3908299162106561f68309143a286c4988a0b128e369441a855707860f143938721029a22ac4638ef311c624042e288db037a079c19c833f07122962075c423161633bc58e80eb109217cc58d83ed105606541c48aed161e180458881a9163618e42aa848b106a28446dc87a9031e13163688b1489172c6c3908299831e2c520cac3ed0612065453c8a37156a0fb441586271b4a20d42ab87270e420a6458a85e70989040e0da81e681d72c7458d810307120ddc2118b0b084a109c20e8a79146e2ad4417882b0c4e0ee40758a0f1412270c643884b0ebe1d843b38b17115a26747a38b150da216ec29e848b162215e4788453d96362c543908a79156a20ac4258767204a25a42118b0b083a28dc41783b909162c447b685e503c63872245cb1b10961d8458b880911ed03ae58e8b1b02060e24576837707da20ac6d288350aae1c9c3908b151632122c58784c51056212c50f8db91436253450e898d084a108c2138a79146e2ad42f38c0711ca24941758f6d0af2203c3d8852d0a5616bc2e8812701d513160c78b108917108c585841d14f228dc55a83b90ec21d9c58b8f6d101227f4588410387da0c240818195941e24c466c833910222f5c5e981d50d862c5c8108b14820729e451b8ab507da20ac1848da5106a155c38f8721162a2c643298103109628744988cd9067220440ea903082071c9c3b3879f1e86204448d901080cf235400f864f00ce040c0ca848b070a0de441585bf098a14f42dc8ab08b7f28cc0a38a3e898b16fc41586270f42286c426872f09891e861f6882b0612282c4a38da5106a155c2e183c50e4e0534779472f8ec216e673884e889171cbc2dc848a8e5f20341848ca906a6288a2dcca8b10562b4429e8ad5112a319229ec6cd0ec23a3c65c448b87da20ac1848627091614f45078a09126224f44a28c8718b63d041e183c518c6075c0b88273123a01c4019835d11d114f64158c730c022a242e1448b905618146688d2518e50656033819508460e1426285f3112a29520cac067084a108c2138103101a0fb41848627151623a40ca848b141e24c419d80bd1f2614f43028601119626542dc453d99de2cfa245c423032a23a4511842507da20ac18486271b4a20d42ab871f0e4e0a642f39011029a24b44a283c709161824812891704e606f42ce88d889d3225468644c5912a3fb2245c423083a0ee45b28b3d0736266214ccef30c0a3d0a081c06714da27540814147912a3cfa081cadd15420fb441583090c4e040c5078a09126225146438c5b1e82051a081cadd14be20ac5248c7280cf0fb441583090e5e040c4278a1d1436287c4988a0b128e36e42628da5106a155c1e183c50e4e1c840a6829900ce0de4474814d0532))) (q (q (ReplayFast.packedGroup 6 0xa46d843bd80520ef2530c02914c13cee0148f3a8ea300a43a84469805211a2708c0291c213c960148fc09dd300a47744f0180523c9276fc0291dbd3b760148f0080f700a403d4e6d80523b7203cc02900f100ee014803a80fb00a403e403d805200f201fc029007d29fe0148a7e8e9300a43a4475580521d526cac0291cd9337e0148cde9a5f00a46974c99805232623a6c0290e99310e0148c42989f00a4627405d8052017260ac02918292fce0148bf2984f00a46134a8786f236524b0c029150e258483c87fb13da165406a8163134e21042da888913b1423e4148601109542362da89a6950f20f45438842a11714742804ebf80523afa543c0290822116c2358401150d42260ae813ea10f1d7c36050858976166241fc83f1112223c7ca5083854a0a2a83ec02920f942060af847c907f1044840883e9c170df41838e0b1021275629789d4a10341ec4dd507f8cb22014360507d8ebe1d8453f89a4a0f700a44b08bf3083241ec4ec8889108141ee4b08a9b20eb00a483a507997e626ea838c875107927d662a89f520e141de1088fd50d3941d64478f24a0e7077c838c1d9180141be1cb84331d3537ae014803d00760c14183830913d6266c4038deaa0db076c185833ca0d71bec62f468f8d1e316a834c6590f163e5a833c78710d141960c080f6a0c706040a050618f7218f282fc88710314176303884ea0b70fd40618340a0b3182468750578c560072828c4bd1c0d413e2b587d6a09b20a4300884e82d705a40b5884ea09721bc3de886aa0930b7411a5047873206a423b504191024102822c1a10c71410621f8868a07b241410c4927920e249a81cc5730c6d40de203834e99cf22446735035a046233a819c5b113b140c614383e4a05723fc0f350298a6e1a6a811c90704354076143844b07c93fe60ee8ff8a037213c668860ca03320dc1f38ffca02f224c37c8820a027091c41a500f84661b02804c5350ba105d6215835d02ea213a803c72b1f4e145441941e987e607a2801c42b01c60d72800c5850b313ff62fb8829109e172c20e811d07bd254e1fc88ab12a53fc63ff887d10d13fbe22f863a9fdb0ecc6294fe98fe6219a7f2c7ff10393f66455895307ed3f4e30d85d49fa3185c4354a3d904e28f27e6c81111b227da65fc213070232fc5224fc988723f1e20083dc9f7f0fec1ee4fbd85aa0c0a72fc82b084e397a7dbc87510cd3ece3b385fb10953ebe17a82e29f4b18444354fa3911e21027d0c22508760daa7cec1a915353e6e2148e6310993e5e14387169f2b2a6c4ec4f8f835211fa7c5c6d503c2357e6af88109f0f062c0c283e09f07191c324889a9efb0ed440e4f75912a33827b7c4df11ea138a7aec6e70d713d3e3fa8f4b887221f44354f478e4200727a2c8d914113d062a485da9e771cfc39e805c9e23084c325835f01ce228a76cc3ad1d8b035c1a5449b893615042664ea9897e13045f24db1882e106402e4d4f9a9e2e7c25c8db09a9f36c4251880310022dd41bb83b11a9d3a3e2b984e09c9f12442664d4f975219143328b4f060e2ba45568b2104260784364902d137e271c62c8bf91226353c34e835f049e130473180e901ca2b2a6d8c3b31b6137c60728b069b631fcc5838c1f16ea200c5a780e5060e20045d483771b6224b45fc835f04260ec45904db190062d3c18388150fe20ddc19e81d50d0e2e7c1d881e11641367e1ef82a707c9365618386c50c8a330410989bf18b22fe434e835f06b605cc68f4d7d8f5231fc4084d6b82f218e2684c1fb0d09341e4e089e099db15746ca89829953270c4988c738cde28e63f5833888d320f442082b51472017429184690c8128e60b08163147131a622483dc98a3142425347098e1220b45aa4bff9c9e19b256dc82714db1c245aa4a65959e004c00889e694b3192418588da9493076c5ff4a2f8cb23e3a4e4c3f30e5a20d24b8c6490616258a315c8230e4219143628761145e212c4b8869b19da367c4e589cd004a14544e08a0b13c6315441a8cb90f52055c14d805519c618ac4c2855c92e31d844118a2f10961b1432287210a6e27244f189e11386282c3368833090a29244b885a30985292628a8a4192d2129a51bc39506d927264118761145e212c29b8037109a27240bb86c50c8a1c8465c87a9119622b44c08975146e19b46178a1110661444315855c946f14dc242850f098617e42ae4a2f8ec21b1432288230e42287450d8a1f138627345058db918aa19b46838cf91afa20cc41a8cb90f560a6c28a82bb02ae23024e4c7610d8a1c8416382bd19f227243d54a2397f223641ae835b0c96037c0718be693fb196c32e89ba93bb14dc4eac17717c526761ae82c706bd266605f830d0675265677b8c50930f1bdc46fc04309bd1e9e3fc8ed88e8b1b5440843bd8026005401d402d877a03ac00f802d112e0fb43d38745130d1e9e46f83bd81d6007c44b83bd0f4e1d1458147a7870e00b41f683090f4e283c49889aa8f4f007c0758897149a15cc1f6882b106a1c7c32081a9008a1e9a4c3cb0315f6246e1c38fae91ef1dd435c410989722f1c2cd87f30ff6043c084836e91bf007c0758897149a00b407e804511bd23a62da8b6891bf15cc1c28897149a0fb441580290c6e19042f981a70342237c499892d193630bc6438a151406212c41a875f0e3e1f5c3ee86c30dc6) (ReplayFast.packedGroup 6 0x36428b8c01f164945be3158b32a2db01cc31981a71b2a1f728b5c0a5025145a6111826aa2cf258c50d8852a2cb1534674516385620f728b0c60b109e05cc2d74c1d80e613fc27b8135027a017460e807aa2bf321c495884f1096172416585351a8945761cd836ca2b708b40e95159861e45528abcb25061e2c8a8aacf451065454e5ae8b57161a2d645608b3b150a2a1a8a8cb5703c22c32752cea51615453e5ae872116ad4536059813ea29701cc00883bc9bcb19146f2514985060f728a3c53f0a3615d26c0c4a31b014516112836ca28706248965141889e44f289fc78d10cd44f63c78868a2770b843ca513980e6004c00a801113d144de38f87151d5544d60c38c46a2671e345b65131808609ba897c04304d944b616f8f2580e63c92862c72116da1ddc5b7402d865600b2033c23d00cd03ae42380ea82030cac0804f8b8cbe3e2a35dc07302b60172048c0910d7533b60478cec805b08f40164067908e019a81fc82b207d41ce0119072997f1b3c65f4ea9806e3aa2075c32b01d540ee413903aa05f209c8174101908e0402765c82b1d953e2e27790c4895f0e1c7c54497892e12ba7bdca571ef516f641385bc8f4b1d1c3d24557904e155a2f1c82d0bc53b6e2a88edaa21b209c8864f658d923d924eac08f13a9277601b89dc9dc719747714ec390563b0a70cc82b1c3142fe33090bea0ff1e1c83f4fa1872e3e82628c48718a131a618f8c689a9f1ffc6a74fdf85ae3f7a841c1c3210527f632c89fca257137c2a084e2a25301cc0098011002a269265bccb7224d41960599064a24f01cc0088015002629fa892cb1d04522e92674c07319d13c960098f24a247200c1d08a0c9b7f1f8c4254bfd861e0d7a571c38f087e0db2569c4231e1101ce0398ad317fa36fc57151218d861a0a88fc3250ff94476444883ca1ff21f487f511b817e0cf288cc807063e11241b65117802e036a88ac019027d444e60389d48d271a4c6aa5013904e0fb480951118bf6343a887c0d707520d32886c3ed1069442e1d18348a1d720143fe4fe585360a5c1254e3f8db638fa575c8931ecd2afe3ff887d1a1901ce55f8aeb21d621f40394ab3876a38aa039d0eb00e62acc1d98abf15d63f9487547a789321e9a647c37903c23e9c6478deca213070c100510785121c5a882cc2f126d440e110836ca2030ea406b8e7c98e727044978c72950f1c845434acf8eee2204526c43910d101ce0398a4d159d43fe3ff8ce0a1fb21dc6884e7f860e0d7a6f4c649035e19ba6e6c43f1a71289e402877d144d35e64658ae78eda3a7c16390f88ab315643b38d7c957f2afc8754adf938219b256bc3071cfd2b1e6868ce101b52b0e00c80da957f43f456b8de915be18ac3b08ae711122b0c6358abf15ae01cc5678ac71b9a17e46bc8d7110a143f60398acf1b8e2b1c1d985b3156543ee4978340a1f3191434e50f7862e28da473c39511cd43d60ea8348a1e7070410050f18e6a210a877c26f04da070410250ed8e6a20f2875cae317fb2b1c0398bfc949b16cc5634073949a01cc44a8ae280e701cc4418a4c98171c7c60550e98bce179460344af896612ba873c7990e2d439600b813ea1c70e8440f4f2186de3c841b54d2b900e34aa870c58b0ff9437e3b484291d3d43761cb8e1a981f163460750db8eda3a7a86cc4ff0ba92f5636f8bd4a1af321c5fc884f0fce30b224ec49d0999435643a8840a1a70dd412e836ea1a304f41f150cf8ff21fc41cb836e80e72bac0398ac6a19b260c2af4da78e42369c33650c787ce0d0278dc13d0bb5369e6178a11106535061bc89f298cf258c49d8c2c812715e478d904c80eb16143fe4073812601cc56b85b1159e29346338ad300ea1b4484a8ade98cf1b746334ab788521da44284315914a0c52516c3af02311afe2c38ff2812f046c08c80ab01f502463f886be80ef07840434073908e025c049807300ee16c456790c715a6063c312863880eb211c03b80730126025c31c86250b8217cc04889f7190e27e450589c100e9025606b8594810f19c43f5833c80eb16d45598627012a024c043807500e628b403b8da7111e225c40d8ae715be208c39089c9109e20d46f3841d07ce0fd423b8ef3075e401c55b4091812a024c048807500e601dc40883770b6a2acc08d811901ae032c40d80fb070e2adc3758d40a197138472784e2a193242410c50c78b622b3c526889715be18ac4478ae6a18b1cf425887150a9e1282861c38f0695430618087d89c6b10545f94407880e38d2833c80520cd29de3f68a76a0930dc4824836ea17f0a2438d50bb869a0d240b190ba880b100c202805ca17b0c6c32b834d06921a1434381630a4a42ee15a805c983b198438182b3183a1d5285cc325064e27aa85bc7f10e2d42d614383dd05c21c5a859c2bd184142c641988370e4e0fc44fd50af87560eb402250ad923e28827bfc57f1efd42ae18c8ec4a15305640a050a78ba217240b7814d1e254296420883d0816337a851cbf308322102850c5990d020d3a84fc9c3126228e4338509d844e1ae284dc44310d5426655f8013002200544f5509786021f8284ac573112e1902849c025004619d2848c0d101b205027a0c5851e82327205ac0b51d7141e65598013002a00444d34fc18ff61fcc1b68371030e03da24dc4e30936137a4cac16301b500a601489949b63)) (q (ReplayFast.packedGroup 6 0x27b43a491fa8f4b16242c389ed0b0a1fec3f987f700b2016c3d28ee916d607540e081c303ea478c8fe8b2707ce382c59e844906ea418c1f24e559b362da48f089f9141616242c389ed0b0a2d943fd8e551f922dcc41291eb0e3e20d41f391ff24021cf45b652018eb20a2461151ff80ae09f48fec3dd07c611340a051eb8fe61fec2c285890b0e27b46cd8b6916de39548f587f70d1212ec8fdcb6d05121c5c85f878d0a0147e61ff83fd00b947de8f283dca3d707540e081c303de07d45878b270dae10e41ee83e507ce0ffc0a08e0b03020dd459e4fc99caa1fec8f58fc8a3eb1b7465b51f39086463e205840900b942a6420883d081629825e8c7f717a1395672a8b6c9dcf1fdc02e8a611dcd39565ba858516ca20a45b78d9b16d247844fb8c8713fe24444fc8a0b215616242c389ed158a2a2452387fb0fe61fdc1448e55083a2134668884f0ebe1d843b48607189a1c5c5b588cb0e3e3cec39d873d028a2dcc8cc88351bce1b042f2820904462f3c4fd8fe5161d39564f6828907ba0f943aa83e702ba050479d808100fe060485f8799211626443448683167a07540fa86c31c162c9a6cdd1e113ee321c4fc8a0b0b0a2d9433291eb1caa2dd441490a916de463c1f384011b362dca8c7c58516ca2dd441485890ff61fdc1f183dd030610740a0884d109e016402b875f029e2db438b90750eb942a672a8b750b0a2d9441491eb23c227dc64389ff139e27e450585890ff61fdc8f88b731af20f9c1f183dd03061074854884d109e1d7c2f9814f16da1fdc8c787169af320a45628a89148e20d441b8b6d0e3e1cb439585e70e2e27ec3af8775109a212c5b581770c0a1b1c6bc51f196ea16145b288290b12161c4f687fb0fee479c5b38f0b194a212c20e875f1dba2db272ad1eb0ff639547e48b72a3df02f42cd4e55a3d647844fc8a0b0b12161c4f6858516ca1fec4128e5516de1c8441a83e7184547b6251859a9cab2d9441287fb23da1e0c3c290c5002620d42268e54a3db2d943fb8b6d0e2e1cdc626871f0a0215247218fe910fe2d9a8f5c5890b0e47944f650a590e642928f3c88b2149478685587f30fee478436191e316d62f3c35c91e716d22f4c5b791e98eea2db28f3d1e10d86478c5b587f7179e161c8f390ab0b1227b43fd84b911e61a1c0e181ef07ba0f94587815d148a1d245b74bcfa3c62dac36185890b0e27b43fb81c104462c3c36a8bcf16d1479e8f091e316d61b0c3f987f70d721af421b8c46a3cb0a245b651e38d8616242c389ed0fee1b3c3638b0f16d207bc5e751e1a15620428eec7f30fee1e44437854d0d8142ae8ee8b3d06fa42ac59351dd86ee16242c389ed0ff61fcc8ee8b27070e2c3c11091dea3bb0ddc2c4858713da1fec3f991dd23bf10cc1b651dd86ee07044d750ab86ee0e0c57a83fb215535164268cd11a89476e13e83dca3b31de43bd8010a3af475c32f8661133d475e38a871b05b61de480f4c7d8b822aac63e51d5819616528e9d1d3162a1b3c5ca51d38d8e1b5458b4e35973a1b5458f407380e638d2857c073215d42ee03990baa14b01cc85250bd80e642f283ac07320e900a603980289b6301cc6d843bd80e60ef2530c07314c13cee0398f3a8ea301cc3a8446980e611a2708c0731c21384e0398e129dd301cc7744f0180e63c0276fc0731dbd3b760398edc9cdb01cc736401380e6004a008c0730021005603980148e9301cc3a4475580e61d526cac0731b2937ce0398df299bf01cc66f4d2f80e634ba64cc07319311d36039874c988701cc6214c4f80e6313a022c0730089311e0398c4680bb01cc02e4c1580e630525f9c07317e5309e0398c26a3a30a7c7ec51cf853e0ce28e6c6e30efe132404851cb80e63c940088015002600fc04851c98c8a1b1c33651c78ff6161c2c4834d03da00ea8e2c2b10409409e0398015204d37ee03986190c3637ea8e1c869225a0dd28e0c5250b3146fe03981fb1a121a1c29290baa37b2d041098b88a3771fcc5e3440580e610128dcc2b505660d4281acbeb0ec2318c761853b08460c3c4158f0902ea40d28dbc0d3074a3ab28dac07317e61c5a830c7b720c1407e0398015203d44d6039880906e21af489a86b89c3f387c3d44e6f831639ba4a7c37904261b2432281e10ce226fc4e38c5917f2244c64d90f90d3e0d6c1af907704960ce419e853902e60a5c0a988cb129d46ce3fa87f90d7a3ac48d8c2df046546be42891ad9ae243e28d5d1a9177a20945c251a9904620a45c151a7976a208c5db4d5f8da2357a8d2c71b0e2a0b6c145499b80e6004c00880151335467e38a919f0e31468e3f888610e29468603987771cda1c64434919f8cc2467616c828aa14701cc851883ca33701cc4448f00a30b0ec474b8ddf16662ce47428b2f230a1fcc37f882111122cdc3158bc7165946161d88e85165e377c59c8e9716662074720888923093a164008e849bbf1ffc6ef4e9787623a5a8ccc547093214028cbc01b09f60a328cac07309ee017409785d6a3270c9c19289aca323006407b514d830245328c7c63b0f9a18e28c6c6dd0d71462e09a83e2a3130a0438b512f8dfa44ba8c3c043012d4616596862b166d460e44b90c0a303084c10a81e4a2ff06a431f517d8f06219a8bdc6fd0fc145e62218441103545de50d8beaa2eb108c1878362a2e703bc03c4d919046) (ReplayFast.packedGroup 6 0x16145b28565164e0e248178af516ce225c2b58e908acb2f3459e8559087616242c389ed087a004c1bb826316de050c5b9858516ca053c3fd87f30fa63f0476283e71c1211640148c7d0aca19045b347d3979a2cf41bb85890b0e27b43fd81c104420d3458780d707162bd22accbcd167a0ddc2c4858713da1fec3f988b084c710645ba814316e6053c5a8858516ca2b145448a470ab21e9413188108f4b20b44fc89f71416321c63187a50fa61d9c302884a8fa7109c2ab882d1eda232c85847a593ee321c63189f91416155c416884f19a2181c4658be321d242c2131c79d08322dd40a18b730b0a2d940a78b51105a16242c389ed158a2a2452387fb0fe61fdc1bb8bcd167a1e941b68fc1083a10f421d80130a521f4c59383ed061203ac8178b67035224841e1827103a607540f7826316d2046c39080bd106a340419f4921905a251c4908a1b142a318c4278557106e181c2f285e71811098e0f7826316d244d43158b6a8fa71fcc3fd836d083a16247e0841916ea050c5b9858516ca053c5a8882d0b0e27b43fb8ec501ae0f9c1a681f516d218ac3908b6b106a282464384c9210e21323d2cbcd167a0ddc20c8b75029e2d442c4858713da1fec0e08221161e03ac1c587d3164d10662c4858713da1fec3f987a5141e336420c8b6f0ab220441bb8bcd167a10fc458c36d06de0884587838707162c9c57a80d706c910663d28a0f19b2106440888810b12161c4f687fb0fe60ddc5e68b3d087e34ac1b6836f10d208ac0c4878300251e964588bd116de2f3459e843f0f492f361bb85890b0e27b43fd837d07060e045938af5161e035c5e64bd191620ddc0a18b73029e2d442c4858713da16145b287fb0fe61fdc0e78b670bc231f47218da507ce2c9c5e88ec5069210fc0f68ef49163050c5b9858516ca053c5a885890b0e27b43f987f711622dbc44081cf16ce178463e8e431b4a0f9c38f8b2717a2110422180130f063fa42a4871516d92f4638f888110d621a42a88785218a004c5b4817f03ea11f43e08684839f22043f981cf0f0a1e0c00984431fa122c62c4858713da22c4220844300262f445b388832266073a5e8c14316e616145b2814f16a220b42c4858713da1fec3fb8bd09163050c5b9858516ca053c5a8882d0b12161c4f687fb0fee22c45b38bd18bc231f47218da5113a0f9c38f8b2716d207d4344858f069d22c63f98883039e21ac2a8861700261e3c5b647a582862dcc2c28b65029e2d4441685890b0e27b43fd87f30f4a390c41a910d16ce0f9c59388831a060e3c4358ec51d711e965a887fb0e422da45b687a516ce178463e8da507ce2c9c1c781f506911e963f98883039e21ac8a085510f4915662c4858713da1b4436b8b69161e07bc5e844198fe61fdc36191e3179e22c45b54285850a004a0e7c7f31fd221a40c586150882004a0a1c1cf028610442ac41438b0a053c2c4858713da1fec3f98b2708320e241c3837d15ea2c3c59e8e05044234e45b68f011c12119c421814317e510660a78b510e9a10645b4858516ca16242c389ed0ff61fcc2bb8c4f16ea21dc78f4c4f964e0c245b786d1105a06b45628a891022019c07589f913ee258c6438bf90c8a40d45b58b6d167a088c83a8d3916ce107465245599f92210c5f98b6c877f1bac35c41cf989e2c9c0ea841916d21d345b786d10b0a2d940a78b51105a2b145448a470aee35646c5884310821c7c447887716ce3c2c5ba8559102227e44fb892f129a321c6f685e3194a0fa41df81ce9b172c9c0ea8b690da20f9c7d64d59829e2d446278b270b12161c4f681c103aa10645b4874d16de1b442c28b65105a1fec3f987f706ee0e1c1be8b0f167a34e46ac845b1e3d356621f8b75083a210c420871f111e2d9c6528a1d138631545b586eb2269313e2c4858713da16143fd81ed161e43f4688841116ea223c4218f0b189e0ddc1c58ec515e9313e20c8b690e9a2dbc368814f16a21fec40889f7190e2db47618bf3167a0e3c77b47d3869a035c57a4419829e2d442c4858713da1f4c0f781f51f9e20f4627841916dd313e0a78b510b12161c4f687d303ea2c9c0f78b0f070e07547e7884307ce37b449789f914891f4e7e787d291171e4c43447d38fee3e0220ccd591116007a20bc7d3082e106477347d39f92298442147a58c2e004a0a7c58516ca1fdc8f089f913ee282c6438d9b16d239543d28b751052053c1f387d3083a0f2c42691f10ebe2dcc41a871f0e2e2db23e9d1e113ee321c6cd8b691caa1e940a785890b0e27b43fd87d302ba47941f247d3a3c227e449789f7190e366c5b48e550f4a2dd40a783e70b0a2d944148a0b215616242c389ed0ff61fcc83183e523e205047788b73030205e441b85e116ce1f4c0ea81c103ea0dd45938d8b16791f4e3fb8c4f0c721f4c31d50638fee47aa0a7c5890b0e27b42c287fb0fee053c83183dd23d7070c13e8ee8a0c747941f181830281053e2c28b6516ea20a42c4858713da1fec8f5841d109e17cc0a791e507c6060c0ac906323ef10d400951eb8b12161c4f687fb23ed418e2b586388f4b16242c389ed0ff61e9421c91f69f931fec06c834e8f4b10e41f38d9b16d239543d291e113f2282c2c4858713da16145b287fb0fe61fdc7e4840b02ba05845b983e5104a20d441b81c30e3e17843428b6710fe21a43df86409f93))))) (q (q (q (ReplayFast.packedGroup 6 0x345e1848d16991f0fb4647526f900a1b040e587fca4db1ff40e98807047146f68de8b12a4d73264421526997a2499e1c783489acb210c22d883c8c5318a437c8d64a4cb19c4598926383c22c626b2c6290dfa3d041e688431aca152485f86c30c5210e43078bb124be150c2a885f3064a1074219845d109e287466c8bad15263b14930cf0f1021497e4118bae88bb118422e87dca4a30e947624d658c523d041e68439026a0f642c285d509e21b8c02e832508660bfc4058d65056d492e5b9867f8b622e42314c325010618a47a0858507b2312492586570cfe1bd492887fca4970c94314858518923d041e688430872128c92585f30a9242fc3619241175d494e1d58418a48337e47558eb317562ec49208f32a4970c94314858518923d041e68843026a0f6421c83b9002e128c36185d509e213f402e84d70dfe165492981d5038e07c43fe80db1006204c4a78a5524be492c5d5494f973a2aa45728ba7163e2d3459b8307129d492e7558eb324b2492c799525fa4ae497c5de8b730bf22e4292fd25924bb496c3159245a48a2da292dcb890bf22daa92ccae9155a2c845cf8ba916722a1c5a75257976e2dbc2fc8b8ca4a7020415b845d08c610cc74e809701b5312632e8c48a4a3200c927c23903a537e66fc8b96a49728744e1924aa483287491ec9c324793ace4118bb08c5312e47a08eb30ba614fc92384390b0a3d041ec83cd1d66151c278813500ba135c2a584fd10860c9425192510dd649045d7865d083a1b0c7558bab15263d6c411925303aa07043608809249e208c314925596e217e45c746299e1e2f045c586291139494e32e8081056e074c22e8463045e025a759cf41079a210c09a83d90b0a10e425190bf0baa183c26b84b500ba2ebc1928eb324a31c040f582fb056d3ace75585f3083a1b0c5498eb303aa3d6c411924f909e28744e18675249b2f045cd4eb38cba005c0e982b7045e11742318eb30231490632e81f12481492e33a8b96a49308840e952478c6e119c31c52458bf22e1a921c80b0ff949060e986ad8d5a1ff291fc30717f548f63368b9699d72014675507da0fa1d844fe89a4a4770ddc1be8371213148e618c9052a46f379c3d492358a223bca7c8c13502c60f8a511ca2311b210a47c8523397ce0d6a82bd057134148c602e84f71cd9462e202918aa45f061c0c083e4a45b060405980faa457016402d841aa453225c8bf52278d8e43e4641cc83102143662c590d8883f107c2108be2a3e3004c8f8464f912e193a912c2f5244710ec23f522186021b941365037863240da90fc5851e8237d42ed4e559caa0d3a90ec7790ef6452a680c05d17a2340290dcaf10b6a2cf290cc78710dd485e32886df0d713cf60908f3ca3eb19448fa5215830a0c7c1f28e6f054e0a32909cb130dae2e32908c3ed221a35a41e2520f93f623ac094520d87320daa5f6c6eb098e2fb27dbc6151f6d482e079836aa41313fc38a5207802a26ea8fdd1eb23f52f563288bd4a40b30944fc5203872e313a900c43307bd47fe64c8844a3fb44d486e51fb8316154417091f1802200544de51eb8aa2062c1708012a3d30fc446051e5887a33a418b838f0876452c1b851e38f161e248a551e18efe1e048a5519591fe230a899c77d110221b2874c2ab0691431600a8011002627b2855c40f0355421e24184eca0c71b5c58b5035808a13827e8c0290b293f3e3c6886e9f930c5c1c891449f83017425d85909f5b282c7214f818d7208c465b4f6d83ea0d3278fc44910dd3bc630991949dd306a408a4ee7839607141344e55863a0c6c4de4d9b85a20c0a6c5c7190e2a07441454d798732330a6acc44310d134e670188690f06452a680c0d30695313e114880906e11f563ea87c7056d2f46207840d00b92f3e2c28bcd993a175409a84f700b924863fb871d1163281c7ef47d3881239aa34ac6ff073e207a2b2c6f91955156636b8d7c8a7b07bc343441983da0d22131cb73029f222478f414383ea1a22014c58516ca053c5a8814316e610645ba856500522f342ac8b3d083a24845e787d3164d00a62b289f7190e27fc4e789f91416098c5b7841916ea050c5b9814f16a220342c4858713da16145b287fb0fee1a540e481c10052108c59e8221161e00b4593838f06923bdc1f3840d1af23ba45b440298b12161c4f6858516ca053c5a8814316e610645ba856513ee321c34a81c104122fe41318b6f105a1fec652884f179e3c245b385f3164e2cf444b838f069214f401446958aca27dc5fc8c8713f2098c20c8b750b0a2d940a78b51105a2b1454487fb0fe615dc4588921167a0c3c211817506b6398c4b186951a8924862b289f7190e098c5b7841916ea050c5b9858516ca053c5a8882d101a16242c389ed0ff61fcc490841d087610f4652884f00262d9c2f9856b112e2f3c593838f22fe3f025e7c9f914160fb4184903f1b4924864fc8a0b16ea0db469c838f161e2c9c1f683091b4a00b481f48b196ea20344268beb083a2cf41b68d39071e2c3c0168b268acb1594408826316de478c5b587f7179e1fcc36191e90d7115965e68b3d0ab210ec2c4858713da10f4009841d04c62dbc20c8b750b0a2d940a78b51105a15945048c87194a213c5b385f3112e23522b2cbcd167a156421d85890b0e27b421e8013083a098c5b7841916ea050c5b9814f16a2) (q (ReplayFast.packedGroup 6 0x19642ca92e301a203643538ebf1f8a017299cc6591d0e419c30d885b20fe201438b82d7224d4cde966801f25a62d5c58692bd164a2d748a78675070e4b5661c8a44a5634c5c2eb91d90e0212d431484a30d86165493e931d015a060403c86a70f0e264431092d5259a007c4fc914f16ae4af44e08674877b4ac41de4bdf97be4432958c22506da0dd41ce92b0a66b21bc98d85d4a66707dc1a45331968618ac5a4532585ea11e298fd10d16554c6e2a58df4a3b31d348ec529181962a4a8ecc585263e4c5c25186c323b2177c27b86fd0dc64c6c3e08711265e4a449928594a65f068484a532581b203445e8805d252e01e298dd31723b2177c37184f70dfa4c7c25186c3264e32742ca861325220364068931aa523007c5af8b57161a4af45928b59070e4c928ecc6fd23b148761f683c6a3b34c7c98b86290d864a443af877b23b21de4896921d002647c44cf89d9251249f42f98d6106ee0e041b59098a5234c5c26a931f096a49f42ca932109fa188c44b909509164a42996c661050a1c5a995c66104fe1c6a994d3210b294c9e097813926374c6c02e5325902230e4816532380ba0a2c067807aa643175498885daa63f4c5c3bb862917e21354440886d10d2122c3ee861b0fe20be438b801305154c762eb927d0d7602b498dcfc500f14c66939834ea2af37f48ab53178b0a4c4a98ac36f06da00ec115914aa6274c0490f8f932623061493946a590121ff43528374a61f06a484a530d9ae2214a1dec011077a3c941ba530b88462d1a984cb6108462d32983c4d50c6d4c160f08b36a6070be43ee53018baa49f40408df4a5ff0e9c1a552fd90061ff242fcdf910bd4bd618c92f4a5f72d0c1be8b2ca5f30c7c46952f785021c6a6d5cb9f176e36ac5de52f5864a080a979cb73166e2d3456b8b049d0318643c68e80a06743148198a648fab0c643ea52f184fa26ea977c18722954b269648b74a5db2d7c6d28b3497f70e045fd52eb900e3752229c08108a54ba65a880e515e5117e22f84610c7d49a618b9268a5cf074c03d517f910645fa972c393257d4ae618b92b8a5c734dc310807888a7020c22952af802a4a9600992a4a47b22246354a698c7e117c40e485fa47a283a314c4b90c511f56202834e8c53217c2c286291086102420583cd14d20172314d2af252a217c3ea92e325ba18a420e86c309ae12ac4d0807d137a27a44f686231a4e1be4373801d0c5644a2693c9bd13d2208c01d807d0be6409c4278a1d19b220442da83771a4d4b8e21a885ea55b49645db524796ea42362da8b068fab4a542c2885f255a18a486c8c0f179e327403d89a100fa0a041e6884309aa44e44f692af137a491c38b8659225218ac00e86f90dfa409c97187d50406025484652e3a0724b8a923c07b00fa4a74813924715354abe21c885ea53b1be4373879890bf12e442f519f8b1a3a640084d65830601e42c685d690bf35948cf92950b0a49f442f8011255e3d0242fd19f0c524a5442f845309ae1354255807d00763afc862929d19de409c2da8d279a4e269a42fd19f255a4a542c28bf1227218a49569295233e16145f88015002226844cd927d10c6217c30892e313b21be437f881d003a267c1bb8a8b074e206a971c01500222a6a93ec585255e175a8cfc629255a4a542c284a301060b8416c82d3250a467c5ed86430cb213dc03d84d709aa47542ca927301a2033c64e805d0be61104311927d0dfe080c15b8895254549f62c2859524d6034416982dd05c21074361843b24fe4a74380826503aa49f48fbcb9b17762ee48fb8ba4a4fb4b8c50e927d2512213a93ecb63177a209c93e52e393863364338881125c32d0c1c18afaa4fb2e7c95d927d0ce1467e1708f07233d4b7e90f813d13754b0660792c10ba94b7600885491e354b6e4dd8f1b8b1a3c6a96ccbbb2576204296bcba10ec22eaa6c2c31d1b0948461849210a5ab498496952cba5962d827f7c4611fdd4b4e5af8bbb01d62cd2968cbd1069d4b3e5af8b3506120f12966cb61177a4b2e0758b36a5932d440758b26a58f2d44962c5b515e54b0e00f8b6298df31bc52152ad8c52161494a92ad243e04f496085d5086a10e4961860f240d4b0e2558ebea58337d4249807ca57f0c5c1a652bda2a22c9295dcb4f06fa2ce295cc38f14314ade1be8b46a56b224c63552b396ba404c59952b1816603da957d2730b294ab690f818324e63e4a955d2ab0b1a3afa955c5db027a3afa807c6e91002403a954c0110039374e4018dd29027204c3fe4cd7862e335a953c58b0b1a01f2952c01113754a8e22c8640a5432ec44158b5aa53b118494e5273815a49ca94fc0b301ee49cc08d529d88be190294dceab106949e603f80830c4547de3158bb28c5349e4314929523ed4a664e1866ca52f07c415b52798c524a5493c8012a52b062c0c18c9ca52716dc5835291834e017293cd2790cc24a1293cc07f0b0a005c93c921ea51f0a0c0e9528d88961134009528b9d562eba941ceb325054a2675e882b16c14a1e427884d24ae1d8492d528585c20b6438b5283a4be2ef2940cc871e662ec293fc8970fb949f64df8c2f190e27fc4278811177549ee0c581830bb149e69398594a4e349c493bc01f16c62d5c5ac862b16b949d6190926901b207c402e527382b604fa938c01f16c118a63148081002e3d0409f815b1f25) (ReplayFast.packedGroup 6 0x4d41fe93a8a7470ca496d83250b0a18a49d153ab87ba09f49d4c4b500b94e9e96b884aa6071e144409302a7474e8c9d2c5d50bae147409a805ca74709f41fe83dca5b7161419492c11f533e3496d46ad807600f41bb837d06d627aa353c3290c521ab474390690dc61a9c19282890026325609d83e48d4f1ab499b86dd0cb2161419486a50c521b0c7d4939d0be61a9c3758c948d4f19643fa86a710861f4c38a840b0a3a017264ac4a3274a27644d6801d137a267c4d0907d03c20e1c4088d6113f21f8c64a539d8b0a0ca45e6840910853ea637586ad266e1b7419486590b0a1a9431484a30d863ea42f993a30fea2024353939d0e2e14742e9828100ba16540b183dea74717cc9d193a5864e1ff29d1c9d9135a00744de899f13d241f49d0c823070e35827d4cc0f13b226b400e899f134227a41c38fa914894cde31484cf266d4e7e83e925ca73b3c6c38a89d9137a27a43af8f0f24b91ab62c283290c52487c09e86ad13754e6e2a685510d811ab632e8325243e04d425a805d04fa0f7415886ad27294e6619293978cba4a3c1168012a72b09f40e95393a5ae363a982d305163d4e4644186369f531c847d489f8a7030a241f2534f86320fec928531d8ebe3582352c629065216142ca80d101b20c6425a840500ba1a941ee52f183aa19d2947d28f002549764118d60a4831ddc918511d8e2a349c3cc46a585024bc2194c6a5223a0ca2764c30f168d0ca635286e70d4a1be41944d8397622ebc5d5925d2481323e2ea85db0bbe3b047648623002e4d3c6c14329991e4e0419486a50dfe4c74938538f80f601f403c8daaa71b18ac5ab531d8b0a16549c384b50b0a165406c805d01a2323c194931d1d7e3b047e24c8f8d4a1b9c64750e984620db2647c6a50df21a949c0832909461b0c26a86ff21d22254677864103524e345cf8b63177a2edc5908b39191e2d3a874c4b50d4a3e4c31480d900ba0e9c5e888951eea11e43fa90e8a71b455c9c6938b1d014a065d78bab25364a04504538da2ae2d845d38bb5163e2cdc5a6930904261d845f583791ae94e2e0758b33165e2c245778b2304261d841bf84231aea2faa9c4cb091aee2c8a9c3c5852642487c6fa9385810249ca6cccd2718563662994c58526510ca631486a50ffe377c43e83a707360ca29c1cb9126272dcc8a9c5b316093a068a98b24991f1c84647432990d6186430d88690b0a4c4c2ca832926421c343fe41c7862e0e5495f87fd038e2862194c5850b2a4c840578e8106521e3c00953818de61a927d2c7ff10f63e929bfcebd106d4df6079914a82170db40858374a6f74434597537987122bfa9bbcb5d01d62cca059c0b300754dd600f8b54a6e71fcc2ef5371a4aa2eea9abd357109518ce319847ca6df017406a8594985713f4615536d84f64dae17982b6a5cf0a149734391862e0e441a45369855a106a9b3c05d26cb03642ca53639d8217529b0c4fd0c1e1752973c717225a4b9c3cc50458c2641129afd12d06d54d761e1935b82de04aa7fdc64b1ff53d361e38f4d07894d66097805ca43b209c90e5243802204cc99e805ca3b31ddc436508198da28ea352c4b90d4939de0ae8e769dc7058c8404ecb88f211f41d78e309d0337d498d861910d907968ca81e49ad70c3c5a54a2da24e3b8c53f41bd837a2042352c6a5096a49aa055c0ab007523367658b5a8d4b161451686a50c26175c26a8d6a8d4b476498b8a2d1d0218a425186c324fa17cc30786a50e0247dc6d584d72486198403d84b50b2a475499080d1019e1c34389805d05e20b8c11288cd10224d4e9589347964e4c8e2da8aeea487128c6d58d2709ee47dc2ca93230ebe0b7c16a935310220ddc132934700ba07ac03d80ab015e0dac921534782be058c23b53239a4e13dc996871704f64c8a693c71505b61c6a352d317145a3a0493e860f23b218a436186eb09ae12d49a380112296004c862899b23e2349c0758423135a27ac18b86a4a68f19643c5932d0e2e09ec9918594a5630df41c48af0a5232d5c5f58b429d0318442eb84d50c7205e493e4a2da62e476495886eb145a3a049ac808100fe1e649a38ebf252216529a3c4b51f8a01749a38594a6b34c5c5168e810c4613f499448cd93f227dc9a989c1190e23349abd3550ec22d247618b5ca6ab2d647618b44a6a727e44fb89c1190e2334944884aa0af07ac1324dab8022415a466cb9f119a36aa82bd1392252004c82b91f0a69f1c64041828aa69700449a84e818d86128c8ec931725621bac51684cf09aa3a049a7934b0ff212d430d8595268e02bc02e933d26a3004c54d534f8c362d7c5cd8dfb17722e945d9878f0c8a1c84996866d0b2a276461780d114224d368868b34a6974c5c95884cf09aa3a04516861b096a16549a3805d1526475454d8661050a07ac009821f03a54d265a18b2d06fa0cea9a1c01126854d1e06a8a92a68b4cb403d5343a27244a400989a1003a1c848e4534183d6074a98ec5d509fa165493e931d267f01fc3cc4da596ba3694599533d8f1e09ec38b533b827201e299cc19d15254b8e390910c945b4c5c2eb85d5256212d426b859524fa4c7435d80ad02f20604388870d00f207ac51687f503a6097408c8a92945b06040bc92e3145a414a99bd3392433201490c52b1a62e476438084cf096a18a425186c325624ce499b8e870c46))) (q (q (ReplayFast.packedGroup 6 0x12143af89dd25bb16c45c54a4192da129a4eec585112e15cc997909524fe40e42c981a703520be496e80da890b20444fb8c8713fe273c6b0869b1d3e27742428a40a75710cc1ee51e5a3ca0dba9d4c41120854e8e2088842a7432d745f58b48a73f35dc5d0539d81e200ea9cbcbcb152519f633e873d21754dae325869a979716145e54c0b925e282c8868c0b18b54cde2c280d90b3125fe0aa897ea66b0fb418483c29e231934788531d870e0e2c577420f8422083a98cc58501294b9e282805c8cf719ec1944dbba3f248024d2d1f925b61c2c27f8dbb07c6434420e832513494b6e2c285daa56f2cdc1be8b4ca5573ea433d9162a53b0ff415483dca4030c7c9005281a5ba303a927c78505f20b8a8bec61922f948fe3c187dca41b111c2228012a3b70c941f282e30276004a868c32721a1475e5c591938b622db28b1c5850b2145261fe8e49272943de31b84710c713e565028f9503fd34061d28d00a04f00448134f978ef63e5a873d16303fd42e627e87790e294226219920c932b10d44ca4ff187e620da7f5c8cb12460bb27d4c58513d70ca42c849ad891601724d2c9ad13d626944ec899f070248fa7cac2b107c13d3e2c58015027617723dfc7bf0c7d3afe96b8bb08e1f1f5418c82a50e1d378e8fc83dc9b7747e41f04d83900643da61ec5510f2d30e63078613002927a618c83fb074e27a2563cb9716623e9c58c49e987ba0b3c23c46a5a3f21a9402e499585f211f2445cee3158d217e84493189027201444547c181ca39fa387c40507b91a9e1fe86a584f24daa194c4ab065118a695b8b308813078458e43d18a8615443ee43cf8b16177c6158d2700290ca61e7858506520ee4352862909461b0c38787c107ce0f4460785d50bae4b049d28c3d1bea0f4c624840905621be404186a725161bfc2ca8813132a1fc40e6810b129e217c99a928325351a9e33c86f510250f463e0870f0b0a0ca47c685db026a1a9c1e849bb9b76212a353c40927510f4619487c10b0a1c3c7c685db07a2177c78d83cf07721a943148fa918921a9c3ff8619002626ec4f48c39039a1ffc25186ff0b2a2654085894f16622b6454e8ba1172e2c645a38a87175530e63ff87fc93d319e43fe49bb8ffe21e470146a7865216141e787c10e1e3e342ed83d107ce3ea462485f30d4e1bcc94192809027374c92747c18e1e0f3c2c283290c52210c3e092c1274a0c948ed47c19f1a3c6c2ef87c10c3226ec192914900251f067c685df09461b0c37c8fa9064a39241ee828303a2004c2a685510c1e3fac3798d828e1f0f3c2c283290c521c3c3e08c0f0baa175c5e6939d187a04ec1e982b113d21ffc435886f0e1a204a4f4c6f909fa0ca44f48661272e4b9a4f4c6f909fa01ec94e87170cf23afa3e0c70f079e0ca4314931d0f82102c204883d00ba21c4443851d25551f063148329263a1a9c38783e7079e161435284a30d861f0499b8c39134a00744d689e90de637ac4d086450e4219b44e38c9b0dfe16544cf80bd03c20cfa3e0c62906524c742c287c11bc63c6c9d78ebf8cb24e3a6f1c3290a3a47e2387c3cf0b0a0ca43148e3710861c3c6078bcd00f601f414083dd12163d3c94e470f8d4e18a41948e37079e16143528ebf0ffe4cdc61c89a5003a26b44f486f31f2a176c6f187f907ba1c3c7f84f95934200e401783b90ba60f7c67a86ff21722a1c4cf4ebf8d4e18a41948e37079e16143e08ebf1e36176c9c788010cb2378e6f1871a9d7f174c1ef86e7064e4e3a3e0c6f3079d1a9e37c83cfa5b61a9c2c283290d4a18a425186c30f8212e498e8ebf21ce0f3c6ec8f1b0bb6177c4ec89ad00f6269400e807d07a61ab45eb871913f21e644e0885b107a4d0a1e7d3af0a3a463c98e83cf0c2230e47ca50e78d4e3afc314832925b61f0498e85f30d4a1b0c8c98dd910863c6c7ca861121cd464e3538ebf0c520ca496d87c1263a161461591931e36475c88e5193a5b6161461586a71d7e18a419487c1263a1a9436185d310860f7c8c9832723af18447ca4ebf8dfa3afc314832925b61f0498e84b90b0a1a9436191d6a63b42fc2e99380a3af0f9c8eb87f10ff2376478d89d9135a00f401d899f13420dd40f08e0b13d537663fc85d31bb1475e9d7851d231e475c3bb93ab0e2d475e9d785d30be64c749d64ebfa5b60ca43148e370dfa3afa71bc3251c6d3afe96d83290c523afc3fc83dd07be0a0409a93a89d7f1f0496d858506521a9431486c310863afc3bb87150ba6220460d4ebf8be6475c28e85d307be0f8419382811d7e017492ec1a721290f3e9d785d3270230ac2f983cf07ca0a04143805d02c6439c9d192dca1cf27644d689a5003a26f44f486ad0ec249721e7c327079e01ec87351938be644742e983df0fea0c9c8c989d9003a26f44f486ad273d475e78d85df0e2a475c4ec89ad137a27a43af93a0a63b0c9c18f83cf13b226f44f48f0f0e2e208c98e53af8bb60f4c38d5381864a4e029d6c3e527570a041ff805ca747062405d4c398c360c9c09e901d25b91f0696d86a70b0a0ca435286290946303c2ea85d7179a4e7427e813b0502063c3e086fd07fa0f74192919313b201ec4d2801d0d5a4d0c61c8bd68f83063c96d83290b0a2f3414086a70c521c041fe83dd12164bd43e082b6a5b70ca42c293a31f1a176c09a92db064a18a49d58f8d0bb6) (ReplayFast.packedGroup 6 0x7b433789bf190e26942c5858d107d269620888430e862fcc3a08e79134a335c5af8beb1695376e2c9818f090a1c042088fa3207a2a7c2088fa30746210c70a8ddb20ef035c1a84ddb83ee376c02e503d8b26104442193c717e53cce1a487fb08220d241a8831b1cf31044421874117e61d0c4d280cd264213fc41f49a5826a39e44d24ddb8a4a4e5a41dcbf30652210c8518db1107632862b68ca097830c9c09e90d107be0b6421b92808b27164c7ad8593177a12145db818f173e2ea48fb8701047a1b0c2e08627178220441bb8ddb16724b641c4837d160e06a4021811b02322dd407985851e66272c81e92831d7a4d84219940f23e140f61bb87210c8a2ab45359077141e270c66781db065e236c2cf857d0af633ec34d889f0eca40f283bca6b15d244344e4883510662d8c1f383f51de610cc18f92010a0a0f7423b82a30d753cce5cf8ba90c8a476a6edc485031e47dc2c99319248d2f062c9818f173e50145d44593890a063c8fb85931782164c242818f27fe47da428c62b1719164e242818f23ee1c04361885117322e545ce876110462da42c9884b1ac2286c1bb8a0b0b6a2bec2c28b97263206a4021936125f6046c08c80d501e6452c17a843b044a11dc13283e7238a0ac441a841b0e3e4f2a2c9c851031e12148fb8b9d10462e545cc8761152a2b4452986c30be63ccc596907715f60e2440889f913fe27dc5058db9190e16142eb90530b260ca438f88331bb6396283bc1a90be61352799c851031e12148fb8b69263216d457d48518c4e12140c791f70e021b0c2e0885115aa295c5d18ba70e42208c83b8b6b24be2cbc79988110b6a0ddc1be858515fa2d140d48043023203cc944884b1436287c5058db9106639644e48157246d4a263af92d726c2502c8944f33965e2e9c4118ba30e4227e44fb8a0b190e3964886884b1e66213c1f38b590ebe107476e9113075e06a4021811b023211dc05582f51872436292fc18f090a21448fb931922272bf42da8b6aa0ef17cc5b585b5281a2bf26edc15710461eac3d48e9f052e42cc288911290a312140c791f70e021b0c3228ddb176a1d8483b940510220ddc9fc85b50b0a2c1404a81a900862cdc08c837d169a4f8c07981a90b0a212c428925f251210749b0914b281f0bd423b940723f141de2428ddb031e47dc36185f3280a204483b8b3707122c14a06c1a909ab18e426a9162a0ef4c6458285b527f1376e3228485031e47dc38086c30c56208c6ed9405102241dc9f1884aa0ef0ddc2c2875f25ae41dc9b0861327f216d458093190352010c08c80972296502e21d822505ea0b8ca04c08504c9376e411862b0c8a1b0c2f99405102241dca0393f90b4616742da869b1602272c98c8a0b12c62ccc1828309065a376c5ae929b083a4f82a03c4b522c541de1bb85850ebe4b5c9b090d9193a175427b93f90b6a2c040d48043023604640ad86bb0302452c055914d245a0bec10f9076a80b19149324d4d86fa3532a01c28903a54ffe9ff9401971216c45b553ffa8024ffc5c854018c562e349ffc5b127f14ff633081d2a7f7057c0b0834aa7f32dbc3158b72a7ef02840624485890a3d6c2428bbb27eb2dd484a81a921194fce1c48b06a7e308249135395864a4e529f7cd9527a94fb619283e2a78b04d42ed854927893f0e0c58fc2a78b4f141ef53eb85b20f7a8b6c2f90ef645b26b1c5d51ac617626f9c84121da20f466f8df302ba487c80050fba1f627e2532c01514c94fa66ca877b1e0d4f9e8fc843508f94f965aa83091655121637e8484a2070c8488153e3943a44264e19108a7c347e47ea53df83b63d329ddd3d927754f762f4872b1bcd4f6e87c82c710994f0e9e185dc8807100c0fb831906914f6639683ef1cb14f5e4e489faa7ab198485c80130ef64cb29e9c1eb04fe0ada9e8c3af035212029e7c65f09fe281a9e6c4f7217d462e32f84ff21723e5c7a749a58632462c02e4485890a2eb424289a516be3ea46ca925d278e007a4d2c485175a3ea46ca8737278e26920b4c1690c61482676e89d90cbe482276ec661064a3b729e5d0bf1c6e13dc8fc53c98ed6130434d53c5886a10dc81353c3a17e04f44ec4485831e1b0c24293c3278a2c547d4871f0e6a36545ce93c7165a0e1c40889f9141644344d28b56a52f09fc94b53c5890a4f0c7d487c70f9236549e293c7003e4f244d28b58a7934f1c00f871f0c8a269459284af1619269609a83ff240226929e3c58526c94f16320815f1f254f0e39b84f70ade12d429353c1912e40e280fc011203d4efe296869aa77b36c442153bb8b7a3d0a2afc9810abd4ee63bd82f9086a45b423e53b7880a0c647eac3df07ba04d49d84a6d905629b215ecfd51d3e0af4163824aa76b08443b690f8a767146433653b1850201729d7ca0b13821cac8e485151bcd4eb601b80350d3d328627b8526890b063c6fc8485172e499458c86c310220ddc1c0838b168e2bfc18b8bcb19423b12932c9f923b72704884d1631af71b0c2518d7b0651431e1529108a0ef09f422291da99432f44292832893bb225c0d48ca0890b063c6fc86c3090a2e5c5988b19095e07841c3871f10220ca44fc892f2002210c05e90c6890b2ebc941818f1bf21b0c56c8b9717422cc458c84af03c20e1c38f872b10220ca44fc89ff138224bc48889cf24ca28c483b8b5b16da)) (q (ReplayFast.packedGroup 6 0x2832a0cc803103d3d9e44a8f66a82f1ffc43d8818a82b097440c54138c8a24ec49f893d12c6273c50e857b0afa4f2467d8e0d17cd50463ff887d103121465c88b87171221445c95373876a207a93ec3a71041097612e85850b2a32742c8815b06522fcc9c351af842646ba85dc41d15ad13561bc838515e1097612e86f326e642ec12e86ff09aa49c412e887d1e524a5493e540f86f22a2aa06d377176d502e16e823aa80b2ed43b08bbca7ff2e643b08b9ea67f020499f53e38e42350285dc25d0de6097487f93730b0a42ec3a989eaa7974a445cf50bba6e6161412e9163065212d4255875d056a0acc6c2938f0636188440a90ba946f0c5c401807f087a08d451b52a980264aa29e2c7ff1ee9387e70f8832a7874e345b1525f8022497a9d9c87d1a554e369c68b5ca6e71be412e53358b662bea980c803038d4a260e0803c838f0e543108317038e1ff4824865f0155358e5078e5889e3020402c84f11ac538462c28e10a5030de459a4bc181ca0dfc1af425d831e09745d68073242216145e051098882110c8134bc184ba121438080730bae175427b9109166a2f441d1927d1782110c0bc8fd2a21309745cd848517662ee43908b5f174a19148869109141d09762c2825d2602458a927c807089e21ba12ec58504ba17543818fa890c309c4430521190ee3c028d0c5152765097612e85850bae49f486c85d5025e13dc5f99326a317020403f8794a137220c6954e8d9106426a73cc78d1d192a7e38881d290c304741e4425d831e0972233c4fd140d0976233825d193a4c1c31d81791cf10976242921123422a7c039848523161fc490891a10f1e47fc43087f50fe6119c38090d9193a175409c812f02f213dc388807900ba0bec9a0825d08fd4686039921108ce21b422091a0a423020493e520989fa29ca8c5c07308ce21ac43382e12316468622191fea31716148be518782fa061c08c4f478022004c7a389a09fd30e8c0f68350953f1e5403f927c88cf121423387531f51119e23384d5993a49f40bc84d488cf01cc24287011fd2119c54f4fd385f611da54fc585153e1e3c8ff8fd30e0627aa54fc86f0fe21fd493e90d9193a4dcc0bc8139025e13dc03c805d264e09fc9a082fb056a097423b4467888610fc2308467153d3fa62428fe90ea60ca40408e78953f461c54f517d8a96175281ec82724213fa6039858517e1375e3c2844110d9266e60780788f8f004c90347bd90360fb44cd4593904e4cd2242c4850b2601cc3de8dfb175a375c3e38d95026a46826ebc2870f0a112c7cb8dd70e311ef62c98073090a3fa460792810f8e1ef49048bac9fd3164c0398485089611348138783207a3fa45f88baca07b01cc2c984850896113481387c7175a42e43fb84fd23164f0a242c59300e6220481e92811bf62eb403988810f0a21a43f882f9249e365499e84849a830c3c1f68d40a07b164c03984430882409c4408dfb207a45f43f88bad1b2a42e2940c86d0eee2eb2932c6fd163929ee4fb8bf913fe273c4fc838104260c3c53d5041900e410278fc3871461164e78f80730b26184481c525f802600544d04f1f80e621fc2c9c59323ad1f2e4038f1e8f93113c434459380e61ddc7d487c70f961f246ca873724be164c21c8acf23f21fd47ea525f8c2249560d3863c8b2701cc2c9903d0c3247fc220924f8b0a3b8c2ca5241875e11fa8ffc011002a4d428d0d01d0fea380a8a0c44b1dba01ea868c807228140f62c285d7025e49f273cc5850bae49cc2cc43cf8cbe13fc1e74dd78fe237648254ca1a6ca36525e0d3c700b929263fa834a92c311049274485a482121402e45938886186c43644858fe213dc8d0407380e62ec4039848517262eec2c990d117e6376c949483f939e36e43b290f905761eaa242c18f00e62e7c5d48645090a2eec2c987010d8639e44478d11160e2ce41c49265102120ee4598e1288274c8480040738826063c24287010b262e6c9268b97172a2e643b086c310762cb473c8afb071220444ff89f71b72321c447883f0e3e2fcc91b80730f56069c94882e51bad20fe4478329194247fa41dd3c71075104e2098bad08262e942428bb30ec2191441f8b3515c22a9453185930d8640f45c790d10e3e2fcc3a1814500e625845af882b24aa2dc4647884b0afa15ec50e8a1f138636e462a8fb1149125862c28bcf026a2f049e285db064a13fc4b05237984e2102868c593065216148008c1924d613dc9904413907e104c86891db8b0a16548b19053243d43462098a9f207b41d42c94f33a28e15d42a287148bdf2c941c48af2882717bc2098bac9af70b5c0e4823a991f20ac7958f608bdf063c24287010b2617bc73c94008bdf063c2428701207a104c7d48645075e010c8b184b51af61d5c4df82fb056631642f782648827063c24287010b2639e479984011932104c20a807309ee0ca42938561223a1fc43fb8c8e9e67063c24287010b260ebc0218f331086164a81ec18f090a1c042c98bab075e40f42008c9900e613dc19485270ac244743fb883d264211c473e4f2b90563caa81ec3af0086210c799cbf30346035408d4e79875e010c44781a91a5218ec3078613012e48948a54e1585620ab41324ddb81aa3e4a4d2cbf3108520fe2c9818f090a1c043618ddb174a2ecc3228761175a0e8c2088f330822210c38f83a303aa) (ReplayFast.packedGroup 6 0x314e62992a4a40f2e7459b84af163d45f65da86d11739095e17d847704ae0ada893c8751c213e9644080da9be721cc6f94f4b97362ee458e8b5f1696503c59a4eeba63e2d52771c8050c32186c89342f387fa0bcc23b4dd1833a3742709d21f0b2133ae1138090945328a44fe4cbd9c9e51a2629c6190c3600524f3c9c3199d269e57f85b316d9222e3698da690271cfc34247c78b662cf2331cb51093b16cc57940af90fa52ec05780db0cc600540088f250026127401f907e8cc71864675449d90fa02bc06d94bb255d036e2208812815f21f43ff80af0c323d2ca0a40af81b602bca5d887d0ffe004489e8fcb0cc5036e43e87ff0b0a036c4d380af13ce314c2b294bb157e21f43ff87c708823bac434804505aa1274a34888b2649279e43e94651c25269e0578c5329762afc43e87ff0cc2197c89e89e700fa269c2d990c498a718447d280b79fde314a057d4bb10fa1ffc2c280af016e004c06dc61922fa219a05bc7ff10fa52ec05780b70b0a1ff41928e130636005c2b28abf088221a416a935f1dc6036a05bd13d0026186489f40af8b0a1ffc43e94bb240e1ff405b8cbd064e384c057856526bf2064992c5850b2e19ec3a98328997b44f400886191979481e2c292070c3201f427c85d4a40f1ffc2c287fd0aca52ec55f887d264a481c780913d002a44a489c935f133e4ece1d88ddea6bf426455f9079002a27b4072830506fe084c1af893b13825044379925f1e8e43fc660881aa64b52ec43e87ff276610fc1cd88691d724d7a775c3b110fa1ffc220932505ea21ac23f81611dd5481e2c294bb240e01eca5fc4ab0b2152f63ff843f07363c82a5dc87d0c36110c794509d8f164272a5cc229073e47f2a5bc78b0e3900f601f803d00f6528404886590f2d0eb61d68dc698eb224c63a4d3d9a7a004a6c9c8231b26212aa5ac54d0aa21adaa2bd45707c952ce16b82db0d7152c65968b6916862b5c57d54af9ece22542708e93008952b614087390e2d52ae44a8dcaa9531acc3ed54a789fa1e246264d5d8a96151c6ae54a5a93a33a462386b8a9470b843cb54a1807a00fc35e4c49864a3122a4fcb2d060e2d0a8d9c4c72365527635e912d0d6d50ee44a8e931ece50eaa4dd4811609526650788349cb7396c3a45497834e1902a4ac3e72927208c4278d259a4a3962a48c7f50fe2523e1438754a91b41941f2548b85660812a44cb5716b22d8c5ae862b16c1521e17993e6a64b0ec49925485834e0592a41c65305023cec38d4ee987663ba2a23d44716d5520657e8b010c562beaa3fc68705661a0aa3ecb4f26622d126d2c43910d52a5e54b8da4a35f2e9c5de8b1f169a2e74a029309235d45be5978b39166e45bc596547b874e207aa3cc05900ae1d729c9d3931bcd51de52d8a9d15b23022a3aca53152a2b446045473808644c41368085038247141ee4e2d8762224c716547187623902a37c889116551b617b946b844a09b288fc657223d4fae9f583e29dc30c94770546989c2137c29085749aeb0c1c6ba5145863e11148a254678562081a85ac2b1216935d66ba884c848f091c41b546590fa22ca953c4fd254e176aa31c3b31419518606480ef0175266e8a08013251a266a620cc410eb9517e2b787e0a8bb016402b8758a8b7194c18c81f528053c6e78d89bca8b31a241948684a8af367c1465455863e0db29b5c4bf26d5514e401839f1c815146226886aa89f0c1c46d544d889a266a8a0d141064e04f480e499b82764e0403f861b133613fc7a751418f1e0a1c8a0865f09fe1c72a25c84f109610743af8edca1c3197c87054498de62082a23d3f916d14cc69988b4ca88b209c4158bbc9e3b20ac1878f1c8c3b194c30e54438df2224c93e515d860a45748ab5441864603daa1fc2df10d150f63798d4f9a9e2062a1dc0452195353e6a78820a27b110489e54398766405aa1bc5230ae950d617d81f9226114ee0cf863a8a5f14ec29787aea86715cc741543190fe1ddc9a1c5730fad4a7e39281e318a927d636489f4a163155c8585287908e4a1a73cc1391cf148ee8a5923a812720a40494469910e11a28dbc18b236d45b6207916c8ea31b743a84ebf8f3a3afa6aec8091ab948ce1ae80e901ce48ca8afc82922bd27d684989f499db424c6765243802a4d0a858c827216129ee3678a7a9c3b424c70e4e799cf2490a91dcf252475470e40391c2805b211c016483f8d8a20fa7f5c08d1fd545261929148a4df060494f4dab802a36aa90ac65d24dd46de03f9214983b1c2c60e516d80ae46da573c6c715cd019e19580669e8f00547a346358c6a45b24f4c43513d14ed636493b48e1f016c3874d6583163592947c325251d32964148ca4a367006c8d950138612404a9f4c05727d145063c791409d1b185c7464ebf8d1a3afa874c80921d14876184921c9a2f209c68b52538636494a8eac58923a9357632e8d5ca31b19448c65225872e48926e6c8071b9900ae447802a9dbf198476f4dd79102375a66bc38f19ad2f564048bd49edb0c6c7b6469590061a528cbc083232d47ee43291faa117124c8455131875e44c2a17c73b1fc150b63b18be2a85702747a654298a3e1d5aa13c54709c150962d98aeea84709bc13582f50475508644a8820872307ec1c84d518afa354285ec1f521791a5e34b8362a83f03241a5541d9a4e420c38d541b876a)))) (q (q (q (ReplayFast.packedGroup 6 0x12e45df859103ea161c2c489bc9f930e9c77b4927876a3a1215dc5b3160d06be0d782bb052a086c49382ea9f4b2d4c8868b289e972cec8868b228397072c3fa87fb0ff20dcc35c878b0e06177c009485d96be404c59a485b90b621740c64f07a1aa41c40b18a609dc7223c41d4d098ca63422551c73915461f62741c1fd0d090c4e189889a9bc320146f04e79802a4aa2708c12b1e9937ee3c7924e9be71b7c6844d85900e11244354d3b833a4902696c785090933ae32886d90d6d1d6e3b2875a97e322048ec4bdf839208ca53fc21304a128b689881c1047527b65a4837d1665266e402877d1102219a49bc65d14311f26152828c8eb7085c87c461b898a2ecc49b8b98898b3abc2628b1c8c3346041ad461188f211fc8fc8bd1056a058420d4485900e1f2209cc6eb19d502be09c80af0c2221fc81c40af8b0a12145f880af0c36186409c8777264e47fc813461b8c32375c09c46198eb6458c25580af0c3618649a58dfa8eb704e48b184ab0c3612140578a9323aa376c9f7807a89af474c408448589ae02bc09c84851be616148b184b9096a1d6c2ea485f927639fa3adc881263637d42b48d2d0fae0bfc3ad4857844e010c13444858dc612122e9c7491b69151e16b83dc89af186c30c92af02721e148b18f8d096a12e46f980af1f4a220417c8441090a21a43ec87f50eb64a74994422b900e113c115832106e9133e1ce804328d904fe55c8a5d156904e609c8611193a04fc0568f92827f151c2c281390c22175427b8c9d027e165426b927308724eda09fc5470272184464e818f224e16145f890d9027e02bc26781390c22327426bc179110618ea267c81b22963c9492f90272272004c7a38027007e27b483f91290c8a16d425790791a52267a09fc07f0f1e04fc03d8661242904e62a380af0b0a135c2e984cf063a215c8cf813928c22a4a42bd163097212d426b84cf0a8e174c90888570f1e28b43f8934490af29fc3ae44cf815e458c2e984cf09ae12d425585470b0a215c42f807917be198418d827f03e249b48878a9290bf458c26b85d310ae02bc2a384ab13364d4481348578a8e12ac25a8e11133612e42c2807f22821e3c03d932d06361d74159885f0bad174e26b9163096a12e42a385850c32186c42b8017063a0344008878f1f92475476980bb0ba604cc02e8f0714ff0ad41598d8490af186c30c9163095602bc42b93511bf5215e2a39163095612d426b8a7f0c36186425c85850f1e01ec99686610c421d7415782b5242a215c4318095035611f253fc585277a428c83d88570c4128b673c8c9c899f151c2c28805243219643c38bf1252a133a49bc6d51635133e67494a5099e1b0226bc0af298e151c26b89371337161474c4937815e2a4c2c2854722c612ac4cd8079272228b4a2684d7126e02bc53f4bdfa6b2327253fc25d09722f1425a84a30b0a376c65e805d00863d2c93089f91382282ca078a7f0ebe401493089f9125e455c5ef934916592f7e93089ff139e27e44e08f0f22ae19149c48671037a4af41f6930494ff19847e2871f23922cb45ab935f1739266e7419163096a376c02e80af097228b426b8937178a12ac25185470b0a266c12e8cbd004e010c330801327223d2c99e92610e3e27e44e08a0b281e4724926499ba282266c8194a2d89ae384249bc4ab0a8e161440292190cb21e1c5f89295294a133c51644d79d0602bc2a39163094612e42558a7f1a763b8c5e2861b0c3212d42c28ddb1f26017405e84d7197a009c021866100264e447a5933d24c23c3c38f89f91382282ca0791c9165a2d5c8098b9c89af458c25a8ddb00ba02bc2a384a3097212ac53f8d3b1dc6186c30c832909ae1c0438f82b3055e24dc5d98b3516be2e6c5dc8ba517be379249bcbc5249a2a6ca008013043e47241328c2f06ee24da771c6192282266c54d8dfa9a7702bc8b18a930a8e12ac53f861b0c32376c5f9883d0652216c65e932d004d29fe30d8619100a19643c38a2d1dc629fc2678d3aa74b2e7467e8ba6a723201c7fa47c196e62c1459b8b4d07121f027a5cf4b17654d265ab8b9d07da4d229a2c44110dd04fe03f9141027d485602c805714e61d7427f93448a7b1bdc29e45478b0a151c30885d522c637d42b393908a8f458c2a393169c8b1b74328947e98a7462c0c1886e98470ebc72245478a8e314c90a84b5080a0c642c292c1274a09f461153978fe221aa90ac0af272e151e0c78546992f325c4084547815e151c5d64e83815e2a4a6f7cb371c162d322a3c58518a617548a380af22c6128c96093a51bea4c6c13e80830a8e1f2c90a8bc51c2237bc3a987f1065253047418a92a9834a2c19294c524c249b44fc81d5138219cc5cb531f976a2ccc1f68b5ca51b4c7c5ac4c538c36186462980af298e186c30c9163095612d47c6807b265247e49464fc9900e113c7e492b89a772014a608d3aa81f503c5d354c9898e1282a63d1d51525531632190eb1bf1530e59986d11659530632d865d00f5501e4219407231d52ee3758266a82b0b3c8415411a95a2f3aa07cba3165e2d649718b94a64f43642ea85d709ee04bc6ca9326a6d335444b1535fa21a1c7c38a90d90bae13dc993535b919628f2992d35b078d07ce32b81f30d09384643b8e109877201c61d528d864a004c141928d07b94c7e59783ed174d4a9623d936908fd) (ReplayFast.packedGroup 6 0x23de32c88f6a1ab02bc5b250c59772364c5dd50998da62c7a06dc88301b541f61518302a0f34c8491c85da8b57321c5fc8ec30b563d5a01cc043007141b62f288389e73076c004906d0672054c79c50279fbe1c7280fc033006a39fc5404fb990960b2c4274f9d8dc21ba40754cc5875e33127a3c6f71a093c963ff8e8d10f644f473cc0110c2a44fa728cf2b164537ae5a7908f167936ae1d39420868f1bcc3de84b9178e166c3fb834698632d245a186c516892a6e5808e5116352996403886893b3114400849a18ae61f824a9c953074e1fcc6494997874e324a4a9c59501b2254c06894bf00f207c41d3834892a7017442183598a4a164215dc2bb172501f62c885950a4a1aea03dc88906b101e603e807b00f2004249acc8712563ff2464c7211c8522e619e833902a60a7c4a9481b8702084c56945379a1e1dac29b86a08f871fb43f486cf1aee21245fd420f93ee2fe4109838113fe273c367869d0fd60d7c1ad81730c961a846e2891101ca039c754889b1172083a01fd237107900f61518268807315cc37e84e0805f0c0437e8e28804f232449a401d887e0daa008c01120f200bc73c9439003900460178e790022004c00a801d218a00fc01385b300ee2992017c79d003a004c00a8011007e009c3e18997005e205c26f946920be12e443d803d1b5500be3ce87c3132e007400a801300223f2c6088dcb1342407c89489d922724e3c7a3801d002a004c0088039005e43fc1cd881b2132350454349d9803a1e743e18997218a11a453285b31a1a41e24cbc01d00260054008803f004e46ec40088150ffe51a42348daa8f871e7400e8dc70f7a377c6d588891e024aba3ded1bb141901de37c8e8e803b01dc3fd87f30026004400a89d9003a409c3e180272296431454d85b520f216144cb8c310f7a47c4300907d1052212c50e8cd910220ddc91d811701ae206a618c0d5034a044a3ded0270026004400a89d900ee2a6c86285b520f2009c01f899f0b0a1fec3f987c3028201747928f9d2272166c00a8013002202f406b881b247637ac0de83e718621ef27ced0d5056a41c2792c0130022005400e803f004e452c79284a30972163c4d0811706ee2f4c4fc92af138241fc9218bf320e1267e2b68eb680ef409c4cf8013002200543e1803f004e452c8628a9b0b6a41e404a881b102246c40d489f9203e046408989c1125e0e6405e80d5213201dc18384db067a15b40ea81e100ba497c7dc92ae80ef128c25c80771341267e009801500223e744cf91b1802a004c00880272296431454d85b51a5241e27cec37700260054008802722960e2c83c8f9d0231276681391b113b2409c00a801300222a6c0098015002200fc013927d0ae6136a93ed27d20f216d4862527da25200540098011004e452c93e858f0352044a93ec4a3002a004c008809510361bbc37e89a1203e0e1c0f0902d185e27fca0749d9a04e004c00a8011007e009c270857315351f0e0098015002200fc01386c30f8644a44ec9401204d27663e191290d86004c00a8011007e009c4ec801d0d8a4fba4ecc013002a00444ec87c3225226843648e97133d27660098015002200fc361802724f91f0e3618013002a004401f80271e4a0244a2689d9100220643e188010d8600540088013007e2064013803d10f651a2a26c0110026005401f86c3004e46c426f801d0da212e492f540f90221b0c0098015002200fc01394018d8e4fbe92f927d8972137a8d8c013002a004401f8027153615cc37184e09ecf3d9c44a927d20a526ee41486010ec226ea8c4c7f10e7e4622290c5210c791af68d886bca7230114271535f80861ee43dd84e30d0244c28dfc7f50fe20e8c8df50a18fea1fcc06c90a0a6b3153c2704d0187020e2c5a78b07062e3402659ccb31021100e1d184029e370f3c78d5351959202bc574534b8bf217d45a780af167d4d262928c989ac732a46b153458f8e2bc299ec3e71b254cce2d98afea6532ef42fb8b829ddf3bbc5de531b96ce2dcc2f08b648f871f0c27052a98b662bda944ca1d127a3d5a936cea316c9493e400947aa48346ac5de9405109537361128dcca443183c2b38636a42b52cc5ef51ff90522df28ecd33300b947565a78ba9042639fa0fec1fd00b9471e0ea8340a33f078436987211951450618389bf138e2fe44898c9b1cfe093c07f833ca00b224c66e429598aa1eac6f48295047e07926d0cb8d17122ddc3848da11725344e443883c988f200c55983170742200c623801700363b6479f80d7069a4a247044c478cca0c5c1d080d714312f5625a859a8f9b196437494b889bb062430f420584da09ac17d820484af194467b8bd5087a311a088c05d14c2344a077c043075e41ec180922122623c940ce80ef05660a94158918704ad03be021862306020ebc9109131044645040ce805d040a03bc94484c7095a13743e68d3b0902061c0b181108f9b1f3480240ef875e031c077514180b2016c2b78205096e1d24a5484dca24f1fe43fd84a0945b0ebc0218a2d04d9188e89383af0086035c08b461f8c3e02bc3115127875e035c8e3809480e702bc039511b85ea51aa83dc22705ea09b2819c881193d33a6041807f05ea09b467484769c9b511c5ba40fb803203ea077c0ef033a3932809c389061a446a802c6510dba1a0a5dfc1d5283a190c33849bd81b2)) (q (ReplayFast.packedGroup 6 0x21f4635446988d2207275cc36f06da3ae400b82349e430044079843d1e4134e60c48d38a9eb2cf42bc8b3ea9e72dd42bc8b84a9e337e4a758962a8d73dfc4614885a8d6221442094ef882a337a05dc0bb00f13116008861f0f0a3112a76c44308f903d65b18309167100ee07a803aa9d72d6c4168b7ca9d3200459783071ce151ae442883ca62b2dac3008b7a8f431e845bc4a4d8ffe21f45264efd88860042696cd2d2829299617c844108fd1ab64128a0b129a20dc2e583e7023a0f822a9c5531df9158e93d88688aa72c241c48aed1e1e0ddc0d48a65111e225c4418b1f163653ac59080eb161a366c1ff83fd0aa61fcc4048b170c563f0458a455396120ddc787838914ca225c4418b2101d62c34a758aed063e06a46cd91f907fe38146bc836d01e2154c0a08b190ac60c7c87093148ac7158c30786388aa70f940e482d7046a515c35680110cb2478c26584f30ac651ac2a985250b0e3b526cdc31f08ee366c15183dc9b370c7c18182cf07b9299657681a9161253a4a75847f08f653ac15683031f7a366ca768a65164153b6a7580eb161a0c7c1b69491163153ae21f8433164203ac58654e9a61e2bb2911c2f9244550564038d2b1d1a5052a72c807087e36bc74688690c2a0b5400841b98c9a258c0dc869e91a7196446946bd8d7a1adaa71c88f108952ee2a5908aa82b185400844b1896201729dfc65703fd0c7618d831d00f103360668078a2a318548a8537b9e5221a49a6d18b24f7154430f520b8ca61ccc7b551e188f612041698302a2a3185c0084327864e01e217bc2290dca386c6278187226a478432e82290dca02448e6801105ee51b4a5d84d329161f6a791c39d241536f64488d4e9a83422c2a5871693e71f5c3ec856b2116505438c493f8ef21dec00849399de2177a40dcf2310651ede3628763277e1ea23dac6450c92086a252c89f094a301a22ac7330e6e1cd438f875f0ef61c143bc87750f6a1edc3dd87b90e061ddc008818302fa115421e89f3173a2e9c40d8b37169a2e9c5ce817d083a12041bb8939163e24fc1d88bb8927f10745ce8ba7169a2cdc1bb8939163e0ebc9798ba7173a1b1c49d893f1382273c8e493a5094612f426c4939860e330449c8c28903719145a68bbd186a2d8464f8b1f0d9235dc4e78481074e24fc40d8bb8986b0c641f149f38eee1dd439a87330e061dec3bc80110e6e115421e817d0f761edc3af871f083a27cc5cf8ba9169e191424083771b7a2d8c1878d41193e2c843648c349a832d8c5a78ba9173e107459c8d4116420ec475e94e5221936f63bd8779273527ce3bb87750e6a365439987030ef61de4008873708aa10f49bd817d0f761edc3af871f083a10dc24094e322ae454493d871f13e6443459649f386ee1d7c38f8dbd13e60ec49a649f38ebe1c7ca7486c913e553a638f910d161127ce32294e927120fb44f954e99396274c497894118523a928a8c37716ae2cec5928dbd16be0ec41d99151161a2bcc3648cc1042645026dec6c71b79538e0be818301b205929bdc17d0f761edc3af841d172a10dc240837724f64dec64f83a7162e2e9436a8dbd9b7a3a7a9bdcb590e3e4dea93dca09190e3a7a22ac17d03161edc3da875f0e3e49ec830843d29c6115441054e78af22dcaa71d1ab07ce10745e891f929ca20d45de8b8317722e445ce8ba7169a2cdc2fb837d29c553965078a0919b2321c42693cb17762ea436392d8a9c71b1c6b054e18fee537e38b854b0e35147e38b871d0a3e1402a6ec397198540c62229030a9b70ecc6494cd38dfe334c59c88891a9d29c65838a711725334e66989538fe61fd44a98cdb1b610a56362929f0e4a0a52a6cc761211d535e39a8b7ca9ab17dc6c854d3819e01e2a68c5910b2a12d482991f907bd4d6e2fe935a981f43646078078a99f4a0c9d35241a4822e9aa66d3fb03554fb614493eca9971db4212884ca98f17847918e42a4ab225c92a4f778c963ddaa62c4432983110400853418b12161c03c87f70a7b12e429e403d83d600f49a054b9898e12ac26c4eff9dfe2c02171c011045a0a143c582e2a9431b74a5054a982f618e2a50d021178d51ee25d805ca04316242c3807903ea4082a35d1e30e2a41a42798010a0ff52d4a4e50278cb21e1c813907ea7434e845db5243a4862de291cc6590a3e466491c5461973e2e1c2fb8b78a89b424c529540f8312025aa00c7f506914fbe21b83dca33b1e243c5801085b3467416c939b886e00429c7c187012d49f65838383169d16362c6858b00f1497e5a483831601490e3688b7e877f0e8c92191d90a4a4e3c1df8411069207b492f43bfa4864764292938f1b660e8c93e822303da19740e9939b0ea61c142c887f3077d4e6e372830104cd4e3e06885890b31497e92f8078a4fb01e492191d90a4a497e2c38590a3b30e8c77b8bd123b1490e37587f5063a0c6c3fc94a1247712ac3fd8590a4731c0c35b5237895616628d8c18308ed066e0cd8f5a9c4f1dd432c87370fb6146c38a41a5825e176a0cdc8970dca1dd45dd8e2705fa0bdc3e8805d033600442b58b750b6a19040d28b068fa31cdc2b887d68337389c3728775268636543e8819b0c81389e37287751c4d452e8fc843708f944fe40482290dca23da3c0c7810efe004289cc88f193211ea458c6590efe22044028de1159e15249cd88b11895) (ReplayFast.packedGroup 6 0x4372950c0af2541545e797866f0cda076c25255158cb61974055551382e205dc9674d69a21a35a42c941f39f8207cc06555118b2a1afc065543f85ba50fc11c4e7590e239d2a87c1410ff9533e01094ce852b014c14a514186fe4502788c7eb1e211ede32287b69e3702bc78d550d8b1616426ccc0af1b31104e2c28412a99720340164c53830a314a94fc0af22392abe3c38aae94a30c3c52850798ff641e2818c82b2995391e362929e86370c6c723475b8d8a1d6a5f4c58b17d13cb618f90309adf1e1c6b74bed97da03422c4c0af1e590c8e8cd89fc8283161c19140d18642050203cc0d100f104c60988078826f04dc03c40c7818e01e2065c0cb00f103260648078827b04f403c40b9817201e2058c0b100f10c8e2c48078815b02b403c4141864601e204cc09900f1006600c8140802f005c0a040f7802e03daa85cf3b29c154265eb88110d9e2c6aa4ac73b16e64b945dc949529ab16d45824dfb810601fc30f8dfaa92b51ac79d5473910650568689414a8d7035445b4bd980862f62920d329248151461938d1ca5cb4b94a24d341178d511659480eb16a5508e0b0815927d9507e0788b00a5cf150c31d52e58de646ec25c8bc728c6011424d51cfa8a20042794c01b09993bf643e87ff227a219c435878d1df939e62a4908a88a343442288e789de31bcca0b4e4783ea074a71fc87b0ffe3ca4434878f22a134de69b8ebb00f103fe49e890f06fe093c07f835e819f01e406785948a0f20242838ff500f12b2e1bb8e3e8e7f4274565467b81ba308a116cc6305ce391a099c13300f1072ea228ebd16c1004e9728f3b0ca616149b08013034a473a009c73f0b0a4d849728ef10e16004c11685910ca619ec34081cb03a54b968138f3b25ca01e40678f92a5cb161427f84b30825473e0088285296d471e9c091eb1899469e38f84ff0e160c9c1f283e3083a5252813cf3b026a16142ed84ff0e160c9c7c88594864f0c941934f7987ce471a65bc1a90c712b2e0088789196d0b46403836d05a25052557c659140e409a54dc0f10b622eca4d1cbb5104a469c0578b7e84ab035c97241478bc25352078ca350766051c5bf80af0b0a1ef498c82551692200c6778695192649c418f8dd301e22abc5d54255828e2dfc0578a351bb62b2c1d987bd17324c645998ba30c8a16145db80fd15ba2a8452f8353060e268c505892f12c6311c58d8a9b1d2a1bfc5598889171a1fd45b78bb51cce15ec2be89c91ef209549ee88c284ab010c59980fd1542297c47088a3018a06b419f82052846502c98f825528e53de60ea81db2262228c17d92e71185311e183864506f21b247bc49a3828e2dfc98c8b33060e02bc6ed89a315972edc41591a723fe2d745f98e529347286c1a983b3146a051c5bf87bd173202bc5db8ba301fa2b74550832b13462c6c54d8e9500861bfc5598a4911122e3492b928716de2ed46aa9357083a1d7ca259491047608124d1ca1b139624ec486821306f21b2467f93b50a6e05d45654147876628d45d180fd1542051c5a48c47060e377c5db882913462a6ca24882106f22e643618b6f0c8a07842bc87ef12c63f7464d91cf2245268e1d989a30f7a2e624d1c889176a22545c685e1188e0ecc07e8a351746051c5a48ddf176e20a41838add1542297c32289a316360de436481e106720fcc1fa91231382282c4978963200e3ce4a3551238d92084c486893b1396286c1258175276a14dc7f549a3946a2e8c322866511122ed444a8b8d0bc20ecc0a38b49188e377c5db85f710520c1c19586ff15661fd45b785790126258c46d8f1d083a286c4d193c328e611bc7fe4cff84260de43648cfe988f0ecc3de83b31bbe2edc0a38b49146a2e8c5998623173219145d5919b176a54249e1831907f645b42e08c47218e507c8915509861e108c0498b6ea2470fec61a93ef0281311e06b834c828f448c5cc8abf028e311c5994147a24628d434a832b0766200c6498bb5104a2edc5b785790c02051c5c692770bc210cc18f836d01e22eac75d80790392512c3568a1aa99f172c2e48149090e3002a13ca1b109d03c600b80f120911dbe035806d0edd3f7618381e11fb9342e37388208673342c19c5407881e11da9a5c18b29494c5e1d08dc6a4a716142c88595243e12d435d43ab94921bec4488821076a0eac8ed4a498dfe0ec452485850b22165425a921f09561aec056905300f20bec02191f383d609ba648c5b3293529268f98c9124a616143fa8a4923b2034465d8078a58337d429f8043284d47ce8f989fd0ea6458c93cc3291f263d9c90f51f387ce02bca8389fd23fe214483f928b1c9a20d45048c87176217e4a67507f93fa2eba807cb4126962cf261ec8871b9527f68b193170b0a54242c88f9301aa47cc5cb84a31076221c5c580af176222145d591ff16da17e44fe8df9274e2e8450e86c5138619b438f940693fb1614a848591243e04ec7c980cb1076221c44280af100231244fe80792582374c248927920fe30f4807550980f6476a8ffd1ff015e4a0ca3792a0a3e712ec53091f2a3ff47fca32cecf175d47fe8ff946529d547fe8ff8bb0a153221c85442dd85ba08e2a83c3b11d095416716801ea05f108c817550385fe0a9c7e1550189ca5072a7fc2e10021526ea4d8b06a9fb2bbc58380eb15e553ee3c6878f002153e609683e4a9ef))) (q (q (ReplayFast.packedGroup 6 0x21aa521ce3f16d9117e22f85672275271e17092ee816f4f1443d87ff016e39d47db8d59298102de7928c11282e1be443d87ff103a0ddc3618a43089603fc05b8df925162c6459881e10cde271c64d8c5b175d38fe8ff8c11282e1be436180b7015e2cc45be928b1bf215e446c89bf24c619ba225c86910ce112c8a840b7816e38fc5cb40b78882454405b53c1863e52348e144d589aa2bbc1bf8b22a62f211c00f52dd8cb20c7c6e99069028242fc1448d5d241a00449178990a47f285c8475193a56a2d1a755c5350ee10b2634f82c90d35356e2f08b8a9a330e4c7624c75a3262cc44178139175a3aac6ad86f92872401463a8aff0fe63a5c5b68b471632346407282131cfe24ec6238b96a32704e45d683a7202e3aaa84bc30703c2448c4b18577188d2bae065811682732db496e8eab0e3e464c2b995230e3e3aac09c88970ae6425c417917b1a3220444fb8c8715d601148c985f317623acc425875f24fe122c17c8641265e069c008805d0a9a3ada8ebc011034218f28bdc897060245ea8c9d3c11d5545ee2b9917a9ccb179c7324d5b82722e8269ec9a122a12bae9878eaa934315cc98148e78ad648fa370d443166104e66ad8139175a3aac3708aea8f8b21fc701915110cd04e68eb8eab11ce1c7c44b81390602268209cc82f02722d1c69e91931d561df45d88eb30f8a2c6468c8745172d1f160d08eab112e1d7c4fb8c8717d6212c5ad85f30c7e068444b87c50ae2452a8c9c8e71d561c7c8c98b8b112e4d0a81ac6172a6d34f6755871f11ce413c8eb4d0b8af22db2473c6e31d5504e6755871f0dc62db447380810272413ca3641399d56239c2b484c902721b8c98b903491cf34f45b681391d561b8c40495390cb6131c758949d0efa54ec4738d0b1716007c07f831f088e0dbc1d093329a1701dc6858044aa772db45d685b117163aac37185732971134e2698afeaa73356c1cc80d11a7a2024a98836e9a1722441d08d0aa8db2e2c2d88bac9ab72db457f946d1d562bfc5b68ce70b6a2eb269ecb6d1d561b8c6ad84c9098e34f457f85b5175a339c747d46d16d934f640480f31a7a4e726adc1391ab603cc0228aff16da3aac3718e8f28db16cc5c54d5b9d561b8c6ad813910121e040488eb104624e740088045073f15a4270413996da3aac38f8139073e2eb41ce8e1b8b6a2bfa269c5b516d904e611491cd17da1b8c70d8c4f030e00443c082d328da04e426987daa47f220491f4d739ae60d5a84bc6c3212e474aa99c01f01fd413e44b8781209e54caa9bc443226554ce3c0801105f21f62a97c7810fb534661bb952f1a3254cc5d68b1907022d1c18b8ec501ae54d65ea8bd0aa6754bca1c928a9a334a2c58c8b31070e2eb4449837706f234645a35531887610f400851e5862e4792a97d52f168e2bfc58c838b175a4ad4945552f96320dfc57f552d912e2f4423d8479034e0bfc02e552ba2a221b2a94c6e30ad21f5a894d1290302005a894c0b30302006256bcba710462cbc972912915ae549e3ae85251dd31fcc2c84ad7a62a2dac73887f10fe6374c3fa8057056a0aa494e83e327de10749168019002e213c0568a1d1dd224f456b8afca2534b943fa87f322c614949b0875d056a0aa47ea93ef086a44a26a3c8831a8d54960d094ecaa474c0c8a850299a1e1dac8145521a26a0db2a8fc6eb00e5508636f8072a827076c33853bf86fa0c1c0ba49e5860e0df41fa89e519654af632289c11416258c6678fc3866220d27c2c1a9112e33127aec5f30c7d290e43d8dca915b0e6ca104507910e428a24ec6590a0d03fe7e1849d100203fca388f85093a200407f86db195e504c9df80450db612e426f84e309923a0207fc49d100203fc8028b5c81ff1274a838b57277e2c3495e951f1676455c369941315e64efc592838516c21c84a8d88ad093a20045218ac1150a20cc19c8a0f07e60fd44e189310cea19bc19e8643017e03fc7c1820913f6143c70f875f1eb9547e24e951d8736371aa09ca3509394efe1d38dc709394ba60c380f6915b4ba445653b38c4201e2456c8ad16ba3e166ee849c915b22b49d98b550bc22d4c2c28b0d0f3a12746e38bc70b2a16441bb839b074e2d5c8a780bd09462c948ab92bd0da63e147d353b3aa0e12720ffc1c103fd1f3606887cca5d352ac24e4cc78c12331a7e5c6cd18521fac6bb449da5ca127262fc6530de63412376c6ed18bd3a0625c94370aea3414345805b277d198e8dd8fca893b198c9d9849c8cc712743ff8b5716b22c343318b5510f6504c2348b6119de3dd459d8b2525d23a02234c87b0ffe11a2a09cabf0939198e24e8abf0cc54ba61bc821325d239fc49d8cdd0fe6311a24ed51d1d2e2c34a8e849d16aa547c5b18b5716b2224437c882106ee15cc59d82130d922d44442951b14862b04a1c94af1b564ba425e8b2522ae504c73f449daa3a2d44a1c849caa3f4ad4a8ecb59278622b67e18b60823f047c4565349910e1fcc2c88841269220f27e1c8891f852ace3ff8ab298231ffc43d8c10a9d706a41cc847ea5434a84a75551b96c2072c0578aaaa9ff0c741a750ab89ea469268dc301110210fc68194ff1a3605ec85554ff887e0e5c23c4fc39e022d6a3f0c3010ae61bf401787e119be49540d385511f8653fc23e4417882e07d40a04c09a75e2b9c604551984ea06fa12bc6df04ae) (ReplayFast.packedGroup 6 0x32c1108266a87b24bc025804700c2018c024805f03e651d478f8ab514160fb41dc8f93159231f4566943d06ee0e2455881a91cf950f65058f93159224bc025804700c2018c024805f03e651d4413830918b65184a1e8962a8c3199c886542d8dca43027f9c0bd067e0754a2c868b0ca64e1a0f9ca0b285a443438f8ac90b0a2034a30838707122ad455894211fe6376c0f98f92a8c3018c030805f0096011c0248c0b0ca651daa16d42d287b15e4562542d94164434413830912c6190c38f942d181712e4605542d870e3d1c55a41038cce040aa15cb85177a46aca0bc5e7196550161f38cb2a7d712ac5618596a7cf41a400853e3864e0f8a9e5c11f16420e1c5dd53c58db201ca601c13b18054e86372807287d70fac7a65267862e499a9bec4351a4e13dc9f053158bbe187c2ea530198fe1eca97ec68328fe1d62606c7f9060a303297ad1ab1dde20dc5de41a58b1a058c0d284ff017543a640490e926fa0dba956c13b0c26327292cc0cb0b2d46cea989046a2bb006c330854aa2b30ac40b1805ca15f034497e50a38ef61c5c13d923089cf191c0938f3d1e5e139c5f14ed99c9a1e8498a86011bff18ac5c14d4190a251846a085f7265218ac5bd4d4196fe17dc5c649bd8ca626f24f4c56d096e138a4dec685140a1a0c6a0871a8577194ca17873b283a1a0c84584b7095a020c841854a823f27a408f913b023e1bcc5e58b3909721ef44de90af0e92138c6ff856f03f9047e5d8811f23362ef208fc11f16722f2c5d88bb705762ea45908b9f03c227a45c98721199e1d946178b851422443407f861924b12f2e37c88931a9d27d640194da8ecb1d9446449e7864e1ff215dc6e71002438415d411f823e27a41d68a7091170c5c8d9831c8ecb279c507411f973e2ea432289e917262c8415d9439176e2ec48cd8bbd17964ab48ae8305023e08241098b4f10063cfc7048ed8823f27a45c98b9f1752191415d94391762466c5de8bb70e422f2c956915d0fda24ac62c8b7516421b245748aad0d3e43e426084bf0eca45645a790a3170a3c2c77788c9298e172c4458a0f0a1202944e184ed13ea047c4be51598c8a2ef4a1c8bb70e424562956d34f1d79457646c931929e545665de8b750b3e4d3c98c80ff03963bbc8ac4bcb8e422ea44df8a091bca390c2518bcb17090aee5ba89e90575428e2c2930117613a3e8ae8b4e99cb032c2ca4ce18342452a4f4c89529562ea45908e8f173e1b2432292f50df22edc5d892ad167233945a7821321462ef43908ce113d203fc0e5830f115e2c1c83c893b1382258c33694f32123128c8b149e999c21fd474e89e907f6431c97f8c3527de42449108010a6ef060c00b5355863234dc1448c1527d94ab697a86f9176241d46778b4f176e3a3c5cf94ab17522c845de93e325594bd6a558ba91b5622b497a8b389d1f1bcc44a943d1d1d4bd634692f507724ddc9aa92ad977a0cac956889528794dde7a98bb0a5eb4bd45de907517614bd607f8b4f16420cac97a943d173e4f8c5db93558df236f297ac895003d152e38b871b0a961402977cee50f31498e91f87b0a3d30f7422384450021473e041807f0c49457618388d8a27746eca3185418f7a0e9c1d880450a813a3e6d58b389ba73a3c6e98bb110fa372a87ac079069541e65ba8bc1169d3a3e5d58dd31f6e2afc57f8dd317563edc05b8e8e9ba74b5c4008dd320f243861d9881ea0f3269c5c592d71002374c6574ff19a162df26e9cdd30dce4b5a6e9cdd317621ffc05b8b8b16da16cca6d8afe9fdb15e41bd830718cd3ede75f8ba89ba72eac379928b0dce2ebc96b8bb1016e2e2c3738ba10dfe2c643798b97015e2df44648a0f1386330487f8b30838f186440180f1038e3aec27f90791f25071e2c2849d015e2edc4018695038e4dda30cc803063e43846e9441f815e18345e1881113ee321c4fc8a0b138252240e5889d0aae1c8420f944d106a4434a3e83e707e245bc18b861917521d9c631838f1f6e145487a86749f6f02bc5d48a9915aa3dec7a1884f0c162daa30cc317199e0754933460da80a2e9a20fc81113ee2fe41878e6306a6321c4fc8a0b138202bc2e0889d0aae1c84a268835221a0fc420f8ad515322ea49aa8f570ece05d49ad8f7b17c618348d080e71e5d107e187862b199e1d8c3228aad15d2468460388c3083e23fc30c4dd9978620444fb8c87291251f40e593cb274220444ff8db9197227dc64389cf13f2282c4e08beb14d62ef45d4889d0aae1c84322875b23421eac41a8d7723d1374e2c288031ba63fd4607813d1e5a176c7a080111aca37627a9c887007d3c9636d8f529de31dd438b4e158cca203477686c703362ea2619cc3327d6175c2ed8549002130ce09d8c32890b54c40088fd3044a3852156c43f073206a4a75847b055a0c0c7de84849ceb0314004942a9c7f53646b88cf88a8312e437984e309be15047404075900201d26abc8290ece18146b04a438bc23fc243dd219166121968a891ce8d4b179c46140b79de202da234c7652859117e1f383ed07ba03fa05bc469016e117c8a8879310f61ffc7f68e931eea1e3c16d82d505be1e144328617015e1d4c352915d14851a966ab87fb064e4bd43528059034e4f9a352cac30d4a12a42cb4d5787ba0f941ff8019002e304605c8d5688bf02dc43d87ff1dfa207466e8dcb08be)) (q (ReplayFast.packedGroup 6 0x238c19d80bd128e39d42da8fd099ab075c49783ed0612209c50587bf18ca0cec05e8cd4998b24bc1f68309104e282c0eb87bf18ca0cec05e8cc519ab22dc94d4cc58106075c441878f227a1fcc05789471416209c1f68309221a1c7c72086ec98cb220c1958377070e0e242a98c6522a2110417a847f03522bfc86892b098cb220c6958a552561315e2a2863c8f7f282c886871f0f7d302e0a0859097cb11e49158610959719145b441cf839e050252dcaa514c62f92473c86910ce11048a847bf83ae02bc0e381f3128e24bc505882707da0c241dc87bf15962eb463a8b7d153a296c5cb88e71e3e20e462d8b190bca179c0f188c30dea53c43729035209d2b2e0eb887f128e1ddc51e89a12a5528f620e84410b26454413890b710cd1efe0eb887f038e24bc1f6832b0f7e07546f68a3d11cf21fc5d688e7071206a457f48e786562eb41c3837d0712154c5a38aff087e33123dfc1d710fe1efc221844100224544473856b149f118c31f47bf83ae21fc5278dd717e221b43c192af0f7e4e5c34247bf90fe06843df4a4f9a7a075a51ec6530eee1c5c50286f1218121e6378900a83af075c0578a0b104e0fb441b8ea710f22df432981c71e0a443438f8c0b015e2df4329832b070e3d1c2a94879815e071c505882707da20dc78281d71d4e20bc886871f06120cac43c83870aa64c6c2bc89630c863d1a43cc3ed0772282c63e8a4f1522209c41b85e7221a14640f98947125e0c2462d829d11861bd44b1864318151bd62e28f7f036248720ebc0af03ae220405781d70cca282c8868c750eee209c1f6871f128e0c2437686f5083a164c13887170fe22b2a37ac0af10d221b43f985491c811bb638c871504e21fc46c383c283af282c1f683b9221a1c8437a41c7838e075c505910d18ea28f405b89470e3e21e43768721170e373c5bc4c4593921ca45cc4bcb853a46540814acb9596219a43cc7ff016e21e466a877710d210740c5859304e21c642a48c44838f28f40eb81c714160fb44178b9f023e443497a8721176e1bec6de4acb90d210740c585930c3e09c42a48718947b075c0e380af173e282c886872117962eda429d4b526951f3668589628f4321a4a5e878d09b91bd65c68c7d16fd1bb65c68dcf16fd075e0eb81c728a653dc08f467984e207246e083c283af24bc1f68309038e075ca38811f1bbe0ddc19d80bd18b60754636887d1a9e319405b81f3128e282c41383b9221a20dc14e85192022231c455859b0b2a240447886790aee1fec0a08963287e040c0e9827107860f1c0b7809d025631f45488ffb1711075e0e3892f14160fb418487f10fe61ffc08f86f5221a1c7c34281d52019071e0e3889503ae1bb440e83b101d51bb649783ed06121bb419d80bd18ad1bb60e3889519de075c42389471416209c1f6882f06ee208440e87f110020b04a3e84230b2609c4886929b0e3e1c6c38b8ee91f5252ea160c8950cc5075e0e38ce703e6251c497882707da0c241958cef1d2e50e426a8c5b0676075405e8f930f9a28c43768b7905822a547528e190846075c2c946ed98ae1bb2160cf77172a482c5d041d7925e33bc74b943909aa0cec04e814903ae02f40ea8c6d14163fe445185e5123220e438f824105820b141ad893d143a214c2e389630c863dac7c987a08f9b24bc1f6830909aa0cec62d8c6d03e6251c505882716162bb453c8b171622386421180bf1eee164c14881b11e7a226c2f288fd10721cac0f344d586561354585837b15d91b6e0f08e971625071ea1e81c6893b0dec9448ec2838f07cc4a3892f1416209c1f683b9221a20dc28c849d0cca4b8c4e4929b171a507c52f8c7d0bd62dfc46388ab038e24744788b491c32108c1bd859318b62664120806b0255127650583ed221a1c7c4978309093a2e1c0808b8b0dea194c34281d503de0cfc0a08f98893b127489d8a0b104e0fb442388370bd60ee463e81f3128e2e545298b9927fe07a451e810111d6245434a83ed07722d0c9488e19084628740518593127a45d410a821704e51276505882707da443438f832b077220043e68c7d0db62de494d8585079e12745a184231f3a4384a588d7316d11b6e1f6892f0ca2282c886871f0db61a140ea8acb1bd91f364008a0b221a1c7c49783ed170e1b6c32886851e4a43840ea84b317162be46f6838506f62c4c3e68b409c83422c2c84a6f8cb23bc2515c1e702061c84550936916dd07ce0f98ae1125e29bc4498a2b18b63a5c55a81e10cc62b42537ce41017a07cc5708a0b15ba29bc55e8add03e62b844978a0b07da0ee4886871f0e422b645688653215e316c0ea868528b21bd456480eb18fa2ba405b8acca15f0de41bd8ab51562315ca0d4e4183e62b84031806100be012c0238049125e282c1f6830906760cfc1bb81d514562b745378abd06f20dec55a8ab1124e2afc7bd8ae90c562b4488686f51c821c7c3f8868494df0fb41dc8cef159a31f48868ac90e3e1c8456c858515a2194c1e790ae945728ac5748a6f287b3a5c0804a6f99de2af4a1c837b156128ae3ff8abf1c5a2ac41c28ab483e724bc1f68309287a02f419d838915620df455e804b008e0184031804900be07cca3a833f03b607541bb8f1f156a20345378a2b128e282c413910d106e1c7c63a87210cce2b744b1830128c22b242e28f7f12323d32a30c3cf2742) (ReplayFast.packedGroup 6 0x20dc28c829d03e622ac47881c7128e0cac1dc8e19014e04ac051951309390a4e195823d003d0a4601d8103038e07cc41383ed0612109447582911606282c0ea81e1173624bc1c289991cba0a4c33c88390bca2e045d687331b7919e638f89aa852707845cd81dd154a189c01181d514163fe41498ef30e6220e2149cf77174a3ed45d64291838e23ac5818679105e0cac1dc8b1d05262d2c1bd82908527225c1cb8292852323ac0e38b03125e0fb418489991cba2a94313803b004607cc4a38a0b104e2d2c70c84230b2606c41488be510722aec4618ef311fe228c2e281e70c8e258a55dca0b07da209c18481c711d624bc19d8be5107202f42f28aba97cb2c744f9c71f22f526ae7f08bac91d719e44978a0b104e0fb441783b9106e2294475901111b923ae44b832b06ee4ac4149855291bb209c18481f30076008c50583ed106e443428c8bcb12c60a74463891d0c4e251c77986a50b8a00147a648a58076282c886829d104e0fb441b85190046040c0f9892f11b91096313803b0046040c0f9892f1416209c1f688a5221a20dc28c829d084a237678f838720221cc2212c1c7084a29d457686a527422bda352c03b1416443414e882707da20dc28c802303e61bd435244258076282c886829d104e0fb441b8519004607cc4978309071239742128ef3118601a437a48a5838e49940e3803b03c21bbc5cd4409a78a4e842048b9a8cf3225c2b586790c4e23740e380810076008c08181f31416209c1f6910d106e1c7c28c829d114a2e042f38bad0e6224fc0f087dd06022c7246ec5290076008c08181c703e6282c41383ed221a20dc28c829d114a109453a8af70bce1cc446181e10de9109601d8a0b221a0a7441383ed106e14643618023038e07cc4978309071239744088ef313fe40fc4e78427005a3d0c2128bcb275a29e43728f7a914b1c7c9e280731d0e31d233cc56b112e282c886871f0fae154431b410583520412149c3012a622f948bd41058ad63a243ef8e8b20c100ee497830907da0cfc010810303e6282c413910d106e14640aa81050cca00ec39840a186560e1c2a9837d135500ee497830907da0cfc41389471416443414983c7013a047481d816f083a0284082883702aa1c7c33c80bd1bda0ddc19583b9114a0e1c1be838912c6154c062864311ba23ac09585c118fa00ec4d5cb411f0a4ac2477c3010587225ca75403b8de20ee416186850d0607bc25980d101764e7401d8af915fe24fc44b89f2914b19e4505910d0e3e04140e38db717590286082892f06120fb419f8a0b104e20dc0aa910d017a37b408181c703e6251c05088a5052640ec1e3816f0b8a04ac47788e1018a0e2455d48a58cca055428c80210e610416497830907da0cfc5058827106e05540108ded114a02844d581050189311645588f10aee04742e28ef302562e0431381670bae3d0430f49ab9416209c1f68837221a14640eb81f3128e0c2446e88e311d622ac4e4829320762e7c1e384270b8a04aa452c92f06120fb419f8a0b104e20dc0aa910d0a3200846f681c703e6258c4528389017e2a945cd8f8327ad2296413830912c6282c8868c75125e0fb419f883702aa146433c80211bda040c0e381f3128e0cac4d58b9b152a1cc41c392fb0526154c89f83c7172a0274326864b114a238c06249ab9416209c1f6883702aa443428c802103e6251c18489c918b519e6497830907da0cfc0108ded0206071c0f989471416209c5d9910d106e0e2428c81550cf2311462d467982060fb44978ded038e2ecc1be8b4906120cfc41381d707720caca0680bd06ee251c2ca82c38fee1fcc3fd814103de19e4924410383e6251c4978a0b104e0fb4184910d106e07a428c8cd50bce040c6f6833f004222ac46388e3123a041473a410399aa251c50583ed03ae1e7441381e9106e443428c81f30bce008c463891d058617144808721125e0c244b18103047a019c9e589ab173d3356505882707da075c41b910d0a3207a40f9892f0656361c66a802319ce08f41c3801f2022189c7794ce79b0e3354505910d0e42209c1f6883703d2251c6734dbd8ca651626c3c3b90656282c0e381d70f3a443438f872107da24bc1848b8117364b4c69ed4211fe63e4a673cce7029a487416181b120562462673c02314164434390882707da20dc28c81e903e6251c18488ab118e2f2c4788901123a258c0f382c3014e06c49ae4cd59416209c1f68837221a14640f481f3128e24bc1848ded067e0e24010815518b722ac46388e3123a39d237aca0b104e0fb441b85e7221a14640f9894706121bd462d4cc58482164a161c82707da0c241e2921d0586090262dcbcb12c51efe441913d1a79075e0e381b503ae220c3df8bad28e62d2c1bd8b0318b61104632d15114a9316e1bb8883035211fc62d91510c75316e86882f516960de458e47bf836a075c0e38bad147a1efc5d24a3d910620143c388e68f7f06d40e380af17022dc42bc88270612258c3228b9b125e0fb44d541b583ae220c3df80af03e6251c4978a0b104e0fb41848c6518da316c662915119aa37846738aa116fe2e8c5b78f770af2258c0da8d870f1a21b420e8a3d0b26345c38f829120da3cf26c3c0111a9f068431d4d3d9106239c746878d0021339e4138a0b03d20fb441b910d0a3207cc497830918da4044463891d1156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2edc7ad8ba91786283c32289c319b212bc5fb881125b22c840ea836906cd0a4e08f82930b1a0f2c9f08c0f09ee176c7ad8c3902790f2e149858d086e47c427e84090e3a0f2c1ec8c32881313f42c681b123f617745e6840902790a4e0d8818f173e0c4c08f8bbb05121094626875f091e47c449f94a70aa215145db8f5b17522f0c322849d08662d3c65f8b2126c217642bb83cd052607b4885449da1ee0f72247c4371929109638184fd27363b721e3c4fd078e3e5c008440989fe4f3c94e91fb0ba90f160c78c4105020f8a189cebd1d6620bc8d581b10e3e1f8c08f8bbb06262c840c78b9f1dda12bc59c934f160e0e2c40889f91382424433641b1878a06c41e3c65f0cc204f43fc871309ee47e41f143c5878a4df40d884f709fa47e46018010878b0c9c19284ff1e350c4e41791ab0626063c5cf4313823e3d6c41791ab0b0a3acc75e811f17764ab41e2936123e210d41898367078e2ea432c86eb21390f1e363881113f2270484891c886cf047c5dd8377228a2d3c95d838326322c1a189c7f5071a4f82148d1bb173e0f141898645023e2eec36387f5071a458c8ec84a3167219b461789ff1422204496c883507120f9c1488b0706ce01721e2c71f0e420f1a189c7f5071a47648dd811f17762e7c3638645062620bc8d58b3929e60a4c5ba836910220f144fc89c118aa333c38f83c7a2f62eda1b4cb39071a047c5dd837707122c1c0d48e2f008639f41b480d503ae09921e2c1e303b620bc8d58b850c8a047c5dd86c714d62ab4574881113f227fc5008a0b12c6273c198830d106e50ac41a85e50e4219ac60389fb13ae226c25f936b091e0b247554313a9e60e34189808503aa20bc8d58b9f0fea0a4c77484a30ce226fc46c80f523f24eaa1b3c39d035238bc1b38fd2871b1fcc66d43138fe64d940fb82c399b60172149c11f16724b6474789f685231fd43f983e707da2d8c095c1351865047e08f8e95025506ce48287b4836342fc78d412b823e2e4c09589271b5104ae08f812b28922e7a095c11f19a604ac5db8ba90d8a19145c9811f14d62ab45de872103622e1477794f323563c2c3b2881b22aa369c2438c5103661a544b38313169d06c608f85850b22165425584b514e2376c0d881d785f601720d8c6ff076a376c02180cb23e60172095ce97023d04162c290d90baa040618e84f723b101ae29f908a8077071c0eb8065177601ac49783ed06124f2c19d803b16423e2478f8023020607cc5058827221a25fc41b406b820a040411e81d700ca00ec01181f3128e282c41383ed06120ee45c98c7d221a20dc14e851911562f2c4788963014201ac00481b1264904160eb810300ca2edc18081c717760cac44b812b07124aec58388ef2a621bf4082412b83ae040c0328bb7038e2eec49789c107da0c2419d80bd22f600bc38f88b7173e166c99784a30f0247245d4410183ae040c0328bb7038e2eec4a3892f1416209c1f68309065620dc2de814d20222e4c1e28389257610744778b068143282c41383ed106e00ec4a385931a2e06c42e2806a80cb040c03282910076008c0f989471416209c1f6910d106e0a7428c80a10202164c0d88efb1416443441383ed106e146401d829d004607cc46181c7154a0c245e586f500d6258a080c03b0046282c886882707da20dc28c829d03e60a4403280a11156250c47181c701fa24bc1848423005a2f2c1c6833b27ee258a050c1c702062ecc4a3892f104e0fb4417830906560ee40a285eb029a40445c783c506ee225c0d4841d25490196148803b03aa071c4a3892f1416209c1f68309065620dc14980650bd6179c0a69011114a0f142a9841d060202841618b77274244c2032ca0b221a209c1f688370a3200ec14e802303e6251c18488ab118e23c448e8409020208f45e5896300ca1a94035800903620f0c1e38427025501ae01d8a0b221a0a7441383ed106e14640f98023118e247445588f1128e0c247a680a7025601ac0b78cc480cb209c1dc800300ca00145488c7d1c21102645288dc8527040c55080670d4a0a4c0818b7f1542071c1dc81d706565034505910d104e0fb441b851900760a7438f802303e6251c49783091de6053490e8b6f0362102469e8b9888130a740118947104e199c7a68963123a15f42bd88a88527040c0338aa10d4a282c886882707da20dc28c803b053a0a4401181f30612399c46189fb179623fc4b1829303b628aa149c8ff053a079c004800d1536160a148c103038e0a445d98aa11602019c35284088523282c1f683b905220a4c080823d084a127463e8a910d4912762048af6884b0a440808a0b221a1c7c01d81d510f2282c88685c10526209c1f688370a3200ec14e802303e6251c4978309084a4ac419d90111156231c471891d081239d2212ca0b038e0a44886871f104e0fb441b8c75079e0a4c08093a10b820c0428c803b053a008c0ea81f306120e5c13382210132102453a8af915f6399c0ed86671186228c4b1857b15e91026505910d104e0fb441b851900760a7401181f3125e0c241c48e5d0b6e3bca149ca0b038e0a44886882707da20dc28c803b053a1c7c01181d503ae07cc4a3830916063c145c785c10812399c463891d05262c745e5830112c610945a5839704ce08848058b9b175a076c1e78f4d01323112212c03b0046282c886882707da) (q (ReplayFast.packedGroup 6 0x23404787f5100220245708abd158a0e043718add102227fc6dc89110f6604fc7eb872103aa2b94208834f052316d406b8ab084f7196436091e306e106c632c86ab045e08c4064801109f61c52082c84d109605dc082812f17c62b248478ac4825f2a348478a88820b18243028b64820342cc17540cd823e2eec0669246819f16642518bbe819b033433087f705260f3c67240cd825e0a4c1e781b116c60c4c08f8bbb019a2ce401d89f9019e04145cf810110224b641bb80d10b0a30aca9890dd22063d6c1488ba8820b07bca2c40cf83622d8c0668b39007627e4149811f1776033c0828b07071209ec4084105819e06c45b180cd167200ec4fc812f05260f3c08f8bbb020a09ee0808dbd173d041608f92d91eb64e7471741019c2a1b445db40cf8526163461581b116c6033459c803b13f204bc1e7811f1776507427b80cf176e3d6c2e291f1250a0bd4082805d0202534c5ba85b5160e07e61d78e7c820b2ce408f8bbb03f20ac45cf8bd325760e248238b06819f0a4c0d8941d09ee16346158b63019a2ce401d89f9025e0f3c08f8bbb0602033c02b81f90562428c5cf80111c2a35946e893f31021033e2c68293079e033c02e4101823e2eec0d381a325262e4a066c12f05260f3c0d880cd02025072066c293020a1634615812f07460f3c08f8f5b0b8a47c469384f717a20d449b680cd00b904160978293036207b41e7831d023e3d6c08284c304f50416309810484f74cb477291f0825f0a4c1e781b116c620bc08f8bbb164204bc5db8f5b0dae104c59c849d00e60b541b487150e2e13dc27e827b1f8a070c2478d0124d20c6c5cf427b97a2163413d4369879e0c7408f882f176e2eec3298661173e01e450c92b906ee0c6e20f8dd885ab12745d4811f177606c45b18b21025e2edc36b841316721d7c2c282d50c86194c330870d197e4c8495c8b4e85ab127409781b10526047c7ad8bbb16c62c845db86d708262ce499f84c30f320b5416d83cf063a4a7c27b8bd106360adc77283688637047c5dd81b116c62c840978bb70dae104c59c849d05263d6c99f84c3253e13dc5e8879905aa0b6c170912d00e62ea41e781d5063610245cf842506d1102624e812f03620a4c08f8f5b17762d8c5908bb70dae104c59c933f09861e6416a86650812080218dcbd1023e2eec18d9297173e01743228721034e501c1bb8d5e89870f3c18e84fd26c2183c2ec87f709e249cca0e92d0893b0a4c1e7811f177606c45b18b21025e2edc36b841316720c747ad86591d0e12743c580110986161449c85c503e2074c35887fc8987047c7ad82931d0e12743c580110c261c442c285d4893b0a4c7438659023e2eec0d88b63164204bc5db86d708262ce47ad83cf0e2a1c5c27b8bd1093a130c3f9858304f717148f8827b06d1171699d86130bad160e7e289390509130e32c87171d0e0f3c18e87fd0b1a0a140e486c109a2411224ec11f177606c45b18b21025e2edc36b841316721964149871509ee2f4438b83cf063a3d6c24790c706920e94923448f8e2a13dc5e88717079e1a1421281c306d301740668133290904be590829303622d8c08f8bbb025e19643ba871706d22ce450284130d861a147764369825e196414987750e2a13dc38b8e870362123c02b8fc504f6163400893270c260da2247c12f0cb21dd49e39230825f2c8414981b116c6047c5dd8ba900e61b3c2098b39091e161409784f726421272097c3cf00ba2f4499b80d91caa04bc9ea84b9040112761e7831d0bbe4f5449f91a50e32194c14582cf218e28643ec846b1ca904be02e8bd1025e06640b2448f823e2eec0d88b6316422ea4367841316720a4c17f8408884b194c741441380760e1c2dc44098b0a016c1e78bd1252e0f6e03c859487970c5c861436996c6047c0cd86590eea007c38b90a31f8a4f3c5e8908300f239521a1c31d23b108366e2820d19f614e42614293831e2e7c38f81b116c6047c5dd82931b2a38541a18b3907da00ec886891b13f2283c59088111386066c1c48ba9160e47242518f54868716146508293831e047c4178f5b05260da41a1858526c2176c2eb8c4109fe1c2c383861305660c7400885950ffa01e48ad880a868716140d8818f105e0d0c3ae84f70a4a104a1a1c1b106d20a4c08f8bbb031e2e7c5db8f5b00ae0acc154840d07960ddc1d183a517a62c1c4fb8bf906860f6c88a8e5487b7061486c8e5486872c845b18b4f061e4c84939834309fe1c1c99d81d3041241e21e5c2af081a46e493981a123610da6149811f105e3d6c0d88317071e16149b0836907960acc206834887970e3c18b818f0eba24e402c90e524e600448a68fa114310da61c7818f26c2176c2eb8c412a6213dc20682af1c7a1842149c11f1776063c5cf8bb70da220bc7ad81b116c62ce41f6803b123627e4590881125b20ddc1c48b0703521614717804326c203cc9378485188106c6189811f177629ac57481b10e3e063c5cf82930ff21fec18f8319064e2d3c95d8b3909fe0da42ea85db026a0f6c6ca871d176e3d6c3af86d117a630e46be89f913fe0ae4a5b8511138224bc6dc8ba91c8e33044f288c10f550da608f8bbb113a363470a8bb6852706c414987f70cbe19843838367827a176a149c1b1031e2e7c38f8313023e2eec1498287086a0f743aa83e707f61dec3c588351672) (ReplayFast.packedGroup 6 0x82455e82d5157203ac6608ac10e3e394a16ac07b1b062b0420e882b10990a4e56280b715d207cc572888700ea20ec564805f00c20124031804700963dec4428add0ec21b34046808f24c507ce02f80610092018c023804b00ea3dec0f98add0d9a0a4c55c8ac505aa02dc574862b068e2b4216acadd00be01840248063008e012c7bd8acd05aa4d443158313a2762b4216ac08d0116023c2f085f5136e1c7c3908ad918be2b4214cc25104262af2149c1f315ba0a4c56886f300be01840248063008e012c03a8f7b0d9a0a640ea82d513c6243c101862f15790b5656e808d011e1ecc3d8871f1fc2374a14cc1f315ba0a4c56886f30656017c030804900c6011c02580751ef61b3411e808d011e0a6448789e30f661ec438f8dd30ec22ba405789bc8533080c7eb8abd06ee5062149c05f00c201240318047009601d47bd86cd011a023c0f08721199e341c3d941f3a88607ca101c05f00c201240318047009601d47bd808d01120de453f41f39572224c02f80610092018c023804b00ea3dec95a8abd06f2084ca1c900515622b143f980e51cfe198c49d8c4728e901d6031806100be012c023804900ea51da0e2c38707022ae418b8abc836319440884075847a06c403a924f15c2222c56282910b6a2ac409fc3a52a6a3b1203ac29315ca0234031806100be012c023808f009201d456e813f28ea1c8436987b305262b9455c807515ba0124025805f00c2018c023813f28ea078414c8ae110021b4c0d88659011a02244f189e1121e07cc52e824d15820ddc1bc8209157a0dcca989454827f07140d88659081204fc1898ae105aa1a1410182a71e761ae41ff8fde862701d456e8ab903621964189440980ea2b740e28ab903621964046808f10021a14570871f070e1b5c9808a44827f01d456e8ab90362196409f82d515c20c4e1c386d7148a10244ff82091b720c4c35c42d580ea2b740e2829315ca06c432c808d011e0b54342875f0e3e063c56487af13c2282c7218caf159910260468089070e252a16ac1c503621964342818f24721c7209fc1b10cb2080c09f86b8840707140d886591cf504fe32c81b12966071411e81c9046604fc140920104061e24382912d0d1604dc09684b08407196435b82031e7604c409684cb0021080e34587150922147409e9198827f0724409828a80eb071403a8fb515a101d62048203157208f4332807510022b8436a8387083e31e409f40758362196411e88f729660724119829315ca06c447b820905aa24340f98ac1063e24444ff86590866480420f8ae100ea0e6c4498cc3084b39dc89444098406071455c806300c2017c025804700923ed4a3a82a707ce06c432c823d081223dca598fdf039208cc2128acf15d110960d8829315ca0f9c20488f704120b5448889ff121a282c20f8ae11cb21c7c96e441f870e1d12204c1e10849080e3ba8ab905262b940d8865900c6018402f804b008e012418d947503c2102410183e7083e0b5410488f7084b20044048ae1157a1b54705441f921a07cc56083ff18291026024804b00be0184031804703620c6ca3a829315ca1fd451788f718961264104832705aa2b0401d890c84070124025805f00c2018c02381b1063651d43ba8ab905262b9432c820304120b54486894d03e62b041f18c4b023a139438b8d95081204d44028ac923562ba456285790c021742204cd95026a48e216ac1e1011a02241248387070a2b84a1c8ab084070124025805f00c2018c02381b1063651d43ba81c505262b9455c865911ee02440e987f310021c5c6258ae10e6e36548cc84990daa04cc2098c331581071655c8659047a018c030805f0096011c02481d5140a0b54a3a8203040e519c0e281c1056610247788adc88130a4c57281b10cb2023404787210da60a6457088010d720dcc3af878b0f5a00444f081c727de2b0218dc73314dd0b5611e8a05157206c416a831b0c3a2b7218dcab9047a281416a81d505262b940d88659011a023c14c8ae110023dcc7928f71038a1c7c35c83730ebe1e1c3c5811f00221ebc4f08a0b038e396456083e727dd0b560ea868105262b945378add05322b844008659047a0c6c05780cd180a16144f382d48637196438b871b0f12422a16ac0eb15810a661c386d705322912149c1b105262b44a178f6903aa22244468ae115ba1b5c9d48ab9070e204414ccc791fad0a4e149919b15c10a4e149838b07020e1c5588abd1572035c66b429385262b743698665047a0234047881113fe36e448887b3027e1c7c9d142938362223432c87750e6a1c543eb851b193243c213dc9ff0e8906c618d829905aa0ddc14986dd0cb208f41c58381070e2ac455e8ab90822335c8b6831706922fcc70290c7036209ec35491b485330a6418d836997ea2b3214ccae505aa0124025805f00c2018c02386dd28ea0a64570838b07020e1c5588abd15720da4390840886d328f457488230d8602340478369142236e43d984098dc62b721b4c317106a0f9c68c429985aa0ddc149829885ab0b5418dc6e715c10c4e3af8cb885ab0c4c4ff891105a90c4e024804b00be018403180470dba1d14a3a42d58dba0a4c361823d027e3f5c0ea82d506260d3460983a5156216d401443138ff648dc18e42d58d861b7411e813f05222b12149c0490096017c0308063008e1b74a3a86c3047a))) (q (q (ReplayFast.packedGroup 6 0x18c023808b28ea0d1c009820906263dec913875f052235ec2488add07c20f7448587f90ff60c9c39b87390e3a124c35d85988627124456e8347102227dc5fc801304120a4455e834706262b045698f0915d210744408cb4862701d455a86e50602389c3ba86590026089ca56805d06d2225c0d387df22960c4a248c3470092012c02f806100c6011c0459475102227dc5fc89ff139e36e4046808f09221ecc3af871f0e422b64572861115aa1b041a38291157a004c1048ae915a6306456046c1802608241488abd068e2014360841d1e1210e456046c190d221d41b446118092012c02f806100c6011c045947509221d7c009820905221a3467c8ae91af61c5c3f88661281621dc43445c593f227dc5058c871cb2352474f45838f72190228ec56b1d1618da189c56b002102862cc84bb096636c4a7f401386d2018c030805f0096011c024801328ed022e03a94491569004e1898add01421d7c2488ad101162b54046808f0f0e2ba456288f300261c7c564923f0f5d12461a386d117a631fc65c40a180ea2ad40458ad50dd60284031806100be012c023804909221ae220ac6fd0ae638048a8802f0f06475a09cc87f0f8a380c3c18864811702841a3808d0116023c09c8ac106262b743658bd713fe28046dc89b90f621d7c3b08ae926a210e4434886f10ee220c2f98ae5159a1784318431380ea2ad4101824d8602171209cc075156a0c4c572841515ba1bf41268139112e0da2126c075156a0c4c572841515ba1bf41a3880d102218443638acd15a200bc8bd935f049a2ac209cc075156a0c041488abd00c6018402f804b008e01244fc89f7138200ec6438ab907463234133947503aa1b1c62a871f027243043af877717d62ba220ac34700ea2ad4046808f0d962f5c4fc89ff007636e455c87b30e3e1c8456c8ad10dee3422189c51d06260f9c64c84150b051476446887715ba1474574458380ea2ad461f858315ba1bf41808cdf28bd160e1488abd061e0d1c046808f0d962f5c4fc89ff128e36e43d98cb90e3e1d7c3b08ae926a22b6441686ec86270c4c42c8ae886270a4455e83471056108c645831289e31bdc0fd83490ff2271418e40a180c6018402f804b008e012427885831ef6028457493510d532b044168ac50af202bc1488abd061e0d1c03a8ab50d5220444fc896315b2191456886f7237e0aec55c81b515c91aa636386a5a3762b42050c4f11582017c030804900c6011c02585831ef601d455a8291157a108c28e8add0dfa20ac18787f5068e018c030805f0096011c02491bb28ea1b1c322881113f227dc180874d12c6321c57280a117d62ae43af8ad923b21cdc712467980860ebc0d48e2f0cd7025c0c48a548ccf45eca7787e08c3b1d7c017458380ea160c55a44f180ea2ad42788583958a16d455886eb0b062b748e680ee89e313c4148880d0872202a308c075156a0c042db8ab10b8b0ebc897451d868e0234047851c8b070d1c046806300c2017c0258047011e01248dd838d28ea2f4c36889ff1b721ecc38f872124d62b9228ec7610d9632045eb44f186d21fd41c691f907be2b141488075156a16d49168e2f1561132e1ef84c382620172258c1a9072e1bdc71780431cfa50d407989e900ba058c67480110ace3c0c65b449da8d64d0437b94351f810a4603a8ab5072e2fd45668ac50b6a2ac40d480431c5e39f406a829089231964a3b420384062ac2247c37301290d1e1a383688813196411488090d8241bc86e91030f4e034212bcbed04ad0dce88781ed02810d1e562837700ea2ad42da8ab10c46010c0d48e2f1572046c1be80d5157a0a461a3858700ea2ad40218e2f0352046c06a82910b210d1e14880ab04420d1c02e8e390ada267c27186eb1da10d1e17d9056852312d4255805d015607ce17d822120ad071691d80d080eb07cc5708075038a0e1c1c0838b15722af45588ac505220226a9a8d1880eb01d40448ab085330c7c8ef407583e62b8403a8ac50b624c3c566408983e6093203ac08900be01840248063008e012c03a8f7b03e62b84367823d15ba1d8465c89e319b25422044c08915ca0a64189c74d15b9093657082038b6a2b12044c1f315c20a6456e8ae900be01840248063008e012c03a8f7b0d9e0224408837707020e2c55e8ab111022fd46958acd22a206a4911408995d2017c030804900c6011c02580751ef607cc57086cf011a02244ff891104062ae4189838107162af455882d5041209340ea82548627080c55c89ff12222ba402f80610092018c023804b00ea3dec0f98ae10d9e023404482510412084c55e82d5900e0c5c571420393fe244414c8add15d2017c030804900c6011c02580751ef607cc57086cf011a02241c38413040609445608abd0412112418f880706ea220469c8da4853307cc5708ae906d21e740f98ae1047a220c14c838107162af41568ab0853307cc570805f00c201240318047009601d47bd86cf011a02245eb8ad913fe51cc4888298852724444ff950883e707cc572829315d20b5444292111ba50b560f98ae505262ba4438805f00c201240318047009601d47bd888515ba1b3465c89e3139a198ca3a86451aee53dc55e4293852607cc57288850626017c030804900c6011c02580751ef607cc572888515ba1d843668cb913be321c4f189cd138608f43228cf91aee) (ReplayFast.packedGroup 6 0x29e414889ff122200dc552803500622a5414f86d514fa093c0ea829300e61fec53a80d7074a0d32149c29113fe24440978a79053e29f4039809514e904be01b8aa50dea2a84a248a950da21b0453e8623025d0a4601b8aa500062a6436286a914f20a4c54886f515421b4414846f580062a64376c02f265e1e02354c6c50d8600dc552800315321b5436b8a951542194468286110e92497435446c5806e204455246c1806e2a941b48aa900062a6440889f913ee00ec5fc8a8520de407a316cc751c85184601b8aa50b2f00a45e34369852618b4548429f952a00dc55286d51c450a4654a84b9052104be0978a7485272a240fdc0371ffd04be2da8a8880e72a2401b85b5154901a64048e050f023e0201bc00315321b9c4008caf15122a440018a990dce200487086108007000c54440338ef23b72003c3a309e21bc40fd8bd10e8e39ca001c003155a001c43e800700062ab43ff80731031001e55283690d8e2a54367944914f1000e1b48a9d00062a9436586c715422a54002c653114d000e01b8293151a15e401986010b5e263c4e7898d143a262c4a68a0b105201a40038005000628940978a910b2e2a844428aa90bc217242e5829f1c8620dc396872b02963e7a14fc293151a15e401980370c0216bc4c68a1d131e273c0978a910b2e2a844428aa9131625345058a25053d04be01b8293151a15e401986010b5e263450e812f06d21a343b08aa111224b9454a86c91d2629e21b4c293151a15e43468035006600dc1b48aa50d8216bc4c789cf19f64b9454a429f802620942f08e43106e17242e5829f0a1a052c39846c18c0217d408f80b7152118b683a8a9c86d30a4c546857900e61a3401980370b6216d45488a750c5a272c4e889cf138223ec4ff85af0be618045568369152a191436091c909461b145548825141620441bb883512c60f9c19683051d8a29f2362c8750c7616442cd810d09351b0638f86c120e22aa2360c71f152a1c8463a943115410da6039866506d118b60398035006e33ec54a836989720da45e3429385262a9431686a98b622a42316c62d1dc62aa2316c585153a4d843168aa105262a94039868d006a00dc0c78573152a432c3638cfb139e27fc2da8a75012a010c53e841f14f118b60578aad0c56063c54a4293815e2ab4039868d0b0a0a4c3518aa10d4a2aa4315862c8d4b221c41d46a3912215cc910943a8c2316cc53a4597806a00dc3b08dbf0d450a4e0578aad152216cc53a943907660c8c55087bd155218ac54a407380e62a9414986f915410a4e01b80350d86184454a8cfb13a223ec1498a7d00e62a9401986a5152202dc556862b1552141c4fe85968d4b00dc01a86c30c222a5467d89cf143e274447d829314fa00cc35285af0b6617d453a931915191a963f28579151a02bc7f18aac8c2301cc3798aa4852701cc55286c3006a00dc54a8cfb1396274c4e089130dfe0a4a2cbca8d0af218042d7429385262a8454a86c3006229e47118cc1070a33fc3908a75150227d45544293952a1b0c01886fb14f2388c1c28cff11263fda039c6c30d1a00d40198037101a01cc54685790b6216d45488a7505262a5467d89d111f616bc2f98601155a0d1e4418a54852716d453a86ef0dee12e414983468753035c880848f00860ea40cf831d062e03ec08b4347897216d453a946b068e1a24248c7f70cae195492c42938d8607541498a7d03ea035c1e3c1410b2d0a4e53c803500620e1c149824e86d31fdc3468a9509361a0c3438141152a07bc022946b068f3cec54e42918dba2a242da8a7511e62f1ca358d31268205043a48a7903ea2a846fb8a7c84071b8c69982d3196904ce2c681330175023e555882d170502361448281026e04b427a805c8117223478040758dfa4302031c19d22e6308a030c46f04da09bc11191c480bf0214a458716809716cc5b240498f8e2d02023c5b31721004e0098ac504060a42009cab100262b8403a8ab5008e2acc574404780262b8403a8ab5076a0234572805f00c2012403180470096022c7bd8e9715ba18ac3de8ad0811b004c570808d06462b22046cac500262b840478ab1011a2ba405b8290811b004c570888515ba017c030804900c6011c025808b1ef601d455a808d0d8a2b448dd9470811f004c570888515ba017c030804900c6011c025808b1ef601d455a83b5011e2ba404686c30d8a1a9440f408f80262b8403a8ab50ffe21c47be408d958a017c030804900c6011c025808b1ef6023404789ba852316cc566420380262b8403a8e951569022e03a8ab500262b847428075156a004c1d88ae080270da4024804b00be01840318047011651d414886d115ba1b1c56a86c3002601d455a802f0d6650cc1014313900a04e2148c0490096017c0308063008e51dc2488add068e0124025805f00c2018c023808b28ea20444fb8bf9002608241488abd06263dec913875f078e2b045698f0915d24d4420e88810d5221a21e3c0490096017c0308063008e022ca3a8347002608241898f7b244e1d7c1488d7b09222b7440889f717f22af403a8ab5078e1074a05835b1dbe0c1c1ff8ab9186a056c7f443c78092012c02f806100c6011c0459475068e004c10483131ef6489c3af82911dba08ec03f80831af6124456e861123f20ffc60a87370fee1c641e38e408c230124025805f00c2)) (q (ReplayFast.packedGroup 6 0x4ac74a812b026620043f9936122c63e4c3ff87f50fe2052c9b281c7079e366403c84f700ba07c49778fc4838f149402e82b505660e9ca00414ba37604ac09988010fe64d848b18f930d4a1ffc08f87f50fe245bc07580ff255a00441438f910296149402e82b5078a3f5460e82e114e5052e3f99361255a00443fa87f126f904ce40081330df61a8a099d4391002458c3f993611c9e011403b412b871a04cc8dd87ff0fea1fcc191814b038e007c07f91f90b2a04ac619943920a5071e3ff811f064620048dd81331d2e393442885f90296461437f803310061fcc2c8859502564c8407f81cb26ae13f42118a1d143632f449e81c700864bca0a5c38d0fea47643ff811f064620048dd83a7202e393442885f92632526c099880304fa03fc16c81cb02950b668d78b9d21322ed20a5c0330ffe047c400814b143a24f452882bb86fe0a4658b8b150c562c6a13ec3a7202e0c8c8dd812a82971ffc08f85f9100620043fa87f1250e4d5c6aa841d1d3a1d7c8638754826704cca218133287204cc37c925300ae016c3ff87f505fe224c74b8045003e03fc8fc8c030356521c008856926b21f7a099d07f0ffe047c40091ff13fa46ec4288e4d0bf24e9c50d8a0b143a24c44e1875325162924929805b1bf200cc3fa87f3026645bc9388835060e47e42c885951866128c19484ab017a414c05683b304fa208422f8465056e075419e867306f22c52099c7ff100227f48dd8e4d26323242095c8010ffe1fcc3f8812b00b613dc96d8bcd1b324c54760854d0a4a31348008be9015904ae3ff88010fea1fcc3f893e1086a10dc008920909fa4d8a019c80300662d341918803025600cc5a681330de60aec5a34133900600cc5a68885167a1ffc08f8b3f0c02200409580ff0522286ca7a8e7116861914728880300662d340998b410a0e2d1a099c80300662d344428b3d0ffe047c59f8601100204ac07f829114362534a7a8e710bc646ec16c8b23100600cc4a98b4c82571ffc08f8e7110062cf40198b4d110a04cc0958b3f100201ec591814500b2015c0a58b4129ea46ec16ccb49147e2d0c61882d88257102c3fa87f302550b6600980030c8a1d8441494d9143a287c4e189cd11b629646dc8e4726d60c347d88c00829722146898f5321521d5a099c80300662d343f98133134a336c8c7413390062d1a019c7f3006604cc720801310061b045a08133167e1784a7a80331ce246ec5a186450d522d245a387ff023e403c4118b3d147e1fc423380ff09960a04143801102ce0b64736805d0ebe14146aa8d93143a286c46d8a0b129a390c2e5872d014a052c90742d98066200c3548b49168e119c07f84cb050e004414482810d822d040998b3f0bc21ffc08f88230fea04b4362883707ce0b641ef46c590061b045a08133167e1784a7a87ff023e1fd43f98a09190e24ac7d58ffc89971fd43f8871b0e3a365422a94f9127d119e40186c1168204cc59f85e123761aa45a48b470ffe403c3fa87f11d2e007c2338fc91b2a1c6a233c7ff023e1fd43f8801f218e3f241d38e6d06921d7c99e413380661b043f9813326290a961d3801e8267200c09986a916922d1c49f87f50e224a541528c9501fd0a964018133167a1d7c3608b410ffe047c6aa8a1b00762c8c98c85b315e104ce26588030d522d245a387ff0d821fd43f887170e2a13dc27f813300ba3f1415282a7050203fc362834f08cd1b1607f807908cf3a5c00f413390061aa45a48b470fe2132c38a84ff0e2e00cc360813308ce03fa099c7f50fe2504414484dd29a604ca265c03310061aa45a48b470ffe047c360900f0fe6365498a846701fe04d48d3446790061ffc36086a916921fd474b8fc9003d00ce40186a916922d1c3f987f10ef200cc85c846709fa01f42ed40338026000c40186a9169246ec5a387790a5239c45a186450ffe047c3608b41201e208c59e87f1167e53d42f080331cda1c540a2871f1bce45545048c87125633cc7dc85cb078202940b78f128067000c00988030d822d0459f85e129ea1aa45a491bb168e1de42948b430ffe047c8078823167a28fc3fa87f109ca13ec27985c91036253448f872b1436284c6798837083a4eec1f380ff295a00cc26546c18d82200c3548b4911221fcc5a38d950b2a057c39746c190061aa45a4889110021b042b98b470fae1de4a1d46c190064054354c82f100639c43ff811f0f3a46ec99846118aa21892228c3fb27dd0c56001831487870dc4974836c86d3201c3bb90d108a254aa167cd6b16bd0a7e5dd8b5f174a2e6c5a586451e390a4e38e85490a3d0a464159356849f1bac32c873e811f023ca8d42498d9e2e8a0fdc88114c904fe167907c825f20343a2924c81472c3c36b8b6e81132f4401a407387860f240a580a2806f104401ac03524a100c60188035863a1fec06b92368063035c09f400380620ddc01b8aa500062a6454485b10b6a2a4453a81a9006a29f41c3837d14f22a043758e2f1cfa20245f682292a2a44d40854035806e2a9454485b514ea00c406b862314f20e045408317011100c6544803103f62a42018c29113ee2fe44ff891113f2282c01b8aa506d22aa40018a99006a00c40978a7900e6194447984b90dba18448dd8bc7031e1c7c3438141151a07540fa81c1104a09242da8a7d1c1e20d41728a75203e0f9c8d94073825e) (ReplayFast.packedGroup 6 0x22aa12cc077104209645c888c106561ffc09591ab006620042868b052872490450e91bb119d143603b8821008d096646087ff025601dc78588fb00660c1c08f88f30af2217c41091ab101a1b6c349825901d2039c2868fb929b2343c20588bd283e3a5c02091bb00661fcca1c8aed15f633fc623890c8a1b287450d88db141625347bb864d106620dc2e484cb07ea0fcc28682d88d2723043ff807711f600cc47986db1042200434c83790d262c4c74b91bb10a11a4e2bc8033060e1ffc09588212356047c3fa902f01fe1a4c4b188f911b6286c48f8a0f20311a4e2bc87ff025601dc785811f0d2e262c50d86930b5d1a5e2bc87ff025620848d580771e1600cc08f87f51416253441b85cb07ce04747fe83df143a107449e898d0d2d1a6646087ff025601dc78588fb00660c1c08f88f30af21b6c195882123561fd4401902f01fe1a64505892f129a258c7338e43106e290c84085cb0b9214341f381c7023a3ff41ef8a1d083a231a34cc93b1316286c1af85af0d323552401c8c10ffe04ac03b88fb00660c1c4798579104246ac4018801121e1994322885112c63a5c49d91bd06bd243e03b91bb170d1b6e47d88c111e615e401983070ffe04ac41091ab00ee20043f985e10b22128c36d92e5170d23fe13f805c8db71994322885111b23a5c36d89bf205a2c4a42fc8c100660dec07288fb11e615e418387ff025620848d58077100620042d991bb10a22e1c74b8645237a258c42f48fb80ee20045c485b30ffe047c03b8801171223cc2f08579025620848d58f0b0fe61fc457e91bb28722e5407887211b22206c9c9875f09ca1c541ac8a7291e720840958b8300ee2ddc3ff811f10022dec8dd8b790c562dfca1c92a89183230403b882111e62e442d988af160923ce3ff882100ee510c40088f30b6644ec42848f38ffe047c40088af2376520246ed0c70e2d230603b8b2b118250e4a1248c180ee1ffc4108801227645ba410c7ff025601dc7858033023e200c400888511821f9c3f58307061e03fc03d94e9164e2cac7f3884b143a27342d98aef11120ecc8c288210d864e22460c8c1233647fa463c98d127a1934325846701ce1a5e34b85ae918304ac460919b1fe1230646388851182466c6e948c7911200cc3ff811f084622cc07f48c18ffe04ac03b8f0b023e459c40088c1233637e2460c8891a5d1e7e5658b6a8da7107446e44d5878a071a03bd1bb0da601dc37c8daa86c32da45938af500660dec32288850ffe04ac8d5879d023e3a5c4608b0e80ef1b4c01988010fe61644251807716d62da459394391d2e2bd4587821303c21b248a0902c80ef1b4ca1c87f30b2a414c400880300661b4c05e88c70af2224447787f51d2e011426a8b2f15de2c24072837f042601dc4a0835f06c2455c20e94d089ab01142bc80331006200426a879f15fa0394479479f900613540198307008a1ffc0958885235623cc0728aed15f60784322879e91e723cc03bc9930b5e12f403b48f380660c1c3ff811f0fea326c4a0833b06ba3d5c1f3841d07be03fa463c6d3025600cc40188010fe62de45bd8b2928723a5c26a926d1622084c46348ef8be640e2467cba7173a2e0c59b86450af2513a40ac7f306b20172369d1bb119e0ec49a487ff023e20043698b17162a2c6c3158b1e8da7233c1d89349074e1ffc08f880122de0ddc0198e4d0766526c07280eb01fe0c1c09588cb008a20548d587f111de295c5d18ba7172a2dec39086d303c215e47ee8d631bf2192432383f507e62b5c479898b143616bc84784bd0ebe137ca57806b0e2923ce0f089c1141624bc803833d05b202fc26548ef80660c1c09587ff023e1fcc109835f127624f46238a1d16f253645cc48cf90021ffc08f812b269246ec46588cf1bf2374c44a88210d8646ac01993a7143a273474a8baf17564e7c475cb170c562c5246ed30d21f1233e44a882123760e3440087ff02564d2444a87f30fe2233c539933f0c224c1c2c848cf8fe6164473c9306919739343008ed916fd231e623885e8027004c52d44e780263c62001c0030026139a462c0132469230e001801320352306001909688d3000c00984689173004c00195169157000c89148a98006004c69048a78026000c60448a58006004ca67429580260a52252c01300061292451c0131e71227e001801326b5083e0018013041d226e00988b883cb004c0f2488b802648ca43cc0031aa121c600988c090cb004c00193ba90b3004c7ec483980063faa413c01300063512409c00300263cf23f0c0031f051f1e001801314451e9600980030f491ebe00991d08f5b000c009915e8f4f000c00990a68e8f000c7bf473f802642c239cc003002641ca39ac00313a91cc60018f108e5f004c75447138006004c543470780063cba37ac00300264092362c01300063d0a360c0131de51aa60018ef88d47000c454400f8006003a283c003113d132e00188a288cf000c44d445f8006004c5f1440b8006004c46743c58026000c46543ab8006004c46240718006004c0384329802622aa191c013118d0156009805485b3004c461427d8026301a0e3c01313f5052e00180131a3d04ce0098be68257200440187f50fe61fc40958f9322c604cc90f9387029601f415a82b305520f740e392ab1ecd071e8b183ab05ba4e54255813c829704ac8b192790267)))) (q (q (q (ReplayFast.packedGroup 6 0x7ac330932b140e36541578f6f28d232f4359826893f73d6c78586d11ac1165ea248043225612ac672850380ae198413f932b140e23ec6ca878d10a1126602d880d1526010c2c2951f0932140c7818e988a072034549805b2a3e126415380af0b0a512401e85b1262a13fc281885105fa3e4c06581eb2261140e406951f0b0a010c2ca80cb03d6088c17d8268893316142cb93150a0637d424c88de8b2f010c8958f0325821752153c80d1526010c15385852a3e458c2cb92c1262a3c0c2ea459780ae016c178cbf324d50a9e406803d0b622a4c5c5805700b626945f982a722ba05042c885950956032a051c80d00622a4a01ec80d1526028c01e8031151d0996908801e807b2cf4183837d0b2e00f45b482f1017a3f4201ec03d04c91e7e5b98b6916de393446490d4807b3f4405e803c894b4814408403d895612d42518b3d060e0df42cb8b69005212945b5803d16de1b445e989fb037a2db44fc805d138224bc04381d50cb20f9c2ca89a501962dcc11183ed272a2d4201ecb3d094a2dac5b3859713fa010c25584b5005227ec02e82fd0b2a032c77382230cba00f21cfc4c9073d12965b3859713fa12d45b486c70f3e12944fd805c8f3f0c1c1be859716d21b1c2518b6f102206f44fc83e71382472438f87210f3d27f62518b6906fa0c1c40686c30dfa1baca8f8b6f16d62d945eb81bd13f20f9c4e08a0b2392232438f879f90862dca252c2fd06fa0c1c40889f9125e0cf40ea913085e32c3c151c6d503c2325a08bc17903020462051c80d00522a4c07e8117012a2a3c0518bc70f3a2c3c3a68b6903c21b541c38029148e2d9c5b9841310222d444fc89ff063e2704505891116da234c5b5879f1eca40b461287e706160c3473384a51d8d028e40680291526028c04a8a8e8147165c5b48b6f022e028c58783870e8a27e44e08b6d125e07841958029148e099425184ab205a19c433a80d116d61fac3918721182e007c44d4117822e0996014859083e7003c4b6411793fa0bc44068a9300860e7425a84ab00ba045c065822103d6099415182af22ba2db208bc39d022e07cc9ce49fd901a2a4c4fdc0d51fa127d6021839d136e004411282ab05851376021839d01e6067408c42f1901a2a4c021839d1bb6547c17889b709ba00440798bd8936f010c1ce89b700ba44ac25582ab04424e7457542ab84d60aac13649b7896a158427142f1844a09b417882d300ba0e340e2836c89bb2034a8f8a9300860e7426e911b00211376406933882ff3c0c26e861f02fe04623d0c39d1cf91c4e8d59465089626dc37cd4912a55012e35e8b7d009648445c1404b96fa1af477e887d0df22dfc0258b11137a2de40198d0d15ee43fc5948385151603fc526878716f61e843898b3e8df31be465586bc845b1da411649e3806613a24efd07516f9276693f856b0ae23384008442580660e6c6618433084a48024ebc0331ee91bee08f91ff23563d4c78646bd8d7a00cc8028b7e8d7b047c025879d13ae511408f89bd16f21bec5c1862b16f6012c0198dcb1b8e1b9ca8e846108d62df432c8e370d7a050426389e693af047c4de8b790df62e0c3158b7b074e371a493c76708bd1bee8cd8b7c809726f45bc803300962bdc7be892713b22dec37d8b7f13ae2ddc05b88871bfe047a025c04b1d2a2dda4ecc03326e5275e5b285b315ee0ed61da89d5806638aa4e9d1ad109927462148c20938b395c43849bd8cc62254449913a91eb51fc34184e311ea34fc3ac48f58d06138c26f873d11e91bce37989389377281487347a1806644f405b843f0f4126de41791ab08722aaa4d5c86f0fe21d524ccd127064d264e18c8fbe931f020c03f861e92ff48445d649679bc2419c21c91090a92153455742198816241c10c4113833e45cc0894793900a1e4c8c6495386fe30a24a5c05512d90f0e0c5916486430c841e1494380f228dc8c849398972126c5e3491b80664dea463c8c709d9244e18b8d18921f196447d490d81ae02547b6814091f71e2438e48f39026172a474c4111f4512ce2598326919f196ca6443738ff60dca463c96508bd07f60fe9268889f113c4ec41438fee050c0a048c18ca65074344485f8ec227fc4fb8db9190e42cc3d548219ba62eb20eec1dd07e6382a401c8e915f520060ab86c08da71fd43fc84c71dad18a63148bac834b069436945dfa3a636320d2c1a50b0a13fc2ef47ff98ea20ca0d2c13b193a1b4c1938585031606240d285de8db71b5458c46d38b0a04ec70941a582760f7c6cf84f72702069402e469986e20dbc10486d28d2f082409980990d270a249fe43678b1a0d9a2a0cb8f16e24dc42fa80af1701143628681bd16522cac59b85e1196514365dc8f05048e2cd21b0cf0f163a4a045a5425990ee22ca095ce3b0e5e33f203bc7eb13ee2fe41c0820f0e62398c20540338ffe208412c8801006646ec7264033a872096401988210ffe01dc40085411c9900ce12c803328862c9a019c25915ea20845b987ff00ee2d9c095880116d62d948d5803306560dec2868a0b148646ec1b08e4c8a1b1ffc08f812b04b201dc410880116d646ac7858a1b10961d845b78e9704b220045b587ff023e04ac41091ab16e601dc5b38f0b1436212c3b08b6f16ca00cc81780ff0ebe213c20e87f50fe22db43aa830706564c6c5878a0524162da40f0833907e6) (ReplayFast.packedGroup 6 0x438235bc74904651ace0198cae8a3f02bc32c87870d721adc26484c70a3e0b5c5ef4655816e2e445b98ddf0766454a2fcc1c1046917d64f8847a8b2f195424986828a9f153c2c7c5f31dfa3c2c08f818f248a163c4238f0b006617cc2c285970cb21ff42fa90d9063917d6922858f0b2e541c2e9d31701fd16ee01990048b2f03fc4238f0b006617cc92d825d0c56495c61b95048b1f211c78580330be62f3c2c282810b1e496c315900524ad163e32c89e709fe23eca5b8f4e8ac30574894454f97162db4286c5f90bea047c057804a894b110c69d446193f227dc7bb8bf91115101e3bb8bf12346219a151c3a520ed09ee60c83191e021cec5f987411dee03648ec8461206e431c20342659e4e3c345b1411588c204520cac411077e210a097c39717da08a48fe4091807a02440b18bc714c23c1c3fb85850052050420b858f0b76445c34186c310220a8c4fb8b291672321c3a880a39fce423a048c091178e00a442185b514c20354a248aec812302445e390430fee00a42c786890b6a298406a8afe812300f47838bc70ff600a40a08417108606542da81c314c203540ad8aef160e0f8c0338af2807b2034549803d0b62028c547806b047a0e1c0489213025e2e1c25c82650b3620444fc892f04f50a8e2cd80bd0fee1a2442181d507ce43ec408427b897202f406a8a61178e1fdc3448f7910850996406803d0b6204bc5c384b9012201ac11e921301462a3c1c38a932496104c4088b5513f2282c497859b04ca0c1c5a080d5017a12e435f8bc701961fdc3f9858504f61c7c34481d5140a0d041f38d6684f72b6c41a83e7073210cc724829884cb12e42cd80d5017a20444fc892f067a07545e387f70d123cec5c5412f807a16c40488b8d00d608f4909880d01462a3c1c381e104f60a8c097924b0e4209b433a80bd23d904be01e85b100d608f40518b8b025e09945aa412f807a16c440680a3151e01ac1c38665025e0a8c13680bd13ee321c5c59211007a16c44068f9316ee1c247ad8f0b28961262151c03d0b6202445c6806b047a028c4068a8f070e09ec0f092130fd64f94337871f0e423064925427ba5aa2e32007c7eb06160c34338800f148102460488587297d08ce25c84911b6902464068a93012208cc065425b8cae174a119c80d1526035405e806b01462a3c01e85b104662d04183825b04da174c5c3426d870e0a8a12dc387047a190c3fb86570cba2e1c8e981e1094908ce40680a3151e01ac1c3823d007a16c454981c504662e24367881113f2270413d825b0fee195c136427b8fe62f1c136c5911b022e1a12dc80d01462a3c0358387007a16c4549823d038a08cc5c486cf01aa02f412d93e516aa06f41f68b8b07ce2694925425b807a16c440681c504b602bc5bb870901462a3c0358387152608f41198b890d9e20444fc892f141602f422490a50216492c72483e7068220d441b81e10e3e36d4753425b901a028c547806b070e00f42d88a93047a08cc5c486cf102227dc64389ff139e03547ad801f14da2d545c58d951dbe512c6da875f0b4633f45c342338cba2024117810b239a289c9069374812320340518a8f00d60e1c01e85b11526166c0cb84a3097212d45c386d503c2096c3f187eb0c8a2e245c586e3025e27e44fb89c1125e321c5fc867514721c7c1f38a6f012207140344091901a01ac11e803d0b622e245c586e30eea1e740518a8f070e2d041368f5b003e38347cd8b55104e0c9c8348289083a08cc38a8fd523320242136c6e3100a4854513425b80d620340518a8f007a16c42cd84b9170e078436a84a3070e19c4617827a80d700f42d8806b1715065e3fb859480d701ac01e85b1101a2c4ca248b871526010c051825b2496065c5c486450b2e166c8b1859101aa2ddc2bb849b00ba2fcc38486fd04da4f944b1921114363c2c6d0426d8b0e050414490bf29c2146c2668eb6832f203412d924b00d600f42d88b1328922e1c54986eb0cb209b425a805d01aa376c2ca8b770fe60504384824f0446065c47b86b91cfa2e343af878706ee27ea136c6590dd6010c2cd859109c603540a0805d134a2fcc111851b217e20f4a0e846f04d1096e035803d0b6220345899449170e2a4c02180a3151e165c2cd80d500ba302c12d850d17121bac27185550ade148c28d8b8d217e1c843688b55075e00ec13689e11f75143656d9449170e010c40686450d6644ac2b084f32a3e149c75b8b770e3e153c2bc8c4d0a191ace322868d00362b6c021880d099a237c75b86fd2a3e451ca1b8b8d16ee42fc39085790a1b4f947a28eea84b7006c2cd80bd15b620bca248b870086203410482230442087c5c48b410d8e0c1c1be83af0d66133400888df033a461ca8f825b08ee0f9c28646b3808615848288eb68b2f01ac01e85b1101a2c4c54984b50a0701740fcc0d5034607e21b8c39d273a0dc224cc1410b290a9e11d8d7b0ef61c5a035c03d0b622c4c5c5803d0b6212645bb8579054e492c56d880d28922e1c0518a8f152601ac36186fd0dd62e345c488510e424af44fc881106ee0df45a08dfb038a10fc4038e052206434c0088141273a3f3c255865f1da901ae24c805b101a2a4c02185032332237c03584e08a070a9c40694491526010c01e85b10b2e050428186b28b2f52fc4068a93008600f42d882a70b2e3394359c05700b6)) (q (ReplayFast.packedGroup 6 0x1e4400844b7874612da3a7c38f062e54c423b94cd02f601fc8f2836b101217e2369c0d717a9123e0258b8106ee07fc227848f16220e2c1c08af7167e035c48688af04aa0c5c1e582b121e62f44704856d1d21123e0ff844f00962e042478b3f07060ea457b448f83fe0c5c0258b81091e0d263a78af681ef0c5c8ec894f0112225c327863703420d2422c84cf044203dc1b544cf828232ec1ed4349862e47641808479069254c40f683d102820d62044c1a90c9e0222266c6452052229a0ffcb2903fe113a204c1f909ba102402189f5136e1fdc2c39469025e1332204c6fd099d07fe0258b8106fa2cfc1bb838716220e2457b840900762d4c2198e9b16f63e145bf86cb141627040ff84b10da62de439088b78cde0cd441a440983fe06a450d88b70812473c4419224916f06a445b8b7b096227740fc8e3916f22dfc02e862b05f6351c5c248b7845222b60d480430dd607e471c82ab00b910262f99151170a212c427875f083a3e145bf8b7d0ec210245bd489180962e0458885b515ee22441bb8387121a2ca2448c04b17022044367851e90b7454401e485781ce1cba429d02308150c466f4831106b51e4e6f4821a8e9f16d45b246dd80962e045eb89f914161b2c52587611bce35f428888008a5b1eac5418870853b0a743d88cfd0a5a117a369c64528922de22bac56107b9147e0488b7a853b1ec43d5829d0a2609f2227c04b007a2e0212dca2b155507fe4178ecf28e646aa0c1c64d0995057e107876300ed043e05787bf16f904365bc80af173d042e192940281232f1c45b87f3268212e472286dd1a6240840ff918d1c1e1fec3288d05021a024408780d502163cec22794a2821f1fec36e86511a0a4d043f984b91c8a34c481081ff231a04340488e0f140a0504022911720a6138c0b183e31d023e8ca2e8787115a4b4c96485b529f9043625c87490f7203549c840918fe64d0425c86dd1a62408450287fb0ca2341408689970e9e1ba402290531ede0d840c183e51e0e0244969410da6821b7425c87f30ca2341408688f5008a043c50680d51e76096a086c9bd097239149a087f30dba34c481081ff231a3ef40a087fb0ca234140c1851f021a1cf479d915901aa057c1db8476821b1fcc9a084b91c8a1b74698902103fe4634707858502821944682879728ba4bf48e7911713d2043471c451f8dba12e46988e4503fe1944682851f0f26517497e91171a7e138c086825b22a238e212dc03d1759060e05e93410972391436e8d31204207fc8c68e0f06c205043288d050e3e214ca5282e102fa060c2718639008a265c06a825b1e761e5c2268f49007a21720c1c17d0306271c05e875f06c2281438f85551a7e1ee42ba91590c760f8c42d91571f464b3496992b30ab22c843698b0c8a7b195c29e481783de1b7c8b446d381d62c2235cc18929511ace0a085910b2a12d4a69805c87b705041ed4269808609a442b82230022032c089456586021dd471391d90da60d0a259c31d1a6d0b762598c0c8593191467d82c90431012640b8b4d0d720b745a780b7168202bc59f8891168a2d0c0248b0b21fe2c8c0f087650aca2d2216eca3911222d1435c86b3105e0b7499846b99122012435c80450de52246a5586b28dd322246e546b3946e2d02024c6b915e2012444886e90d6522460198a3716821a9405b8891105e51c4a3e4a39902e2d3251bc6b92689205e4448f308d7328d40198a3711262afc35c881719262834a3e4a3780663432517c31711a5158e40385631a5528ae41791ab1d9e21fc3bb8712944f41941f04a2593f2040c3d28b2894471fd447349fd860e26724fdc071125127c62b9930322a240e24cbcf5514c1261637784b90ae651249c844cf936e133c008494f871e15c42b595312a5923de18093d08f9f11dc3e7847a91bf225c37883011cb64302448c03320d51a6632e865b019224da29ac09b06b90b760198698847308dc11c82dd05be3b72212c033073610cc212836f06da0ffc89493811e5a08d2295c52b0a6a387a445d33516d12216643892b109e221442548878bee321c495884f1f7244442e5816f115122167dc85c90b9605bc29a88a890cf0474900483b9ba6363c3ff44f18abe18c225bc4f11b6612dc5e8477b949a21f4019839b1b0a0a64661855122851bee1f886c48d7b20ec20084248d4b011c91e80b7023e41d4352946f261603fa352c885187a1a9405b86fb0066417c37f8887103a0ddc4cb90751742374c08f8b19168e2cc41098d748d2704dc1ef43b584421a4a023c04700660ed45c88699912233721dac3b52625157e67183c50abd011e02394ab0d3119566b98f5689d3129c3384047976a0ed458289bd173a19545de8ba709d21af43a08b1f16e638fc1098b4d19de011a3a8c55d00aa26123a0c3b113a9151e0e68547046913a62748699876a4e0a274cbaf0caa2ef44de8e9522c612ac2518f930b0a00cc9d98b37259a03ac30c894e876b0ed4274803321c61b9c2748cef17224ad401990e30d863cfc1d089bd173a19545de8ba70c1a1d040e5927126320c5c06b8ec52652286470483650d311d065d392b5176a00cc1d089bd173a19545de829904122dcc71f8baf0c322e0a274cb1f137a2e7432a8bbd00662d3451a8ba7042613a46868b9111262ed467c89cb139e287c92085852632311c59b46b98066) (ReplayFast.packedGroup 6 0x9845c182dd034e14c2170c71f04c22e0c12d804b170220449218d3514c10b7638f82611706223c12d8b7f00962e040da875f13fe36e431e85550f5200ac921426184b62dfc0258b81036a1d7c1a48b290c4e0984169c6cb0a5d0986411848f00962e046c6881113f227fc4fb8a0b1b72321c0f4883507ea135212dc1b504c21ee412d9255138d096e0da85f304b62e143c2915084b706d413082dd1706096c24788970ebe012c5c0858305a6358216ec7b90f76225c3a58cdf1932069c23e863d03170b840c5855100210b4e13081b500962e040d381a10e921e045114261912e06d44f8909520720684308425f860e3e6a0dac3491652012c5c082d3036a2dfc1308b8304be107c46f8b1116fa1ccc329845316f61b3c16e89f900762d4c71b890b0e2a281404683df064e2f6c344446d8ae61bbc3eb4453836a2dfc20f88970db24d0a20fcb7908a6097c0da8b7f04c22e0c12d848f112e0b4c1a48b290c4e292c2b9802f1622078420f89f913fe27dc4e08a0b125e00ec4888c8717f22d4c5be8e3708ae2e1415e9007139211b4239847d05ca092c261871f18e6200441944c3841238dc3eb890b0dc62dec1098b3f063e480404687150fe2197c059837488e7012c5c08261170606d45bf802f0ae6096c247889705a60d245948a4b0352069c0d08af71b2a004482d87dd091654a4294827d08e6017411a845f09e64efc7368b3f0fe21fe41b6446d912e0be44ca88f524fd115e44b886d277254aa20fc3491652012c20f8b8088a706d45bf804b17021b5422942dd891e012c4088b8084bf06d45bf857307ce06d45bf889704be1c7c16e8b79292e1d2216ec1b516fe0b74229c02f16210b760da8b7f04c22e0c12d848f00962e041a48b290daa0784654949884bf06d45bf889704bd098613081b516fe225c5204261836a2dfc44b8c990ae21d2c12fc46d0fb906d65be81b520ea2e0a0dac2d306922ca4525882f16fa06d45c291ab08ae27e45128a0b125e2d4c76e826103d2097a130c48f028a0fd441b883502aa1c7c390834116f2050416e81d50ca63474344918928f506d65be82d300962e041a48b29110654ac3df8453292227e40da8b5284bf2df441782d30692292c8d4845713f227fc4fb8a25141636e46438bf916a63b7428f871f0e422de432987150e2e0a1c2ac883707ce02341ef83270b2e13ec5ed80110d1206847ca826104be11da046c2870502023400884f3232e130a2acca4b0e4e189c360451f9416270441791a900962e043ce83491652189c41a883309aa1d843b3876916f619642ac851102824be459f93bf00e224a431f82eb0a3e1eca31fc04b17021b5c80389f48ab3189c525880089ab20bc8d4804b1702123c525884b1d3e156413e84d5130601bc8598c7a8ab3012c5c0848f0f3a144436e87a90a5f2dec28fc091248513560bb81c704fa0f1449287350a5e15640804457891e1e7431f445380962e04247879d17ae114c5228b7b044e2c420ebc88f193244e423c81a703ad0b4e0258b8106922ca416981ff06fa0e245c18b3f15ee223ca9881a925ce3a42169c2d308ae15cc5bf445785a6115c5c284d517060d24525879d0c7e28945a9856708c50b4e389845709aa46ac5c282d316fe147c31f471380962e0422b8b8509aa2e0c8d5841d06922ca43138a4b112e2dfc31f89f7144a321c5fc8b531d3e213c2198769167e0c1c0ba8d4d0b4a230a31fcb7f00962e044088a45248616fea248b108a3f012c5c08b83083a0d245948627149627dc5128c8717f22d4c74f84330ed22cfc18381751a9a230c75181a911210b4e0258b8108ae2e1426a8b8323560b4c20e83491652189c93f87df0e3e1b0c40889f913ee282c6438bf91f4a3a7c42784330be62cfc31e830702ea353473181a91d46230a26ac4d50a3e3e8a298cbf316f9147e44792a289ab3e8c232c56d1931118e21a939a88af10741a48b29087e10e4221844122a237f45a9801113be2cfc0258b8106922ca45c181b5127627e46a6835b0412159c229922924d9114e0258b8116fe29145eb881116222dec9218805242d0b4e169845308ae110c2b3801088af115c0158b8500962e04229857316fe115c20e91ab1916147a22bc4530aaa115c232857316f20b940258b8116fe490c40889ff1b721ecc38f8721108a2e0a229c45708ca0b940258b8106922ca4525845316fe118c5bc924310822e0c3908bd313f227fc4fb8a0b125e36e46438bf91f4a1eac3d9843308721c4c2988b3f170a22740f493bf060e27947cd851109a9118e231802b1705118e23182d308ca16fc8a8863e8b7f012c5c0845316fe20bc169841d170a46ac6458b7b0ca251242df48919eba213a2dfcaa716f9114e22b82d308ca10741a48b2906022c4451b85f322a22e14229843316a609944488b790b7e2e0c01d94269123012c5c0834914722ca2229ca3705a645440c5862516ca2e142f983011622115c232841d06922ca40258b8108a622445bc8a3994722e0c520d4d7108928e612d8cc9083d22465c291e72356213c6448890946f118c232863e94572e1451e8b7c8c67225c2b5857100222f446eb844105f218ca511cb790d8e2dea4fac09116f127a6395827c8693012c5c080310691271e6ca8b7c91eb069c6ca40db900a220c06d8e8d11ea239a4cbc8051106288c06d8e8d11eb))) (q (q (ReplayFast.packedGroup 6 0x111405883cd02824e042c28e37023a0f9c169803f0aee0e5402388250b1e3bf408f845908aa42fa22cc71f1a4a512a22ac11f0b1e20943af84e508aa1742222c0b1079a05049c085851c6e057400b817905a6225431d43cd80663b8422294bf079a279a22ad0ad1095111601980b1072a52fc1ebc3271afe279a1eacbdb0b210e560588edd03fe0e521e6c0ad032d0e560588edd00660e541e68ebb015a0f921e6c0b11dba05043fc83270e3a124c2c843a1a3f2242a1cac0b11dba1262149d08b0b3102c601980b107ae0a4ca8786590c863aec09e803f0282347405683cd083a02cc024919b08724bfc802811f22de14bc7264293806602c41eb8ebb07b23b84330858526ee01642a5919b08c60a4c22a878925ca51e2149c0331dc210e42c2919b2356047c058937707ae118ca11803f0aee198475d83d9023a313414984e50a7e18e478585d1129a286ca2540b1806602c47708289072a53842314395872a02c49f682890cc200cc770803f0e3e309c023846308720ffc22d91f908b2542c08f8c151b2a148c3af91eb0f1218f40a3885081f3015c0da40b1816210e408f919b008e118c1ca803f00663aec32f84fb07aa1c7438d88fb0ebe062c3bc85450e3e4b940a38851112a29a2058c0b3009210e41ca919b086e05040588033064e51444f386430cb20e8405d856101f10e868d5803f083a032c2dd916f29363fb472640b180660c6475d83fb25fe4fb405893b2872b00cc2c28ee1254e118a059c0b30c3202cc2a383950742494c02b8445222e0c7c0198585032e1ff2222c547072a0e84059858524a6015c9f5831f034a04f46cf84451e8200422a3c69501660c7c01985850ffa371c929805b08660a648fc854681671dec059456182823392085c661021514d6a2593a6816702cc29a8046816718bc0594425839239241f2922f07fe005a059d51d063e0d4c01980b31c5a464c449842481675474677882f007e047c6a088510bc200cc1cd8cc3086620bc08f8829063e0d4c1dc9447107615e475d8885141220dc1f38e37016648022acc31f11a514d644486bc8a5f0c1c049451f81fe2d7a287c11f1775123e153940b0ff20f72050c599014212ec34093bc88e709f486644538cc2441a20fc72f061a107a04fc09f0a69113e18684ca87b717f43b7884a8697078415e429d90e20a721a4c55b18b90b8621490da84030fec18c834f06960e8c10042dd871e0c5c1b64103820636b2169ce3727020614132c15d002d007621f8877003a06242b1403f807e113a130c3931219096e4378edd0fea26ac0ffc281036b0504a5f86b282670504a5f83da821f0a1c3298754820b0c7c8f4804b8ac20f9201fc04b170206d43af825b16fe04142f9810f170a062c01f888f170646a424782d31ac100fe12d8b7f00962e040878b85036a04142a885f30ebe0d2459491cf0c221e5c3cc803f1096287466c813317a629142df8b788267012c5c0837d070e0e2459f8b1105c22bda01fc265007e46aa087c105036a45443c78b7c820b0d24594804b170204145c2810f03fe0df45c18daf167d043e12d8b7f00962e041308b7b0d9604145c281b50ebe0d245948a4b17ae27e44ff89cf021e2de42c4922719fa0b745be947329f62d9459f816726d613041838133083f15f44b142dd820a2e140da810f16f216240258b8106922ca412d8b7f04c22dec5eb89ff139e220c3af909b167e1d6c65f82dd1706107ca7d82592541107e83a918a85bb2c443f3804b17022f5c4fc89c11c8e27fc6dc892f0d961d7c52587211e2a3b3c3d58de50a1e1e343c782e510e200442528e5d15ed043e0828b852376043a130ca2b020b096c5bf81b50ebe012c5c083491652292c16e89df170646a424782610e421ca43938b7916fa194c20f845308e606a428f852f23f215645bd87890a622cfc183858304fa041474f8a1d127a33646a68a4501ba308c58845838ca605141fa805d19660ce497b86c303aa422c345410584b6277c5c18b7f04c21c845bc8b7d0ca6012c5c082dd020a1b5c7a38b10820b0d240da875f04b6277c5c18b7f04c21c845bc8b7d0ca6107c0258b812352123c22982dd08e61ca4393851f0a5e47e42ac8b7b102227dc64381048ab3123c12d8b7f00962e040da875f06922ca452586cb19162f5c6b08cb302ee27fc4fb83f51b72273c643827d038e24942ac8b3f08521cd41e287b10a6e084c080455984b606a41cc84b11b3504163af87890a622cfc21481048a630e6418f90e88a5f0d240da825b16fe277c8d48b8304c22df43af872116f2194c20f82dd08e606a426ac05b00b2135431c451f85ba277c5c191a904c211cc0d48349036a1d7c12d8b7f0e422de45be8653083e1c9c394862714961b0431c86bf028a130c02d84d58a363f0485f814089874ec42a5447380962e041a48b29036a096c5bf848f16fa1d7c3908b790ca6107c39387290c4e292c57b847307ce47e426184bb0d821a2434181d50d8622d482d44c396f2123c0258b81196612ec8904473869206d412d8b7f091e2df43af872116f2194c20f84531c6e05045e3445380962e0420e846319161e245bd441f891e2dfc0258b811652292c5a994450076289450d881117ae2fac3618b7b025e2cfa170c2291e450b760258b8106922ca438f82611706223c16e82e10712295457b42dd8e3e) (ReplayFast.packedGroup 6 0xcc00a803f104a2ee404780cd02da098c32f80ad0fee072c8d5823f0e32152414942638e2e023438a425b86fa329c59b41cb802a46ac0e5825b011d0976019803f104a2ee48d58bd3134621fc925423f850e216a0b6c015235600fc412816d292a036c0d2c0331e9105b60b68033002a46ac01f8825177251cc01e416d8066005401f8825177206948be89a3173a1c7c0478b4d047e098c008816d06fa0e0c12e416d8066005401f8825177220440198015007e20945dc89f717f227fc0b391ab02da2e9c152c0db007905b601989cf1b7200fc4128b73177220b48d487e7107e1edc1d5895d08620d746168bfb01ba05b45828e2f163d098e00a81cb011e46aca48886910de220c4c7414b82e6052a12ecb37269e2c1211fc083002a072c8d5823f110654aa11fc033002a081601f88251e91072e00a808f087246aa0d7c8071b4506960198015007e20945dc808f2356069440387c5007906960198015007e20945dc808f23560694189924a834b00cc00a803f104a2d343ce8b9d177246a43f38ba7035e069411e83810426135c703922713ee14e4165877117f2276c1af817300e1069600a808f235610740d241af8066005401f882517722e9c5a68d95011e46ac3f38bfb01f62c7a0d2c1a502db00cc01f882502d9069643f86f90271062e019816d80d62ee207dc88108720ffc18084571d96306a066c015011e46ac21c8edc802b02bc0e581a5002a0c9c09e82890cc2033438e875509fa118a066c1a5015e072c09d8015027a0c9c09a8585019a1c0c2ea91eb1c6e0ad403e40cd8cc24f34615805d002242d47724015815e00540668bbc802b00cc2e080af039606940b682050b1613fc32f801b027604d43f188231772303c1e7871f1b2a268c8be80fb13f227fc4e089cf0cda128c2508ed5097a00544f78287296e2e9a07dc033015e072c0d2816d177204d41e78d9522fa006c60780fb09fe197c09d8811035e0ddc02d8281279e15440c58015225a4edca5b836b22de0df4a3e4205973a208c08641af815e072c0d2813500ba0f3c292950c834b06bc05781cb064e06949f6858d186506960d280af039647e427b8c4d06cd069605781cb064e081427e870d0e221c0c1f29285034a0042102c5d9015e072c8e38366835f13fc2c585da831f204418f92b682db04ec09a858b09fe197c81394831a4e01747c5801081f700cc05781cb027a0f3c0c7871f181e04ec2c687e3177203ec8c8924b012a30e4903951f044a010c1ce8204829f20a42e8411f82da2c1207fc033175903c63298f3b098502de1f381d524cd02c611f81ae80f717d423f404791162e1a019c0470162047c03d80332956371c1d883a70ba500ce0588033200a053c4de8e4c816300cc802807b01fe21f487f8ddf1d26198c1bb8b2716de2c3c5b48a8b04c501262fd889e808f02c403d80472956372c6e3887d07620e9ca99404780664014078839b07620e9c1d98049008a1bcc12e88190d860a9405b8b8d17122c4c5c391bd16562be45c581e12282466c6678046854b00cc80280f1073601ec1d3915707660ec407f938b023d097603d80ff112a21f400f40f1806628346ef881d1926225442840b18066189c152839b200a27545068dc7247a53dc40f8047023e1b0c058803f04ba03c415d88ea84bb48f41cd8033141a371ca7b811f008e40142d9948081630e6c0198a0d00f603fc4ea8dc729ee31ac00f8317103e4c6412e80b1131e3ae419081c108b6354a15dc0470a1a0de403d80ff0af2178415d87610ece295c5ca872111923eb45048a1b125633cc2e586f5024e0f04383915485770de46aa83ad143a286c39087290e4e27344a68a53172a4dac6e2850d06f201ec07f85790bc223ca152c50d06f201ec07f8049054a2afc08f8423109e286c50580331a1a224c87094db008e2afc313807b146a1bfca319277006a4c641f38c7d007d0a963a082a523364cca152c033200a0114024807b01fe0c3c3138379008e0a9437982bb015e00fc87f85790bc22a5c50788db0b664cd43228afc8577011c03d80ff023e526c07282bb0ca90a9603d80ff1b96371c43e82a486f301ec07f880d105a20ac1bc40038c92000a1bcc03f015e143a160c0af007d02ce3fc869881630c5c0198a191286412203dc5bb058202c422a8b6d17160b04a37804708b202c48ff8395023e153c9d38a1b141601ec7338033088a17a42f0803f016616cca318afe816751bc02380b123fe0e541608459023e153c9d38a1b141601ec0f48a1d127a24c43a080b300920c1c6fc875311d6236c1e683790afa15eca4d8c6d01ca0b641af820b09951116160946f008e02c48ff8459023e153c89d883a8583278c03d832b0162476c01f80b11a1600cc1ca86a500f602dc08f80b300920c1c05891ff058237e446d8a1d200a20bc46593a680f701ec05889d7166101ee03d80b10dc101ee058844500f62cc2222c445072a02c422c8b6d17160e9c9a787bd192112360e187c888b30e54058887d0872246a22ac0b1175511160588b30872b02446ee86e929560e54a8380b10dce11142c29253146a312402d8057008a3dbc9f592de888b372ca5580470a9e02c48ff887d023e3b3441d43cd8b0a00cc4f590e0872b00cc7ba8394875b17dc7d68f60872b0eb41ca80b1134d0e560588b8a85a7123426540b1a336)) (q (ReplayFast.packedGroup 6 0x19448758689092a02e209bc04b063e11244038375015a392463482d71cd21234869900a815b0c7c224880700960dd405681c905ae0f4ca2b40ad900e0c7c224804b06de0dd4056817b056a1d642928137132208a40e0816d1a6104de057831f0892201c05683e518a6023c0ae801901721ff4403831f02f602bc224808f07ca057400c80b9031e012c1b78375219e11ac6bc81372781063e33b87fc82f7012c0bd818f0383201c18f844906de0dd4355846b035d063e02580ad063e1124403817b21a60f941b78375015e314c04782350106063a0bdc80700965374056831f08920f94403804b06de0dd409b817b18a6063e23591c282f70c7c224880700960dbc4c8865102da1a1209bc449063e201c05780810106023c11a87910ca252d43e540ad863e11241f2815d00961d24056813682db0d144dd4137900e04e418f844906ea05b409b82df131e1f2a0b6c807063e11241f28375015e195c0e0808f030a412c3424137900e08d43be8ceb0db21f2c2a691b7239502b6019880702720c7c224836f073a2a4a025c449063e02bc056804b07b902b6057831f089202b409582db0f96263c05680af063e112409582db110606ba095d457051a015c89440ad88920c7c05780f1050602b2078d22f011d02b605680c1a2a2426a056c31f089202bc212911900660e64549408f87ba09941f24015802a51940579282802b005401f882501e2023c05691ab29f6113409580c10d7e2e72078c033002a00fc4128b73011e46ac05694fb089a03c49c08bb90b6a158458240f1806600540478327007e20948d580ad0f0e53ec226812b01822e74a4a8bb9030a06040968179026e03c485f851b02da215431e924a82db00cc00a91ab015a1e34047803f104a1e1ca7d844d025603045ce9495217e422c71b83e7174e2ee43bb89a30d961a240ea81c103ea0dd46f7412b8fe21fdc330865f026e0f5a060c0330cca005401f8825235602b43c38ba717721ddc4d186cb011e53ec22681670ebe299c060871f0e0a51e40b683dd245e0f9415a818502f2017411f8523169a05ec0c78b730256081400584c103960974320803c83971f8c4fc89ff1382273c33790f903aa1a5a0c7c015011e46ac05694fb089a0304382816d07ba1ddc3329479056a017438181ca82db00cc05687030e3e05b400a803f104a46ac3c38ba717721ddc4d186cb011e1f8c0c7899913f203362518ade8183005404791ab015a53ec22680c11c6e03340c5c3270d25033601980c1002a46ac05687770f0e19940b680cd0e0208f404794fb089a062c1ee82810e220b2a0c5c015007e20948d580ad29f61fd4746818a839705b414940c182da03340198015007e20948d580ad0396096c1f387770f0e1994380823d13462e9ca7d81670ebe2ee4533808f23f20fec2828b3702561b2c3f38811244e06f470589ff042e03040f18db9139e0a7212dc015007e20940478b4d063e0c4a0e5c033002a46ac05687770f0e1994380808f29f6113401f882502f62d3418f880721a6060412d417b80660aec5dc416d8066199400a803f104a46ac0568787174e2ee43bb89a30d96023ca7d844d0ebe12f49d289cf13fe063c0bd816d04b606041ae416d8066005401f8825235602b43c38ba717721ddc4d186cb0cca1d7c25e816c831f00cc00a803f104a46ac0568787174e2ee43bb89a30d96023c18c818e82f700548d5808f015a53ec226803f104a1e1c5d384bd1cde0f7c0c08179047e2d34102803317720df41c18b3724a22c12066c0152356023c05694fb089a0334193817b1c6e1a4a0bdc033019a05ec00a808f064e00fc41291ab015a1e1c5d394fb089a2ee40e5835d847e2d3415dc37d07f62cda0e5c0cd002a023c19391ab015a1e34a7d8313039604dc09690bf0986422c28d84d88397005404791ab015a53ec2269381013204ae0198015007e20948d580ad0f0e2e9c5dc877713461b2ca7d81670ebe299c5b98c83025505ee0198015011e0c9c01f8825235602b45dc94fb245e0a248b9811e82571d6c09540cd8066005401f8825235602b43c38ba717721ddc4d1808f0ebe1f8c066871b25ee072c16583d306260aec65f818b002a46ac056808f29f603340c4817b23f23a3444187f30a42128215dc0152356023c05694fb089a0d740c6816105750d760198015007e20948d580ad177253ec30b803c8627005401f8825235602b43c38ba7011e53ec2268b4d047e00cc00a91ab007e20945a680ad17720c4ca7d425b8066005401f8825235602b45dc808f29f611341bb825b169a201c1b7831381e6047a12dc03304b62ee2165c015235602b404794fb089a0f7c09682bb80ba0a4e2548587094108fe019875f1772201c1b7837506ee4fc2102c033002a00fc4128b730cca46ac0568787174e2ee43bb89a30d961d7c9d289cf13fe16c412e863b0e11072e0668015011e12ac4cc416d99064e92066c0330cca005401f8825235602b43c38ba717721ddc4d186cb011e53ec22681670f1a1d7c53387e70fca1c44845849f019a0f741f08c691f0e1fd418c811d169a21ac59b8b7306fa097491389ff1406085410b89cf274a04ac42b8c1f11a1033627a801523f2023a056c033002a46ac04781cb02da02b432f8717050e454410240ad806602b40e58015007e20945dc808f23560c9c80e885a815b) (ReplayFast.packedGroup 6 0x144c9a984610a960e741e688050f2247d22a5c6c3088245448bc88830f0615ac52787de8a2711048a88512868f11840e1854f22a20d1c9a94513a2f2159c8bf44618aa20b045938b2314762ccc2a9854b0a26005420e843922f2455c2948461165e158651e8b308aa720440e14551815e2cc22a7c3611106110417a83b28a9721dc7808b308a27144c83a8b308a272c9c441854b0a2621b45988d4f29f5152e5918883038628ec584854b10da1d7c107887b165d152e58483611646220c8a8854b165e419c598454b802a27dc5fc81c31476084c1078b310ebe1d8c3df9491164a2ff453d807781d201da289d15103860bd428983af2645144e8a884411106070c23f81a926450ece1bb8f8f26a50bf61958389076600ec58240b38ca202ca0f5c7ab0a261ec2089c0390992010c2b994b905fa09a415981eb0fb6032c089878089b327bc6b894d885df282488641018a421512027c10105dd0136027804c80070494001420d8d920832168c38f05a100061858000820b1fb4082441788661362131c45304c5028620b80a0876b1fe41da45478b82189200bc5c1002d00662e080188a031704280403f8bb600fa2a2c5d5007d15062eb803e827b04f401f44f989f200fa09ac135007d04ee09d803e8a73184c01f45318c1e00fa27ec4fd007d13fe27f803e89ef13dc01f452f8b1a00fa290c585007d146e41780151ccd14364178015106d0a56417801511390136026829487ab161c1ea420d801a0832168c31705a1000600088a2820b1f9c082425f86fa097a030c46b00c113d684988b889b30e646cd44c5904a206a261c825298d12b69ee886489531bf42b244a187de1bea07bc3a301ed127e1dc8a9680d31b8c0344485872e121224cc3991e4112563e081ca8927481c0e5448d812224e21b8c0d106e10ab644182ac8917105468d40ef8dd603ba1dac651126d079601181e4864b0c941da446daa6214c21cfc6e3073d04be375812e88b3220469544518632114222bc31f23d111564419524889319445144445911e199a212c87529c910564408d2c85e710d417944078cb252da046c28901190f5e401818087a7444c0c7419b815e066a1e7c6511be50f36a6181c2876f45f40e543b38bde147a1d8d2fb03010eb695d850e875738d40e543a79dda143a1cecbc903850e6e2a98230872b12b44c343818d4643221bac78106e90de62ee803e86eb1b941148809242e33dc17bc7f905ed0dbe365869c86d320ac42740659d86019450d4033806618a21b0c03306c10d9e019861a86bb00cc2a04313806625fa16dc03312cd0b3e01982ce802700cc009429f80660a7a0cdc03303350b5e01990c4859700cc42e42bb8066131214ec03323ed0a4e01992ce851b00cc976428380664b4a132c033224900b6019802c820f00cc083425d80663aba12dc033151d08fe0198a92846f00cc79b423180662c72115c033171d08160198a6283f700cc5a541d180662eca0e6c0331131072e0198bb8839300cc5b841c380662cd20e0c033160506be019880a831f00cc5d2418180662e6a0bdc0330e0105b60198bc482b7164425191c8820b17242e7817122d503ee59b85e1165503c60198623152502be0198105030200540788777015e00fc0b68bb9173641040bd8b4b16e22e942bc8645031e1c7c6ca81af02b603ec59a8b1d0d923f720d7c0331e0a0b3c8aa418f806604140c0816d173605ec5d28645015e00fc5b8857901e21ddc8208881002a06bc167818f11f2122c48f812b09ca15a49f484070e32540c00841af806604140c0816d173605ec5d28645015e00fc5b8857901e215043bb904116962ee47828015159e056c3f88b350e2a0c1c27288f9123e17220c7c033020a06040b68b9b02f62e9432280af007e2dc42bc87772082220400a80f1059e23e448f812b09ca101c4c78d8a830321cc876415b8eee2b3c3f894ad08723b740828ca70402098c0ad8d9482f722040788777100a266c4588d590c3d05b601e80f190fe1ddc47380f110c62354a62413796ae2bec5a18b15061e254a078c87f0eee239c3f880f117e254ac31a82f903f611f409b8e6d081e00cc0ae930f076d057643f8414826f21fc3bb952b17e2185406d80f1015e268439b870b0a02258400d8415046d0416082887f0eee1ccc236410580660414549412b806602bc01f8b710af2150400a8bb91e0a1722082c733046503c643f8368815b1baca59408f8096112418f8807015e023c03f80ad06ea08ac16b823107ba0f94608815d003102b604780af0106112408282db0f96263c441807f0106112418f80af035e470c16d8104811f023c05681af1b0a06248a8927a815b0c7c0578449011e02b4212911919960c7c0578449011e02b4212880701e207443fe812b03860604894928f00b2056c8ee87d5026e1f2c8a88139807a03fa09bc04b0f064a2c07f8df916322e5c2578b30825711244039103073a03fc05cce1b005102b6a2b812b0ae9023e047880729b9023e0198807063e11241ba808f0ffa073411a86af0f9645446bc8a92811f00cc403831f08920dbc1bb83750412012c057803f015a08d40e4808f07ca314c0c281390f961d7c5d68df909ae474c4fc89ff1416273c34e8ba70c5a2e22056c44913220502025c449063e201c0258375015a39246348cf505ae39a42468137046a))))) (q (q (q (ReplayFast.packedGroup 6 0x49aa0d8c7f90cbe04f41f1411180b601641b081110dd606c42a9836102221bac2b28059008601844d28032822300e42a9805f08ca0d7401c856506c2017c08886f710ee165c60c829e8b2f15dc66d446f9af65022088c05b00b211bc0888653006511be2b2805b06c2154c02f804306ee43bc23788428acb3c040194465911e538c2328e90850b01ac27b91a5007e15140c282848aab13f423144eb8e8e13ac26544df884635a2268c6bf0a42447c2b243958ca606a40f7846306c60ff47e94363835209ac27b91f9018e0172135cd27217e004429785390a8907be27e90bf0835058e834865908a61c5427e84ff09ee118c00891f9031503be3b48926810b27447308927109501ae32c878909a100e608d837d03de2c941b080390aaa0f9c2a9837700861bac0358b2b035238bc0778163012e48b41f0808504d6088c2cb91730956137a0b1c043230e025a077c1a907290206077808102c507be08d830f06fa080c59c842303de2cdc00a803900be173c74f8ec30ebe2cc42f98659164e0d8c82689490a42150443087168b9f28741b1c93d0aa6046c1be806b165606a4187836104062ce4211803906ee010c717809701ba06241b18209115901ae1b0823d0c4e01aa01cc11b06fa080c01c85c703de45ba2e3d44906c1155601e85c70b9e15543af836102360df41018b3900be154c1bb81a923063f9c02181f90baf38bc04b8189030e38e402e867900c23f4a2e3c3610dfa155408d837d06c2080c59c86eb1fcd05c60b8845f1186049c2e3870711b5173e2aa836102360df41018b390b9e1bc436f8fe68b9f155408d837d04062ce42e780911fcd173e02f83610aaa1d7c18087d9112e173a2aac80f06c208f4035803913da07bc1b0811b06fa2cdc00a855306ee06a40218e2f28920ec43908e21012e155435c40398072173e1b0823d00d501d60eb807483df0d842a9823d00d6223c33c405f8aa60d841bb81ef00be0c0413745bf815e03fa137c0430dfa43bc159826e8aa7046c9a9855303850a160088285080d16ee07480e7002511d63b482ea823318042bc81cb002a07444198d9122aa1314504875f0ed21d9c32384e5190e29cc7068505118d017e019805f242216ec1bb836103de017c08c822b0582046c0e1830703a20ec438f80150396232450485cf03860c1c00a81cb058208ac2f085bf119228240218475033a53ec495801505820724095857909ca23643218645140e063c37590ee8b9f0b040218c230392025c2bc84430312236490c8645031d16fe16082db031e19141bdd15506ab15e40e44119808606a4441811880bf0d842dd81ef06ee017c0b290750b7e0a720b2c1a906f61d4a02fc03306c2046c0f783b10b760eb40b2805e866f19143b08f6280bf08ac02181c3060e0744102871f06ee00540e58753053a1bac32c81c906ba0cdc1aa8a1b10960d5c679875f0a3e107476e805f04de0bec3ae85230b9d0d564e08a0b12c6272441a93dd0a3615ec02a833512da129c339433786ba0724315822b060e08141bb87e90c8e19241aa8a0b1f5a272441a93dd0a360b6419b8521099605fc2a080e70bab047405443558fd2262c50d8cc71cc233cc55b840b06aa174e4b98243848616ba2e7c52509c517064e08a0b116d16ee0f7811b06c20ddc1be82030b7645bc01e85bf808606a47178097230e0624375863b0c7201842b68fd30eb916ee2dd803286f7223c1bd87570a46144a2ddc36102cb07e45f940c7826a4fb40b2852f018e15a627f803e872b010c73e8c23102e02ac26383948a7b1d240d183ff0f9d0dee17d82b527a107be08d836103de070c1bd849d038107be29e81ef26a514f679d803289a313f438a441b8a5e0f0e27e83b38a62151216fc3fd07fe3f0211dc4f70a890466335811883df07e41b041d7849a1bf418082df145a1dfc07741638dfa0c0404185692a5e28b208dc1fb26a600f41b0804303f60ddc0d485bb02360f0c2b681d703de2d3c44183b308f60bec0b191f9083507be423823b03f600e41b08377078616ec2b681d7008606a408d8d2909a214f4a3e86f7072a09ac0f780aa8a7b010c69481a9012e062445644d186c2010c1bb81a903f616ec2b6811b09a20aac06a805c84770d841bb81fb0b76159c0d485bf0a7a165c794823a8a7b0d8402181fb0b76159c1bb81a90b7e004429e86eb0446137c25580628a7b0d840fd85bb06ee06a401c83c30ada075c29e85bf808616fa2ddd35306c20ddc2dd45bf80fe025a2ddc0431a5206a4a078cb68a7b08ec29e947c8b2f06a40218223098e018c04b4513911e19021e1c37706c2010c0d4938f1a5100e69a983610a26277401c83c30499163e09a803e8b1b1b3436582308b1714845e3458989a603fa2c3c32b070e0e6a081cbab02062d6a2c2c1c907122bd22c1cfb7176d15d623183de8acb04f42a045638ad614c431e4561827614e41ef87fb0a81154e1bd81c08aa3084c5e040a181ae02822a7c13d007d032600c80170191152e1c281c088c31514988803e879b3e346fa93850a810e4e3a382d88167197432d831707264e7462780b2868f2614a3586b684b71a0c34486f71409080e12d820328e62cc2101c34704060574584420383860f341a3851308c2220c3678b2f0ae6080c8a891328a274d4c7c28360868f0d1c2b0839c879b070c220844322f2) (q (ReplayFast.packedGroup 6 0xdc0e0835d00c60284045874d00f6143c13d851f009a07ec7618a1d127a00742118231059e0dfc61681c881431d34155408b81fe1d3403d4063807a0c4c01e804d003a04e40458f010506100460c8bf30e8608fc0da80f901aa068c71b922d0229013601e804d00f60c4c03183170822494411f406380f603fc03d801d050610042198e370a25007600e8445007a0074026c08b01fd007600e807b0c2603fa00ec07b0142013428788770039013603d80ff00f60744031818f0ec2211c050816d0302081411e907504560d7409885650a3e20ac4258a1d143e270c4e68db921f2082411d871f17e620fc0a28645009a14b4336423b8aca166406885211e02210c64c8e0909ee08ec25a85270fe2150c88e413180f641d4115818100c605b40e8818f0ec2028432281c90af220a4a6c8e3f09b2287450d8a1f0412130425f89c3129a36e47d88963039215e483a835d072e0c1409881c308223bdc4d24131860a0814184800f089e147c0ea897b080210cc08581311085028603d80a101fd0aae03d8312814301ec05092110a1d028603d818100c607ec0c781c903a241d41ae80a10c4607e40e183070556159417842ab8af220a419b40a1a0ea08fa031c07b01fe1bac03d842904561964780823f0c460ebc02180a103f201847b78bf300ba12ac79982fb27a60aac03184e10d6a093a21ec1a1087a11fa291c46308f910a683a807b01fd0966383827d017e078c19e407b80f643f4015c259005600f212cc07b007a036c12c817b10ee31c44208c99085214942919390884b37e42578b1884b301ec43b8259003b10fc403801d018210947468dcd0c2b3e84a759440803b36bc4038877087e21a400e9211269900761cb8daf0452007212cc07b2422185412c92a122ae37e40b68033058220443e689f88c2b0a9403d46138ca61cec7a346118dd61022307d53121d10f3606e820921110bc61e682f08beb4de459845998a4212ac27f84610b3117761d68541027600422b2c4010bba26942b2852e8bbb100442189a50b1e13fc27e870b064e118c7e3407b80f600f205dced3017514ee290853a82cb1fd419384c717c101ee83a8bb1005641d42fa888f0bba059426981a90732295432085432a62151c03f807a8bfb4c741cd416589a6223c0b2883c8beb41d444785f50bba22cc47485fc8beb0d9c44785dd116617d450e8cd924c2204420880351de917f601985f5143a336433c84468bf72d245998ba3060e3c5a2facf5f119917be0e2812f240654540cb45dd911e22cc83a8521107a00ac42082b52852326423091c08bb70854a8c41839eee060c4b14025804a00840118087147517660ba8f9b104d175e09d85390a81173e00b93808a6720a430285330b9115be32c88090dd608a45f6952083d707ac2b7441f8b52107a2e3c13500b9165e29c801082632fcc61383df023a04c484385d08adf1d443d84565826a4fb22a9c2890315113e185844e87d70c243a3881312320fac16c44fb89f6106229dc4ff0831144e18f87d30369107e4b8841e8a07002c24487a68a0313dc01f805f80be04ec49f44f9a0a62b0c9f144479dfe2f4c1eb418d888e0632238c471209a20a46458b6a81472ce40518b2681f326949f680f888b7077c70e43cd8a420f3422d8594891f2bd48268b0688e32edc8268b6e879b14841e6859488df441433a446b9aba243a1e6c52108c20f342c843b389f20eca232c4cf00b9116e27b846086e73aec9d9834e86431fcc0a0837304420c821e0c1a90c9d09964e18cd911b619bc1978810818b08bc190409f813e03120cad225018104463f683c10b950286050874d00b203fc11b89a517e6484422d846b08e2100428781c90506147c0ca811103f619ec32a4195847a1964346805b1012099488190ab06e1028602d80a108220e9406b81951d5910a644781a90a26148c41e44198956233a1f1c03f18860f821d8c32913510eb627e854486c3006c76f8c4d00b21402133c6fd04cd093618e841900f1087e3fc86610cbe43d20ebc7fb0832050208dc4f70e35025e1318bee80eb0fec035906908c6004409d8d9680bf04d410b8edf027900e63af81d110421d840b1818e80670ddc1b0811b0aa6017c01c81c3012e0c040eb82c1075a0ec41ae94490086020437e824d145a44c403a90ef08de087c44682b10396019428f848f00650ec604b805f22f60d820ebc039012e075c0e5808b0065075e1b08097060200e402f85530762147c04086fd03ae093451687db1af6087c2b780ff23f2123a1d8c0390392046c0e180970b7e0eb43008064842f13fc32f8714837f10a43b6821713a5062610a81be830f19746e1417f807645da04bc039012e143c2a98361289205fc441867882ff00e404b850f058204440e5822b03a2046c0e1830700be0ec439088c9141224ac16081cb0456178400a837b025603fc32284e51ade063a08bc1f90dd6010c0d485d6812f00cc04b85f30072154c1b081c906ba1804717922d0a42150204bc0390222211c2a9836100860ddc08b81a91c5e025c0c381890a7618e42b685c7053a1bac0308fd30a05045e01c81c90222072c0e888470aa60d84021811b03860c1c02f8377045612741d8829d0e421bac83d865902fe045c6f381191b2228243af8c8702c63b0c28f41178bc214840358541022e0042088c05f0222) (ReplayFast.packedGroup 6 0x9401e88110d861bb42238117875e07e47178043022e41ec07989b7002105560aa8049004a00f44fc803b0dda2d748378eff075e045a10ec6e50e3e31d43ba918282ab0094103801d02aa2ed2103c01d0dda2ed20aac01d01024e0a012c02502a30d045cc4025804a05420a9c7eb094647bc1364151976e10447ac40a18b622e4a012c049004a02841ba80150d1a36342f0809d052e2c4a04ec0151b1a179c40889f91382424c2f28a0b13920b644b58323125224240e3827d13ee2fe464389ff1222253449781e1095e087415e87e90fc24efc68a845f013a18148048d6081430074012804907562c7c9828493102211bc3f487eb175e192432389f9094609b44a68c7302a6007405e83ab102227dc64389f9128e2c7c0a880a082a7005400e85150a1203ea0a8c01d075620444ff8911163e0a3c1f48fe5040e2d84104810b078d028600e801502a6299c19181c7123a255423383f9013a532c1e4884d058a09ca02fc01d14ce01cc02f4025802a01243468375102205544fc89ff13ee28044e08a0b125e24446438bf9137200940a8872d0e563994050827d04962c2c9df845f19c6181414b8b130bc218c42db84e684970054396881113f2282c732872b064624a417682d912d6242413e89f717f2321c4ff89111382078410e824b1c164efc105883108be1d1c30287ac82a3005400e881113f22704497802513ee2fe4643868d260a2d3418393bf02a2007c5c8889b0bee145c28c8dc90f590dd61b38341882200f20aac01506a60124346881113f227fc4fb89c1141624bc4888c87004a0554732872d0e5600ec19182d9121224a44af89db12d6087414b8b130bee32941ed8ccc852f104458d421d83c20af4176824b043a003432484e882ab00740d28151803a10445da40fb8b861722039c15502ae0d0202fc3b10be1012600e868d166e28ec5968b3900922c8c02f823d02a2005410d82950e422f4c4fc8a0b106a055c4fb8c8721be2fe44ff8db9128e270436880730bd2398407d8305053625a470e421b802a0a543908bd313f2282c41a81570da2355c2f280fb002a0a542f28bd313ee321c86f8bf913fe36e44fc894d0e421b4414d82971abe1eac3f487eb0c8e05d4182840b12ca1c1c48384ed0f6a0d6c1af88491e69044e2b985210dca010c08984e3096a4dba0a8cb3300be02049a3407b8ad6069c03d40fb802a20444fb8bf9190e27e44e0827d10b22414187842315a63e6c188821a80bf01245918b2d00be005400e8b37052a2c243a289f914161c8441a815714762ce423d89f7190e437c5fc89ff1b72251c4e086d500e6189c2f48fb31cc2007c205885912d60a6c70e4073802a055c39084290fd619240ba830511da245c4a889790bda014c13983f7084601cc7ab405f803a005402f852116662cb4584874513ee321c4ff891113f2282c36a804916462ce451d8b370d1a03ec6c6883507ce055c0a8801f16562c942f48e6110b20a6c15e8b31104e1dd420e81631b2a04d42c7870b07c1054600e8015166e2cb43a289f9141620d41f386d51b1a2ccc4fb8bf9190e270451d868d0c4e225c21487eb166205d47cd8775104e10742118b2502c638dc2b08d95083600440d3899481f7007400a8b3317f2321c5918b370d1a1c7c63a877502c62c948ab84230bb1017e00a801d16662cb458486d5166e03ec02f8d8c81f7007400a8b2d16121d1450089b913ee321c36a804916462ce451d8b3718ea1cac07d8cb306ea007c59587af0bee39840a88fb909e10dd659987750e3e225c1ba40fb803a2ccc02fc41101f5012600e8b39165a2cdc02f829517a627e44fb89c11416321c25584cd003a005459b8721106a1b4451d906f164a318c27080491f6612b41b444e1803a2cdc3908a3b0852190c09744cd803a28ec59b87a520de2c92255cb3900be2cb45848b31003a2cdc51d847b091314840e288d288f7005414a872117a627e4505883502ae1b446ab87a51192179442c8bd313fe36e44fc89c10da20ba467687b2888b16d4020405f96662cb413d8b090daa007400a881113f2282c5998b37088a2cac8b8831f086611ec41a8e4307ce0f7c09a805f166111ee00e8015166e1c7c63a86590eea058c13180fb280a4802222c411166510a60ab866f23420a6c36044118dc64c3c99780450f020e7c714840185f200421bac5730dc61f5a1b8ca3d01fd0d2e1cb856f01fd0c4e1f981e319510c1600a845f01de338c78a42f7803a00540e5872125c620d428f83e701fe15642978e37051211ac90642f198ae1e52155c01500de42cc0f5423b802a1332114c3770066161c1c48809025e08a42b7865d0cb60dc457f408184f608ec040427b872e0bdc097426f8eea058a12fd17b04770c041d7826e846f0fcc0f18d62837b00543b693da834716d40008878834300544b88ae7141627249d7803b129a1804732904d038e229c3d38467091245820ccc01507ea32cc0aa81bc826302bc5d04115815e2eba07cc13500bf365402f40d5912e45ec180802f0e3e36543af893f03321712050c01504be0d2c585408b805608c203dc3ff0a45018e44b87750cb21b8c2b98e290fa22a8c17c805d034e49542b18596809b00745d7402b912e0c041cb843d06e9005600a801d803a223c688801d111e08dc3a6802a806f118c00881a108f50076031874d00f6))) (q (q (ReplayFast.packedGroup 6 0x1ac02f8025013a135c4fc89c117522c840f08ccf176e474c01d8b631a4627fc488815116ea00544e081e1199e282c80389c91cca09f445d8925088a094a04ec01d004a189c8e9805f00d603ec26b89f91382282c4978d23013a066c3158b1b13ee262464389ff139e393400a86452052270469181530a42078445f419b802a27245d18b17052a0784803807302261b0204ec0250139058e44b893f0fae1f642b58400813b00548e984d713f2270469189f71312321c4ff89cf122200ec04e86452052058c5868b0f02a605420b1c01509ae27e48e989ff122227dc64389c11a46027432289cf2052066c00a89c103c240b425193af141627244a681631cca08ec0e382d90c0e25bc4b5884f041a31440b787470ba1066e4fc89c103c240b425191d31a4627dc4c48c8713fe273c0a981638a4216420a9c0150c8a15e44b1830d034102763ce803b162e2d640f082bd02a2092c04e4151912e14842eb9039212a14c431a801081f70074012916f164e4c3c99140b1802a15ec2be850720721bd4656406b80be00945988c750849017e00e8015004a2e9c3228bbd163e2cdc8e984d713fe27dc4e78c87037a40a402f8bb500ce18346458cbf1ac205dc454405f803a2dcc98794d48093078470e4025807a036c00e80150d1a0124012805f177a2e7c3688721052a2f4c4fc89ff13ee2704505803b1b722fe40f4883516c60fd403585110a2a401c8d08f150f6619d459087eb057e02c483782eb169e248c1ad8e7f12ae05cc218406b802a00745de8bd313f200ec5b18a0b03d227dc5fc89ff1b72270453586d10e421a340358b2120de2d3c18380eb81d627143d540eb8646276c73188711c961dca035cfa702a612ba02fc03d01d6017c012879d02a20a3c03586c302c603ec5ab4163803a14ec32c85210bae058c8ce824f28f20e3440a859514e60ad414082af056613e427e826881f700943ce80eb01f6012401d89f9033501ae00a828f14a6054402f862701d608f407d8521004a012440889f913fe27dc505803b1b72321c5fc81e916ae175c035871f1b1a20d41fa906f118a2d0ca4f8d7d040e1eca147c01d002a017c0a886590c4e03ac11e80fb004a1e7402486d10e420a545e989f913fe27dc4e08a0b1b72321c5fc944d03d220d421483f51002231428285151e2a1ecc33a875f0ed21d9c172804f03aa29cc49184ff09fa0f143f08167277e0264008939905c610ec7a541518092009402f80fb01d6189c5cb801d002a1e74945823d0da20a545e989f913fe27dc4e08a0b007636e46438bf9289a07a494d842910021fac2888f150f660544103c7690ece013c0ba89fa81d700f400e80fb00be1484012879d0092189c103865901d613fc1d98545007e14e48ce80110e2a1c74a3c8287222903ae00a801d0cb2189c15d881113f2282c0f4879d01d60a5c5298b570bae0c9c8ce806b0e3e363441a88010a0a0a3a14bc015003a196431382bb102227e450581e913821e740758721052a424c41a88010a0a14448038d7d161a1d7c0b18327051f29cc3ae84fd08c64a72103c01d002a0aec40889f9141607a44e0879d25164a6c3ff944d1002145456341a5803a069207dc01d16e6007407d867e82ab00745b940fb803a03ec02f8025173a2f4c4fb8bf90f3a013400e853b0cb21bac290812f022e4bcc984841d0bae0c9c0b1929d2a4e093a07dc01d00be00945ce8bd313f227043ce83b70a42012496585d7175e01ac38f801d163e03ec5ce405f80be00f20a8cb5b20de2d1a08fc0150e4e17946c6405f80920094313811f0226017c37581171005044e3688112823f007402f86eb022e047a02fc627004a1e7402482bb01d6017c0898b15002a2d5c529881113f2282c0f48e6513ee2fe464389ff1b72355c3138b9702a2363441a85e507ce09f44c1855d1afa1ecc07782e5277e2d0c219904707ad054600a865914a61e7438f872720d2071c13e89830aba3d441e28167277e46740088b43226e098c2798dba8227005440889f9141607a473289ff1b7227046ab8721052a424c2f2832304fa0b64494898312d6157470e8f150f66078423a405f803a2e7401282bb102227e44e08049163e4c144a6892f0f3a03ac02f80fb8926054c7d3405f802a007453386270e461c9444d805f0fd61fb40078671090e03ea012c151176e055400a801d02a2044c5c98a6b173e2edc5de802500922c841d392c303c21d144fc89c11416272428d900705b225ac1378e1c822700940a88bb716ea081c089908c840f05442088bb680d701ac9f3415182a2081c5cc86ed0079081e0a880250092081c01e426d802a108c5698cd10622214a103c015003a1bb452f82070c4e14845b7819b13f227dc505803b190e2fe44e48b5d20de09b45a48de7106a0c1c7cd93bf07ce2004282828f0d86045c5808c2d083a15845d5865902c646740b2929d0eb90a3e00a801d141627243138a5f00762d741368de7106a200428283e713821a342148bab104e190c0b1841d28f21d742b08e3707c60aa48ce813d09fe1c720cdc811088e1b0c08b415183360542137c71f04de31d2136c71f02c631d20cdc03d0822007400a80250c4e14840248367176a297ca068b1b102207844fc89c1141624bc4e490071756058c38f8de700e61b020b1c16320d2467429c85dc82ab066c5d8402582aa) (ReplayFast.packedGroup 6 0x15a600e948882570074095408f803a023a025c01d009514d600a85348abf00542af452b802a14aa2b2c015110d158600a8cc68ab3005442f4555803a51e22a1c0150bbd14de00a87fe8a5f00546c6404f802a013a296c0151915149600a8f9a8a4700549df4519802a319a28bc0152051144e00a91108a2300743064339802a0ce2285c0151155140600a88a489f300547ee44f3803a526a278c01d270513a600a8f76837300540dc42d7803a0b5a273c0150a6d138e00a8fb889c3007472644cd803a4a32257c01d263d12ae00e93a4892b007424a44a7803a511a24bc01d28f9124e00e916e88eb0054a25446f802a29ea223c015274d0a7600e829c852700541494445803a4a2a21dc0151ac1109600e9308883f00547a6441b802a4a6a200c01d25990fe600a882687ef00543e343e9802a45821f1c01522a90f8600a8da687b700548594175802a05d20b5c01502d507a600a81e8879300547e643c7802a41621e0c01514b10ede00a89c88763005428543ab802a2ffa1d3c01d092d0e8600e8a728727005446b4375802a23e21a0c01511b50cce00a87ee8663005446c4325802a258a188c0151c190c0e00a8cf285db007453342e3802a212a165c01510990afe00a85ca857b00542e442b5802a1742159c015109d073600e81cc855f00745a641cb803a072a154c01d166d0a6e00e8b04852f00745da428f803a2e9a135c01d172109a600e8bbc84bf00541e44253803a2e72123c01d0ea5081e00a883282d3005441a4149803a2c7a082c01d16c103ee00a85f7190e213c495872b0e5a178402a815312fa117c730816f01f6221a043c015065223c416c85f70c8a021c4d989cb143640a40de884f08e605a422f4087802a25ac32289c1010e3ddc4b184a728261d1a043c94d125e270408283330662314404340c3803a005432281c30396081428f830900760fb44e58a1b205206f472f840b00e2117c470891d0186081c41a82cb1ac6283c504824111b6251490e814927ed081e00a83ed06121cb40a9851b0bd628241238339128a05249ef40c3803a00540e581c30a3e0fb410280c302a620d41658d63141e02fc0f189c309e9054e39689e8818700541f683090bd6030c123405f803a094c0a9805f173a2cb40128b95040e2e645eb89f900762d5c12f9473011d097e00e801502a60b0402f8b9d165a00945ca820717322f5c4fc825316d215e44418a53141607a40b6811f1cca0b644fb8bf91686527c7e68731162a19e41eb4253803a017c1038b99004a2e545eb89f914162e1c2d8879e82a7017c5968025040e005400e8b9517322e7c9ff8b9d17ae27dc643884b0be62e5c645841d13f200ec5ab8b6929b2148408085dd09fe13dc1438152832f032c0cb420780be00f498783d68347225c129419b8a4203e40988555007d04c606a80f923f20f7c2b48326822b035407c8dba82270c1c32282d906461d1c48e81db0bb503ee00a857f0bc213b42e640d58e6e140204ec0150bc2221a039ca771c0d017e01e805f004a080c03986c70b72035402f8883013a009410180730d8e0b0431389c11a46044c5b7857901f6505408a41138d8e044a08ac015003a1b1c4e08645251619bc1018a0b12c60cc494d40fb802a17ec39092bc81ab017c04e8025040601cc00e8203110603ac5da82c129ce0352075c01d06120c1c5b08b4d282a023a06ac0150c8a2f7204ec02500be080c03980af013a31d405786c704060b042dc80150c8a1b1c4e08a0b18aa1f3400a8fc2813b007408a805e80e7007400a82c1108e2e9c52b813102da2e8c4088721052a047c4fc89ff13ee179c505803b1b722fe444189c9106a2d645d083e7087250543df8b450fea0c1c1ee80eb050e0a0411e952b06061154a7d405f803a189c012805f013a03540b6916f102227e44e08d2301f6044c0398bb682270054322881113f2282c4e489c10e420a5495e8ccf106a46840ed815707262002039c0fb02da20444fc89f71312321c4ff89cf022614840394153864e378a039c015003a05b440889f9007652244e08d230c562eac4978a0b1c9a054c1fa89e519663964a3e80730e3e075477f832503522f649ce84ff0cbe0ecc1354153802a20444fc93af0c8a282c4e489f71312321c4ff89cf125e08ec0e382d90346258c8b084bf089d044e00a801d02da191481489c11a46054c9fc40fb802a0074313816d102227e44e08d230076522450589c913ee321c4ff8db9047a2e8c5d48ba10e420a5441a815701f61b0421488c50a0a190c78a87b30ebe013c539892309fe13f43f084631dba026207dcba31752189c08940d581aa017c1038b7481ab03ec363819b00be035404e4253a4fe27642b882870741092e00a872d106a0a6c337420d802a1b1c40889f7190e27fc4e789f9041a0fc4a0b420d802a282c9ec86c70c8a40a49d788a70d8a417207dc0fb00bd035606a88108343225c0d042078b6a097c58341a191ee0f048fc419b802a027463a80251bf2189c0cd86c71b1a20444fc89ff13ee270450589cf190e26246918c55234220d414d88011762005436390291662054c5b6419b804a2e8207dc02504be0f4a04ec01d004a2cdc02f801d002a2e9c3638645102227dc6438bbd13fe273c0de804d13f2299c5b9806b176a18344f78c8b1ac205dc20f406b805e4cbc49f405f81f6)) (q (ReplayFast.packedGroup 6 0x1dd444b83010dca50b43ef807b1b2900b60e181cb07da0194a4981fb005a022a031c1cb043a1042030c0630091004e024889700be07240e181810396063c3228013015a147c0a886010af201842f28207098a283c284929880c3017c0e480490302070c44b818f002602b428f81510af2072c11b8645040a018411881e1198213e46b189bf07ea321c62c898906620b6482683c7037a113c45484bf07d1018602f81c9009206040e18897031e004c056851f02a2072c11b820503420c040c881c11b2a05140d383ff00c212041cb81fa815b072c3228205061200ec1f6910d1396286c6b18a0f2792076c05883408027017c0c0818f0c8a1e740e480490386072c38f872d0e56004c3008579015a062c0c8823103c206241ba83250a160ce448f81fb07ce219c15f4189846207840e485790c02072c102830b061a062422782d907ea15bc5078a091262427c49585011ad906468bd8048831707242bc81cb0e561cb438f818f0c8a081441885e705b245ec11881e10312113c6ce83328313120c089c897207215cc84a932f261e3b440d3893f008a267c4d640ad8af2180432281c30396081428f81890612323c2f380930ed61b12009c05f03960604395872d0c8a012431381c30336147c184803b1396286c9e481bd015a08c40f08a31005a1a3c496836900260cc42d4869e815b27cc02440138396070c28f83ed061208143609011029a24b44a28331243a0a4c2bd857d036e109c0094061838e06fc1838645015a044c49d89cb00c106260e181cb040a147c14683090d1e283c50481db068225142bf83ea815b0ccc1c983251282273c030ca1b2006145c1e2404980020b0402f822b0302072c02481d11192282449580ad04ba05b409584e501fe19643c38a0700c21c72098c509090e25dc62840ad80be03fc02f81810386000402481d10262063c0e5872104560b044648a0f0626282449589c3040a19643c3812b09ca281c38e83a10a0a01840f0919f1c3a0fd44a5406183920b6c3c38659100a08ac1188be10dd6093c05684c7030e110c14585b30316070402180608263072c11582c11192283c4e18ccf03b61c846f28645141224ac2f08205039204ac2bc811918a2121c1a080a503e5012602f85bf000100e63af82ca8003017c28781c30302072c1ae80010092074414e83670e42021c28f906f03f60c1c07f829d20de07ec0e5818103a21c840e4835d0a1e08ac32c82270262148429d83270072286c505816907ce1774737861f233a13f4626854e807314ec19382b305c611d420e80388263072c0c081d10e42178400e40398ebe19643aa8141007214ec385854e81f70edc9ee851b04f9021e0e583ed00ca524c0fd841d17da4372024c00100be07241ae850f0456070c0e58189009102162f08118809306040c780ff010a147c36482310c8a1b0c0e4835d0a1e08ac0e5820508e61cb43958669010e287450d8931127a282c28d832911c601240fd8307064a0cf42bb857927ee42ec0984087856611d420e814101f604c428d83f50bd615e450482750671021636482310d86143c0e5819103f60126204823e8003017c0e18181010e0a7413180ff0396074439081cd03920d74287822b040a01245078a111412270c498893d062636e464382b309c60b8c23a841d0ebe09bc0fd808512d200040f08fa70cde1fa438380990a76314426140018ac20c442058907078a248c183862b0e42013c3c987b306be156c35480e501ce17ac0008707099615ec1f1426f8cb207440e5906f063e08c43aa919f027e0f9c23c847d24020e647184049839607443158721040a0edc9ee851b02d2390c0e3827d00aa0f9c481896d05ee287450f89c3127a36e413781fb060e0124175c92506961eac72b82ea86971da4077879308560d6a137c5210cb210cc18f92011c6e0f7409d808d027a0a1c8ce826f0a890bde0e581d10e42390c1db820527ba146c13e808505ee07ea137c011074e3b52131c35d0a1e070c0e5851f050601941a581fa810f017c0e4835d0a1e08ac0c081cb010e062634680c30a3e05be13180ff0f3a06245048c87056611d420e8141026217842bc816e84c7072c38f80ff04de19643ba85e10af2098c38a84e5057a253448f8a1b14260acc286841d07ce0f7c1ea83268187143c0e181cb00ca007c13d81fa810f070c0e5818f0c8a030c04380ff08e70ee40c48a09190e0acc23a841d028204c42f0857907c609d618385648313390c0cd4087877219140e5820501fe021c5048c87056611d420e814101f604c42f585790aca0c1c198408783961cac39680ff07721914102851b038e245404381fb060e06fc13a8473143a286c1a0887903b60622239c51306220f12043c51b02a61cac39683b90f3a04542f080870a190456290811481f70ee43ce8475028203ec0984407850e101c27f89e6844f089c3c58435050e3eba0c8c03b127605fc3488ad282d701b40c884730c6103ee0a985f70bc21cac396851309c611cc07d845f136205aa0c1c9b5143a144c271847308be05ae0b5863082df24ac3d6816f057d005600a8182837f00540df4111802a0442281c0150a050cde00a8336810b005404243eb802a0faa0b8c01502e113ae00a84ea84cb00541324571802a170208cc01518c1007600e811886f700541bd456f802a399217ec01d05f9) (ReplayFast.packedGroup 6 0x3afc76e865303fe1d5208ac4b1160d03f65eb89f9141615bc365811f03d227dc64389ff1b721d8429694d91aae0b8c0bb8a4704fa256422f90df01f9043e2c5805e81c30c1c13e86cb01c2038a063c05f001a007c0638a3b04060e7459c8b2510221e942c540c7801a00f407d80f313f227dc497803b17f231bc5ac8b0d16a2031c8ab8b3b0207084c5fd820f029639fa063c627003e0d4c0638102821312c41e941038d962f5c4fc89ff13ee282c497803b1b72273c64381e918de2d445b185610ec214b421d860b11520f6c163836f0fd606640f540fd8d961d84296843b0c0e0aac21640f3948a2f5c58b40c7a8e6040a05fc5d70786004201cc3b90572043c4548038816306a4160852105be544420b81af223d012ea39804a80830ebc0d483951e760ffc063400d803e3bfc00f8ba3166600342c3950913ee2fe44ff89cf017e0ee458d86cf13f2297c01e8041176e0b041568b49060e084c5fd8b6f09d239fc10785a701ce16840b98e630372132c4ad8430808303f400f8ba3166600342c3950913ee2fe464389ff139e244405f8b1b0d9e017c01e8bab01622d2410981dd05c2148c273840b107222f40208250816306a4219841707fe47e479d84d50d7e0424768899e801b007c01e80fb00660034a398baa801b007c01e80fb00662ccc1c48b0109622dbc0fc81a90f421374717804317462e64322880f14be2edc006857901624e3421980ab064a0cbc19680f2815715e430080dd1316286c2d78535097a02ac4cf80191b7503ce00f89c114164ebc20d800f0906173c9ce40b18af218043228309191e024c1a0876b0dea283c886856f02a5003600f8bb7007a2ccc07d8389160206a401984b116de1e8405e81f909ba010c407837d06ee003421980b10be638e48fc8fd300f502c607d80330866007c5998389160200f42588b6f038a148426e8ba31732191440781150162287450d89cd01e502c629084470a6a0b8c1e180b10ebe523c00840f3803e2dbc32283251756167c1e18cfd01e600443af94910779045601e85211c5e037402181a90066007c3f681151316286c2d78447097a0f0c4cf848500f50456197852113822284338400d803e2edc5d18b990c8a2ccc01e8569095e0c2401d89cb14364f245738107081625ac08a800d03b60cfc4998c2f0cde352c33841158a4208f45d182c9097a2eac4cf83c3090a0172083c60b084e0da207dd44900bd038e19182d91202079c80984ca81c3085471d835f01c611a2061c43f100e0e64047831f223237ec702823529f63b7205fcba316ba2c6c367841280f7171c6dd402ba63a152c0e1401f80f600cc00f80bf0056104205fc03d0b7e00f406180ff003e01ec01980bf0259030e01e850f003e08ac0e5868d020e030c28f816f039102fe12b827a803f02fc00f807b082a00ca05fc01f015e04e204ec3011102116425283d10c3d007e00f809d01c2070c03d81c1070a02fa04ec0e1013a4d1a070d30f003d027600f807b0712161c04e8afd160e01ec2c3809d00660ddc07d80e10be903ee03d83890b0e027444b803315f61914363811511de03ea08ac38905360ddc44b8587060210f417e857108662bfc38f893f034503ee50d861d05c5027644b807b00663e140d495310ad6190200fc23f013a00f403d803306ee127400f851f086614f4119409d807a063c1ae81c9030208ac28781c3040a072c03d80330316007c28f80ff0c8a0d4c3ce811508e617842bc809d0e561cb4504851b01f614340c1832d0681062e37e84088313282c2de8e5f047505fe2dd85d3081505c6826815482c7075419c413d860e1542079cf2d002214e40cf80f30319038644b86f1060210f409e407b80f60d1c0704145a3f2017413c8456827b1ccc0b1412d863628147da411381f20de427f84fd064e15d2070c03d00f6001600280fe80f7017c2df807a810333c45194065860e1c84971803b09be05fc0328423141e24ec50d82c50ece40f4528817080f7038402f850f0092017c208807b00be09ec0fd80810391038602f8013031e01240c086c9017f08c403580fe8163197c0cb407b8a3e01ec07f408180be072c0e1803b1276294404081c0815b15cc84a932f261e40e40d380450a8e15346ca8eb502250236041877913b1018618f85d7044a08840089457076604f2009c05f002603fa013c4331b11004e02f81c90a1e01240e181810396081400981d1053a1c8432c823700c2018c056823103c2358c1fa802703f60c1c00e85e504fa0154045896d143a270c70e4027839606040e88721015a08c40f08d6307ce0ee432c820508660c7c90083dd023a0a0409f808d208e0704013850507420174096919c804f1c846b183f50af208dc13e81c705b202c409787e101c202fc013833c825f3f6c1c940b18af2180439087eb089e19bc4df89c1190e262449589e10ac2413427183050a060fa2056c1cb0302074439082370cb218ac102823d20de07ec183801d0bca179c13e89050116287450f89c3127a36e4175408ba11e0c440774067990e26242b0905480c7196429085d70786467400884632922101a030c05f039606040e1850f00260744390862b053a147c141830925c600ec0338a0f1276286c4e18c6300c200b40fd406182ea09b2016c659025d004e02f81c90092004c030860100c600b428f841100f7)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea24800a801b0054026400b8012007c14b803d0552017c0aa800d006600e428882690016094c1d7828f0d960bb40fc800f1396286c25585a305c5003e3228033003e2704192832f0cde1114391806f001e12fc26c400d80120414a24800902aa00f40d4805f00660034441922518c9003614782530c8a0aa4184801f052e1444134800b066e3cac2d189cb13dd002e129828f0b3e16744f78d7105c5002601e801f001200cc0108b2f0b0e0e2457e81a900162ea44419473087e48948a882f12a55002e010803d001200cc59785870212008401e800900662cbc2c3838915fa0ddc0068b950e42002c011843316d606a400f8e2f00861e840fc84dd0156282c0b48ba107ce38dc90080190195008e0d48521174202fc1e191451e5a0bcc3f8807d06c5002e0068021172a1c8401e8009165e0e2457e801f02da00cc2c38b6b03520e1c3138b59099a0c2401d92e313c2286c5078a090ac2318c08389c3126225141e280710816117c71787a11246260448e897301ba02f419f81e303b6013c3d987ab0aba014420f824109ea029c2c9800b1092019a010c009006600f400f80210406124c598865300460c7c2198b270b6a2bbc0d48041097251ac2c584171e7647e416f825b1c72542c1f281850a8d010601e8203003e12c424940238042080c00f8493001a2ce459886531fce28ec3658009164a2c9ca248b090bfa008c05186010af2287450d89cd141625349b58dc50aae12e4a358f3b0d1201042f288132a02053a020c73f057e049c23340238406007c2c58492804300340048033007a161c1c480410042008c01c8b750af2012c08a8b9e80971b2c322872104ca283c0b4832d066a04ba01cd473011d008e00485872892003436580090b0e0e2402080210c561d840198433007a189c00f9481094e294c84786010af2287450d8a1f131a282c6dc8e2f008607a42b780dd0b5e12f4260899f03d647e41729046804300241c48587006600f4010802300960452011c03d001a002401980210082161c00f80230af200e4025c883100e10fc0608e8d1b9a0bd430a403996c603d45cf86450e420cc417740238b0e13842c2888303520652010c0410012161c0068033007a008401c8a1b29b2008a01cc0390b0d0086423838700660d4c00f8020808300241c48587007a0b04025806d160e01840208bb080c30b04036803d001200cc025858707122c1c219800d0d960ddc00f810d0a421914390857113c207e4037858300c21eac14c82e5071a47e4823406f8a4202fc1e19145071a0512036c0090066012c1c48587001a0ddc3159449007a2bec5cb8521035202fc1799145071a01ea025c2c100120e241c38587001a1b2c019835300962d8c07a8a6b0076272c5ba80e1021a1914390910d141e28444e18341107e333c2cf857b0afa076c1c08cfa80970b0400483870b0e00340198353003e5124010403989620bf2011c4b10b0900863b086cb2786138401d89cb14360b8c81881070ac2168c350869b03760862004c01f0012080c1ce881113ee321c0518009165e003401e8203167214b400f839d1fce10ec0bb8811166228ec063805f164e182400a8b23041e512458440158ca627dc643841d07720d4c18f80391152156438f80148013031c1dc805f001a00f4313800914ae2dac087857900422ea4441843900962d1418380fb01e62c5c4fc89ff13ee1b5c0ee894d064a36e45fc8989023e066402a827d12ea008c036806f0bfe04e2037ca5700aa25d4036832912ba23c416c8b17060e15e404c806f086235341ad80e7041604a416982b48133295c13e8b170dae04e2036c57900da180c074824280471d7c225952b29222e82010c10f00122dac0068601004203ec831843a8043043c0048b6b0c02211c2bc8a57018e0ee4006801f0ed21d9c07d80f3162e27e44fb86d7141625346438989023e07a42b7847100aa3dec0b9897507d2140c033401583de447400884f7027636ea004c0c70772017c332800d007a189c3658bd713f227fc4fb8a0b125e25344e78c8717f207a4087811f0ade03f40968021038e0b640b78d43013e15e49b5844f002a0c94091809b00121cc46f58b470f7e1fcc21c82df1c6e1afc04c40098012008416c844f0652238c191890104fa256458581e701c6039c0118d148137002401082d9089e0ca44718323120209f44ac83b90cca08f40f380e3067a026c011849d15e1038624e8b06813f2f5c4fc8a0b03d21b2c08f856f125e008413e89590c4e0ee407e89f717f227fc4e78db916ea2cf41838e3b09d2052c5b694fb02ce027c7e5843100de04e204fc3070652238c191890104fa256447281e701c234540768023813e267421840218042008c68a8a3e82df043c01e80c70c4e00341dc80fd0ebe052c2bc812d17ae27e4505856f0d96047c0f489f717f209f416c846901f605bc4418439089654aca488b4716320c1c398832482df2d3c59080e923a9052e5ba8b6d110610e437c87be825b189c02f83b901fa2f5c4fc8a0b0ade1b2c08f81e913ee26244ff89cf1b7225341a9831f0866012c5ba8a6b04fa071c16c8959122a350c07d8b21025a4dac6e284cb04ee048c217814b0bfe117c17382110599052e2bc8a6b0d9604e426085b50d4216bc1e68b068273117c17381ea824715e40368603024613b415a412d8ebe) (ReplayFast.packedGroup 6 0x1e495c40038656000600f8003000200cc00480150042265c0258231055a00aa010c003002a00040198021005617bc1184021803e00040198015101200241bb80030352008401282828043005400085ef0065005600480010066000c00a8003000200840158023046100860048003003e143c0108001006612c402082828043000c00480010066007c14e8015a8e603fa004c0150122002200ac009000608ac00f8001006607440e58181002a0b042f088c9141e28244e1892b025600845f6804a8043072c00f81d103021c840e1823106ce3e9c2958130802b000c0e5801f03a206043908001006600240e1850f06ba0054015823120de021c28f40158006000401980091012007c1bb861105060a64661846d01fe08bc0a084fb2739002600a8003001203fc000803306ee08fc6fd8653100e10fc24e849901861e347e78edb0a92006c61d80d112420db200ac0030456072c00482c1031e007c00081d10386060432288c90eca282419781c90af20cc2004c003031e007c14e801f0006074428787610456000401981c3039607241ae8d55143612e401d851f086600242f081470af203fc38f86ad0ca6096a004c0030396070c28781c91aaa286c01d851f14160004019800900561624118865300861cf47a340098972000401980030396005424880208003000c000800906e20122025c43f21b9012602480910011004e1fe8e6a8013000c07f80010026002401cd1bb0f7d004e00180ff0012000c1158013039200e4001800104560b040e585e1009610e40e180c303f608e41838bc7028238dc08583e702c5012e0e4849d007316cc0e04013801200041608003039608ac2f0801f031e07440e182050a3e0a34184803b0d1e283c50489e103aa24ac0e4835d025615e408c85e309ca0d0409281270c86192c32684b909d6141c07f88c10d0e11a438f86c30dee1eac1a4823105d20b62004c003031e007c024818102da03fc00f800303a200040e180090a3e00e40fd8645058207242bc830703961c841d584a31dd21efa004c1cb0e421914160830907da07242bc83ab0666128c64d91ef0675000600080910011000600180ff0096000c10281cb003e074400982bb0002143c00481c30bde07ec31381810d86045c0e080650a3e0c1c390825d0cb2072400e80e50af2179c2f2804f211e2874498893d068227f473f82590365013e30085790cb20c1c346820503961d7c3b487670f4605940278a1d127a26341a083c12006191c0bf404f8c021c84159808b083a09f43aa83b707e6078c13882a11429012e00182050396007c0e88013057600042878009038617bc0fd862703021b0c08b81c100ca147c03180fe808747e403d8281004d0026001850f003e0a7400081c90012008c118804101fe000c0e08009031e007c14e850f03a2070c2c594d9143a24f4021813d03f5010e001801f053a12e42198bc70b36050482993808083007c00181d1031e072405894d90af2180450d894d01fe194ca3584b91e76096c38d94df0d121394231814f023a4e047ca40238006007ca24829c8013007c14e94490505000600480910001002600080030456007c28781d1038608140e5818f0ec20024118858d050607241ae8d55143a286c50f893d139a282c6dc8dc526d6146c0f483490972071c16c8879089e0d04321873103f60054010c0030a1e072c16b8de707ce1c7c12d8026802b17842c540098006143c00f81d1031e1d84000822b0386072c0e48d55143600ec28f849d0b124d043298f470e3e3cec0a383ff026a163c2a084fd0e163e1c30f400380120a940048003055208a400a40038012005400182291671000e00a803300422c9c011800901222cb401e85fd03520e6c00f8b3314760024019880906ee000c592802599860a642368417045e47e40a0939d096a13bc4674003801200f41bb8033004a18042bc87210dae08b402089e114361584083904d060a25a40218a0f1412270c495804b0006179c09082be8097014c22d400384fa17941d8811107c6000c15e4043803e127c0b485e509410106004803d06ee00cc01287210dae189c00f89c114164f6424f85e70bca071413e80550c1e260c4b685290aba38743628245209a285c3d94025838a183c2988567196d008e0048b2704ae00f400486eb022e4c8a010c0150452002200ac00901220092006c5b50535002e10989f913ee083c1928bf90ec601dc1af4009803e002414b828f055200f4005829b07122f5c4fb8bf9002a0524010800d00720abc1098494801b008400480150292007c14b828f0552002c14d838917ae27dc64389ff139e017c36582ed007a1444134843b059605dc01182af02aa53642b0800c80472fe46438389060e084c3e184e71cfe037c1fb4021801200540a4801f052e0a3c154800b05360e245eb89f717f200f4200804d02aa51cc09e82ae801b09a414b828f0d96003200ac0090552002c14d838901f5003e2da81548017007c0048297051e0aa4176803d0016161c0a480f313ee2fe400783b9002a220c01c80eb055e040c0aa4015801e007c00482970552002c2c380f313ee321c02f8149051e1b2c176803d0a2209a421d82cb02ee05543008561041e0034157400f803e002414b82a90016161c0798149051e0bb401e810508020c2415682af17f610840aa815f08dd)) (q (ReplayFast.packedGroup 6 0x1c038917b082101c601884f080db1124036406f8002050c2c8406d800220246ea4069990a5132033c0010cb2016c38b8217218e0c7496880d911fe01e2027c30f084614940ba83f88047001c15280228067000437588050cb21e1c5f08187098e12ca011c001000e5284000803100ce008c38f804f000e0efc1b3881113f22704a26924700663bfa033c0010046013c0038091077e14842aa824706ce196429d8811145e0c744fb803117f200ac161827f03e2074c10492c724362b4c5fe8df116e9008e01180658016134a019c7a5258d008e03380650016013c003809100460d9c40889f717f2491c77f92c700661e940408f568047000400386eb007a01a43fd87f5063a4d9416184c708323ac4011840d05f61c4415b406980021bac1d1865923b23bdc1c684b50ada133c011852704462a7c0c340678002001c32c85210a760c743fe805b26ce04cc13f81f10e2e1ac40e9405b8a42196402d828480cb002c0008007071e0186015805f9012031202cc08300fe151a02bc0010da60172027c007007300f4014c00108220efc8bd402580020c5c0598068800f001c00ac00f001700c400040078002002c0189449008a001c361848c800f0004003803d001600e400a9449004a00c44088b5b15fe2e844fb8bf9009d009600088831a06098401281fd00b60152005c001002a05b440889f91382348c5058007007a015c160803100b2047c014855700162e5457e8b450e420a5418781690bce0f9c01581c705b2006c0d6896b063a1d1c70e83c903aa191c3f0834f1026037c05e80a88017001c00a803d00ae05b4408805913f2282c01485570582047c4e08d2300161efc6fc805307e20b6401581ad0e8e3b241e4400b800227e44e087f30fea0e3401091d916862da458a830f001500a600a816d000e0b0408f881113f227046918a0b16b22d5c8a78645052a05a42f3802880b3000401880151dfd015e000816d11060e3c21f941505a211e41f3805280ab15b416180b50c6d014e4088cb10835014600080d706ca4ae200ac007015e013401e83470029013e5a38b1916da0c3c2a84015800e02bc00a8ba0808f057401e40158002001c0578df918ea0b0400a804723a6135c2a189f913ee17842f285e71382282c5fc8d2302d200a40278b8b039e02240ad8136809f27041dd832509d216045cb8b190e723152023c001000e013c363815d0062011a027c00106020e8c0038881015e31d416088110a5e27e42f08a0b02d20f9c819847902fa11045c5863322a218da014c00316ae092c42c4015815e31d41608415002a356c2a14015800210541c78317091602748ec832106b1001e003828f04d201440278511052e1b2c21d860102a9003e007829a800f00540038b6300a2013c5d88ba9176e2f5c5359449164200a45a7830f16ea002e2bc800a8053000418b838f1dee014c0fe400780020054003804f00a200a402a881100623a841e9405593ee00cc643842308e100a6028804f002a00041c7831704c23bdc0fe805b0976014c96b82c3289200a4022849b0c021b0c21d4053800212ec02d873d02860b0a028c58b0029013e00a8049868e00f2020c001112e0e3c02c81a72a5a158ca98403b84922c6a019ca3f0f4a2d22012c001071e0c5c02b840f27f60e448f04007802a001c4088b5116b227dc643803d0b1653641a38b5c800f00045ac86cf0d962c340038b5c803f00041d2890c802b0054147810504d2094c0aa86450d8e007c157830f102227e44fb85ab0649007e000801504a60a3c363815504d220444fb8c87007a007c847804d0a2203dc021401f800200540aa8521012a003200ac001002a2da42da803115f50056001801f004a2ea45358b7516c62d3c32286c7061e20444fc89f708de27045058947064a2fe4590824b0aee15f42bc857b00e6085443c84cb11fa24648c08c55199e1c7c63a872b176e00540e383e70a1a053420f4025800200945b585b5006500960008025007a1b1c40889f91382348c106856900762d42012c0010a4202548898001007a1484313801f035e1b1c40889f913824ebc691802518ea1884015c1330001007e000802b16ae010401e801f02da03dc8e9401f973e2e545b4803d0c02294c408843b003e2e5c9ff8043912e02b2020c0010056148404a83d6805701040158ba90002010c0248a5710221e945d183d300974c3c01e40438002010c024d1d30c460f4a021c00114ae20444fc89c114164f645d0803d0c4e010c5d182950e4205a41f3880124ce1454978402b800200ac5ba86c7102227e44e08a0b01424fd45db8721199e02dc0b44043800214841e19531071e0c5c77b8d952a5a000429084f708c2033c1a6402b80820004363881113f22704691820d275e27dc64386451416092c4ff89cf0312009463a862b0a4200f404a80431dfe000463a852107860e3c015952d05f213dc00885390201010e20e9531056617cc1d640418ad22d4401e800100770224962403380622bf2015c001129e225c1c7843d0e3e31d449f87dc804b1b1c40889f913821914505824b0a5e20040b44023800207dc0f6846480431c840ad401f8f4a000400f820d01ee2e6200fc00101ee2e8a00ac0010746087c00a87f52802476427b941c802b00041d1821f06021ff4310831d054e13fca0e82668013000418b8ff51d76) (ReplayFast.packedGroup 6 0x27dc6438003000e00f401d803900a2111c2f981af16da18042684051976200e601c8002807700ec5d8803d00762db440889f7190e000c96b908f0b1500ee0018007013200ea01ec049000500e60038099007200ee003810900fe002c06b8089086648042fc906506d500e60d78054806f225c084807f00d200da010c0131c6e06d200ac1d90e8e0cc2001c003002900360cd80068007001c01080030072019440282c10102196401d878701ea155476e80cb089a005a001c021001a00f407e805100062ec2028c8090016001c03f808901ae10cc66190c7144d00f600680390042091c01e8521000e00ac062865d058601dc3539149012a01ac7f7400d8042002c02880fd001a000c923400d800e020432c800b101203d4144822f00be11ac085807b08ad000e01c80210d1a002c77a881113f227040068eff1006002c77a800302022c2a028c0070042018c01e404b8eea00ac1cf8360807300f4014802181fa01440038039011e012c63a800b1dea135c4fc89c102f6011401083d680a3014401c402180163bfc1e98de50042128c24d4051800e020403f80c9087238dc00980e901e61aea025c039015e31d407e800b000e023c77a84d713f2282c4e08d230582150c2f385e51bf202bc63a8169000e002c1dc80b304960f5a01cc0fd000e0ee401c8c751bf202e45cb804b00a6150c26b815713f227045058d2304964684059404b8016012c02840b9807237e463a80fd001600f41eb80b9001601140398ef48173002c05c80cc8073002c01c810681371484040807f004e06bc08280f7218e040a045c15308bd00e600580fd000e009c77a810900fe02040d78ebb011a24fc00880390a861c7c229814100f203dc04d80e9218e004c38c853f08b900e60038027035e00e42f080430115023603f80d3086e154a045c00b1c2d00e600380811d7601fc005852101f200e408980eb0175009e03f8027218e035a01bc08b060200dc0d38d950119042621a828701bd041e27985b509c103f600380bf80fe01a407e8081013e02fc16140cd902227e406685908077201404086590f0e114c07a4031806200ea082c0810a421ff2081c6610361000e001847a8203000c10d40018da6000207ec1d7000103ee0a1800080eb01d400040f786e6000204bc097000103c6078800081eb34dc00040f3899e0002076c4a9000103ae9d9800081d3080400040e78e9e0002071c8af000103860fe800081bf264c00040dd8546000206dc2d5000100d601a800081b3000c18a40d7a4ce0002069c451000103464898000819f54b400040cba6aa0002064cca7000101e603c8000818f095400040c5a6ca0002061c3cf000103068ec8000817f100c00040b7a142000205ac3b5000102ce0018858816319f400040ad8e1e0002055d34f000102a69758000814f49a400040a397a20002050d0bd0001027e77b8000813b1884000409b9432000204cce33000102564d780008117327c0004089871e0002043c0d90001020e06b800081030c64000407f87f6000203dc345000101de0f8800080d30e8c0004059874a000202ac0010632194c11c945b1a6d013e36d8b96808f000429080948073000407c828927da198420287370235007e00083a507f60b0465384391326431c09f835108ee034c0ce80c8801b01a452f40078002007c006800700163bd421f8d0306ee00f444182d108fe11e40b08bd1081a0152006d449003e0a94006823d000e011c0b6805900ee00e4027925f25c2191490d80030e42007c160800707060c3c57a8579066204bc1f18a090bce17942ab802b035a079202cc07b0079011e023801e80631b2c831401f800201640038377003e011477a83171dee00c40fe807d807a0004048856d133e00ac35f8ed103ea43dc933403180b2001c00f8ef500a200c41bb80610097012ca40838b0521007e02c8001003e00d48b6840d00ad01660008007001a00f403d80390062497c02c84b725c21c841bb801b1412321c03e921a803700040b483e700563fa400d824c80fb001c006803d00f649f4027842307060164247805b15fd013e027800680b3003401e8031000e01eca24805880f70ea4000400d8002001c18b83770019016e00083bf0a76016c1a14059892e0e0c2794039855e0e0c14d4031807200c2025c14907160a6a018c001000e016401880590096011401e80738002225c81c802b00363b444cf8bd124ea0f2a018c0311de901ae298859680b300f4039802f8602225c2b9802f0dfa01ac28e863700b21e6a039c073007901de57e8383168901ce290800122f600ac1ac801b068501c607b800080db188c000405196420e2c583404f95e60e0c59d404d8002365427b941d08c24afa011c001062e00368ec832119b5001e0068023000e036c0d2400d800e0244011804f052e09a41298bd313ee321c036800d084a05c2006c001000e20240368023009e0a5c1298bd313ee321c134804d005a0554826841d19460b74028800c80db008c027829704a62f4c4fb8bf9190e09a4082806d055e3b0c7ab85a502a901b6011800709120132027c00701220004011825304d2001c03883bf02921d144fb8c87005209ac0278ca5084a0e3c012806d00be0502027c5210046094c0a4874513ee2fe4643879d020a001c346806d009e0aba036c001071e01b2038c0010046))) (q (q (ReplayFast.packedGroup 5 0x6040b687650e4223243228a0907c224ac011823103be07640e4812b0af20464284848707c6204c05280d880470064a3980f08033000c07f800500060a7400ac4b900de3cec043859a801f001400181d0801b1fac3364005800a024400680290009003611f800d015e005a006c003000e00340fd80ab0a3e4c3c115805901060014287800f016a00542f085f71d86286c5058fad26fe14dc38f83e70eea237406e40158006001c007800d03f602ac28f850f08464c3c00a835d29260f9c01a40158006001438f80ff0eea019a007c003000a03b407f400d804a001600185bf0009002600181fb0a3e0b3c5fe894106650016001800500060024006800f002a010c07f4015800600dc07f400f8006147c0068009031e0604322850f261e07040e48579001e08c400a81fb059e108c1bf8518802b4c3c0228072801f0024017800d801a02ac11f400d8006143c004822b0bee1e74078800d06aa0a7a006c003000e08c428f850f045617dc2f0818f0302191400681c101a207241f3857918fa283c5048341190e24ac0888302801b000c003800b03021b2428f85f70bc21914007814705c6364c396872b143a286c1f889cd129a0b649da8dc50d361d1c299800c801f000c003851f0bee17843b5876d001a000c003800b0eda1dac0c086c90bee17843228e431f5a283c5048a1b138624ac72f82b318aa044400a840a801b000c003800b03021cb4395800d1436288450589b90b7a05ac045400d800e002c395872d1cbe0acc2af84ad0d8a284c0c98c768013000c006800902a203fa004c00301fe003400481af0a4202740154009800603fc04480710082148400483c30fe254c400780ce802f000c07f400d8006003400b809b01fd005e001800d0a42020406080d501fd0036001800d03f6147c11581810a1e063c07882310d92084c0e4835d06ae0a7c50e893d139a45d42d68cfa801b00340018521038a022404f804701fe00246ca87f1001e028c053805d218e0bfca6f80e6801f1484026400d8112008a005c0030409001e0e58003801e024407e8003009e03f40018367001e002c022800700960032007c00f0006001c04c80490061003e0038003017e474a001c00b001e000c0038099007210e406f803d027e032403f82c10076220c22a847d02b2005c00c814100f202b4842805c8077002c0018007013200e421c80df007a04fc01d808f1dea032408e82c1102227e44a68b6d010a2e2a01dc439019201fc04086531c6e03d401d809729f621540bc94ec8077194c040807f1c6e03d405b8f3a807300e41bb80030016001c0408099013e011477a807d01c100e600180911022) (ReplayFast.packedGroup 4 0x7242bc807f12690046004853b008e002400285210016004c32c806300fe042403a808d039a15548ce801103562a9c27e847d0e3a0f6401f400b8012003c0028003000e002c00a851f0a1e0604390801306ce08c432c801903f60b3c211822d0392180400e904d0126524c2f385e51436191c32483ef038e251c409891504e6097a00cc009038a022404f8061018e03441588056802b0024001851f0a1e12241678015008e070200ac0050012000c003800f00160724290848903f60604390801306ce08c4072837f1eae195449d893d1382282c50e82071cb22fac76183110b2a10a407785f3017a1fa438385d50a81004e0048033017e000c28f850f003207ec2118003002a143c0e4800700d2004c8268a1b1416006a00cc02d0011005605f805b0011004e00780070012000c38f872101860602004c00301fe0054001818f0046009400c81810c8a072400f800303f608c410980030f7e1fd43f982c10af207ec1c680c501c601740e0837f01ca002421c8012803f003c0038003000a07240c08721058208ac2f085b306f6070400f82ce804b006400181c900da07042d9822b0f7e1fd41c680c0804700640e2808928e6036c0118653289202a46fd8235014202c425c80fa8047003c0028003000e002c00c82c128e608ac2f08353031e)) (q (ReplayFast.packedGroup 2 0x1e1c32c81c9025616cc27281c100020e82005c005000e003c00180090a1e004400581c90c02005411581810e42004c1b382310156009c0e0804503f60dfc00c841d08c6413486b84c90ace28744df84db127a128c0068c2c803301fc0408020802b000c0078007001606044648a09000e000c28785e10102) (ReplayFast.packedGroup 1 0x1700120244004800b147a001c00780030012001400582c1030208ac4648a091256)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h96 h100 h106 h107 h110 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3027 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z3863,Z894,Z894⟩,(R u96 Z1511 96),Z2394⟩,⟨⟨(R u71 Z312 71),(R u96 Z3299 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3949,Z1039,Z1039⟩,(R u96 Z1639 96),Z2586⟩,⟨⟨(R u44 Z540 44),Z3495,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u96 Z1207 96),Z4028,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R Z1900 u69 69),Z2695⟩,⟨⟨(R u71 Z723 71),Z3689,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1384,Z4137,Z1384,Z1384⟩,(R u57 Z2083 57),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3104 u108 108) u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3885,Z926,Z926⟩,Z1546,(R Z2431 u107 107)⟩,⟨⟨(R u1 Z377 1),Z3320,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,Z3971,Z1079,Z1079⟩,Z1687,(R Z2619 u59 59)⟩,⟨⟨Z590,Z3540,Z590,Z590⟩,⟨(R u121 Z1257 121),Z4047,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨(R u96 Z775 96),Z3735,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1411,(R Z4153 u53 53),Z1411,Z1411⟩,(R u44 Z2174 44),Z2863⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z953,Z3910,Z953,Z953⟩,(R u96 Z1569 96),(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z427,Z3373,Z427,Z427⟩,⟨(R u7 Z1122 7),Z3987,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,Z2646⟩,⟨⟨(R Z628 u69 69),Z3579,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4069,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),Z2787⟩,⟨⟨(R u65 Z821 65),Z3776,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1440,Z2276,Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3255,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3932,Z992,Z992⟩,(R u96 Z1620 96),(R u121 Z2532 121)⟩,⟨⟨Z478,Z3415,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4009,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u100 Z1850 100) u108 108),Z2678⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1347 u59 59),Z4088,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u100 Z2038 100),Z2811⟩,⟨⟨Z860,Z3827,Z860,Z860⟩,(R Z1478 u125 125),Z2332,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3040 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3873,Z898,Z898⟩,Z1516,Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z3303 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,(R Z3959 u107 107),Z1048,Z1048⟩,(R u1 Z1653 1),(R Z2592 u122 122)⟩,⟨⟨Z555,Z3505,Z555,Z555⟩,⟨(R u57 Z1223 57),Z4032,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),Z2733⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1391,Z4141,Z1391,Z1391⟩,(R u121 (R u106 Z2100 106) 121),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3897,Z933,Z933⟩,Z1552,(R u44 Z2436 44)⟩,⟨⟨Z391,Z3325,Z391,Z391⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1720 100),Z2626⟩,⟨⟨(R Z601 u5 5),Z3550,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4054,Z1263,Z1263⟩,Z1958,Z2768⟩,⟨⟨(R u96 Z784 96),Z3746,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1415,Z4157,Z1415,Z1415⟩,Z2181,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3231,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,(R Z3920 u107 107),Z972,Z972⟩,Z1573,(R u57 Z2497 57)⟩,⟨⟨Z450,Z3380,Z450,Z450⟩,⟨(R u7 Z1129 7),Z3997,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1778 100),Z2651⟩,⟨⟨(R u6 Z638 6),Z3593,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),Z4073,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),Z2792⟩,⟨⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1454,Z2297,Z2897⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3259 u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,(R u96 Z1625 96),Z2554⟩,⟨⟨Z493,Z3437,Z493,Z493⟩,⟨Z1176,Z4013,Z1176,Z1176⟩,Z1857,Z2682⟩,⟨⟨(R u7 Z694 7),Z3633,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1368,(R Z4125 u107 107),Z1368,Z1368⟩,(R u100 Z2043 100),Z2815⟩,⟨⟨Z870,Z3833,Z870,Z870⟩,Z1486,Z2343,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3877,Z905,Z905⟩,(R u96 Z1520 96),Z2411⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3307,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3963,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2601⟩,⟨⟨Z574,Z3512,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4039,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),Z2742⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,⟨Z1403,Z4145,Z1403,Z1403⟩,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3178,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z3902,Z942,Z942⟩,(R Z1558 u32 32),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z403 65),Z3333,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2638⟩,⟨⟨Z612,Z3566,Z612,Z612⟩,⟨Z1274,(R Z4058 u53 53),Z1274,Z1274⟩,(R u7 Z1968 7),(R Z2778 u53 53)⟩,⟨⟨(R u1 Z798 1),Z3758,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1419 96),(R Z4161 u53 53),(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u44 Z2229 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3236 u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,Z3924,Z976,Z976⟩,Z1579,(R u121 Z2516 121)⟩,⟨⟨(R u106 Z457 106),Z3386,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u71 Z1142 71),Z4001,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1831 100),Z2658⟩,⟨⟨(R u6 Z647 6),Z3599,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),(R Z4080 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u65 Z837 65),Z3791,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1460,Z2302,Z2901⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3291,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,(R u96 Z1629 96),(R Z2565 u58 58)⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,⟨Z1190,Z4017,Z1190,Z1190⟩,Z1880,Z2686⟩,⟨⟨(R u7 Z701 7),Z3644,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1372,(R Z4129 u107 107),Z1372,Z1372⟩,Z2051,(R Z2830 u53 53)⟩,⟨⟨Z876,Z3840,Z876,Z876⟩,Z1491,(R Z2355 u42 42),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3099 u108 108) u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3881,Z919,Z919⟩,Z1526,Z2422⟩,⟨⟨Z368,Z3311,Z368,Z368⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2613⟩,⟨⟨(R Z578 u108 108),Z3521,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1249 121),(R Z4043 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨(R u96 Z768 96),Z3729,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1407 96),Z4149,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R (R (R u106 Z2168 106) u110 110) u122 122),Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3183 u58 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,Z3906,Z949,Z949⟩,(R u96 Z1564 96),(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u65 Z412 65),Z3351,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,(R u106 (R u100 Z1733 100) 106),Z2642⟩,⟨⟨Z619,Z3572,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4062,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1977 7),Z2783⟩,⟨⟨(R u1 Z806 1),Z3762,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z2888⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3244,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3928,Z981,Z981⟩,(R u96 Z1616 96),(R u121 Z2525 121)⟩,⟨⟨(R u106 Z466 106),Z3408,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u71 Z1150 71),(R Z4005 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R u100 Z1846 100) u108 108),Z2674⟩,⟨⟨(R u70 Z661 70),Z3608,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1339,Z4084,Z1339,Z1339⟩,Z2019,Z2803⟩,⟨⟨Z849,Z3823,Z849,Z849⟩,Z1468,(R (R Z2326 u110 110) u125 125),Z2907⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3295,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3945,Z1032,Z1032⟩,(R u96 Z1635 96),Z2570⟩,⟨⟨(R Z525 u107 107),Z3477,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u96 Z1198 96),Z4024,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1889,(R u100 Z2690 100)⟩,⟨⟨(R u71 Z714 71),Z3663,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1377,Z4133,Z1377,Z1377⟩,(R u57 Z2076 57),Z2835⟩,⟨⟨Z884,Z3859,Z884,Z884⟩,(R Z1505 u32 32),Z2388,(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3029 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,Z3864,Z895,Z895⟩,Z1512,Z2395⟩,⟨⟨(R u71 Z313 71),(R u96 Z3300 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3950,Z1041,Z1041⟩,Z1640,(R Z2588 u122 122)⟩,⟨⟨(R u44 Z542 44),Z3498,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1212,Z4029,Z1212,Z1212⟩,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1385,Z4138,Z1385,Z1385⟩,(R Z2086 u42 42),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3886,Z928,Z928⟩,Z1547,(R Z2433 u107 107)⟩,⟨⟨(R u1 Z379 1),Z3321,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3972,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R Z2620 u59 59)⟩,⟨⟨Z593,Z3545,Z593,Z593⟩,⟨(R u121 Z1258 121),Z4048,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨(R u96 Z777 96),Z3737,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1412 96),Z4154,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u44 Z2175 44),Z2866⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z956,Z3911,Z956,Z956⟩,(R u96 Z1570 96),Z2488⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨(R u7 Z1124 7),Z3988,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1768 u36 36),Z2647⟩,⟨⟨(R Z632 u69 69),Z3585,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1298,Z4070,Z1298,Z1298⟩,(R u71 Z1993 71),Z2788⟩,⟨⟨(R u65 Z824 65),Z3778,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1450,Z2280,Z2893⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3256,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3933,Z993,Z993⟩,(R u96 Z1621 96),Z2537⟩,⟨⟨Z480,Z3417,Z480,Z480⟩,⟨Z1158,Z4010,Z1158,Z1158⟩,(R (R u100 Z1851 100) u108 108),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z676 70),Z3620,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1348 u59 59),Z4089,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2039,Z2812⟩,⟨⟨Z863,Z3828,Z863,Z863⟩,(R Z1479 u125 125),Z2333,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3050 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3874,Z900,Z900⟩,Z1517,Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3304,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),(R Z3960 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R Z2593 u122 122)⟩,⟨⟨Z556,Z3508,Z556,Z556⟩,⟨(R u57 Z1225 57),Z4033,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),Z2736⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1395,(R Z4142 u53 53),Z1395,Z1395⟩,(R u121 Z2107 121),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3899,Z935,Z935⟩,Z1553,Z2437⟩,⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 (R u100 Z1721 100) 106),Z2627⟩,⟨⟨(R Z602 u5 5),Z3559,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4055,Z1269,Z1269⟩,(R u7 Z1962 7),Z2770⟩,⟨⟨Z787,Z3749,Z787,Z787⟩,⟨Z1416,(R Z4158 u53 53),Z1416,Z1416⟩,Z2183,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3232 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3921,Z973,Z973⟩,Z1575,(R u57 Z2502 57)⟩,⟨⟨(R u106 Z451 106),Z3382,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1130 7),Z3998,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,Z2652⟩,⟨⟨(R u6 Z641 6),Z3595,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),Z4074,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),Z2793⟩,⟨⟨(R u65 Z832 65),Z3786,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1456,Z2299,Z2898⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3260 u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3937,Z1001,Z1001⟩,(R u96 Z1626 96),Z2560⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R Z1184 u32 32),Z4014,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1863,(R u100 Z2683 100)⟩,⟨⟨(R u7 Z695 7),Z3635,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1369,(R Z4126 u107 107),Z1369,Z1369⟩,Z2045,Z2823⟩,⟨⟨Z872,Z3835,Z872,Z872⟩,Z1487,Z2345,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3083,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3878,Z907,Z907⟩,(R u96 Z1522 96),Z2412⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3308 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3964,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),Z2606⟩,⟨⟨(R Z575 u108 108),Z3515,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1232 57),Z4040,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),Z2745⟩,⟨⟨Z752,Z3724,Z752,Z752⟩,⟨Z1404,Z4146,Z1404,Z1404⟩,(R (R (R u106 Z2165 106) u108 108) u110 110),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z3903,Z945,Z945⟩,(R u96 Z1561 96),Z2470⟩,⟨⟨(R u65 Z405 65),Z3335,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1727 106),Z2639⟩,⟨⟨Z613,Z3568,Z613,Z613⟩,⟨Z1275,Z4059,Z1275,Z1275⟩,(R u7 Z1971 7),Z2780⟩,⟨⟨(R u1 Z800 1),Z3759,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u96 Z1420 96),Z4162,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u44 Z2230 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3237 u59 59),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1586,(R u121 Z2519 121)⟩,⟨⟨Z459,Z3388,Z459,Z459⟩,⟨(R u71 Z1144 71),Z4002,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1832 100),Z2660⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1322,Z4081,Z1322,Z1322⟩,Z2005,Z2800⟩,⟨⟨Z840,Z3792,Z840,Z840⟩,Z1462,Z2317,Z2902⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3292,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3942,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1630 96),(R Z2566 u58 58)⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,⟨(R u96 Z1191 96),Z4018,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1881,(R u100 Z2687 100)⟩,⟨⟨(R u7 Z703 7),Z3645,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1373,(R Z4130 u107 107),Z1373,Z1373⟩,(R u100 Z2054 100),(R Z2832 u53 53)⟩,⟨⟨Z878,Z3841,Z878,Z878⟩,Z1499,Z2382,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3100 u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3882,Z921,Z921⟩,Z1532,Z2424⟩,⟨⟨(R u1 Z370 1),Z3317,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1681 65),(R Z2615 u59 59)⟩,⟨⟨(R Z579 u108 108),Z3522,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1251 121),Z4044,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),(R Z2751 u125 125)⟩,⟨⟨Z769,Z3730,Z769,Z769⟩,⟨(R u96 Z1408 96),Z4150,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3199,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z3907,Z950,Z950⟩,(R u96 Z1565 96),(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z417,Z3352,Z417,Z417⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u106 Z1736 106),Z2643⟩,⟨⟨Z622,Z3574,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4063,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2784⟩,⟨⟨(R u1 Z808 1),Z3763,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1429,Z4166,Z1429,Z1429⟩,(R u44 (R (R Z2245 u36 36) u42 42) 44),Z2889⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,(R Z3929 u53 53),Z984,Z984⟩,(R u96 Z1617 96),(R u121 Z2528 121)⟩,⟨⟨Z468,Z3410,Z468,Z468⟩,⟨(R u71 Z1152 71),(R Z4006 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R u100 Z1847 100) u108 108),Z2675⟩,⟨⟨(R u70 Z664 70),Z3609,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),(R Z4085 u53 53),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2025,Z2804⟩,⟨⟨Z854,Z3824,Z854,Z854⟩,Z1471,(R (R Z2327 u110 110) u125 125),Z2908⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3296,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3946,Z1034,Z1034⟩,(R u96 Z1636 96),Z2579⟩,⟨⟨(R Z526 u107 107),Z3479,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u96 Z1200 96),Z4025,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1890,Z2691⟩,⟨⟨(R u71 Z717 71),Z3665,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1378,Z4134,Z1378,Z1378⟩,(R u57 Z2078 57),Z2836⟩,⟨⟨Z886,Z3860,Z886,Z886⟩,(R u96 Z1508 96),Z2390,(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3036 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z3866,Z896,Z896⟩,Z1513,Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3301,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,(R u1 Z1644 1),(R Z2589 u122 122)⟩,⟨⟨(R u44 Z543 44),Z3500,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1216,Z4030,Z1216,Z1216⟩,Z1905,Z2730⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1389,Z4139,Z1389,Z1389⟩,(R u121 (R u106 Z2096 106) 121),Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3895,Z929,Z929⟩,Z1549,(R Z2434 u107 107)⟩,⟨⟨(R u1 Z385 1),Z3323,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,Z2624⟩,⟨⟨Z596,Z3546,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4049,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),Z2766⟩,⟨⟨Z778,Z3739,Z778,Z778⟩,⟨(R u96 Z1413 96),Z4155,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u44 Z2177 44),Z2871⟩⟩,⟨⟨⟨Z188,(R (R Z3210 u110 110) u122 122),Z188,Z188⟩,⟨Z962,Z3912,Z962,Z962⟩,Z1571,(R u57 Z2490 57)⟩,⟨⟨(R Z443 u42 42),Z3376,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u7 Z1126 7),(R Z3995 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1769 u36 36),Z2648⟩,⟨⟨Z633,Z3589,Z633,Z633⟩,⟨Z1306,Z4071,Z1306,Z1306⟩,(R u71 Z1994 71),Z2790⟩,⟨⟨(R u65 Z826 65),Z3780,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1451,Z2283,Z2895⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3257,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3934,Z998,Z998⟩,(R u96 Z1622 96),Z2541⟩,⟨⟨Z484,Z3424,Z484,Z484⟩,⟨Z1163,Z4011,Z1163,Z1163⟩,Z1852,Z2680⟩,⟨⟨(R Z682 u110 110),Z3629,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1356,(R Z4123 u107 107),Z1356,Z1356⟩,Z2040,Z2813⟩,⟨⟨Z866,Z3829,Z866,Z866⟩,(R Z1480 u125 125),Z2337,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3052,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z3875,Z902,Z902⟩,(R u96 Z1518 96),Z2404⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z3305 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3961,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2594⟩,⟨⟨Z564,Z3509,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4034,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2738⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,⟨(R Z1400 u32 32),Z4143,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u121 Z2109 121),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3900,Z937,Z937⟩,(R Z1555 u32 32),(R u44 Z2446 44)⟩,⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1722 100),Z2629⟩,⟨⟨Z609,Z3563,Z609,Z609⟩,⟨Z1270,Z4056,Z1270,Z1270⟩,(R u7 Z1965 7),Z2771⟩,⟨⟨Z792,Z3756,Z792,Z792⟩,⟨Z1417,(R Z4159 u53 53),Z1417,Z1417⟩,Z2185,Z2882⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3233 u59 59) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z974,Z3922,Z974,Z974⟩,Z1576,(R u57 Z2503 57)⟩,⟨⟨Z453,Z3384,Z453,Z453⟩,⟨Z1132,Z3999,Z1132,Z1132⟩,(R Z1798 u107 107),Z2654⟩,⟨⟨(R u6 Z642 6),Z3596,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),Z4075,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),Z2794⟩,⟨⟨(R u65 Z834 65),Z3787,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1457,Z2300,Z2899⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3261 u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3938,Z1002,Z1002⟩,(R u96 Z1627 96),(R Z2562 u58 58)⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨(R Z1187 u32 32),Z4015,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R Z1875 u5 5) u53 53),Z2684⟩,⟨⟨(R u7 Z697 7),Z3641,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1370,(R (R Z4127 u53 53) u107 107),Z1370,Z1370⟩,(R u100 Z2048 100),Z2824⟩,⟨⟨Z873,Z3837,Z873,Z873⟩,Z1488,(R Z2351 u42 42),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3087,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3879,Z913,Z913⟩,(R u96 Z1523 96),Z2416⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z3309 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),Z2607⟩,⟨⟨(R Z576 u108 108),Z3517,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1237,Z4041,Z1237,Z1237⟩,(R u6 Z1923 6),(R Z2747 u125 125)⟩,⟨⟨(R Z760 u32 32),Z3725,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1405,Z4147,Z1405,Z1405⟩,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z3904,Z947,Z947⟩,(R u96 Z1562 96),Z2471⟩,⟨⟨(R u65 Z409 65),Z3339,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z3981,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 (R u100 Z1730 100) 106),Z2640⟩,⟨⟨Z616,Z3569,Z616,Z616⟩,⟨Z1280,Z4060,Z1280,Z1280⟩,(R u7 Z1974 7),Z2781⟩,⟨⟨(R u1 Z802 1),Z3760,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1421,Z4163,Z1421,Z1421⟩,(R u44 Z2233 44),Z2886⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3242,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3926,Z978,Z978⟩,(R u96 Z1614 96),(R u121 Z2522 121)⟩,⟨⟨(R u106 Z460 106),Z3390,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1146 71),Z4003,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1837 100),Z2662⟩,⟨⟨(R u6 Z651 6),Z3603,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1328,Z4082,Z1328,Z1328⟩,Z2011,Z2801⟩,⟨⟨Z845,Z3816,Z845,Z845⟩,Z1465,(R (R Z2323 u110 110) u125 125),Z2903⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3293,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3943,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1633 96),(R Z2567 u58 58)⟩,⟨⟨Z512,Z3470,Z512,Z512⟩,⟨(R u96 Z1194 96),(R Z4022 u107 107),(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1884,Z2688⟩,⟨⟨(R u7 Z704 7),Z3651,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1374,(R Z4131 u107 107),Z1374,Z1374⟩,Z2061,Z2833⟩,⟨⟨Z880,Z3854,Z880,Z880⟩,Z1500,Z2383,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3101 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3883,Z924,Z924⟩,Z1534,(R Z2429 u107 107)⟩,⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),(R Z3969 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),(R Z2616 u59 59)⟩,⟨⟨Z580,Z3524,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4045,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),(R Z2752 u125 125)⟩,⟨⟨(R u96 Z771 96),Z3732,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1409,Z4151,Z1409,Z1409⟩,(R u44 Z2171 44),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3908,Z951,Z951⟩,(R u96 Z1566 96),(R Z2485 u110 110)⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,⟨(R u7 Z1118 7),Z3985,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,Z2644⟩,⟨⟨Z625,Z3575,Z625,Z625⟩,⟨(R Z1293 u58 58),(R Z4067 u107 107),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1979,Z2785⟩,⟨⟨(R u1 Z811 1),Z3767,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1430,Z4167,Z1430,Z1430⟩,(R u44 (R (R Z2247 u36 36) u42 42) 44),Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3246,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,(R Z3930 u53 53),Z986,Z986⟩,(R u96 Z1618 96),(R u121 Z2529 121)⟩,⟨⟨Z474,Z3412,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4007,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z667 70),Z3610,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4086,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z2033 u36 36),Z2805⟩,⟨⟨Z856,Z3825,Z856,Z856⟩,(R Z1476 u125 125),(R Z2328 u125 125),Z2909⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u96 Z3297 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3947,Z1035,Z1035⟩,(R u96 Z1637 96),Z2580⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,⟨Z1202,Z4026,Z1202,Z1202⟩,Z1892,(R u100 Z2692 100)⟩,⟨⟨(R u71 Z720 71),Z3670,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1379,(R Z4135 u53 53),Z1379,Z1379⟩,(R u57 Z2080 57),Z2837⟩,⟨⟨Z889,Z3861,Z889,Z889⟩,(R u96 Z1509 96),Z2392,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3038 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,Z3868,Z897,Z897⟩,Z1514,Z2398⟩,⟨⟨Z315,Z3302,Z315,Z315⟩,⟨Z1045,Z3952,Z1045,Z1045⟩,(R u1 Z1647 1),(R Z2591 u122 122)⟩,⟨⟨Z548,Z3501,Z548,Z548⟩,⟨(R u57 Z1220 57),Z4031,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1909 6),Z2732⟩,⟨⟨(R u71 Z729 71),Z3701,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1390,Z4140,Z1390,Z1390⟩,(R u121 (R u106 Z2098 106) 121),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3896,Z931,Z931⟩,Z1550,Z2435⟩,⟨⟨(R u1 Z386 1),Z3324,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1715 u36 36) u42 42),Z2625⟩,⟨⟨Z599,Z3547,Z599,Z599⟩,⟨(R u121 Z1261 121),(R Z4053 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1952 u110 110),Z2767⟩,⟨⟨(R u96 Z781 96),Z3743,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1414 96),Z4156,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u44 Z2179 44),Z2875⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3211,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z966,(R Z3919 u107 107),Z966,Z966⟩,Z1572,(R u57 Z2496 57)⟩,⟨⟨Z448,Z3378,Z448,Z448⟩,⟨(R u7 Z1127 7),(R Z3996 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1775 100),Z2649⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,(R Z4072 u53 53),Z1309,Z1309⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨(R u65 Z828 65),Z3783,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1453,Z2289,Z2896⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3258 u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z3935,Z999,Z999⟩,(R u96 Z1623 96),Z2548⟩,⟨⟨Z490,Z3427,Z490,Z490⟩,⟨Z1170,Z4012,Z1170,Z1170⟩,Z1854,(R u100 Z2681 100)⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,⟨Z1367,(R Z4124 u107 107),Z1367,Z1367⟩,(R u100 Z2042 100),Z2814⟩,⟨⟨Z868,Z3830,Z868,Z868⟩,Z1481,Z2339,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u44 Z3072 44),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3876,Z903,Z903⟩,(R u96 Z1519 96),Z2410⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z3306 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3962,Z1057,Z1057⟩,Z1661,Z2595⟩,⟨⟨Z567,Z3510,Z567,Z567⟩,⟨(R u57 Z1229 57),(R Z4038 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),Z2739⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,⟨(R u96 Z1402 96),Z4144,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u106 Z2152 106),Z2847⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨Z939,Z3901,Z939,Z939⟩,(R Z1557 u32 32),(R u44 Z2448 44)⟩,⟨⟨(R u65 Z402 65),Z3331,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z1724 106),Z2633⟩,⟨⟨Z610,Z3564,Z610,Z610⟩,⟨Z1271,Z4057,Z1271,Z1271⟩,(R u7 Z1967 7),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z795 1),Z3757,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1418 96),(R Z4160 u53 53),(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R Z2196 u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3234 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3923,Z975,Z975⟩,Z1578,(R Z2511 u53 53)⟩,⟨⟨(R u106 Z454 106),Z3385,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1139 71),Z4000,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1828 100),Z2656⟩,⟨⟨(R u6 Z644 6),Z3598,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4076,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),Z2796⟩,⟨⟨(R u65 Z835 65),Z3789,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1459,Z2301,Z2900⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3263 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,(R u96 Z1628 96),(R Z2563 u58 58)⟩,⟨⟨Z501,Z3445,Z501,Z501⟩,⟨(R Z1189 u32 32),Z4016,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1879,(R u100 Z2685 100)⟩,⟨⟨(R u7 Z700 7),Z3642,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1371,(R Z4128 u107 107),Z1371,Z1371⟩,(R u100 Z2049 100),(R Z2829 u53 53)⟩,⟨⟨Z875,Z3839,Z875,Z875⟩,Z1490,(R Z2354 u42 42),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3880,Z916,Z916⟩,Z1525,Z2418⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z3310 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),Z2610⟩,⟨⟨(R Z577 u108 108),Z3519,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1246 121),Z4042,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1924 6),(R Z2748 u125 125)⟩,⟨⟨Z766,Z3727,Z766,Z766⟩,⟨(R u96 Z1406 96),(R Z4148 u53 53),(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z3905,Z948,Z948⟩,(R u96 Z1563 96),(R (R Z2482 u108 108) u110 110)⟩,⟨⟨(R u65 Z411 65),Z3341,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3982,Z1105,Z1105⟩,(R u100 Z1731 100),Z2641⟩,⟨⟨Z618,Z3570,Z618,Z618⟩,⟨Z1281,Z4061,Z1281,Z1281⟩,(R u7 Z1976 7),Z2782⟩,⟨⟨(R u1 Z804 1),Z3761,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1425,Z4164,Z1425,Z1425⟩,(R u44 Z2242 44),Z2887⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3243,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3927,Z979,Z979⟩,(R u96 Z1615 96),(R u121 Z2523 121)⟩,⟨⟨(R u106 Z463 106),Z3403,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1148 71),Z4004,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1841 100),Z2665⟩,⟨⟨(R u6 Z653 6),Z3606,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1330,Z4083,Z1330,Z1330⟩,Z2013,Z2802⟩,⟨⟨Z847,Z3820,Z847,Z847⟩,Z1466,(R (R Z2325 u110 110) u125 125),Z2906⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u96 Z3294 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3944,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u96 Z1634 96),Z2568⟩,⟨⟨(R Z522 u107 107),Z3472,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1196,Z4023,Z1196,Z1196⟩,Z1886,(R u100 Z2689 100)⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,Z4132,Z1375,Z1375⟩,Z2064,Z2834⟩,⟨⟨Z882,Z3858,Z882,Z882⟩,(R Z1502 u32 32),Z2385,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3102 u108 108) u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3884,Z925,Z925⟩,Z1545,(R Z2430 u107 107)⟩,⟨⟨(R u1 Z376 1),Z3319,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),(R Z3970 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),(R Z2618 u59 59)⟩,⟨⟨Z584,Z3534,Z584,Z584⟩,⟨(R u121 Z1255 121),Z4046,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨Z772,Z3733,Z772,Z772⟩,⟨Z1410,Z4152,Z1410,Z1410⟩,(R u44 Z2172 44),Z2860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3909,Z952,Z952⟩,(R u96 Z1567 96),(R Z2486 u108 108)⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u7 Z1120 7),Z3986,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2645⟩,⟨⟨(R Z627 u69 69),Z3577,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4068,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1988 71),Z2786⟩,⟨⟨Z814,Z3775,Z814,Z814⟩,Z1431,(R u44 (R (R Z2249 u36 36) u42 42) 44),Z2891⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3247,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3931,Z990,Z990⟩,(R u96 Z1619 96),(R u121 Z2531 121)⟩,⟨⟨Z477,Z3413,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4008,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u100 Z1849 100) u108 108),Z2677⟩,⟨⟨(R u70 Z670 70),Z3611,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1346 u59 59),Z4087,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z2034 u36 36),Z2806⟩,⟨⟨Z858,Z3826,Z858,Z858⟩,(R Z1477 u125 125),Z2331,Z2910⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3298,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3948,Z1037,Z1037⟩,(R u96 Z1638 96),Z2583⟩,⟨⟨Z529,Z3491,Z529,Z529⟩,⟨(R u96 Z1204 96),(R Z4027 u53 53),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1895,(R u100 Z2693 100)⟩,⟨⟨(R u71 Z721 71),Z3684,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1383,Z4136,Z1383,Z1383⟩,(R u57 Z2081 57),Z2838⟩,⟨⟨Z892,Z3862,Z892,Z892⟩,(R u96 Z1510 96),Z2393,(R u121 Z3026 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
