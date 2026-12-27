import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2463063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523849793) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 10201735192) (lf 11745419427) (lf 11745419427)) (lf 869299194305118384) (lf 69825364451407)) (node (node (lf 1695919) (lf 3162407) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 117660629778496) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 13134550210374361710628)) (node (node (lf 14429708439) (lf 3490135) (lf 14429708439) (lf 14429708439)) (lf 1515577) (lf 6107619411) (lf 129207851638955)) (node (node (lf 6375612447) (lf 139269) (lf 6375612447) (lf 6375612447)) (lf 106115557187765) (lf 136903762043093) (lf 7583965233))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 15436226662) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 140202699612375)) (node (node (lf 5570224147) (lf 3244337) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 138552693194836) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 128108608643271)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622809) (lf 48933972369429) (lf 7584129101)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 7084401006900703232156) (lf 104576584816600607743361050) (lf 679987))) (node (node (node (lf 204809) (lf 3162383) (lf 204809) (lf 204809)) (node (lf 1053937981860438178) (lf 119856968712216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026932878448541828) (lf 14564335777)) (node (node (lf 29139004497941) (lf 3277119) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 139652607492186) (lf 31339638579221) (lf 31339638579221)) (lf 5436465227) (lf 66528037642343)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 94905178115550791936065562) (lf 990910679573102740) (lf 69826438324303)) (node (node (lf 3422871587) (lf 139271) (lf 3422871587) (lf 3422871587)) (lf 140200686117051) (lf 999919527894007962) (lf 8389615723))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 3288719403) (lf 131953475846196) (lf 3288719403) (lf 3288719403)) (lf 127008023109831) (lf 106993846205060452603936802)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 846777897163571348) (lf 136355548954736) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714439) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 999917878962176150) (lf 131407411994799)) (node (node (lf 3557138469) (lf 14630838362) (lf 3557138469) (lf 3557138469)) (lf 4362592289) (lf 139103053766869) (lf 16980345020)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389599345) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583015338118) (lf 12483436602) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 869298094524989600) (lf 12913148743045081579550)) (node (node (lf 270353) (lf 3375401) (lf 270353) (lf 270353)) (node (lf 3288719405) (lf 128655746220096) (lf 3288719405) (lf 3288719405)) (lf 129206509478091) (lf 127558718603460)) (node (node (lf 31338296188951) (lf 3440987) (lf 31338296188951) (lf 31338296188951)) (lf 3825639449) (lf 6107586579) (lf 129207784521898)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 136903762043033) (lf 132506789224625))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 16107315312) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5704818755) (lf 140202699579599)) (node (node (lf 14161191059) (lf 3424565) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 663629) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 3359079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 12544200349672429731860) (lf 8389435469)) (node (node (lf 35736342732825) (lf 15435874309) (lf 35736342732825) (lf 35736342732825)) (lf 9298010295745849426076) (lf 121510733439179) (lf 1728691))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 401453) (lf 131951596797976) (lf 401453) (lf 401453)) (lf 1630279) (lf 122060287901856)) (node (node (lf 83417800140907063963435012) (lf 3473729) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93089501971846011145191444) (lf 136354743648356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5302214727) (lf 8121032807)) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 12617969311018801217558) (lf 110621361578709332299202606)) (node (node (lf 11476967587) (lf 10201653272) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 51133398294557) (lf 8523833435))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 105565599039546) (lf 3154468903) (lf 3154468903)) (lf 1035945575865442438) (lf 15369789603)) (node (node (lf 47830433718291) (lf 3244369) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819308723) (lf 139654620758136) (lf 12819308723) (lf 12819308723)) (lf 7583965261) (lf 136355080093924)) (node (node (lf 10805813403) (lf 3408255) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 1777753) (lf 140203773452463)) (node (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 96716463925156082222497824) (lf 14832804045) (lf 8523735135)))) (node (node (node (node (lf 1204359) (lf 1729451534465237056) (lf 1204359) (lf 1204359)) (node (lf 3288637449) (lf 14228267092) (lf 3288637449) (lf 3288637449)) (lf 97322144410151951708749891) (lf 17114587355)) (node (node (lf 1319057) (lf 3522857) (lf 1319057) (lf 1319057)) (node (lf 91882494649641645491191824) (lf 139650862661696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 84628054252196339615170568) (lf 3277149) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8120705081) (lf 14295916691) (lf 7584178253)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 16711884953) (lf 132507124760752))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 16912621692) (lf 102815948431523) (lf 102815948431523)) (lf 6778626117) (lf 14967087313)) (node (node (lf 12013756563) (lf 3359035) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (lf 14027432139) (lf 1044962122311188646)) (node (node (lf 50031738724379) (lf 3506535) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487963) (lf 121510599237829) (lf 13429788193593710182444)) (node (node (lf 12953329821) (lf 16107044869) (lf 12953329821) (lf 12953329821)) (lf 69823350956091) (lf 122610245066907) (lf 1693419987324829752))) (node (node (node (lf 630813) (lf 3178773) (lf 630813) (lf 630813)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 6912860231) (lf 7181475939)) (node (node (lf 99516339626131) (lf 3211591) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464594523139899412) (lf 131956831289446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448523) (lf 8121032805)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 122610110881991) (lf 132507192090799)) (node (node (lf 12013854883) (lf 12483354682) (lf 12013854883) (lf 12013854883)) (lf 17114325179) (lf 68725718556701) (lf 8255135803))) (node (node (node (lf 1302673) (lf 3408159) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 12101532530699875680264) (lf 15772442819)) (node (node (lf 10256777031044682629126) (lf 3424597) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416508055) (lf 16174948559) (lf 7449960523)) (node (node (lf 10805813397) (lf 3178881) (lf 10805813397) (lf 10805813397)) (lf 68723570860077) (lf 8120901719) (lf 9372026984762365821102)) (node (node (lf 810742502000967812) (lf 16107233392) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691389105) (lf 16980353181) (lf 140203773386943)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 10920940892388130586632) (lf 14630920282) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 15235326147) (lf 14967038111)) (node (node (lf 1812111379) (lf 3260715) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 126458065109076) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (lf 12416622745) (lf 14698569923) (lf 7181475885)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 51133398212635) (lf 1007699))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 102264782405656) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 14966988961)) (node (node (lf 29138736029715) (lf 3522875) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824099) (lf 128657491050586) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 62129454243941)) (node (node (lf 10404368998033204142098) (lf 3178861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 67623924883483) (lf 990910679573217476) (lf 69826572574823)) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (lf 11732696719620923834398) (lf 8191345281055680184474) (lf 16711876792))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 98531217821735768159698950) (lf 6913024067)) (node (node (lf 117108525703317) (lf 3490121) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447589) (lf 131957099724906) (lf 103916265447589) (lf 103916265447589)) (lf 13893198023) (lf 8121098345)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 122609976631447) (lf 140203907735759)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 14832853197) (lf 8389369917))) (node (node (node (lf 1433735) (lf 3244321) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 6778806341)) (node (node (lf 118208171548823) (lf 3359063) (lf 118208171548823) (lf 118208171548823)) (lf 104465954128022) (lf 5839167571) (lf 7181262891)) (node (node (lf 14832345237) (lf 57349) (lf 14832345237) (lf 14832345237)) (lf 68723839311925) (lf 5973385241) (lf 7584211025)) (node (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 1826911) (lf 140203706269886))))) (node (node (node (node (node (lf 286725) (lf 8523817073) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 12080021521) (lf 127005338427555) (lf 127005338427555)) (lf 869299194305118368) (lf 69825364451359)) (node (node (lf 927837191354318982) (lf 3211559) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 119859653066816) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 7895918115861830975622) (lf 3539287) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362543157) (lf 5839151171) (lf 130857656139978)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 119311441764505) (lf 132507192074449))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 15704342545) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 122610245099679)) (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187619) (lf 139652204838996) (lf 3557187619) (lf 3557187619)) (lf 630859) (lf 128108608643239)) (node (node (lf 7969714099905612644488) (lf 3457381) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 46734814781461) (lf 7584129069)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697964) (lf 104576584825607806998102042) (lf 1666398938913718322))) (node (node (node (lf 79174032212100) (lf 3211535) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 125354526933016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026937276495052932) (lf 122060556402896)) (node (node (lf 46731190542357) (lf 3309887) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 126459138850916) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 7584161895)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124557991190806554) (lf 1761367) (lf 69826438324271)) (node (node (lf 6644129827) (lf 1187847) (lf 6644129827) (lf 6644129827)) (lf 12953575599) (lf 1810525) (lf 8389615707))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 3288719399) (lf 136351522422836) (lf 3288719399) (lf 3288719399)) (lf 963883583311200390) (lf 15504023779)) (node (node (lf 7822230220957683957892) (lf 3359055) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 828761849185206420) (lf 138554572243056) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040845519) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3416479) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 972895731106496662) (lf 140203773485263)) (node (node (lf 6778363941) (lf 15301640199) (lf 6778363941) (lf 6778363941)) (lf 35738221944865) (lf 121510733455517) (lf 16980345020)))) (node (node (node (node (lf 1204357) (lf 8389599297) (lf 1204357) (lf 1204357)) (node (lf 3825524773) (lf 12885426193) (lf 3825524773) (lf 3825524773)) (lf 1597507) (lf 12913288357382577569822)) (node (node (lf 401425) (lf 3408169) (lf 401425) (lf 401425)) (node (lf 4362477615) (lf 131954281152576) (lf 4362477615) (lf 4362477615)) (lf 120410282221763) (lf 127558718603428)) (node (node (lf 48930482233367) (lf 3490139) (lf 48930482233367) (lf 48930482233367)) (lf 8120639541) (lf 14430150867) (lf 1071985919098699946)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 16711885013) (lf 132507124957392))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 10994736874783114616866) (lf 16643981329) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6778560579) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3473717) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 128657222615126) (lf 1482931) (lf 1482931)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 3408231) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120764056) (lf 12544182333624451366932) (lf 8389435437)) (node (node (lf 10625612834976808796176) (lf 15436128358) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9298023808193998979228) (lf 121510733439131) (lf 15168323762))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 5839052867) (lf 120960776274080)) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464596172608782372) (lf 138553766936676) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731143) (lf 860263)) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648939) (lf 12617996333166656798742) (lf 132507192090855)) (node (node (lf 12013838499) (lf 12080021511) (lf 12013838499) (lf 12013838499)) (lf 140200686117023) (lf 68725718605901) (lf 8523833403))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 4765294601) (lf 15772475619)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416606375) (lf 139654889193596) (lf 12416606375) (lf 12416606375)) (lf 12396716465226540220432) (lf 136355549880550)) (node (node (lf 10537361557) (lf 3441023) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 5973401685) (lf 9372026984762366017742)) (node (node (lf 125905692565667) (lf 15704342535) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421881) (lf 16980353237) (lf 8523735103)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 3825508361) (lf 14362001425) (lf 3825508361) (lf 3825508361)) (lf 13356277955) (lf 14967070879)) (node (node (lf 1450129) (lf 3162411) (lf 1450129) (lf 1450129)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461699) (lf 1892455)) (node (node (lf 84628054252200188107210760) (lf 3342685) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023577) (lf 14698602707) (lf 7584178221)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 1117012018962530456) (lf 1085498367650955440))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 17046683665) (lf 129204227498147) (lf 129204227498147)) (lf 6778691653) (lf 14967087265)) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 139652339056726) (lf 1532083) (lf 1532083)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 3539303) (lf 50031738740763) (lf 50031738740763)) (lf 33539064422427) (lf 121510599237781) (lf 1957999)) (node (node (lf 12953329817) (lf 16107217008) (lf 12953329817) (lf 12953329817)) (lf 69823216705583) (lf 122610245001371) (lf 136904835801273))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 105565196386356) (lf 11611234469) (lf 11611234469)) (lf 6912925767) (lf 6778806339)) (node (node (lf 117108525670547) (lf 3375433) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363464596172608667668) (lf 136354877866086) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 8121032805)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911276699) (lf 122610110881943) (lf 140203907735783)) (node (node (lf 15235080355) (lf 12885426183) (lf 15235080355) (lf 15235080355)) (lf 140200551866543) (lf 12839492372788972978204) (lf 2072701))) (node (node (node (lf 1433745) (lf 3522847) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 12101532535097922191368) (lf 15772442787)) (node (node (lf 10268893331) (lf 3473749) (lf 10268893331) (lf 10268893331)) (lf 12819259543) (lf 16174948557) (lf 7449960491)) (node (node (lf 12684894365) (lf 3211649) (lf 12684894365) (lf 12684894365)) (lf 68723570860061) (lf 5973401625) (lf 9372026984762097385646)) (node (node (lf 1026915284114751620) (lf 16643981319) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691389089) (lf 139103053717709) (lf 17114710238)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 10920940896786177097736) (lf 15301640209) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 13624729795) (lf 17114587343)) (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 128657088397396) (lf 864788446912544912) (lf 864788446912544912)) (lf 1053955576194228418) (lf 13208337187768711561254)) (node (node (lf 101715631349911) (lf 3342691) (lf 101715631349911) (lf 101715631349911)) (lf 16711622837) (lf 14698569875) (lf 8389484621)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 104576584825608357357961290) (lf 1007667))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 105563317338136) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 14832836817)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (lf 14832738501) (lf 66527500755045)) (node (node (lf 87421711769747) (lf 3244397) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665770) (lf 990910679573217428) (lf 69826438324327)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 12953575611) (lf 999920078253867162) (lf 136904768684216))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 117110136316053) (lf 3539273) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 136355146301546) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 925801)) (node (node (lf 1946378261) (lf 3473785) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 118211661586583) (lf 140203907735727)) (node (node (lf 3557072931) (lf 14362001415) (lf 3557072931) (lf 3557072931)) (lf 9371810785588751483038) (lf 16980353243) (lf 2072796))) (node (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 58829979623499) (lf 6778806309)) (node (node (lf 14429659287) (lf 3408215) (lf 14429659287) (lf 14429659287)) (lf 101167016493206) (lf 6107603027) (lf 61030076801067)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 66526426865689) (lf 7584211025)) (node (node (lf 6912532515) (lf 17046683655) (lf 6912532515) (lf 6912532515)) (lf 106115557105825) (lf 52232909938767) (lf 140203706269886))))) (node (node (node (node (node (lf 548869) (lf 8523817025) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 12080783412) (lf 15503515811) (lf 15503515811)) (lf 869299194305052832) (lf 69825364418639)) (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 125357211287616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 128108474425509)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 5839151123) (lf 130857656139946)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 16711885015) (lf 132507192074417))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 15704662122) (lf 58827831894059) (lf 58827831894059)) (lf 8338874188302428700867) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 119861129461846) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 131407277777095)) (node (node (lf 7969822190145161576596) (lf 3506533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184565) (lf 48933972254741) (lf 8389533773)) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 122610379350227) (lf 1859795))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 126454038577176) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 122060556402848)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (lf 6376005711) (lf 7584161895)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559987) (lf 12617996333166656897094) (lf 69826438291535)) (node (node (lf 87650737709102135901454371) (lf 1187975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953575583) (lf 51133398294605) (lf 8389615675))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 4228259887) (lf 138550545711156) (lf 4228259887) (lf 4228259887)) (lf 1035941177349128326) (lf 15772459235)) (node (node (lf 7822230220957885309060) (lf 3178833) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 846776247694688404) (lf 139654083887216) (lf 846776247694688404) (lf 846776247694688404)) (lf 8781650092566125297862) (lf 136905372803301)) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (lf 35738222026797) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 6778429477) (lf 15301927012) (lf 6778429477) (lf 6778429477)) (lf 4362575905) (lf 139103053766861) (lf 16980345020)))) (node (node (node (node (lf 1335429) (lf 8389533761) (lf 1335429) (lf 1335429)) (node (lf 7046832167) (lf 12886089792) (lf 7046832167) (lf 7046832167)) (lf 4765294659) (lf 14967070935)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (lf 129206375243971) (lf 1044961022799544484)) (node (node (lf 48932092846103) (lf 3539291) (lf 48932092846103) (lf 48932092846103)) (lf 66524279119897) (lf 14698586323) (lf 7584178277)) (node (node (lf 86441664369572614550798358) (lf 12080021509) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 14564368537) (lf 132507124957360))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 16644186232) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 9371950412022486253726)) (node (node (lf 12013723795) (lf 3506485) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 131955757547606) (lf 12550840499) (lf 12550840499)) (lf 630853) (lf 1071984270166999238)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 12544200348022960848916) (lf 13429734147099646853164)) (node (node (lf 10805829785) (lf 15704342533) (lf 10805829785) (lf 10805829785)) (lf 1564735) (lf 121510733373595) (lf 2039929))) (node (node (node (lf 368645) (lf 3391763) (lf 368645) (lf 368645)) (node (lf 368677) (lf 138548666662936) (lf 368677) (lf 368677)) (lf 6912794691) (lf 1859683)) (node (node (lf 99516071190675) (lf 3457347) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363464596172608782356) (lf 139653278580836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 66528037642341)) (node (node (lf 120409073868947) (lf 3473779) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 12617996332616565440534) (lf 140203907735787)) (node (node (lf 15235063971) (lf 12080701492) (lf 15235063971) (lf 15235063971)) (lf 12819325103) (lf 68725718605853) (lf 8255266907))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 117660227125306) (lf 7449468971) (lf 7449468971)) (lf 12101532535098593296452) (lf 15504007363)) (node (node (lf 47830836371475) (lf 3375445) (lf 47830836371475) (lf 47830836371475)) (lf 12416606359) (lf 14027448525) (lf 136355549880548)) (node (node (lf 12684861595) (lf 3473791) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 66526426882133) (lf 9372026984762366017710)) (node (node (lf 125906229436579) (lf 15704580202) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421873) (lf 14832803997) (lf 8523604031)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 10920724719606016802824) (lf 14362484822) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 13624713411) (lf 14967038159)) (node (node (lf 1712273) (lf 3195179) (lf 1712273) (lf 1712273)) (node (lf 132503030849709) (lf 119860995244116) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 57731273482311)) (node (node (lf 84628054252200188107194376) (lf 3318163) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8120639513) (lf 14430134467) (lf 8389484645)) (node (node (lf 14966595743) (lf 12885426181) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 1794139) (lf 132506722107568))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 17046839422) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 14967054545)) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 125358956118106) (lf 1466531) (lf 1466531)) (lf 14832738507) (lf 1071983720075411622)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (lf 34638576050203) (lf 119311307415701) (lf 62129856929895)) (node (node (lf 7084274890716363292816) (lf 16643981317) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705567) (lf 120410684874907) (lf 16712007896))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 117110136283283) (lf 3408201) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447603) (lf 138553901154406) (lf 103916265447603) (lf 103916265447603)) (lf 14966989007) (lf 860261)) (node (node (lf 981886983818403986) (lf 3375481) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911211163) (lf 119311441649815) (lf 132507192058063)) (node (node (lf 12013887651) (lf 12886007872) (lf 12013887651) (lf 12013887651)) (lf 140200551866527) (lf 12839492372788570325020) (lf 1024093))) (node (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 12101532535098593296392) (lf 8634112179769926238370)) (node (node (lf 118207768879251) (lf 3490133) (lf 118207768879251) (lf 118207768879251)) (lf 12819161239) (lf 1080978823360118928) (lf 7181459531)) (node (node (lf 14832378013) (lf 3244417) (lf 14832378013) (lf 14832378013)) (lf 35738221977645) (lf 66526426882073) (lf 9372022478413690945710)) (node (node (lf 1026919682161262724) (lf 16644104312) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115691323553) (lf 139103053717661) (lf 17114710206)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920940896786848202760) (lf 15302008932) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 14161600707) (lf 17114587295)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 131955623329876) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1053962173263995074) (lf 13208364209916567142438)) (node (node (lf 101715631349909) (lf 3375461) (lf 101715631349909) (lf 101715631349909)) (lf 12953526425) (lf 8043744303020015894674) (lf 8389484589)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 104576584825608357357961242) (lf 811091))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 116558433779736) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 14832836769)) (node (node (lf 29139004465171) (lf 3195197) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (lf 990906280989769924) (lf 7047274597)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665754) (lf 972894631594852500) (lf 61030076833871)) (node (node (lf 6644080675) (lf 17046683653) (lf 6644080675) (lf 6644080675)) (lf 106115691405487) (lf 999920078253801626) (lf 136904768684216))) (node (node (node (lf 1417349) (lf 3375385) (lf 1417349) (lf 1417349)) (node (lf 846773498580123812) (lf 126455917625396) (lf 846773498580123812) (lf 846773498580123812)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 138554169589866) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 991337)) (node (node (lf 4093878299) (lf 3506553) (lf 4093878299) (lf 4093878299)) (lf 846779546229620890) (lf 122609976533143) (lf 140203773485287)) (node (node (lf 6778298403) (lf 14362402902) (lf 6778298403) (lf 6778298403)) (lf 1581121) (lf 14832853149) (lf 2072764))) (node (node (node (lf 1433759) (lf 3293473) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 58829979639883) (lf 57731139018789)) (node (node (lf 10671546515) (lf 3424599) (lf 10671546515) (lf 10671546515)) (lf 104465954029718) (lf 5704933443) (lf 109412288176132714901618730)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 8120901657) (lf 925777)) (node (node (lf 6912598055) (lf 17046757502) (lf 6912598055) (lf 6912598055)) (lf 106115288670369) (lf 69825364451415) (lf 8523849849))))) (node (node (node (node (node (lf 286739) (lf 8523751489) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 12482723857) (lf 15503581351) (lf 15503581351)) (lf 869299194036617376) (lf 69825364418591)) (node (node (lf 139273) (lf 3260711) (lf 139273) (lf 139273)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 3391835) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023605) (lf 6107586627) (lf 130857655943338)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 14564384921) (lf 132507191877809))) (node (node (node (lf 565253) (lf 3326211) (lf 565253) (lf 565253)) (node (lf 58827831861283) (lf 16107044881) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 6241787981) (lf 131407277777063)) (node (node (lf 7969822186296669536392) (lf 3539301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 12544200349672429731908) (lf 8389533741)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401632412) (lf 122610379350219) (lf 1859763))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 3020251173) (lf 128653061865496) (lf 3020251173) (lf 3020251173)) (lf 1026937276964839556) (lf 122060556337312)) (node (node (lf 46732801187861) (lf 3408193) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 131956697071716) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 8121032807)) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 12617996333166656897046) (lf 69826438291503)) (node (node (lf 11208532131) (lf 10200743943) (lf 11208532131) (lf 11208532131)) (lf 17114341567) (lf 68725718605909) (lf 8523833451))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449485359) (lf 139650057355316) (lf 7449485359) (lf 7449485359)) (lf 1035945575395639430) (lf 15369789635)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 138555109113976) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 131957033582820)) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026781) (lf 999917328870719638) (lf 140203773452495)) (node (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 4362477601) (lf 139103053766813) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 8121098305) (lf 1597573) (lf 1597573)) (node (lf 3825524745) (lf 14227767313) (lf 3825524745) (lf 3825524745)) (lf 5033730115) (lf 14967070927)) (node (node (lf 1187977) (lf 3506473) (lf 1187977) (lf 1187977)) (node (lf 7583834161) (lf 138551351017536) (lf 7583834161) (lf 7583834161)) (lf 129207314784459) (lf 125909249589412)) (node (node (lf 84628054252200188107210772) (lf 3195229) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4362543129) (lf 14295916739) (lf 8389533803)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 136903762026649) (lf 1085498367650955440))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 16912449553) (lf 129204361732267) (lf 129204361732267)) (lf 5704884293) (lf 14967087321)) (node (node (lf 14161207443) (lf 3522869) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 136353804124246) (lf 12148170915) (lf 12148170915)) (lf 761933) (lf 1071984270166999206)) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (lf 34638710399003) (lf 12544200349672429617172) (lf 13429788193594112835628)) (node (node (lf 12953329823) (lf 15704563818) (lf 12953329823) (lf 12953329823)) (lf 35738356244511) (lf 122610245066955) (lf 8120901689))) (node (node (node (lf 630789) (lf 3490067) (lf 630789) (lf 630789)) (node (lf 499757) (lf 139648178307096) (lf 499757) (lf 499757)) (lf 5839118407) (lf 6913040483)) (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363446580124630417428) (lf 128658296356966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 100949364644900102929465414) (lf 7584161893)) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 119311441748119) (lf 132507192090831)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 12819325087) (lf 68725718556749) (lf 8255266875))) (node (node (node (lf 9961593105864873607174) (lf 3375389) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 12101460473105837752328) (lf 15504007331)) (node (node (lf 10256524826167014998022) (lf 3391829) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819308695) (lf 132505178595533) (lf 1925227)) (node (node (lf 14832345243) (lf 3506559) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 48934106603545) (lf 8855513644349823500462)) (node (node (lf 125906229502117) (lf 16107044871) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421857) (lf 16980353229) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 10920940896786848202788) (lf 14630469649) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 14161584323) (lf 17114587351)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (lf 129207314768067) (lf 13208364209916567371846)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (lf 12953526453) (lf 14430134419) (lf 7181475917)) (node (node (lf 10671579287) (lf 12885991488) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 52233044189211) (lf 1007715))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 98966247473176) (lf 102816082649251) (lf 102816082649251)) (lf 97926681115943859833552900) (lf 14967054497)) (node (node (lf 1220629) (lf 3506491) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 126458467762266) (lf 1466515) (lf 1466515)) (lf 14027432133) (lf 1908841)) (node (node (lf 10404224882845128286226) (lf 3457387) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 32439015923739) (lf 121510330671253) (lf 69826572574827)) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (lf 11732417495893935505438) (lf 999920078253867210) (lf 16712007864))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 117659824472116) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 7181492323)) (node (node (lf 99516339658901) (lf 3457353) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995749) (lf 139653412798566) (lf 103915996995749) (lf 103915996995749)) (lf 16040730831) (lf 8121098345)) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 122609976631495) (lf 132507192058031)) (node (node (lf 8338730055520019054755) (lf 14227767303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325167) (lf 14832853205) (lf 1024061))) (node (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 12101532535098593280008) (lf 1876069)) (node (node (lf 10671562903) (lf 3539285) (lf 10671562903) (lf 10671562903)) (lf 104465954128038) (lf 1728595) (lf 7181459499)) (node (node (lf 12684861589) (lf 3309953) (lf 12684861589) (lf 12684861589)) (lf 35738221977629) (lf 8120901717) (lf 1974385)) (node (node (lf 1026919682631049348) (lf 16912449543) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557171377) (lf 9298154428528259072156) (lf 17114579134)))) (node (node (node (node (lf 1089541) (lf 3260675) (lf 1089541) (lf 1089541)) (node (lf 10920940896786848186376) (lf 15435874321) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 15235342531) (lf 122610245099727)) (node (node (lf 3422740499) (lf 3211569) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 119309428007061) (lf 3391845) (lf 119309428007061) (lf 119309428007061)) (lf 16711688377) (lf 1744981) (lf 8389533797)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 104576584825608357357895706) (lf 811059))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 117657945423896) (lf 837765199746654370) (lf 837765199746654370)) (lf 954875284410613892) (lf 14832771233)) (node (node (lf 46732801122323) (lf 3277117) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638579237) (lf 138553095848026) (lf 31339638579237) (lf 31339638579237)) (lf 1695823) (lf 7047274597)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550600218) (lf 990909030104334484) (lf 61030076833839)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 990912328639266970) (lf 8523849851))) (node (node (node (lf 1679493) (lf 3408153) (lf 1679493) (lf 1679493)) (node (lf 1433647) (lf 128654940913716) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 7181459491)) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163571364) (lf 139653681234026) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972615) (lf 132506789404901)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 999917878962176198) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 14630469639) (lf 55528894275619) (lf 55528894275619)) (lf 35738356162593) (lf 121510733455565) (lf 16980345020))) (node (node (node (lf 1695903) (lf 3359011) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (lf 58829979607107) (lf 6778560549)) (node (node (lf 14429642899) (lf 3473751) (lf 14429642899) (lf 14429642899)) (lf 104465551376534) (lf 5704933395) (lf 131407411765419)) (node (node (lf 2214846487) (lf 1106053) (lf 2214846487) (lf 2214846487)) (lf 95509714830349899919622172) (lf 14564384981) (lf 925745)) (node (node (lf 10847144907794593103878) (lf 10200743953) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7121298999747529801888) (lf 52232909938719) (lf 8523849841))))))
set_option maxRecDepth 524288 in
private def p2463063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e1e08afc97372674106810b0212060c000897901e2215440a887517822e6c4d44bc585560c5c17c4bc38a1615fc30b85609737012c4c08b9a97831b245dfc02500420cde19b821a977b188c2b34b9b973606aa5ddc38d0fb92e6e5cd8bb98c2e203c5d989b0976b14345da4bb7892e17025dac5d70b7522be41888ae97671d4c3f94bb18c561d6c0414baf8732019a5d6c82f11e92eae3408ba98a562e9e491894511e52e9647a8ba3923222b25d0c8d5173f258c4774b9d964622aa5cdc80513792e6640789b0972b259c4b24b91969a25525c4cb310f612d763108566910f114434b48438c9e1a021efc8d7128a256a106c1f9021604240c180e7004e0094011820d07be1adc44386dd136a2d6c4c68b5d10861e643cd82cf115a20bc47a8b90908712fc0fc8b5b131a06940258981004a008c00089791712264409b82b310d20bec17f8819063e0eb41e88843132a26f4037826f172a259441988a5172f0b4c1b083790fba26e25cac7ef0bf217f44038801134226c44dc85db172713c43234b8996b626345bc82a1114a22b4419882f116223d4410899506c62e2419d4b5d96b62634013802316ba2dbc4ca899106c62de415088a5115a20cc41788b111ea2e2419d8799172314ac4cc8b8f8b161ed25c4c02700460eb41d889bd0fee1ed4308858b13422664280852a97030adc15a801c910b2604001897900de07fc42289531109221e1ef8b891339208618f87b687bf08340fc810b0212060c0738025004600844438821136a2d6c4c683df043e222c41588a716f2264415982fb063e26541f2c3e505a52de65ad8b8d1319220e15082ce87bf07e40258981000600044bc826316f2220c0ff83df00de210c40c886916ff04dc3e8813896f307e45bc826316b626340258981000600044bc888303fe0f7c0378843103221a409b82a116a62e0419d8b75906622c21efcb5b131a12fc5ae899507c62dbc4c882a107be2e043cb8799106623e4494833496df0acc5b682fe87bf12fc5ae899507c60f7c5ad898d05422e044b38b6e9107012c0008883103221a409b81390fa22dfa5aec98312f60c7c17e83c50786020a410c10b021200940108b5d10412db64c1897b079e0f340414b5d84c6221c0858109030626044bc8b7503062d741f38b6d0306012c4c0800111f22e0c09c8b6510cd2d761318b5c910f08340fc810b0212060c073804b004a0084000897901e2215442b8815103221a409b81390fa2221c4da8b5b131a2e34453882b11162dfc10f4b8d8542009401182ce97170c7c3dc4b7f83f22d6c4c682a116a62e044198b6f16f30eb41ef82fd063e26525a9c287034a2d4a5b7c287034a22c419d8b5386c20f8c4ca831f0811221e012802116a6208610f833796de2232199c6e10f690b264ae826988e608a641788d8841b07e4134820d05921b2c0c1822906660cdc085810901ce2dfa19cc5eb0fb50cd622b8545099a1a5a164c20d030609a4114833906660cdc19a81f902160424073804b130200940118003000225e44d481ff110622144438819103a2084434884510b604e403780f10bf614045bf86b7171626d45ad898d0592229441988f9128e2de25c5c6b70db21b4c4d889a50cc61abc35887330ea611244de85450fde23f44ac896a96ff00940118021043e222c446882b105a229c4ad8b7e97131adc36e8b5f13692dee0378841102a23942754b77864a1eda5afc5850f6908360c1826904520ce4199833703f2042c08480e7009a012c4c08003000225e41068b5f02722ddc4ce850116f62e0441988f9128e2e0c0378843103222541158b878cae1e8a5c2c45308e52e0e28085fb08ae15125c0c025004622944aa8b7f859226345ad87b113692df618b8b6096f709a45aec00312f207fc5ae888096f3151422486b10c9a1e8a5bbc00112f2150c0788b5d10a92dd60378b5d10812dce27d852a96e3235c5b7c82d12b61ec25b6c83312aa1ec25b5c7530f252da6012802305921ec45b3cb2f114d2d9640a887503552266013802111312d8e27d899896c30e5c2044b5f90ce2d7640a8b5296b70aac18d82fa96b316145abc6e30f692d561cb87dc96a721d4025898107ce06aa44cc473098611da114c04d0096000c0008137045221b44a0889896a30a841b782ca969f22945a6c96712512d2e25d8066969310cc3404b478b221ee25a2c7cd09f61e8a5a1c50b0b02158259ec4e116792d0611e870a967f0a0c3aa8082967b0a0c0414b3b9252259c4444b398b7a0d243ef4b3787aa0f4c0414b358cd21eaa599c7590fe52cc648f8b2f92c6255a596c945125d2cae26e87f2965312d43ed4b1f906a2c7a593c359034216ea592c14d0b752c8e41689229643151c2948b17962e23e258fc72300a52c76313862501052c6e33587aa963320ac4778528962f20cc4764b1583e21a3a589c6b70f692c462f28066961f1d943b18082961b210c585c053106f206441b481390260022584c671092e1c22583c00900a6204c4af8834960b0024472895f10252c0e46e895f11c92c061c787e295ff125431285b695fb0ab41c0835895f70024037881712c2210a57cc84300dd2bde4a3896712a92bd620c84150e052bce28a851700392bc607d856295df07643474aed88761a3a35ccaed15922b4c35c8ae095db2bb456186c1158d2bb635d86cd15a1) (q (ReplayFast.packedGroup 6 0xc244c64b85804e00845c243318e2a2692086c0250046008408a8861105a2234487898d17c60d8408689bd181a265418f83c708020bf414381f9042904360108023022a2184416888d121e26345f1885f1056229c012810d132a0c7c587899106620b3a587c3bb161d243e012802116b60c6c0fc890e981b04b41b08bf713220d8c441898c97ef0acc1e88358821b20044dc810d1322220c4c6836317c5220e5ad81f917ed04363ee8361071a2f8c4c6410b923e222a027c1090306039c025800112f22674078885510ae205440c88e510d204dc0868883062a008c010811510be2184415882d114e23bc46b8b8d131a042c4ca8bc5078e26f43fe8803009e26e2085c805137a04b40854c0b8c522ec63b387f2809f260c4bd804f1302009c010801f05562f1418b839705f60f0c1e282df0106071c25f861515e613ac2b3844908dd220e2be810c865f220c4c6410d8096060c000897901e2215c40c8869026e267408480e7136a04341d6832f17d626345d88c0917c700940118021022a0b4c602885e9763039c4da810d133a15a43dc831f132a2f8c106481d8fea2ec43fb410d936a012c0c1800112f203c442b881910d204dc4ce8109021a2074604c30117a1216613f8082903b008c010811510be20ac4538b8d131a04e62c28bd4821b26d40258183000225e40788857103221a409c813710b2207442288950212039c2b4810d171615a44da899d009a26040018979132a2f544c68b8d05420d8c45288a7106620ac4588965118e0cec1f4826100de08ac10686010e821fba433c04d0096000409b8867102a22ec1bf4c07864a1ee2602c963114d300e36387b098031b743d84b738a562dcc27b89a117ff18342b04bfd8afa26d25fac8d5123f258c48f4bf3872e1f925f0c95d17b72464431420d841a26f25cdc80513692dfe5bf857913312dfe4bd8b430a161ed42b184df0d2b200440389b913621b8c2f58465082614e21f3c73b0d3d08362bc8be08217009c0118617178626645b9852b0a5e268427b85c30b7504260c1812d01ce0424085820d17360f9c4ca8695163b2c741e383bb16d326f43e58990963b260c4bd8b6913721f0c3e287bf134226444de82b306be1fdc17f827916392da64c1897b16d226443e587cf0fa226f44d689a10fea1fdc3b28b1c96d30acc1c383589627012c0008b7e92ef0094010890f97fa1eda43ec31f0f6e260c00f839705562d6c16f8409038e095c14e86e503e5209637182088d2b26540d2804b130200040d5887510ee21f440a8819104a2104433890f12ee04dc09c850116d20f1c4de85fd0d2a26d45ed89b9004a2c4c5fb8b5113192f6e0128023173226341508c008d2b0f1c4de8bdb034a1a525e0c4f10f291a561e389bd075a009401186951733260c4bd83c3078a020c00f839705560c5c20482df05f6095c0e381f3053a082427886df167e1e2a5b4c995004a008c5b489b5063e2fac201898d06c22c4c1694b6996d226e45e08b6d8ffa26f25b4c501132a013c0258981004a008c4bc87d3173226341508b6d059e0cbc45288ad16d220cc41788f9120a23d45fd85d517e617f41d9859b0a8a13240374bf38fa61b5c4084b99872e0c5c2014b6d8a022f044de85fd004a008c5e28695931a0a8416788a5114e20cc41588f9128e25944ab85450f461fbc3d884490c9a1a5439986b70d5a26a21f3cb9b041a042c08481a5025a039c1f38b6d136a2fcc5cc4b6d98062ffc5fa8b6d1379300e3cd802500462fac4c68c0196260b3a5f9cbf317ff26e43e287bf13220f444de4bf3930625ec5f98b6d8f961f243e38991134226b45b685db0c1e12542de4b99930625ec4078805136226f43fa8b990fee1d6c30e8082961f0acc17c43e7973608340858109004a008c58789b507ce26e45fb898d16260de41694b13804a008445388ad105620bc44588f517f626642c58b1297fb1adc10d4bfb804e008c5f643e7804a008c1f38bf7131a0b4c5fcc3610fb92fde01380250046008418d87b90f6e162c35b899909f214ac477882b1116086a5fac98312f6009c01183d707b2020c30d8b330fe626c43b3876309ae26a44d686490c8e195c2c585c3133214bc22986c311ea1a6c4178930961f2c3c4c1897b100a2fce4de83d707b22e640414bf18eb213c43c84b998c362ccc5cc4bef887a019a587cb9b01ce04b4084810b041a2c3c4de8805136a039c5f5898d004a008c1f382d3059e0d841b1829f06b226425f6c4f90a550f9e453882b1116009401083e704292fae155831b05f12de6455821b16df20b44464b0f978226d44c1897b0fee1fd4308861b0c3a26840418b0f0a021da414089ad13520bfc5b78657053e26445bc8be98f4622944b389469783260c4bd87f70fea186c30e80830ed22f044d44be78c2e1fda5f2c3870fb92f8e0c1804b000225e41d8813701e221a44b0885696cb03c45b28854977f1b745df4be1978626625efc7530fe92f7622f856697b71ff44dc4bd78be61f6a3bcc77908ed2e6e4ce8b9b136a08340848183009600044bc80f110ae20644348bd7026d2f662c087b897af009401180210b0a2f544c682a1059e229c415888b16272c4c10d4bd586361ee25e9c5850c2e19242b085650a2a134c2324b73804e008c5b94bd18b0a1ee25e7c5810f692f3637087ba979716045e4c50b0ac5) (ReplayFast.packedGroup 6 0x17c45d74c19965212625b2c46116c9305625d843e9827145422f86ad0ace1d5c3aa8101010530362c28aa697ff12ec2224bc98db62f225fec091012a28542c28648971b1b6c36589f1171a2b425fbc75314412f8e36a8acc97931b545634bbf8d6e00b401786cb0daa26ac4d38bb98cc61a325cdc7db0fba0e642f34b9986122c4602081148bcf179c5884b97878e1fda5c6c76701052e162c18bc8965f2cbc3d84b7f8c2a190a5b4c6690d15235e4a288d696cb1d543564b53840a0bea59fc43b0d110cc619889ac92f72e7c4ab4979905e25724bbc25b00cd09a61348696921f0c043db48fd906624a434d48d98e9a1fca460c95911f922f634d8b3b043522c658b8544911b259c47c4327864e2d1a431c3270f710f96147821e876f0c9c027c5890f71000602789b5062a0002026c80b0099043603783b7108e2504460404d916226e2025c4e70c8d0006000804f136a03ac08680e7130625ec1f28995009626f41e3804d0f621fdc3fa861d0c36020c3ad876913621b044d4404d878e2f144c68025004600844ab895b12ba20ac416882f114e223443182cf05a6045414f8361034a0bfc0fc8215050e1012025c995009a012c4c08025004600843fe89b911b22634487899917f623bc47a882b105e217c456811505a62e340d5837f10ee258445e490f867226e246cc02300422f145cc81a5022a2184416888d167d0f96000804f136a043401280230042202c4dc88b1131a0ce44cc8bfb11de23d4415882f10be22b41f281149163260c00f87db0bde17c4033839d0fb922662298696909719943d5446f8bb61f82000c0e7021a013c4da899d109611bc4ca830d009626040118021000225e444c882b10be04540bf8b649133009401188a7171a0b3c4c8829f07760bfc0fc8bbe88df0c340118021100a11ba425c04f136a0c5442548838cca1a2a425c04f136a212c4ca80e7131a2f141e389bd021a008c01087fd113226e408a81a51731212e02789b50626267408680e700460084458846f937a220c08a81a508de212a458c04f173511be5e189990c2e009c011802112ae256c415882d11de235c2374899804e008c42f882b11de1ff44dc8397110a266429785c30fbd22162f587e49107218c417895d10971ec45dc86c7135111be295852f09ee170c2b386470892139c237482995e61eaa1f1c2ad07020b7a106c917021301bc414884a809f0434073810901d6013c441898d0612220c4c6879b004a008c167820d115a20bc47a8bfb07c5220e5f5831b11060c3c4ca8b0f078e2da2027c04f181a039c0278301061e26543dc8beb078630540738109009e0c04086830f132a1ee42c5899917d60f1c4de87b70d6e2fec477882b11aa226243ec36f06790cbe494896711a5013e0108023021a039c084804f01d608344428995063e2c3c4c8832f022a21f44c6831f161e264415087b70d6e00940118021059e22944538833105622c4445897703f20bf410f83ad16a60cf243ec10901ce0434075820d110a265418f87b70d6e00840118b0f13220cbc08a81a5004a2f145ad83c7078607e44de887d1372086c447882f11b222665c289a90dc61ffc4d8432f804a008c42f8861105620b4453888d121e0cba442c0250046162c4cc8883131a2fec47a882f115a2e5a1f1c58b1331083644283e30419210e47b88af05a50f8e0d28bd5131a009c012802300421ed435b83e3043e222c447882b105e229c47788d905a611dc1bc84e71372192c2e185eb0a5e26621f1c6b7004a008c1f1828f05a626c445586e30dca20b44d489a51246210a442c20d0042008c08a8861105a235c4468027004a1ed435b889908e6086c10f828b08a6221234ac7a70e090426073899d0212161434a89bd0f9226845b9c51317fd04264ce8c090211224618087b8821326742c2820d01ce013c086810913391a564c1897b0c2e15943da87f70fe62cf4352819317a5042634a89990f6a1adc44880270046008447688ef106620ac482885f11aa04542398477034a112427385650ac6192c2fc860d09ee170c08446958a162d0c2b184df178626f43da897b0d292c76209846496270c6c3dd4891804e008c5b9410d8ae60432434c38d0fc5219e0a6835e821b04345fe48318d6e1e5240cc831112104362b4810d041b2e2c4ca410d933a039c106856901ce2dfa084c59d1341013e0738023004204b4084804f163a26540868819182626d240cc12d163a2654187879b004a008c010811510be2184415882d114e2234167890f131904362b98183009e2c4c434881910ae00044bc80f0809f04240c180e7009e15cc086886713692db6033843d0d1d210e01380251085219e18a8c19132a04b40118021022a217c430882b105a229c4468b3f131a2e345f1899106c2219c5fb8b6c967f0c5c155898312f600940108bc505f60f0c1e281f90106086c10a86b70d921b6414389a9136213c459f879298370f1c5e24c1980460084609c313022a218c417895d1801043602781090ae6039c0868c13137a0c3c4ca83c717d63032134c2691261304e0738109009e15cc0868301020a0c3c4ca8c131819305e32786969827039c1558b5b17d62f541e187b7182626a437189b10ffe30564dc887d072e18f43f24c1392f6007c3498209002e071c16f82e3072a162c0704c1188a6303e327869a981b))) (q (ReplayFast.packedGroup 6 0x1546468a01192632543088c8f0bee1ec46438a05018a31ac47a882f078e22b42028361070e310c1664c878d6e02540498091072e10143f88793190d325603a8071146a18b42ed8c90992715b4049809112ae20ac4778c6b018a281418b8c1b081228d41cb8c918ffa28c2647c09301220c046174c8d8ada0244047812902460c0405b8c6b11de20ac645c957180131f63dc8a15142217e42e18c7d19130c845004c8189f21b84510856b08a622c64588c6a98fb2f54502830109f215bc0628c6b11da23bc419882b11f2222c18f8a0d0f6a31f42a24c7f83ca0b4a63ec6b708a6288437086e3143a28a402081e507c92c86147821c8b4b039c5088a1509f217e42e18091011e31f45028b21145a15b42a385a511f202dc0628833140225546404b219422170c2fc8c7d140a039c50a84f918fe28042b780c5164131fe048808f00aa261c079832101c604aa63ecc7d18fe2f545164c7f81ce285427c856d0a8e23e4419895518fd3206640812a98ff28542b68c7f01e62804642c315180132061808c0098ff02440478071138a31fc0814c7d81ce285405b8bd5145a15b42d2c4f916410b6602c80550b4a17dc16c87dc98f722344aa42db816e03141708a0485b31694642805900aa18bc2fb807100ea18b463d87a90f4a284450a85f90b8631f416d8a0112f20be43fa80750b520d8403989c500ae3204502838d05b208fc3848a2505fe08243a986a714521a2c3868a1c990f1b645144c818ade03146358ba519013216038805501660542640c073138a015c18082cd0542282417f835f04821d74104497980e22714057810285b71e945088a1509f2024404789c500ae261c16d8c81024604ac07380af06020074190841703e228b4347856d143a151c3688863920225e43d842db942a02440478863145a15b416d8c7f863204aa16dc4f90122023c05b82da98fb025404987f10f2231f451442db98d60b6c47681291066039c63f4c8386421ee2640c055130e02a40714c7d80ae015463e8a2d0f722f541f583d1074131fe47c854698fb203c1e38a0c98f7006c00b85a50c2e147263cc09501261d343c84c778866149a625c5470fde039c1d68bea8233289408c8c4a98df18443234119823228943288c77169231ba63bc923105a23cc2b487db0b86162c508843318eb13e42934c738e661a5a638c51b029d1b36512856902321b34637c58b14211b3632884f9086614ac479882d12461b345a44c6d86c21f8a635c4f90a51318e44c8a2098c31aec57bc7a315ee1ec262bc2050d69315610286b0904b126c2e046cd8e1a28a433fc6b71879084639d86968233289433f882b10be222c463892b0d9a28b46308c570ca207945028095012631ac0838a0102321b543868b5b145207e43c887b70e661a9c6314107941a31ac05b81d90ad201cc4e28055130e04141878c550556039c16f836116b60be40fc83ad0f6e1adc1088107043a162c14780e11452005c4124211861e045410883e898d70764633c2ab05c5315e3668c57145931863668a2d18c20c940f28a0498c328940f28a0501260244630840898630c6c15582de8d9b15a433f882b12ae30c450686cd14421aec6334c6988a61a6a366c6cd18cf0c443d846cd8d6e1b345148b6b100a28d2618cc31012602440f286d3140a0e5c3d883010811319618b8408986328c404980910da61ec418087fd186119fe512867f0e2a0ce45184c638d32288262dc42b089611ca62cc503102531562b480410221313e20387f10f2119fe62781e5140a252447781d9144a15a4508867f0866316233fc1e5140a19fc62785430632164a627ca150b0e2894625867f03ca078c0ee8a1518aa318c5088a0511de280451286770ad20254049809100e601c4219870d18b628a42e186470fc6313c3c885530c2e0b541cb838d0dd20f6c35382fe98c715fc50a4c61872e312a62acc550b0e280262fc4fd09fe2c1a62ac8ef144a15fc0f28a0503ba078c0ec8a110e2e317c4e28987016e3154171840b055e0ac400e4c5f8ad2025404884330a5e14ac2e184fb0c8e183450c4c5b8a5e149c38b8c5e8cff079450281dd03c6252447781d9144a15a433f8c5718b628542c485811402284438a871714621f6c2e1852f0a4e317e27e8c5498b715a45128c5918b6284262ec6e30f6d316e51286510e2a28c43ed85e10a662864171850118a5316632884f918a614ac05b82e298af28943d98c4e98ab270c4c180850176030c5834c53853e0ab43d187cf141131462f087da989f1c3461e8a28902f258440b4b0d961a01ba626c6fd09461202625c7151461312606082cc97db03145f64c478ffa28d2622c30705420d8c1654c4385422822620cc3b144930fe51087530f2120d641a8052987b0254049879498771c345144b6b812a024c5b5481589f203142944813902a204a61cc4530a8930ce04980910f62202c3fe8301186530de4ae8bad0a5130d63ca8a2898672834618ca35185f0f1c2034c2d818a0b32615c4650acd16a63d58421183216a43ed4c298446089c2ce859b026204d423f847b160d23764af88dc874b1054259844487470e9403083a2984f14342dd4bd78fba2f5c1cd4c258c9e1944569874b15b52ebe279879487370e6c5d74c23896e1a22610c5130a1617da60fc75704061aba60ecc1d0bde1f6a60ec7db0fba) (q (ReplayFast.packedGroup 6 0x30dc5028397193516a651685a90d6e1b5c64c8a288b53280427d8a2d0b860c4c3d8895712c623bc2938427186e281416c8987138a01d416b87a50cc6199c3348c2b01fe007216bc987138a1f7434782d703da20a2206c5690da210cc29382db965e23ba08cc9570f61015e2b48a1905b2170c280840d145a162c2c88a111402015c50e84330a4e23b44b388f9120a24a44b282db146a1f242fe859b0b4a11e451085a9192e28a436781190cd61c0a2d4c5690126024439987ef18960eb450280c50d9a1d2c51488070efe283216dc7f30e660b6c510838d88a61afc60b42db8ea61d746204057881a28b402c80550b1617dc2c88a011422286428085690b86015c51a87c90bfa1b6450285a91402150c03980710b860c6c15587b7190202dc16d82e3071a1a143d583db12f22faa36cc0c518d6320447688ef12ce258c47c896510be1514224845314421edc331831f0d5a28343998b9907c21fba02bc40d145a20cc02b45a9812602441928b6080af016402a840d145a162c2fb82d90fee16445008a1100ae0f445044107802e006c28e4057941a15a42e1832d00ae31ac47788f512c6246442f888b118e22b40838a05060a0d8c15082cc820f283418d87b70d6e1b94514830f051e0104083821e80af0b643f9807300ae01d405b80c5140a0c6c15582e30f6e07b437286e10d0a16a411f87090edd103650c82d900aa01642e188310bfa17ec2ff8a3518c617dc3f98a110a0215a4048808f081a2dac36c8301196628344078a290ea630d4510892b125e114c4b1894511de23fc6358cc50a911b665b587b112b625144978c35197d19fe422806e881b1ccc50885010ad2270c042898314020c4c36c8a0d101e310c514895712b631e433f875318e6258c4a28a25144223bc4a4892f18d6149c5a286970d3202ec20681c10012206c4a9884503fa01ba36ccccb14521b6418980930122330a665c3130126024433f8cc3986e28141cb83c70809318e50c88310bfa28d42b482d9012a024c2f58a31198620244058a29141a318c5fbc6b717ed318e3d8895b128a24bc1e387f9186b1ccc3a98c7318c52df62298548906328642808831146a2df440187fd145228c42f58a110ad2170c61a895712aa258c4b388ef11f2149c2a284270866114c50e8a211993198c663c6df0d112df64188a35012602441808c91100a2834204839706162812189c313061a28345be8a04998b02dc073812097ef1e4c3638bf6998728c44058c8f141920c64188a1899830f1c3fc483185b214042b487f3106232fe514880f172e2832417c6e1105e2872418c733012a024c3a98c731442114c2a288ff128a24bc418869696d71adc36386d714422dac5144cb5803205344124c958dc2313e331868a9067024c04883c70eff0c7c20342d9996a28c465f8c95142a0b642fc85c30126024402b80550efe28b44058809141a28a42eb8a190a021f0c6278cc1106623e4482859d025a0c741e38a01080a15d42a380e719860c5c1d44cc380e6015c15987f506be1d3417f81cf048133061808095012625543ca86b70ae21ec2639c7530e9a288432b8a24989f02540498091189d1dfe16c877f105b162c3dc477f996a28c416c858b05b21ed435b8c95142a17e42eb8a190a020c7c1908a0d1402203451486e30dca288450e84530ae6193c2a288ff105a24bc639877e997f325416c807500e2175c3164cbd8e661e4265dc2ad06b132e606d812a992b185c51a8cb51462325416c85810f72185c51a8cb514620c7c4008a0c996f0c840944cb58bd60b62659c093012230ba658c735195f195c34b4cad85660d5a655c3ad0fe9329605b8ca499532fe41654ca781f62e12652c4270a791dfe04a80930f210b6616c86170efd32760f2868099330254049878e992f02540498c898dc61e4a63ec6e50f292bce370877292470314167477f946a325c16c8a110b8618bc3068a1909f6326451687b90f6a1dfc5ea8a0515e6288450e864f0d6e07942198b49124620b4479852d018a3222579c6e514520c7c64e492d92d6229e4ac892c8eff1ed403a89c5130e1b8c3708a29143a1c34512866b0efe0a7c3d585a915e61c2411e8a0905422f54502477f8f721ed435b86e314521b8450e87dd06c20c043bf882b194a2812415c1e505962e745a4477f8f6a1adc3dc83010cf61f741b08ca5140a0b2c453882b1116201c3bf821f141a010463e4ca5980e32764038a0c993328d416c860d1432284427d862f193a28144028c991419328e4018a288a4b229448e82cf0a4a1a0261ac095012630d43d84c998b8602540498c991946280461b8c358d6e200c61a4ca38122023c650c0fb193f0c740944c378af6031461b87b0993302440478301061a326264ecc97146a20145aa8a0c993720145064c99940203ec0944b7d812602445be4c9785b2016402a860d0bed32563fe8a2c9927005c00c8674990f23ec4b1894898fb0ca45004b1786362812417c6b70231169627c84530866151458b852685b30b645088a1509f217e42e18091011e18bc2d28c7d105e28b4506856d190e310c4aa8957106620ac47c88ef0a8a31ac29380b7024628040628453086628145108a1d191b0aac33187aa990f02440478301062604a45004c43812a024c3d886b7101e30d2417ca11142a31f4516856d0b4a170c049809100b2) (ReplayFast.packedGroup 6 0x21ce48c890a90e324644804411928a10423d1c9510f4521be4a787a2909f252c3d1484d928e1e8a424c94d0f45198648d8660899f238c2674411919a10420e2c87f03890636439818c908f21c40c6416790de059a051c84d014520fe42780a280df2124037483b908e01ba029c83f00a520e641c8052904f20ec0294009904e0022411c8230011207e40f80089037206c0044b418ce62d02614c7cf185120ae36a882a982700546094c37861a30da65ac51b19690f9e32b83e699a70ad4669481d863a207260fc66f183d0a460458290835702240d540cb8046032a078c03301e103be01980ee83ff00d40ff4459806e116221bc027086d13ae04684ea8193008c0644d1d864a0f8a58ec03f163930560178c1497ff00bc5ff4463807e118a233c03f08cd11a601f846888cb00fc2324443805e110a021c039008513d604a84f481bf00ac06f40e180560382071c02b01c50a76049829c8537024c14d41b5812206d259ec03f1679040e01d8102887f00bc21f40e5805603920fbc02d03ed082601e8208888b00bc2224441805e1102223c02f088d07ce01681f283eb00b40fa41f1805a07c2625c4b318950e9601783a49a3701941d54d19892a16da68bc1b30c952e1e32386430366164a4a4c96312922e1a68ac4950e05344e24a866b0ebe1c0a49bc945126d344666e8a9c9a1f07e422486b091532564454493592c624d2686c1690805342e0cd83589a1314045494d0789e6191a682c46109c92106420806e9a0712243814d018c221fda66cc45319b132be2298cae99ff03041be82cc99fb058c1664cfb89b21c0a41ec053122a20f267cc5fd19ef14042a24cf58f520d6266accd5152d33ce3278a9699e31c3c5504817902e002241bc053106e227a677c69506ad33b611d835699d707643484ce9816e0b32467c961119d07460e881cf06ad339e3d386650cd209041ab4ce584a60d5a671c7151535338611e835692cb0aec4b24cdf8a261eaa66cccd90d2d33763878a9a99b7140454a4cd98f3a152266bc2790e09335638f8a9c99a7081417f4cd1833a06845a14c558cde3152665c27d048117d62fa85f300cd32462f785f100cd321e031806507412fd60d083da97a70b8c16f817701c120761e280f705f11546017868c8a6314c42a8803b007a2d6c4e64551999a324440e85510eb6326a5e5c9490f4515466488ccd0aa22f4c0414269808209a259bcbf508e514c62a88bcb0a622cdc4f28c818dca2d7a59bcccd192220746668c91166e332a2a8cccd19221d4c5d98b570dc61fd431585510d66216601e885897971d3464d453198a6333464887dd06c214c41c38ccf190e32045e589e8999f1d6c1e987f4999b18a45994ccb8a621f72662c02b005e14f263bc4fb18ed14c63ed8c9119361d643ad8c870e9a1d4c1b08cc500ba096c1cc8ccb002a27a44f68657179627943728ca30f6a14c460a4bcb8d7e2f2a665c0830c561fdc5e9c193033a2f4a5e5c03b007e2f2c4ea4cc58fb605ec15e83a11987185c5cb4cbf83ca32ce2198ba699471b943484c9d87b21fda643c29f0542321a64dc6170fe5326613a878c97970c0c4158bcb13b1325e28585810a7532462a180590fb5321e6438c81007600f46154c8181062cdc6404c8793a2020c1ec8c818c561fda63ec9f5010531e60ce856698c716ec2de84210935314e3278651159d042e085821a9083257c4204c4b882a126a621c7a3190e1512620c449186530ee03780ef108e250442d4c3585420b2a5d3c527174e1a02619c0e70a9130ae1e882fe905f21142a242d780aa176c02a85d71462016441782d9012a02442e18a110c9215a42c88a0105ae28a43ff8a351066203450642d7944213e42298c2b05ae2872615c4330d7a149c477c8ef12c62354512c04108e5271611e8708905f016416c882f00aa2dac51a85db146228942a189c500ea30ac3a587ff145123c64ac88f0985719ac356846317fb125c3814b6b8eba1fca512c6e10dc6287451489790e3e28c2417ca25105e1b843718c3b143920be3da8059105e25e45128c3d14521c3c518492192b2248202cc059145a0b645fe4b2f8c9e1afc64e4059942a016451a8979192124be332868880b301542ed8058904b1124073856680b328c402a8b2f1452144c16c8095012201d402c86490fee1fcc2b487330ea631cc3a68a21144a1b1c38a8c33143a256c4a2892f0d2e11242b3882505e61eac3338987138a00745b58b34904b006405588248e031c041af4ba38162053a5c0c7350d2d2dae4c389c517012d8615587aa968b0acc3d54b2f92f220245184a09886614ba4bcc5db00a925960558358925314dc09148f983ca0b3a47ac453118f151434b8845965a23fa02ac05505b220c604a80910c911b6634287aa8d9b072c34745a992f6149a206c2b10f550c4e24c870885af02540498c7c80af142c2af405594320b6404a809300aa271403a80590b8615a402b8a1517fa15fc2c38a2d142217dc50084fb0626103450e85a90d9a2dac3fb86d918f21d4c6398795144a1ec461b8957140a258c47789490a4e14a46298427016e0b5c3d286670d0a30ac17782e28db3170c2bf8a110b0e280427d86cd16d6161c50083130afe284436c8c37140920a647a8ba305991b663ee8a29072e203c50646cd89f628d46518313012a024c3ca87dd0d6e)))) (q (q (ReplayFast.packedGroup 6 0x79450d4e6d83660c742014e6b885e11b2734cc1d1063199472e42d985b220c2733c02b005e266c2f5854085b3024404a82d90c9539962f58e638a1614ea730c1b30b0e328272fc5db0fb53976016802f0d1d396e01b80330a91396610f821b04c60a4272bc5db0c1a191272ac05311d5394e2d1859b026a04c42e28b069ca3139c3254de585420db46f24e4f8b8a149a050c5710141382e44d809d1c15393618583031519392e062852a9c931a5c3ce85449c230ad4708426784ce09bc10e4e478cb607ec34c4e45882a390e25984409c8319743964e3f89f6149a71bc44b1c6d38f633186ea9c7712cc2df4e39861230b271bc5030a8938d658e853c9c6722344694e318b121eea717c4f90a8932de07d8589196d38b61848c491aee2c2a70bce170b6d38ae6d18ad29c531a3c713c94f0e11389628d82b70f55388e0ec8da29c432b6c3288ac89c3f0ad470ec6730f55386e15a8b349c33066c05a4e17833616fa70ac2070d69384e07381109c23080417b4e0f82d6029c06f4cfd85420db467e4e0d889211d2705c22b068538260ed82ce98930a841b68c489c0f0ed41d98af8940b281400880150026242a702c48311c2014c4e080089c0701040894e018c9e1afc3404dff8026246a6a8cd51019502862a58545014203ba6fec0b705a137ee04b85050a8d37e63958727152e2a746fbc6e5104137d614c84069be71cec56940218046008400081109be3274c4eb8d53138d37be07d81269bdb22b45ed81109bd7076c5834de98a0a02742a34de7887614e2674cc0519d214ea6f2c0c705a1378e28985891b09378627f80bf0a51377e59688489bbb193c41544cb899615126edca5f0e6e29826ecc0c30229375e2e18c6c9bab193c5a44dd389fa13fc40b40f1813a03c26e8c4270d19373e0e7823e9b9b10fc3474dcb89f22aca6e4c82918d5371e2c48c829b8b08142308da89b87021c045821e9b8310cc36a85270f3a2d226dfc26704de085a6dec5270c9a109c3474dbb958e1cdc5624db995121cdc5454db78b12262a6dac99f1316013e194804e9b6728ec2c48d5a9b6313f432e884e9b5f19cc11987049b5b13e42a34dab85420db406382cc9b530054008803c9b4f19943474da5808211da6d1c6630dbe1a2a6d0c4db1895367e3a586ac9b3b1b843444d9b884e2bba6ccc30b1aef0a846bb4d97859e148e3ce85230d0136565ce82ce9b271b845dc4d9189fa13fc4094d8f8daa2d226c6ca850dc22a1a092c0fb0249362e284881a8e5f1cbc029893e9b13287c4f38b0c994b079448f8c050d0232941674d87816e14f22c1c50b0b06361607d85609b0719746c0c507119935fe0fe81fb15f535f627387909af7109c3444d7981f60be26bbc36b03c20b2a6b8cd711aeb17d43ed4d738a12141c0998afa9ae319943ee825b04aa1a3c38287090876137460c4c29916a2424614833a9adf109c0ec8bb89adb07643454d6b8cae23d26b4c3290f79359e27084629acb139c6b1c7330f15358633186e10d59357e287843b084935761da83b31619356e3dc831f064228ea6acc58f1905355e14f80e705f1355609a8b069aa7163c6a64d5190a620e250cca19002a004400988c49a9f0a844664d4d86521ee26a5c70d15c5352619087b69a8f1f2c3e88ac09a8b0ad41044d438b861f6a6a0c81b11bd34fe273878a9a7b0c441858a5292b30d8c4ac4d3b8f961f245374d39845e1c1a69bc6290c56005269acd21083e158a699c9010e2a2452698c0dd072a0b82697c3150082087a696c27d0502075a695c2030d6934a6564871515b5349e11e87049a4b136c3814d238f8a1f0453a4d21807e00ec2b14d1f8e1e2922609c7c30f822ae25e5c19b029d27f656f8715159927764ee8ad90e2a2b1a2a8c02d0aa127e6016802b05c527d633989f1855e1eaa4f6c7c50f7e29f24f4c50f0ce21eaa4f2c19f0205278633686ac8087023c02149dd8e1e1c7c56249d98a7a05e429c49d5856214443d549d181fe0be24e6c7c30f8a29ba4e4c2510e0926ee031814e934700fc01e86b492ff1a3c4a7c1c9129d259e0f28b5092c70c84521496185c60b8412d81f292bf143424b848f0b4e110429c495985420c0c4a9c1e50595254624b8424929f094c0f8494d8cda304a2d2c56b0b4900764d9801c9297267c4a549479336251a4a2c997128925064dd8940923726dc48d4919937e246248ac9af1229242e4c7890a920f262c483490593562412480c9a71201238e4c988e2918b268c4624083930e020a01cc0290071010e0148042810725fc0414015802a020a009c013010500460088082803b27c400e494b93ba00724a3c9d9003925164ea801c928327e400e491b93ea007248cc9fd003924564f6801c9217273400e490793920072482c9e9003924064f2801c91c7274400e48c593c2007203cc079003901de03b801c807f00fc00e403d807a007201cc039003901ee03d801c807700ec00e4053918a014a004c8c5001101be48a806e90472454411483b928220ea413c941104d207e4a0881e9037254c40d485392a6214a44ac9611129224e4af88929103257c440485592be2152427c959109d23364b18bca8147258c05148cb92c6241a459c963116521364b3884c899f259c26741c592ce071245cc96712090636465818c90ff232c45c48659196219241fc919107d) (q (ReplayFast.packedGroup 6 0xbac48d830b0aa2003c006800b05d6246c14f87b112ae30144a9405f80be26fc73d800d0016003c155890b06c21f744a0836f11c60f0466787f50fee100c3ac81950105017e73d8551001e003400582eb12360aac485829f0f4e261c017805f005a1ff44a0830b0d1e1f743ed89a706c2170c2ed81e50596231460284fb12ae30dc3d885691d3d1546007800d00160bac48d87a70d6e154436989a69cf7265c73d8ef7937e3bac6da4ef38c362cca775ceeb0fe62ccc3ad8ef187b2020a775c61b0c3a3ba61eb80829dc7003c006800b05d615dc48d4e7b801e003400582eb100a246a6f7c7fd1281375e23285669b6f1d6c3ac80829b6b1fd43fb875b0eb232f630e808285d70bac77b4c098b0a301a5fcc80700391a3614384e719790e86329865510250d160f28ea885d70d145af800f068a3b8c3d3805f005a3bcc1a28c09068a3b8c4cd8543074236d42bc80c508661adc005800d001e0bac4a0829f0d1a0794597c43316920b3c3ce8e7a921f003c006800b0dc62cbc48243a1868a3b8c4cd800b001a003c1758941053e265c48783a113662fe477e490f868a0c041828db70f712246414852e8d1b0a7c4928927175a22bc1668dd70a5d0e863bb86770016003400782eb12821b9c15e87a700ba016c007800d00be002c38689150fb61f741d0834b0e0a1c243af85db09310bae1a28ee31336243c4d388910a860a7c007800d00160bac1bc89451b6a03142bc87d90d190bae1a28ee31336243c4d3889105d60a7c007800d00163bac776490f868a3b8c774468d88661a342974891921e22425dfc02b005237ba487c345001e003400585890612241a175c90f1de222ac4568b23175a3bec3d38551134e0d14771899b0866003c006800b03ca2efc70086810e3e1c544d5879d13662454295874b0ad21abc17587ba9df70d14771899b018a262c2c487b49df3194c32a8b069de31e9c2a889a7068a3b8c4cd829f1de203144c585890f760ca44cb837912a53bc63d38551134e0a7c47c4345853e003c006800b133e3bc477c899b09f20aac4858efb120e15bc0628345134e10cc295868d91ee22bc47c4345801a002c00782ab12163be44cd8efb120e267c1a28941053e1e9c017802d0d1a1b844828eff1c720dbc15988e29207240c0884eff88a6010435b80c50ade13e445588a5115a235c4468bad17b611d461c85291732139c2fc85c3034a191a6f6cded059d3bee006800b001e0aac4858ef913363bc41a28941053e16445a38329132e0de43da8efd1df6007277ec6e51dd6269a77dcb47001a002c007834512820ca440689969df31ea42c58cc49de33bc477bc2ab131d3bc61808309168e262a1a2c3450fb51e062298cb0868b17ac4cd899f0016003c00685db118a0d1477489a709f2170c2b584330a4e23b444687810f6a18bc77885fd137e0ba43fb4781933e17ac4cd856b068a3ba44d385c31dee17e43c0832113153bde1a287b30d6e170c4cf85eb133613e42b5800b001e00342ed88c51dd2269c2198ef713562d5c00e8ef90ca224545b589bf0bfa1e044c58329100e265a77ccba703ca1f7416a898e9def13e42b584330a4e23b45a6864f08a6169434b85fd0e661fcc4df4345933e17ac4cd800b001e00342ed88c50b861e9c02f802d0f72164431789071de61ee42b487b7053e003c006800b08661e042fe89bf0fee0d141e38993132e0aac485830506c63b5a3c0c4f90866149c47988d716de1adc007800d001616944d586e30556007448580411b4a0c240f28781043d3bd6386801c9de315a461c8545135611247784ef39b9a269a778c7a705d61ecc35843458fee0d143ee4eef8d3603ac6bf4e5d8f4e3972776c71f00393bae007800d00161b8c6ee8904885b10d42168b069dd31e9c007805f005a3732773c657118d3b9626d85be9dc71ea42c08cc49dc306d431b81930fed398e2bf8e629dbf036c1704edd8a923b6e422869a9db3114c36580410d360cbe1978474873f0e741cf806696971f743ed839d073e2d2a4bbc7dd0fb61a2c0bd89769aeb0e3c6ba4e4b89f215bc7254ed789f215bc06288290a553b561ac825506bd3b4e3cf82ca92bf143430485d71c1e16ec4af85be9da306540da4d9f8cd6367a767c65505462332766c31b05ed3b2e1b785c7174b0b345d285289d930c8c1f14ec78cda19bc48a4ec58a06112c2a44ec381720a941664bef8a7614f40bd8bee9d831a1c25e4ebf8026005401d4ebd836604aa75dc17707513ae621f86909d6f1d2c3574eb5805600bc2a04b7f89e22dfa759c5631d63137c58e4eaf8afa15cc5574ead8b162e2a755c2570d153aa61678b9d1c01331e21e8cc69d4f023404384769d4b17ac2f785db00aa266c1cd8a7e9d4717f45534ea189e6192a74fc39b005200ac4c58e9d83660c740954e9b8532101274cc4fb0b393a5e05280de9d2b0a643c84e93956239845264b6796ce0b32748c56d1b593a3e06281109207219448141bf837e085a746c70f15b504960d9831d02493a2e326868a9d1314ac743cbad10dd3a160d986449d070c146164c97992e14f42f48e8188261102304c50d0bae14ea106c20d0c1139fe20d84d908c539f618489229cf72e942954e7990ee06aa73bc6190c2a36a273ac0b70a5539ce59188489ce300c401a89e303ca086a02cc091012a01643234e6f9b86) (ReplayFast.packedGroup 6 0x65c0814ba98daa10cc5d48b2e86eb0dd40f382d2851b03ac146418d82660ebc0c6428d8bfe36b210bc28d03c6085a7a6c6bf08a610cc5124ea580823a927a5c10105fd3d1e1be80c105a53c3e78782089703017c1e38b971702067c17c4f4384e6101a5c0c05f078e2e5c17b87f505022e02787c28119ad3af62c68ebc9de31404778499380ba0034005810305ea01f40c88209080e1b8c14e48f9805a269c006800b001e27e44858f11120e3ab44cd8433018a264c4928927175a22bc29587a111f1264e007800b001a27e44858ead133600b44d38433121e007438f894117ca1ee44c982a10fba0d847874b2f83ca2cbc3cf8b489e7710ac32986809de317f42a34ee189e21e2a752c44d08e5397602f83d10fea0bdc3fb8281118936de07383ad05f1364e1e887f481070f641eb8083118a2ee63b187f29703138c04149f980be27e24d5c4f90a91263e2db84e30e0520c60628f2c80970c7407d8b0e805f03ec2c38b72805b00bc007800d001600b4025891b1062250440489b31772003c006800b0096246c4188941101226cc40589450ffa26fc1e38db69063003c006800b0096246c02f898512fa00bc00f802d106226bc36289b30d1e368c4d5898f0c9a24143ed87dd06c239746c989451e723cec1c38b811216264c3d882a10f9e255c4ad8955180a22cc4668b2d172a0b3404d86990d2e07e4226845105ee35fc1d683c7067a26fc0c287ee9b271b144d98805137e3bcc6db83d71de12e061b0800f001600344c783dd1e720e1c18e890b1326241c3d882a112ae301471c8ea48d8b017c007800d0016203c4018945137e2e5c1e388c50c3a185c3fa828105ee0bfc33cc31d0205012e02d800f001a002c79f8d93121624147a1801d1e8e20c44d786570e6a2e04190831f120e265c3628807137e3c2c2bc80c5008219e42c28ee1133e114c27c804a8cf3003c005800d120e3c2c2bc801d120a26bc39a86570cf23d2c2fc861711ea267a7a5c05b0fe61fdc141876f07b2135c6dac1b50c912e06007800d00163d0c00e8d93120a3d1c41889af0e6a195c79f890b00b61edc3dc86b70ad23d2c4cb8807137e3c2c2c28591133e241c770845309f20104062804b9702231c49589310bf22e7c1148db5009611d27a5c9af001e0034005801d120a15a439a8657001e00340058f111e16161448380c5133e0c24020845309f22e04463892b126217e45cf8bdb045236d47a4c11508ea06940254f47801e00340058f43003a364c02f8941101a1ffc4a289bf063e2e2c5a383c70b0a0bdc17c820900fa040a7a2c27f0411364e017802d1b253d0e017802d19453d0614082089e7f017c015802d06360b8a1ffc31d03660ffa6dbc05f001a1fd43fb8db70eb6067c79ec20905fd3cee3998665135e1cec6f789be9e73017c015802d1e6f0c5c171498f80be0c04185898e9e6b03144834bb98dbe2ee2261c4c309d5395e2148b06997b186c3f949878f822522462c61b197919e64c3800f001a002c27b84fb09f219e4462894b0abe1fcc3fb8e5716e6064459e4f33801e0034005857b0ada262c4a58f291e63185c6db87f29e5f1b943da4f2d89f6171c2944f2b84760d7a794c587005600a40d680f902453c9e11d870a9e4b08ec1e9835e9bd707846f54f238c0a113c2a24f2192aa22344ad88d708a630e423685f909ce190a78fc5f90fe520a6062856f1052205278ec00f001a002c1b083790fc22502504c57914113c462c88f10965f079436a8b2e9e371d0442049ab805e00b435b86c913553c6604c81368cfb21bc3d188cd175a22bc4ab852b059e19f43d84f178a1a14fa78ac0c50af6261400f8c370a56059425588bf86fe209c45f4e678016003c00689470b1a399a789c6d30f6133162c0850b19893c461948ebc9e1f003c006800b0b0a16444cf89071e1b10cc76b4f0b801e003400589470b16399a784c7fd12353c1e3ff801c9d7b00ac0148ebc9e0b164475e43eb85c60fac1724481881e1202781c70f00393ba627d8ee89e030fcc3224efd86522d1a4d5cbb913553bee1e5861d0fed3ba60628eca9dc70f2c3fb4679801e003400584fb09f219e274fc05f005600b41cb82e49cbb15a42bb8e66931f27e44c742eb87020d5a02fce5d134e003c006800b05d6246c02f801d100626fc4078945172e37bc30d861d01061d9438689ae9cf709dc14e4def878e1fd26dac00f001a002c2e185db118a13ec2944c6b8ada31aa253c4a5094e31d2174c7a905d1318627d8c3692a70d2c11f467992961884462455187823402174c5870ac10b5611d870480bf39ec02f8301001e003400582eb12360a7c3d3802f005a154416a89bf05d21d4c3ad87590e9a241404189af0cae0f2c3fb862b0c4e267c46285010f9a1a3c63089a685d30ba43fa42d5801e003400582eb123637bc3ed800f001a002c175891b00be170c3fe89410bd6176c4cd88c509f6003c006800b05d6246c3d3802f005a1a3c3ee89a705aa242c18e89070da630da2a8c00f001a002c175891b0f5200bc01585690a7a15dc4cd4195973e233433c852680bf003c006800b05d6246c0ca89bf1bde0034007800b00be251c017802b0f5217ac29f41959b6a0f64774802f00561ea4005800f001a017c4a3853f198a1d6431787f280bf017c3d3802f005a1a3c4d38ee3001a002c00782ab1216))) (q (ReplayFast.packedGroup 6 0x2160428c470a3e0b642a18592810b311c500897914620254049809105ae191c2fc8815146a1ffc51480850f2920562fc8f1d09f215bc4198a0d101a28a44e18a210b4a30e450e88fb0dca2e7c3db8815162d270e04a80930ea632224c1c6e10f6d021635b8c47140215bc4e1808513061b943718a1d14423d34229854511a53d8628c87aa9ebf042448b860a9ebb031416944cd81d6181c2a344cb899a132a592c51b16493d6e0f682e49dcb1b6c1f2c041061e0f92623ca15188e3b945164f599af6149a623c979146201646234f5781c20b927a2c4970b6d3cfe3618f398cae362a4bcc9790fb53cd617180a513253cce20f84649e6305341ae4f29823e039278ec07300e201d42e3861114313c562b888f49e2310642224f0b829a16fa77bc5f91ddf223461c4eeb88321102772c58505b1016650a861700b13afe36485c7186d3af628687aa9c130a8c7044eb581b614ea74fc6810f3e0b3a73bc3bb1cda05ac57e4e6d862e0b82721caf51c85399e17d8f4505f139760bc8c151c9300640704dc587120e2c0334545969a22346df85450a961d143ce85030a0a3bba6dfcb4d111a39226d4c56f1029362e2b988f49ae3142c6b84d758cd21a3a6b8c5810a7134d62838d8a9a431d5430a84e499d71f6c4cb838f0fb9331627d857715ed248649088a91da61a0237ec2250df9324614c840098df1da41e487f4983b175c7314bef97ae2a3c4028aea97af1ff44058a9097a7014c49f872c977f19ec7694b9b8a1a3b9461340af815e2792483ca0100260054008890697131ea417b82fb033a040a5c0c17701bd2d2e17180a91325002e0058b4a96db002c6ba439f80160e7a58ac00b1ced27e60058ebe92ef002c4bb49bf80162fba4dbc00b1b8926ce0058da8935f002c5b649a7801635c203cc00b00f101de00580768077002c01d407b801601ea01ec00b0079268e0058d20807f002c01f499f8016268a4cdc00b1a6917d600585f4932f002c648499380162f4a4c5c00b17ad0e6e005839a92fb002c5cd45e78016179a4bdc00b1629019e005806692a702540488c6e918b002c3d488c4921f12cc24c490b84aa254a462c5811a411e5e0b6814e8d8b10f429f437784a608fa1bac1710809078e33586b480b7002c60e402d83fa36fc34c402b83c60774583401f99d60b4a007c00b007a00ec14f82a11856238a006c1df05460b3a005c00f0016003402d801f0672251a00fc02d134e003c006800b118a246c3688375086613e402d8377003e0c043d88957173e14ac01589451d3e0c7479a890a80571b1401589b2803f003c006800b118a246c36289b3003e265c015c8051ded007e007800d0016231448d802d134e1b441ba843309f2016c1bb8e9f1702242c4df801f120e0c3406287b1005325ec295401f801a002c007805b1d3e242c462891b005a269c3688377005600a40d9812101ce0c2c5c4802d134e003c006800b118a246c368837509f2016c3e9837712fa007c0f2830b1e762d245d487b10f2e1e7c32a80bf018e255c4aa881f032a223448884af1de2174a462c8c5131623e62c88c82918b0034005800f1e7e242c01689a706ea13e41bb805e81070c245d4405b805a269c006800b001e250402d8997100226fc40689b30e2a24543a680830fe9016e005800d001e25041ba8377005a269c02d89bf0ffa26dc756831f1e22266c4fc890709f2242c02fc30900bb03145d4405b801e0034005805d003a1b144db831f13f2016a02ec3c700160034007894106ee00b44d38f39121623e448d805b06021b4c0f287b112ae30145a888e3199e23143fb405b878e0dd42a1805f00ba016c00582f91cba0ea42018e6d0322040a47cc3750a86017c18f8f1110420bdc4c982f886eb003c006800b12960034005800f11f2007436289b70b0a2f544858cc513360ddc01689a70f72371c3da8b8b0602241c35b8997018a07941ba8b2e91f3003c005800d0052243c4a28e61120e0ddc01689a711f2246c3698315133e26fc3fe89af12821ec42bf8e9f12ae266c485891f018a2cba4d7c00f0016003401489451cc2241c18a802d134e1b4c1bb802b0ffa25043d88e9f1cca255c485899b173e30140f280c5059e0b4c3d082a1049e3c5247cc00f00160034014890f128a398448383770b0a0c7c60487bd12160c2447c490f805a269c007800d0016243c4a0880b100226dc4df8cc50b0a185c4cd8bd511b2242c4d783790ca20c0c4158bbf05420314471898b064239725dfc377005a269c5d489858f4220aa487c02d134e003c006800b130a241c4cf89bf100a26dc2c28f0b17aa1ee43da890b08660c04062890f03ca0dd24cfceeb17cd26160158029001e003400580fb0b0e3ca409383211236201479889be86ef003c006800b0ad20ddc4c589851236267c4a58bbf063a265c405880f100a25044d989bf1e66399a4cfc00f001a002c4c2891b06ee262c2b689471cce25044058ebd128926161bb898b0ad2320a1bbc3770af2266a1bbc377136e33142b9899e86ef002c006800f1d6a25042ba880b0ffa252c4a28cc3137d0dd601689a7130a25f400f8925124e2eb445782cf05a60dd43d082a505460ddc78e85c3085a14b275ec00f001a002c756891b0aea262c18e8ebc9d6b15a42f58eb49eab19ac3b082d49ea71d743fa4f518082369426184729e9f) (q (ReplayFast.packedGroup 6 0xbda823c7670ed227e2822c1ef0d1d34de69b85150acd410e1e887fa9fa3184c7e8504185620abc48c503f89f2310a78dc273053939ae3a18f1a894f129c735503d8e76195c78a503b999e1fd43ac89f881af035c17050398b8e168281bc3950726019a81ac5bb0b6e05142478066920b146428d8904a067160402b4ed18c963b4432150318f9e1f3453745f38fba1f6c2f9839ea05f1c3c556502d81ee068a1b9c32510590dc61a1833f054e0aa41b98371160d40ae4ac864f17d1359e3578d670d61409e0f6868ea017142c813900b156540a638a8aa6a04f142c19c8ab10a22143c4a5902710122ab4812d0250eb61d6477d8012a04f142c19c8ab110162a0211cc239002540963f987f50342186c1e48012a0470e7417250218ed21fd280fc2050dd540763878aaaa0370e141c18066a0331f8c1c8838f00cd405e23d8b0ca02b1e9438250138e2a2aaa808c7a50ece1fec26f86b4a01f0eec17b500d86222a02805c50b0ffa2014558898b150140262298c42a00f1d3c3a88010a00b1b4c3648ac299d71b4c565405580aa33aa005c05500152db602a8b6c873f01541cf4b1580aa2c52734c0551cd125de02a8976937f01544df49b780aa26da4d7c055135d269e02a89a680270154009401180aa004200ac055002934de02a8d368beb01542fa499780aa265a4a6c05512992e3602a8b8c931701544c5405b80aa016a1cdc0550735179e02a85e6967b015459e406780aa019a801c0551366004400a8013007e1aca800c0550bc6177c0334b7d8ae22df27ffc6670cd2246a7fec055073e1f726ffc055002a37fa63ec0550c4a189c63e4ffb8fea3dc417f4ff98c8a192425c84f49b8b01546e24ff784b605ec1d34f7380aa0bec3588f730d5d3fd63878ace9387137428985c1138616dc7f9c16f1f153fc6404880b1515342e0d08d0a8217042c7004fef80aa17a42f680669fdb177c2df4feb9fd22bac3e18ac09fd31efc3e48abe9fcf2b8c3df8ae49fcb1c24381827d047d3f8e02a8013002200544714fe180aa1f6c3ee839d132d3f7e38187070ce63f7613d823e9fb72fbc5734fd994d2201453c4fd780aa1ff402d8a6492fb01544be4fd5908a152a70cc7a70f4a067c70c4fd38036124c1204fd180aa123c03385dd027e16ea7e7c0ff05fd3f3600c81029f971da43fd4f8b832e3e2a690c46109e234827e4c17103693f1e36f86ae9f8b08d43824fc38e76297a7e0c3d907ae28127dfc1b30c913ef63878a5e9f77224c41a4f198b42166c0c28f189f7315a408c4fb7852a1e427dac65115ed3ece14c84089f63185430c8a049f5f015474a89969f5b01543c6878b053213cc4cb839b0fc93eae0ce80b49f5313d43214fa78c721e427d2c5850abd3e8e10386ae9f4323347cfc9690fdd3e7612d83569f3710cc2b584f918723e5447d4f9994c21ffc5334f97886615ac27c864f08a61af47ca88fb125630e43f486969f2b2e7c3ea85269f271c5452f4f91896a126a7c7c1e514e13e3653b871f14e13e2e055814e9f1301543fb8f730fe527e602a801113f13e1e3e68cb19bbe32c27c2c35f039e08227c1c27b0e093e061eb8f7c9eff18a45dc4f7d8eca1fd27bdc2830edd3de65f489589eef1c3456e4f7580aa004c00a801112813dce0ce8b3c9ee30a044d94f6f820215824d9c0551365352e6a58aca9ca71f447294ecb89f63b2a4e8c2b713a11db602a816b00cd1dae3b580810ed9394e27d8e52965f1b54597402b804a00aa765c2a11d9535fe01a8d7e9e2b1b1c78a4f3f8e6a3cfa7a6c56f1e993ba61508ee89db315cc76c4d8993523622146c56f0519360e3e68d829a4b138c6924d2f8dba34ba108c6570421266e3d2899a9edb1b0c3c04d2b8cde34aa4e2c67313893dae3ae81e29ccb15fc73240f1830603c26afc6671abd373e13c8dce80eb136403a490b83aa242a1bbc1c906ed3b1e3358ec69ed32b3c3878ad09ecf1c7c5684f6580aa004c008801512093d8e38f8a8a9e9f01540098011002a25126a5cd4b15b93c760558f4e9d9b015400880150026267a42cc05510b126ce00989b29a8b219447b47e1870e1f82647c1d9084e1a42644c957180a30d2639c317188f0f1c17b4c3f86361eda61ec01703da264a5fbc4170a1610fa5bcc2b90f552d7605c82ce962f0104187821e946b0acc1e882f69463071c7334a2d855603ec18c82fa945303ec18e808e9443005c06f4a1d80822de44914a158556264c79a80171ccd28463728b76941b07240f94a01816e0b9a4e1c51316b925e600b80e292a7005c0e389929067354c60380de902b006406f42d98c9e1a6204ac2ab1d9902461598cde810b071c0f9407588361192039c5010bfa30e2038c7730e09016600b814e80ab015402c8a1112f228c404a809100e601c403a82d90ad2162c2bf8a2d142a1ff44058809146a28345148c8f010a1ec44aa888d12a6191c50c85f90a02205202ac0591422175c02a481598722884049c3c717bd021604a809317ed01664bc8a31010a016451a87fd05b2164451642d78b9e10bc293408f85f2351417e4059810a25e451882d90b2228b402c88091451016604a8093187e02540498791010a0b6402c8453187a1adc2c88a2d09f215a404a8091011e1ccc63988c70d2e17e44958931165a191c5cf887112b6170c2a487b10a52039c18080b70241) (ReplayFast.packedGroup 6 0x36fc4525169a2d245ae5428801159945a687e891d172a27f440087ef15121cec5435167a2b23f6a8b2d067159d458e891850d0102458662585b6a2bf104c231515d8156040a694c7fd1a51456e56e873b15a945663089157a24645562868e450b6d454e27c88c6a2a3004400e514f8a36452a8a6c03b1ccd452e7768940a247448c1d2911d0886146487a80149e1325047848918a2931c3453b51478c4a16dc8a2c5190a3601ea8a1c015002245066998f74a27f1c5448049bb802a00444dd8444a1d327e43ba90e905f544f63078014a277183c00a8011227341e47848f74a26f1e5c3f151238fb6448a899d1330f961f1c53a513394fa1f3c56f5123a246436a841d08315d21ffc5705101814e4402691cd2314f61f3c56e512d9d1a2b9a894c5190a3601e2891c28304ea43e43c8511b8886111c00c89baa1f312dc22343a780c601941d34b35966a43e48978013225a44a488d9122a25319a43439128a24744b459a90f9225e004c1e990c306921f8c1de82750506006c8999122a26b2bac5718807151d44ce3c884b7088144b659a90f9225e004c896868710b2004c13d8669056a075a841c7fd210544c64018ae2a25f06840cc8c26a25b446c03e90f90036005c2208063029e430a895c27505061e4288dc6731f0543e659a801b223643e433486872252004c0a581a10b7a312c247843ea2530ae413f9127846e075a892c3d307aa004a891d0f71a96447e3ff90ec8f831f0488f511b966a446a890c9ed0f9629ea7c1c2831f05447e87d8aeaa237006c221843f0cd21a1c03184b3223644760d081990b79446e00b801310b2053c13d85bf0f52075a88cc3d907ae004a880c16b029d2cd68808b350a1a386a59cc4dd0f212cd603f8b352202143400d80170882018c259814f1671445e5598c6915ad21f6150887ca203006c8808487087d33c654d8cf1153944563878ae6a227049c094817101c51a6632b8698a2232a7427c8aaca21f2a6c32b8a98a21b144c2af510ba06e442618b82dea20f29b427c8a6a8b73006c00b8513220a16e2880c07f166a006c00b843f00c6053c8805105829e018c21f51038c4a16f2880c60f0b792ce630785b8966b0ae459c850d166a2ce400d84410966143487a50f3810243ca87ecc5321f943fe5628aa71586114c10850fd8d021c540f28a5ea1f71efc3e38adca1d30fc43c850e195b62b2438a8ae69be737cc56d50df958a1cec5614b39a1be006c59c86e508852ce630790df21f2438459c83bb1fb72f5c7ed50e18c4a1d6487490e0a1f3006c22150f793fa2baa87ac60f0b6d43ce14d8790a1e319bc3d54ee78e763b9a68fcd1f148d43be2298ad098a7314c5628657158543b6572880115151f063df87c115bd437e15c90df0cd23af430790ec9d1b3a3457050eda1be43a4343866907a20ae400d843f21c212cc4e285bd0ed60d5435381d6a1d319a415c8cdea1bf43b45cd834921be125487450dfa1da2e6c1a487e321bd43b61d289c521d71f6c86d50e98fc6436a80cca9715361c3454e4b399672121c80c50e795c62a3c4078ae6a1cb2994871cfbd14c1438634386690572006c21f84b3096e16f4272835508ce1aa40eb50df938a436a86ec50d0885436e4ee8d4aa1b32b24570871f15cd435e25b843e9ddb3bb448050d5833a065c1af50d388a613e4236822910dd434603180650751433e0f2830304353d1628c8f4498070c3460150cd8ac6158426f8f32a19707f439f8698a193186430a9079802641e2863c4b70976192a658c657196143161e18406a18714345cd8c4b0b7d2f5e5eb8a8d10022ba2860cc750a4e13ec55240d780ce40dc06b41558a26145c0b78c2102aa12d44e250bf8d2e42f65c887b0a1772c742af50b98552213285bc75d0ff542d63d382e29187157c2b0846101f227e21dcc06f11860ee2859c33d1aab04c46aa50b18c5618a44d950478c2e2eca814d02915551aae3fc904705fe1aac82d50af8e1e29da82ac62b0c5242bc10390550f4e0ad484a86b4a0ab081c17f90550aba34aa857c2b70022081c7e750ad807a0bfa855c2b500ed42a607d85870aca2f9c3f983d91679429e18e82fca14b1d6c3fa50a38876199c34450a18e1e2b5284fc3d707b2005284ec53d13b2037a84dcaa12133338c54b4dd19ba214aa84bc0c514d23b2c547509588be00fa823c101208d41567a582ff1f9e411c82a908d00753d2e1ec8f4aa12710a47295091885e395a83dd07720f5423e7b886b0a0df11841e283c320dd423622f86b4a1170eec1ac5089850e35f66be8474a10f219470982fea10b0e6c3f2508390122b92840c39b0fb941ce8398ae4a0ff18d43c8507d8c5e1f6a83dc1a109c60a0c83cc011002a246283bc4e303420a0c0094dd983523762839d07315bd41d607f85170acd41ce3868acca0e30f1442c82ab062e0f0c4fc82faa0df004c831506d817600aa835c7610ebe27e2834ca91101e2b9269bc57f15451aae315810107b201f466986ab1a6e159c28b8076a0cf1c5456150658ea61fe2781cf031229418e22f8461002200fa830c1730369417e00a80110026252a82ec80b15a9416e10389b70acd41660bc80e0898711cc2618476a0af019c21e8538a0ab19bc336803aa0a7264c070905180c207ca5f0cbe10221413e12b829ca09b134c231504b83da0b8a824c20707ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1c247c18af506aa17040d08eeca3430f4c3128014a33f08d43844f099e1217028cecaa315664414873519b84ba44ac3c284e5002926ee0d089ba9a4b1e9c3398d249c770ab471d51999f0608d48cbc7050e1212543b95195833a27e28c2c5e7071e11ba8bdc5d718290d4e28c8019092e0d4a1d1c7f10d0e0d4425d917b034245048c2860f0bba176c317801500ce09ec13a825d17aa0f0c1d1519394ce38e45275185a30a45048bd83510bb644c40d091918c1e18c48958014a31f20144018a8aa30f177403351858c2245ea8c0caa109f22ac28bdc3512282006428c841506a545c647c8a14a2db2a7c557856b153e29e456d8aaf15a6298c27c8c750cae0a847434b678ffa29f456b8a4f14ce2a8c062830d16ce300a8b3d10b1fb542be53a90af14f545061a885d7228145563878a74a28f2b745588ad51eda2b8a8a0cc1506a144be1f98648a2170aac88551058af615b451f50e785b631d2595cb2b189541ee8738ff19fe22b844068a8c9fbf0c646334fdd8e1e2452776c4e3002934ce15591669a33004c68c436986de0da45294d25816a01da68ccf7500223bb23f8c3510bae1fc259acf75002a004c579c0111a650d4e1a985c0937701fc0cc8c4b0b811fc61a8845b8976111a1c8c1930c910d4e0b78199029d0d4659a845b137634943418f8307222bcc21d850d225e0d441a9910500f644ec37286e10ee63f7c38243518a1a0d4c3f8870506a21eaa1a9c50d184e0d4c42543918fc60e3c1c8834700ce12cc3844af39a3206844dd845b1a4a1a0c7c1907b166a46247ee84e315e644ea83dcd250d0626ec22d8d190fe23f7438285af1fbf0d444254d199376116c8c48d189c7737141724d25937634942868fdf0fc60e3c1c883491c76019a7efd1471a4a26ec7ef914108b62cd435b912f220a17e428683ad1c8a3f742df873309c641ec1aa80151eea1efc384913b0c9a19ac7b287ef12d6229c44c916d20bd451e3088fdea28326ec22d82831c8a3f727efd1551a4b26ec22d8b35074a44747858d191a4a3f74271801508853f7638187070f4a0d542df4d2585062bd403c4d198b6e16f43d283550e1126ee3ed89bb1a4a10ec59a912f08b61a0c7c1843d1a323f7c692912f08b626ec3418b35087610f43088d198a1a3e0c61385b71a32053c24a806102da05a47ee87e30e0a25048a089190ffa246c579c6e515e545062db84950e9a13d43234d2588b626ec3418f83166a45040d08d25002a34e28a0c45b13761a0c59a8f451a71346628d8d190021448e0cc80770a3616ea788c9411236390e404801c9a73462469c843e93771f6c59a845b137645547218b3508b626ec8978f111fbf0f6c756913a9e232cd422d89bb0c224552721c45b0506390c63e4b6785422d9a4ddc3a5223a31f44dd91450b6e34942718f1100ca3f7a4ddc3a5137600542df84450f4a34e60328fe498fb0a0c69c8fde88b71f6c891845b0d0631f428690c31e130d4c3d54c7d966a448c343845b228245c463e86e523123c2c7848f070a32005430791769e0f250478389189e133c2c8a380151e063dd263ecb3522461a1c22d914122e231f489d8b2522ee14647845177964a460263ec3c118f94506040827b04ea44a46258f0b0b7e01e41a48145087245ea882c01109b63c2e28d8f0a98fb45c41e991050c4a31f47a7880b1ee944161e99171164a45a48a38f4f1eea202c6ff445b8fb645dc22d8ead220a45dc8b88b35078644ec8a051839d2a019a8a0d12308b614348c2426995b62b4c5578a4b0cae1cec229826885932ba45338ad71566293c2298c0300820b2289ed14315d543a63fe90e915b924168c58904a1d32a845588ad509f240f2482ca7d15be2a8c5338ad715660a8432b90d288b745dc1e1910522e2448c59a89050dca462422d860f20f200540088f071ee9116e3708209063e1a0c2de845b171616448ae82fb0f52450222dc5132306161422d4905a20a2414898494b8ee23b32482d12322ee44148c38b350c1a17e41e186df041243a427b85190a3624144a58919123640f448a50e9a3120f0c8b890e9056e16fc0a78063227a10fa874c3c30c1e005486b90e8a30f441459a91870a32146c784518d8dbe44c28c5d1791545376e6ed8a66a31312cc20a843ea263420c575913115cd116e2b0845b2219461e8919185966a1a0c8a0518393f22c742b35181a2d216da8bfd03705c945de3ed9176a2fb29e453182a1067945ee12e8066a2ef44148919177226b1b94876d13521da447c4068a90a2f315ac5595177a20a3f6a4c4c2ab1e6a0bea010c021131144168918683166a44142868611228144163089104a2eb3c0c4a0517395022a1c7b68a8aa2e301fc625911ca2df0a841b1833ca2872b7c3878ae4a20b448c3418b3507b2450428c851b22d244142de51418f5616ec2db80b122d1448e891850d22862cd4861814d22d216dc1a487e3225e0f343078015228145b62c089a2a2d3312c20a807aa2871f6c8a14f8f9f1e29428acc57f22c5455e28691570b793f0e7e18a5ca2af440429d5143a2b2448c8978b350786455c3079142a2cf0c5c4b051638ac2015c4fc845b81fe116c01f5159a1b6448c897915907b6458c2fc82750506348c1d684270d6e183483f91670dc62f546ac916914f62b2c56e8a8f15d629945588ad5149a256439d857308a6) (q (ReplayFast.packedGroup 6 0x32ee15687aa8d473b24351858b0c1203741a4850d1d6a08bc65d8e4508822ffc70b8065096e183c8fa81f31a3a3b428fac2ad002608dc1ab83811da132ee15688698d061eaa351cec90a1a21a411785351976391478582ad06923ad42bf8daf0d4547ce54291698e2a2a2265dc687087a38ea434cec90a1a14ec06a822f10d20d2465d91f51c8a2ffc70b8d0122d2183c8f951f58a1a14ec65d86e8a2d301e489d4cbb81ba1434156843d1b8a019c1ab8cbb046a08b4118814b22ee3d5e308913a9d9330547ab84430d0e08bc1a491691e160ab476487b30b22264a764c349045e45a47858443087e018c3438ec910d234047ed51f18c1e47c27abcf57088544160a58627220947ce156866f002608dc1af85b10f5547c600991271a5a47be1398790a3db004c1009126a3cb052c30985bc9eaf08bc1a486871eae1b948f65103869e08dc882910323c947b668e88691a0243b28f5d1290481449e8938012a3cb189c0094f57845e0d248b488690d0e10fc03191e51e163f6c764c2ad07023b247ab51e9938a01ec8f3c70323821dca8f2c43f096e478e3088642a2d30ab425983a51b8a1a1c1ab8cbb1c7605343b68235046245a28e3c70d14e136be6d78102888b081c17b422f845e471c2c586090cf2111428691ad9c8a46b28f0d1491ccd471e22186798cf2314433c91bf982a1f6a89ac7390d3919e633c822f1d5a08bc8e391348cf308bc37086e50d0e1a0c8e383491b9a30548df8678a3a73bfc1b78e388cf312dc0319189182a1a0c85f91350f561b94370876b0a26146c23391a123ae19e28e7c591180d459e5618a8712b2297289cc2ab0636319c3d581cd12c142fe3d485bf1c2e2e8a728cb9f18e908be8bd822e9beb157c22482109b970adc03c4ce986d2473c52843a781ee27e2117c7db045d0d46289860d0b6d0b262fc8b86845f0d448e986df1b9608bc1a482c9227218341d345b9855635e450a43a7887e018c8c485130b7216f47c58ba30ace0bfc232808104110b268e3835123a608bc1a483a7087a143436f86870d06109c35b91671fb60b245748ce90ad23abc29d8a4b01b20c740d98df5135d33a656d8ad3155e114c1088931045209a4236858d03663942164c2c90ffa2b545588a6515ba1cec32b85710616114c85f42c994fa2bac5598a67061615c41b782a10f620b244ab858d19d1469675791a49d6b163475a43a786a2474c21f84b72312471c36f8dcb045e348c343868306920e9c8ee8fdb170e17e48748a7915b62b4c54f8aaf14c60a8432b91df89f240262b59008a3bb29f45748adf15d62b5c8c58d3914ce0a84185898719150e9e1d391010b7a183c7ed82ab062e476c14b87911ee234b48a482fca3b726cc4fc82fc9ddf2b5c551918b156634e42958eef11d90e9e1558fdf0b260e9a8ecc5612387137c232515787be369289cc60d0afe455c62584d900ad401e28d91c4815702ac01d4dcb845e01fc6258dcb0a1a385a6e5c07f189610fc25b91d6977b144c5de4daf833e065c2de4d399b962a8a117c3510d0634e421e91c723a61a1c1a48daf0a1a263c7ed90070e0a46c41178c2722723a5412a8299235f18e42025139847e46bc14b907f0a75401e3a89007227108be8e189af045e0d526d7c3511a7210f48e98613184e36bc0c787830c8d34e61a891d30d06462421f8d390e061c2425b874f0472475e30985bd031e191a8eac1691745263e24a898e85270a4c12e430794ce0c1c54851d3a38e44c28e8c259075146fe8c4843f1a721c0c38491c100c6005c8df807f0ee543d624a90f48cf31ea48d48679238b1ea417f89b3238a00f2882c7fb236e16f2135c26b155e2a7c2b78a4a84d744145498575147908ae1a0833d04d608aa8dac7c5236946f61a487f6828700440a191bd00cd473e1bc8a68a39b1d343fc51cb901a00728e4cdbf12a934360b68d0ca38f0d2468051c58f52080417f437582ee0dd28e1c061028601e411f4d2b9d9a34ac4cf5149814a00ea2f0d14914e90d462f090dd06a146fe0a7823909c616f21a8c351237e44c28e0c70304fa1c228dfc61117fd2fb65588aa114ca2fb452651bd8eca46ee1178704a373052403b50ab856e42aa8dbc4dd18950e9e17182e5074e0fe432551b586de0d0289cc013227146ce2b180a5134546c633982390e0936be09f81491b5e019a8d7c067047e034c03c51ad8b6e469c2df4daf9b5e01da8d5cab118722b521a8d0dd06a146a617c82f7007608044fc51a7833644021a8c3510bc317843ed46a38dd21eac35182fea28334a4573435186a22ffc22084b7228124b649687eea34b15c451f51418c1e184c3748fdb071e3c26009913a871f1d5c1c74eed954e404c5584bff9c8a110425d85b6937729ec1d88a8e8fe3079453245e18bc22ffa1d1c75b071f0a5c3c843558022053a1a8c34917be1ba21a4c35109760e8c1a491410a32105420c8eed13761fc434386e506aa461c1c780150c1e3c228c8d1910e721cdc567519195a21cec56c438f877a46441c790eca3470c9417051a18c1e1392222c4bb0bae11128cdc6e508810d261d18351230a45041d185191dda26ec20c841506920d54898519184f609d412e43558a32468478443498fe21a1c1d191410a323bb44dd8413082a0d4425d85dd00ce464428c85c106aa0d2412e878923353bb620c84150a32) (ReplayFast.packedGroup 6 0x6c34383490d6e090c57a8b090f0a09542028fda848717040b7814f031e01f403f84bb00ce170c213913304861dd48eb8fdb05321e44203825d09ce0c0481b890522da0c7413587b112ae2e7c3fe8beca3af12ec0b780671f16159431d8e951fb547363d485ab1da9467603c876ea3371a1c3418bcb00e212ec6e685191689463e31f8404a2f72b7c8bac801151145ce27891a09c7708d458444439c760ab41298442a0d3193c44c4fd58eb21fe2670c6e1088d0a4e1a48d01052601c425d8bcb1066176c3178b6d971643b2419c6e5088d1e5e12a87088b67406c1ad45b1995e114c7ea44b384f212ca149c0710bb60a4a2d3c75b1f6d0a4e5b6860d0c2201c425d85dd00ce18cc14991730c262f2c2d385c30692109c35b82950b6216cc7ed8ce1080e40dc1b08301063a09ac3cb88328b6701c425d829322e618c42ee8067052a1e443ab86130b6516c614985a70c2218342fc906900e212ec2ee806705261a1c3088613003616c25e5c5d700e1169e149841900e2169c8e09172906746745744293a2f601c60388519082a1f6c14985b68d47162c322429386923404149883300e2105420c834d0d460d2486d91730102105428c8019087213d48768bcb0b7d43a619282de97972f2c87481690f66192a8b9c60f0c26005270bd17315110a4e03884150a3216fc0a28e17106610641a683491a02183c00a90ed0526436a8a9c35704e210028a0caab14be2a6c52384f90ad60172149c6870872406c1498066a2370a5c20250e99a1a2f2a419c7db00e2105420c86130c1e00548e083490d46183437285f90a3243a4419911b0b7d20ce68087c10dc61b9428c80190d6e162c29d88330c961e248a090f721ea24b656e8ad5156226ec39d892d195d20ce28c80190a761ee40b88833023a06d28a0c375106543a68748070a27720045428a7f15023e6c54351378ad615e451f5127952e15e45215105a1ee43d640091f2a1d3146487450eb90022a1453f8a811f2e2a1a874c41916891a8e03884150a321a8c2db4797a2821ff43d88a7b14ca2b2c3f88c888d4701c420a851900321a8c3cb85bf1c2e44da86ec70d151541a67ed86b70d0e10ec21c86df1f26442c8ee4f93a1d22b6c5698a9f155e195c39d89448f2f2db43518071082a146400c83490b7e385c5e587970c2205a46708fda9eaf2a7c27c8aae9e0f07648854ce18c1e101414b80148d471f6c3514b0196022ba4570880715192c068c79068928b114c2b591528ff7079452a46a380e2105428c85bf028a385c00d834916da18447ed913b052e16cc1c784b70c72406c20245b38dd2184400d86870872019c2d8cfdb2276406c14944b384e60972221cdc506ad0a4e1168292869f13e461c434d8a32385c4c7822fa3820052038c22f0b6201c42db8f571c8901c61a48d01045e16c41a687db00e23684785834f0572110c43490da888708bc2d8834d0d461f6c0388da11e160d3c15c85bf028a385c1a486e52336110c03284b306ae2c041d544b3846e183c009434f922a250448c87ff0ff60072038c3491a020d241178ce1069a1a8c4a2807121da12cc1a78f0b1e0d12ce2d890f5069a08bc1a486830dc2479c8c484b30b66162c30484f506b2192c15d817110652516372919b1c8a110c25b8f0b1282246440089450b16345c4af4f578d062d12580cd5301be162c29d47fb8dca44fa1d2cf9314b501c61a4822f19c201c48828e4500e30d241178ce1069a16c434186e1131e01c4425434f8b6643aa1a6c5b1045e0d241a6834f074a1fec81a8b01070641ea5b6c61122610e963f28d0122610d3e1a685b1045e0d247ab834f206a2c041c191cd1fb50d3e1a4822f0b620d347ab8ce121ba0e9478585bf1c2e01e41a787070fb61d3489d43a589660e945b6901b0c223f6a86ec349045e16c41a68f570d061f6c30890dd1fb612cc80d4f5786961f947ab8b25123625043fe91cd12313d5e1a591271e16385c03c8f56a24f0d2c2d9835906b60aec11d86ff00ee1fd489d51059e16452a875c3590576452a670c9c50b663392380c7a70b661c021a5c2b919c101c615d834b00f201c286ec5bf069e1c22672c2b919c934a669490f6869b43741a686e8a1bb1a0c87590dca20713542718790a1d708bc2d88b78a1bb16c411791771b423c2c70b80790c221f6c89d4b018b6208bc58090349e430aec3d5434d8b620d3411787e38cd62d121a6c5b1045e0d241a687e3088639145ff8f0b1c2e2f7c788807922762db43f24f118cde2de23f1d0eb069b16c411786830dbe3c44861814d0f560d3415c87e322e93c462d886df231216dc3fdc6110fb644c22d8c50d088614342d887fb0a361e9411783490dca46247888d0123d13c463d285b10a1a1a1c6e684b70a261fec23391890dca1ea411783491e223c843b591d7234247b2808cad10ffe2b5a790c6e50d0e1ea43d287f70fea1894696876e9e23146c3d48f208ff71b8422145b1a1ba146c3fd86df0fb63c442d887fb8a361ea41a487fb1e4300f401d82fe8ff708bc343850d21ae462428987db23ca1ea43d283490dd634048f88b871fb516c63ed850d23121b7c343822f0692271489887a90f4a44142d881d12022449a2d8c7a90f4a440c1af81d70b621a9c3fd4ec99e421ec2672c23d06bd1a8e1178349055a3b2435184bb0a6e40046e28ce51c75))) (q (ReplayFast.packedGroup 6 0x1adc1348a7b062e0d4456a8add0e762ac46578b2d12b624c4438892b173e2b9c2b8865713ee26e43d88315149a06cc22d8aa11f2613e43038b7d0dfa233221bc481024109a63bb82430cee1adc3fe831706a209a442b8ad315b61cec5578caf165a25b418b82ab1a4618143f78db70b6109a63fe885715a62b6c39d8aaf195e2cb44b6831714f2348c21b8269119f181c3f74857955e3abc2b58a4b08b62a7a134cad315b61cec5578caf126221c44958b9f08a627cc4da80430b2a09a408281b308b62a7c27c89870a921bf615380e702420aa4240c0b701de14ac42b8429102d09a65698adb0e762abc6578931045224ac49a84530cae28ac4f98a4b04d2010423a84a509d6239446e884109021bf221bc7fd15a62b6c39d8aaf195e24c44388a79145627cc3f68e071f26233c28f850d0bae3ad429c856904d238dc38d843688b714342eb8eb486a30aac2898b610cce19a434291e1216901c61ff86b716ce01c435b83ff16ce116c5748a6706160d444ab87b10afa15c4527802f15650d465748a6706162bac53e836f05422b7c56b8c05130e0b3427b80b706a214fc8ee43518c1a0d440178075232634dc886445b9a46116c5738a7b15ba2994150830b169e1ec42be8571149a00bc5584b4f95aa195c39d895712b6233459684f7042232bc2248ab10c1a00bc2b3855f01ce15a42bf8be088b71ff422d8ad315b6298c53c850d0a72163439d82a106de14fc2bf8a4b016e2abc1848caf169e0b325b3c5c30bae47ec5748a7d15d6299c55191dd06de15dc0178b66a3f7348c22d89b913ee28bc56a8ae714f62b745328aa105421cec32b830b0aee30044ab895b12aa2e7c4668b2d172a378427e84f90422432c7238817156211447038af9005e1fbc0c48be088b71ff45698adb14c629e454f873b06de0a848fd885f1256116c6578449155e144c306802f0abe159c525856901ce010406291fd861204428fdcc05130e38e427c8a4b005e2aba8fcd01b21170acc84551f7a002309a8fac625166547c62298ab0a30b46143ed51e7879e0f3400943ff80aa0ffa798c2bb1e61479628c8497084a1c0c27091e687ff0ffc8984f098a3216ec2db81450916019a670c14d164a3b5488d43ff85260ffc7848665113a0b5483c91f10cca227416a9079029647946728ce0a3cb0efc7ed4ce18d1e253c67081f09e13479478483fe81af0c8c06b4f098cca0b5444e86131e1147961ff866505aa227414991e51bfe47d48f8c2ad0d1e07b48f851f58cca227416a8dff0d1e052c4a78b0923ea07c41e78ce4a3eb096c0f5835d0576246a6ffc0111bfd47961ff86650526479434781ef03da1ff488d8b251e8a25028f8c84b0a32146c03b51e587fe199416a889d1fb61ff47eb8ad51eea0c2c0a583bf035e2ed40d18aa101ce15dc6008be112aa03e44468ab123af13e45be51c98ae2417a8c3c7a906bd0b563a882d499db3e0c676511b8bb2461a83fc5871f7d3e767ce81f09e2b01d42b34dd7802a27e46eb489d892a1d3c38143ff85261adc1ff85f9113a2b5c56f8ae90cae3f6c307860d0c2641e41e6829705663c5427b8d390bae14e429f858d0c6e41fc202827d0702429e707835e9e2b2b5c55984530ae230e478a88ff10e21ccc46b8b2d12ba1e4488b87b109ce083c23a4f498776429a44ec3ff0bf21f0414986b7113a3d248e48ad315b62abc39d8caf165a25b43f78fdb1f260eb42eb860f0c260e042868afd0a72053431b911b1bfd47262fc8fdb1f261ff42eb860f0c260e0428685391eea18dc7ffc3bd22353d2644e83ff0bf20a4c35b8f930a1a3d245698ae715b6298c557873b0cae114c657892b180a175c29c853f0ad2163405b88c714961e8418487d705993d2635b85f91f260a4c7a487fd15aa2b745328ab10e760c2c22991c90f613d26286856916f7175c29c48f58ad623d244ec60d07fd1a1e83a8686898f210444e829087ff0ffc286877705261adc2eb8bb5164a16dc29c853f0ad216342bf80b71c1e3ffc7a48a3313f62b5c56f8ab3149e195c229831500821ec44ad895d11ae2cb45ed847508e61a5c8658111098e12940758b7a9e9302dc35b87fd15aa2b745588a4d0e76114c18a8041195e24c45ed82291e913ffe7ff868f03de07b43b6848b123546f639d88c6838b076c15181fb0389463624880148d0f2f2c2b343ff8d0e3f6c8c68b8709e613c4631814507fe019a8c6c687164a144c1a88075231a159a5f0c7fd15422b54526830b0082300c0628be0a337161c742515d90022b72343c5d90bba019c7ed868707ff3f6c1dd83fea25f13c474a44b389e244ba1ffc2992036101415983ff035e3b541ab915d0462094c25982fe8d0f144c343855f16e601d42e0814d231b2f2c04846878bb2406c1dd868699c3096c1ad4bcb8cce19a401d445b95a6084456d429384860a4c03884bb0bae33821a4c6e121b50a4e14983490fee116a482c519002a052c2e0445b80e2176c5e5845b231a090e5e5824308b7116c03846798eb61fe2121c0710bb60d246808242896712cc104424380e212ec1498bcb233619e428c8415048620cc00c83490b8205bc0a7806700fe063c8768ff90f66100c12c8406848701c42ed82428d0f177431e825d9d36019a121c293237a44c48cd8679082a146414985c1003201c40b7814f031e2f2c25d80670826) (q (ReplayFast.packedGroup 6 0x488652d864f14b9487e545836314c1270e4e18f7b17cd487627084dd084a01ea90dc07f00fa1dba8fbc5d723ed3f4688d8fd10b6d486632b91dc938713844e151e18cca47820a1d1b1028601e290bc6651a293eae3fb82831f554856563880d1509484e0c9819d025148461e483cb1ee9483e3ad83c90ff1483690587f707b237fa905c3d70fed48261ea889d00ed481e2dd8647240b063c0b48354a407063c88051ff87b20f5c8ff5201896a17028ffd1f50fe6417c0088f65002600543998caf122947ee502836f1fc509a63e28268a3ef309c78b819922013cc67988c26a3c31c141bb868ea3bb1f3c631503b856640ea8cdc30b12cd465e550856d1561445e5068a1ea0770f4481d8ffaa173004c00a8900a16b0f443fb50759e2e258417181e9200141065398a6d220e30e2816ca9920d22a4a7ebd1f51fad3ff61eb87f49faf1fcc3fb875b1f570f647ba4f158c4206740cc8f150b813e9e0d886469f2722a403c4f31a2023c5a1a6c671092e0d32777c7050f4e0d7a75ac3cb0c4e1fe239fc5190e7d03d607a803a9d0b08d47984e0b81ce04a26fec14d00f5353e3e58d4e9b7f1c3453a4d978bca1f6a69bc7db0bca3ff2489c8a72295174e02989130ba5349e11e81d68137026c0654cef9b2242e44094ce185720d7266cc3b50fdd31c613d835898c70a844264b7b82da2dea62fc2a110512f8614b87511f4d2ef62db8c710b792dee7c5856696cf1634742402f805e1ba25a7c91f180a365c4664b09802e0382582cc931e412bbe53682a114ad283604680871426114c23a4a01858a14aa305c4f30c1525fe2978527018e317a4b6c1d9140125460d984089233123c4e24917857633847d5801091bb052c76a91f6915319cc69348a7938a0d2c247901a913b0aec67044578e8a115c34b487584120bf242bd01b047633ba41dc751052e0ef47d384048c170a4c305473f8ce2254237ec1fd0e8e0b62305c48f0bb212f2240c037006a1a6a22dc253141910de0c783ff82d206d21dcc5770afa28f21b8cf6915a90d4683882f8805f397c017418780fe184c631418381e600ea068c2ab0d1e0b8c333866923c1028632c8696805f00bc89840719e1e0d441009196805f0ffc12180710cca00bc050868f03de07b47f284972082246428d87aa81432bac53e86650486299c150836f0d1e2ba4533830b113a1adc0ec894f05961c1460287830ea2255c83c87b10c2615a42be8fdb1f7e293a017c0710cca0ffc121802f0d1e07bc0f68fe5092e0344050891a81a3090c01780710cca1a3c0f783ff03da3f942478067092e0aac7ed87fd062e40dc4a080d105c1028628d840c805f0ffc89080710cca010c12186b7005e2b4c5738a6314f20dbc1508fdb03060dc455783b9086e22a446088a7030e0c2452581b301420c042298cd90d3a039c1058dfd024110de5318a790542227445a896b22fa0cec09682210e0a1ccc3c187510fde37fc2fc83c5035e068c5da864901ee164a0c1ca6314f22b9c332889d075a1fb43f58371155e0ee40c183010612292c0d9840708060a5c14c83a91bfe05b4309902c877315a42b58a9f0a1a2dea0c1c4531b7e22940c143718a26199434787ab129e072c15b8b091235083608488eb0771061e454818395de2d42017c3ff224201c4332889d0dde1ddc35b8fdb1fae20143fe89b913ee28bc56a8a7b05420c2c1b887b112ae256c4aa8c0511662cb44468d77005e2ac422981870e661fac3f487450e0a46ac2a58e3704421e7428283430d36060c6bf418788a622346df8e471132336434e87ed0c0e181432c81fd00de382c6bf402f86161ec44ab8c051aee2b5451789f71372144c306802f149a312410687330e8a1d1c3818437092e01d40be856720ea061a106c0410a860c2c3d8895d17b625545ca895b165a235c51789f71372165422d87ef090206041068451098a11d20c0c1890301120612f81fd1eea1a7408084491779116e18587b112b62cb47238957180a31240208d7712ba2f6c46b83b3076a10dc228847308ea1a5c25286591c5a20e440d8877017206ac08a443780820c2c3d8895d17b6256c5b7810900de210447588a310ea120414881ab089a08745cc80b91afd0dc62be85710aee29345588aa10c1a175c8cd4351839e3c3a134c36f05420cea0c3d1b1007503b61858315146d0286399897f0e0901c6021877707fe1adc69180711fb609a451989bd13f62b5c5748a7d15d62b7c32b831706a22acc2298571086e1cf439f81870142182c52781b308b62a8c69c86fd01ce06240c180ed024230e462180b711f60a9c7778b9f116610a42178c6b10260dc42e8822310691bf62b884530cae2df476e88fb11fe21c40fd8b9f130e235c4ae82d705521ec4107847308ea10a458284ea8c1715c418a804101d61ec44aa895d111a2f6c2a581818302044a050cab30ae22b5c22989fb14661654084883b11d6245c42d860b0902293c050845b11f623fc4388aa3173e235c4ae84a70f6213ac23a8b2d041e445a240c31500821ec44ad88d7077311cc23a84a509d5061e559857115ae114c18b82ab13f628cc1ee83ad0772062c0c3854b11fe2cb488b81f905ed10de559857108a6195c4fd89bd195e24ac4988b2d173e21c44ad87b1062a293c0d9845b154634e44c38b7d118e0a9c15480e7031210da134cd230086) (ReplayFast.packedGroup 6 0x34043f982831fea1d8c7b28ee3101a2a1a206c6a30486404456a42439c86090c5a386a31c8638444e18243081a2e5c47c8dcb14f62b8c5508ab114ca44e454782a11a460d8c8b54dcb9b9645246918fbd22aa33741b782a1203a45ae35b84f91dfe114c6588a46a2931fcc68083d9167a0a0c3b18f990e7e417c7e0911923f6004448382a11dfe251a89cc7f30ec63eaa7ccc7f70fe63e041ec91389c2338445b98e429c23390c1218b471c86452420686a30d6e384453d8ae315422bac5588a650542114c89084f921da32c456e807184860c7c0384e118d4610347084dcb9b962982708ce4311f23e646e587ff14fa2a8c55991d3149d372e53b8aad153a474c52447738ffe2982038c6650d1e4794038894f0e121c1424a8773078638446e582f69387144c4e151298e6644a41ec83d722d62b1c54b8a7114b62a9c3e28453054213e46588ac50ec6427c88c8011120145ae399871f0c9e29dc556911114c21f1483482a11bbd4536571873915d544a64dc8a2f15c62b2c5508f0715613c565568a9d105229226bac243168d27c633489f0987b464439a8ade81a31a14068440d9c862cd42064b478a1a175c2c585388db307b46ba449180264542206c40d1c864524351831b05563c545a387f3142a30f424886d89e2b0aac121866516c2034428d851903da4532206c40d1c861a8c60490ec865f0cbc34b440d881a390c8a486a322522a84558914709f215ac229893110e21524073831b05563c52894c40d1c86452435186b722861ffc8c882ab06362ab456c8a9d222243bc2b58caf126221c42a480e71e2b23e461e8e66881b452412186a30819375e1578c3c881b199434791e503de07b47f284951bae44a420680789baf1dcc8f049c38fee270c3f98f151efe0a0c6eb4f899f12157a783c4f9086615ac834892b0e461c847834fd180c6019424785d91fa22ef28a4c6a30dcd42e600890b8a2731d8c7f150f583b202dc6334af38e2a2b62351ce430d4643d456a8e4315e623648b58b7314e629741b782a11c861b945618a9908662b5c5549237148a44e48a4523786123b5a8b5ce430dca2bcc5b989f4a293200454350f59c861a8c72186e515e6236487a8acd0c9e2bac4f68a7d0d6e2a8c5b98d3913ea45ac53350f59c861a8c72186e521ea2b2c3278a7b15e6236489086b715422dcc55884f913ea29943f882a1229143d672186a31c862bcc3728b73100243d45428a7f1f2e2a0287ace4316e6182c3729237152e29c455390f52272296c52191d38542474a91bce4316e648dc5368f9714d548de30586e50d6e43d489c92038c9e480c91ac4531f2e44344cc8a0f13ae295451e830912ce22ac4528b2d0a8a1fa48344eff9dfe38e2919ca8114ae0c0c150882aa0cf200453f4e75973e39d24facbd5063627d42c8851b0a32419c50a5203952628fc52b82a106de0c24415516b854207948a4c84d123a2d2289cc31f008606cc2c881290256191407985dd01c544362b58573147925b621990ff053e213448e88ed169225b429550ff88660b8416f80b703b22eaa87ac32513ea442c8e7851b0a32419e5c48eed838e00f24fac31b13ea0aac89c87ab1cce19c48a44af39c862bcc59ac50d0bae162c149853895e7390c37290671c861b9459a8af318a61adc2ca8eed0b0a2f5487b87b90602426c87a8a7b15962a3c53290fd85420d8c4154eed98a6426c7768ab115d62b744dc8a2f159613e42b5845322b610cc34b87170e3224ac783cb9f1e0e31d2776d16b21361c5456f8f971555355e4008a84966b2bcc72186e50d6e2dcc59a86a31dda355c83346a38a1a175c5da858b0d46480c29d4d5798a6348c18f8d5714f62bac56e8aa122b632bc27c856b08a624ac6718d4f1faf039c5f58a649aaf0c7c62984531fae2264495893110e2426427c856b119a355c2a44fd788a6314c91790df09f215ac2198ce301ce2fac17c90fd053e39ca671cedd0a9207e447d82f7053e233259ace430dca338c59a4f07a46a14aa5b9c5850a262dcc2af80751fe52cd61e183c51669338e72186e519c63bb42c2851316e6443426c8ff299c7390c372906715e63f5c72186e51d5a314c35b8ce314f62bac56e8aa11596456c65784f91256353c48f8a651e0e2d22671cfd71c863ab437286b719c6150c18f8c53159a2a5c5628a7121fe114c27c856b125624c44c38d4f10e20a7c52d85492216039c518ca3116b5338e756923319c5437e86f8acca4673e5c4fe522f95361cec5514fd780fe018c2ec848717792bce72187f30eb647d43fb86e51fae0f6488c909f15e5419e567906715a9488e4248b2d1131390e72f8e42a42f1d8c911512d84ae096c2024e43a45e48cc83d802f225a34047219222a25b44b40178763242d48be919922f21b1484683d8d011c870f241e592110026004400a8e42a46744b446c802e85b715b416d8c6aa25b397c896922f805e48bc7eb880b246547de8fb87f8a46b058c2e95233972e482c3fb91f507b23d3a918c4f30bb22e1a917c02f245b2e5c83d522b94ee202453d522995b2202456e4eb5a4363ad2913cad110122b52896d12d005e48368fa920c9387270c3f94ff38b6e3fcc2e05225854232c26a0cde11a81488e1e483cb1bfd46760f5868e8f0329cc53b8a750f0229b2248c51b0a3245148ce414f80fe0064248814f0b81)))) (q (q (ReplayFast.packedGroup 6 0x477c1bacab30ffe2ab2079c7c5057a45b478682a101c603cc35b86e506ea477c5534375857a3e6c86940f38f8a0a8407991df1bee2a9a079c2a1057a377c3de83011ac9038e0d983290b22010c095812901e627e4071829707860dd2786caa3154245643ff8a9d23aa2a8c3ff8a9d052e46d478651d59bee2a5a8dac1b3065243128b6d16d236a2acc8e0ca8110022ac28dac4f9236a2bac6a788fb069d46d627c82a10f8a40228d2d07910023d3a8ceca851d06290a8b6ca7f15462004550516b92fa2b527bec3c91ef9458e6d48a4ea2b3004400a9158a2bb350c41451598026251a89cc363246511be372846e813b090c2f38ad3013a193c32b91389af735ec725513995b62b2415e8e26813b397c2f3913915ce02745cb9130813b179c8ac8ac904860af471391390bce2a7c53c82a1155e13e43e288cd11f61e8c43f884d11da45645648ad313e628ac4da8adb22ba2ba48b1916b149606cc3228647246215a42788453069e3c8c2a487ed0c0e21f4134812d013a089c11285bd0cfe126c205881aa2d71f546d45163a272179c54f8aaf04860af42e1911b1b520a645258bc10f1a06cc3ba916d0506109c202825b0d2145762f3920ca2b3179c53c82431cbe19dc1508ad315ce1f1486c8a9f01c22aba89cce5f0bce3f6c906907aa0ab031c294416b8a2605aa068c68301a140e61eb90549a4b19c46924fcf89f640e261ec777187939de15b8fce87170e2c73b49a798a2269a605c75d0cd63d4c60587f30c5644e28aac9970fb5454e3ae87f30cd6186c3fa81a122733e0c7664c298f9a30a248bc14d122d3e1e32b8f86894f15ac2534a1d86122872085c6bf0215034633180d0898f022c2635123877a454a873c56d21cd44862859162a23f142c8ac4d19802a346282ac76920a93a963658ea48dfb1afc37e444380ca110a865c1a1224534963d28d24a00f146480350c9856a47b202fc57900bd30062bb8c00a153195c8654c038afa300a81cc7c320710d3e2b5834e9f271d947c94c3d8d2630f20e2c65b03891a1e3d28686a0d30a848da435386a63d1243ec7c510f9315e3378c56a0971aec3d841258b0e04927f6c61721513f4e2868fec9c130c2c7044e77855639da4dbc207136d3f06334919c9f7b1eb48d24f998fce447a72ec6172191390e157904a9c2302047e94d238a6e3972663c663198d258e3f391208ab3063c8ea40af8ab202ba487c415121d179e72f896288df11bc69187db0cce179c12d82591946435c3ca4d97859a47744524d239b2e25da4b1c24316be258a68fc227189931662828c589a2307b45b44cb189761a224b1ce4312c5317e3ff8a76971b1ffc54e4b8998961a224b1c243187e2e245478a7b14ca0d8c1508aa1156213e456a8963048635245268e391c4e22946918add0cae21325c4cb89048630fa5c4cb8921da2e2468087f305060f645c68c5f150e29a45458a7f1502294c7a787c509f2114c150876319622a2262fc96304861edc5c487b51a021fcc14183d90b220c046888c5f155a417c3b1901c9a2329dc7cc915498bf0f643f9828304860da462f86650ec638947e0909f120e44641509069128d317e1b48f7b09ae13746888d1f07fe170c7088c5f1f790ffe32383ff0b792e264b1824323823524713916b23c227b45c48a6914fe294c5488a8909f21b2c15086570e76488a5c4cb89100229f25c4cb892271389e33286890d1646247134b8989f20da44f68b8923ca0a8474188a5109a195c8ae8adea3c34784543516ba2d62a028e0c2431a0223643f987b523ea1d6c2c883d922323f0484f91fb120e3f8c82f8f4f0022251c00789151d0613e445292191ec944a62148d7ea0d30c1476bcd7b1dad3c1e3328d7a9dc746245b9d1c106ee1c224b1cb73048620844b18aa1156229ec1218ee315d644848768ab115962b5407082a1187e2992771c96315aa2b2c5508a2f137216543f987330d7a3c1c57191f51f55258e5b989629ad316446b4496392c6390e121882092c7258c90a89631ece1af44b190ed048630fc2ca8d0122521fca4b1cee3063e258a6b2c64f1aca390c52b4d658f8a03862b580e092c7090c5af8ee320d20c6c190896314e229b48838a511aca28e24b1cee306420c6c834896323a72b0c5548a5d148a450627c8d658ade017a4b1cee306360da43e290691aca2a144b18aa714b613e41508e39114a474c4264d658c9e3b8c18d836920d248cc771831b064241a418084f92282359452991e59002299a8a0c6d51a0223648fa83d707b244648ff9141213e3f04008892b001e261a8f0c80115ad474e4008c5311b22b328b5c8011565452612187b481c313e432780e0a0d30c7c834513990022a8a834ca9720ce2a8c38a88d91535377e1b782a10f8a15a435f8f0d1bbe41a4869d203156541a632784f9109a229471c4f0d8d7e2a4c91a8aa29bbf193c51f84f901c3377c0704d6585420da46b28a811e1a28ea6b2c64f05421f145c480c5059a229442688011a712e264008a4e9327096c033416b8556146c28c8b891dda264a070c64f08661af48348d6521a5029e053816b01c1282651d80c514113c56327843313853b8e12187b69d0f12e43ca4e4386de20aa121ce5f0485384653b8a611516487c18182a11e29372e18d8a1493873a1c293440d94ce34e465f424384862b543518ad1081a) (q (ReplayFast.packedGroup 6 0x1f404082b311f224b4081900705fe2d141008675084616dc2e18bcb154645e4206417380fa05cc7db911a846f061c08d8c9907fe13cc11b841f8c761ed211bc237028a019c14a878c883322a439f807887ff01f43c98275052a446c0b94187816a061c0b5c2ad11f227d418d816b142a2d140e68c92830f046c02a80b50832259420f87830d6e23e40c3892d0ee613743a783ff18a6170c2ee81b50c9215a48758aa3081b1034566441f8236015405a841900aa0acc47c81870ee613c43c8829b04b2018412881b506ba191c2d685ab22e62d1420f84669797355c38a917a82e705cc2c886428833183c309841892cb30fc08d8055016a352449681870ee613c43c5874f21d627f2496cab115422b2c532914114991dce48390b920be45648a08a0488333d3c7ba880120f10d2e88d8f08846f08dc8c385ba82e7191c21b81b50b7605cc67a4237964a08dc1168f0900f102d608d86e500aa23e461f87b50f6e389c2b484190bf2183c309862f0ee60f344898bcb0696259405a4913815e401a1a5c2b3168a2f2c333814d06963c2a3b9d159122641e220cc11b11f21b9402a81870ee613c43c584dd07fe176488d879504ae328c3458419087d1dce08d8055030e1b943da8569187e389c47c8777125a0f3483c91a50ee524b644e8bcb0206401a489c0150022004c82f8f65122a13e422986cb1dcd1dce5588aa115aa28bc4fb8add22b63dd452684f908a6195c12f86cb0082084419788c71262131430382290419046e3d6811b00e301c42f3892d0c1e184c6b287728237046c30786132482229e5c583bb063e18dc20391df04e6476a276c665233d13462c883ab8dce1ed21a5c49b1daa0eaa08dd1850696436c92083bb0236446c44e91cd1795046e92083bb24820d2c3b58b2505660c7c5e5811b23be2c3c28c8077039e43521a5d241230a229c26885d92236406c742834b23321e9433984ec8697446c742834b239a13b2268d185114e49045928f45229619cc48983bf077a134468c4913964a3d1448948a7914e49027b0d11b206913b68a58671092e3d142ec84470e061cfc90e846889a312548f4411b8a32119c592811b028a16d42688f61234213b4033843f1f813d863d491a9238a0c8478e44d18a324514921411b8f522c942de8ed506be47ac11b81cf00263d848ef84d10206046c3234bcb96f20acc5a28667179642b2921c03b238949068c290eca47f3c340a5889d19ca01da786c07d00fe24126d7c1ef05c9061e0a5807d05660f3c7b0835f1daa22741ac80f722363c246d780771e1a073c0c380950757018c1d54f29852e1e32649c9610f56324c82940b58576053400880b518e205dc794523d8e2a48ee4d689eb14462c324d2c9a513c6286c5865239807e00ec2b3520381f60c849018d78a43f2b54565864f243d2de63348b7898e331c41ae52358f2a1e2c13b829aa4671e8402f5231820227e290fc6bd1691387615c8e1ca433291c38a8a42a42f2d6c42c8beaa42b1b2c36d8ad09f2317047c885ba9b9707646e5520d88261a22904c25b03ed33b612d8ceca407216417d51ff807600f417d4de38b12144c6f180fb0122187c7998562a3f7193c35e90fe914f19941dd82b3063e3d0c7128b0f114e00ea458c4f9116147b60f7868aa3cb1a3c149868a985726cc4fc82b31855478676a8240a3bf0acc17b40a188aa02828eac6e5125d46d631383d50fed45ae01b8033006a3b727c9c3d522d53c967c982bb029a3c928b5c14b19ca01f4313890524113e6e1e983d51e9d241624b89049f271d9411d8f930ce2125c3854f6185663e1417f4f438ce23d82786c497047a01da6b2c32517160aac83882f70c6e3d0c8ed4773925a179c3088a671aca25f453287731bee24b26b2c5e7125a17e452d8a5514ae29744be8f9b14c924b64968a690bce184472f8d6514f924b6786892d1a6e179c30890ed21a71b9461f492d9e1a397c2f38611125a40263e287cb15d524b62f386110bf230fc35b89f521ee44ec4964f0d8bce18445338f0d1cbe2992786c80114a5338e3fb92170fe52f8638f8a7a81e70f5c852409d852e1d443c64071813a0af430880f300e229cc53e864f0cae29c453a8e5f14f6338c62f446f94f629f44008a6880e3184430786130bf211bc4be807115aa40447b28297063e37dc1e18c5317c2101a038c97d0f3e0af432786571e1a40248b590d3236a2b740388820a36b0dbc3ff8375069e23ec60291759c7245b647c8a48a1a7193c869516b857a038c6fb8acb154e290c1b7834f11f6301471c50d3959640fe3ff8ac6a0130af44be8f0d15662bac1b7834f11f630143cf82bd11f2464a237ce5f0c2211bc56b8a8710022b52237c611057a193c32b90ed201211bc3728e2722ea2b72804cacd15be338e3728e2688df355c56540f3813a1844307861301e62a645548a7315ae13e415087cb109a2294237916b15322aa427c8a7315ae1f2c150884d114a0af41b7901101c638e4522446f857a2a1c403880115a22b54237916681e70274308860f0c2617e40798a7d201225f45358fe3220e29b44b184530ad640fc14f831f07860be407386cb19c5402653e8e5f1bbf29a46b2c80114f503ce72f82a1013a184430786130bf20af48b68f0d01e62ac457584f90f964022079c2bd0c26183c30885f922da3c3415087c501e6) (ReplayFast.packedGroup 6 0x5ce30885d7023e14342db80ad1d6a15440f5411f8a1a18442eb85b7176a314401e907b023e05cc27984f10936312c8fb875b231a06643fb411ba0ba2a1a06fc11b0eb246dc90292071e6213cc3c3813f0796019c202839301bd046e28685d70b6e47dc3fc811b189507ae5958f3082e72ed40a5850d0bae16dc08f84f309e2126c8c683d30cf1047e5da85d723c6191c2c6843681bf314428685bb0ff21d649028f311e2e14e409f8e0f023e100c8e88406816307ac5b440ad816202b43108b6a816302b45b580ad0eba19ac31281730eba19ac058849708c6335c7b540b18cd6053c13d8f52815b182c331850d0f5602c430880ad01be16dc2e085e317461a2421d90aa81bf198c3c98b888163175c30582930a1a198c3d58611015a16dc2dd80b11e623c5c29c813f0d9a01dc24580670b1a411406f460b8c222ecc6cf43558ed21fca0b9c6250c4e3b32056c611015905ae336816a815b05cc82183d105661d9c46e8c2a807b182c286803d0c422d0c819846108be0d54416875d163642dc05688c519a246c2416cff309363e440318f8a86ab182c310903308be11842c0850d1e220d5465189a286ab182c2868b1b0eba19ac70e8f25057634544cf8d191209038e3318d9c807b14343058de3105a0c8418d80e30cc61b847128dbb0079038e305850d168e391477380e30c4a189c8af8bff00c63f4c6fe835497ff11047758d190ed23852071ce4517fe038c84f87f69dcf3914286860b1bc62d143368eeb17fe177c31286271e1601e46154dfd87ae40826f1c2b521e1346631286270029345628686250ec6125468a85c10ce237f2305cd011bc63bbc8c28ee71a323c043f987630c153c06312860a9ddf162c30891489dcf378c763c61111b1378e6f186250a1a1fcc26e85d70b6d3a168b38a729bc714342eb8b470c2245826ddc43b0d121ecc84e4d9f98a2436a68dc625176134662eb858b0c223404780882c99331b8c64c4cbb8d161a240f88065087d32d636d8a768e17414c4b0414f8ec21c2a071c5c10b6e05bc0a740b5816a46d405a85e701c61b8c66791f519331d4c801434b87a640820b9c3d31f9505ae3b3845d0d59038e05a85e722a618446808bb1230a0f4c8928f75002a05ca05ac5e706961b8c05a86630cda038c306860f1a9230fc0b584630eae081c359434b816a0d2c2f346af80fa01dc15d86ae983f307c00940b581c6184c05a48a784a2090205ac0b501c6183c45342779a7227d205ac0e30bce49043718bcb016a307c3098012816b179c07192410c261b8c5e58c9304ee00f40088419016909de3718bcb002a1d5c13b878c9797137c27186ac8d5f47841af427784ee09cc357441984f209f435740e38bce038c20c91850cd6198c337866d0f4a32646518bca8833179c071834b8cd6198c20c40e38bce038c1a58c998dc622763aa8ee08697179c071918506960d2444e85e701c60d2c8c28675038e1a2c86d4bfd953a44444b2cac700be2922433c8671539245e2308fa4913b038c8a28b448ee32a8c8b18ab286971d7c68a40e38bce038c371834b0ee2006c60f801302963e44289846318a91dc62f380e30dc632645a2434b8dc61d2c6cf8fc51ec20d2c289846281c7179c3b880e3230a0d223b8c9170bce144c44e801b01c6118c3b84917996a22768c285e701c60d2407185e719321dc4651803f08261a2420c44699b762b32071c5e701c6005c00d8f110a26118c23480130ec234aa234c5e701c6461423483bf21d911a691f896481c746142f3889d0dc2038c28c914e81c7179c44e86e1230a11a427a80e3122e3d540084917922e1d8468c491797fa267a071cf6100c232ec03e8f0d01c601dc48b819301ca1644324489d8bce22742f38c991e1a3c8403b489d99262272651c14d19462c9267ac0631a3532d615c90f10bcd136626e84d918ad328e9008cb49933146428d803c992720cc42c8b3d0d5d2f2e763913f128100f601e803f0d612c1600a8013247127d65518a67149e017c566489d913a48fc7aa8015002600fc48947718d621ab4140877092cb22a43b080129227423c69548678e6e2a6a419c6b11ee21ab23c9c4dd09b21ab233ac6af09c21ac22f3c0910c22179c1e88d008c170f541e991251f36005400891cb1ee916ae269864888d301942ec9034812301c42c28b8b00e218342f3918521da18342898fa500ea17042c280911bc63ccc21b84f10c9110668c290da82e7004478140e38c2648fa05ac2bb10cd01c63d68071016a038c1568381064a0b841dd8172881b029c22d835c82e70e0457e84030366029a071c0b50776038a08dc4f10c1e1e4c14c83f52236191a071c11b016a05cc040807d01c610320c3c6d5030d103618f88a7161e22740814173816a0acc18f88f9161e0bdc78e8f8482d7183c3098772816b02d40b5817287ff13cc3c541878d962b0a0b9c18702e609f4141828107fd05ce0c383cd02e6061c04084690236106427386350f6a103405a8c530bf2061c03e808100aa0acc47c892d12262c144f282ff03f244ec56b8ab31db2293a20cc173030e0204234811b016a1e2c206807d01020acc47c8913160a27948f782fe881b08ec30588331dde053420c43ff856623e417f82379e3a0d7a0b9c187079a08dc35b8187010211a408d80b5113a05cc87c841900aa02d4629889d030e))) (q (ReplayFast.packedGroup 6 0x1dcc83c46cd80b63d3a28ecbf90026004400a8091003a27e44d9803d14321b5c4858a05001e3edc7a7880d12821ed42c585911832147436646d7936627e47db80150026004401e86d7012200747a7880d1282306447c8c2b120e3c7c3738665134e1f6c5b98c151b4d3c7e5fc905f007a286428086d71eca004c00880150122007448a876f1e3e3cfa595cfe11281242e4fc92168daf242c36b90789217004c00a8011012200743b9c8071ef11b365fc905f0a02004c00880150122007401f87730db61b347b284531f0e245433287dd0f56242c38448478fa204cc0d383af0bfe03ac5958846907f0a84280813501d202e4761883f11593f46150902a905f20bc34e46d7802a004c008803f0dad3f2e4d98f6b1f952fe62c28bf89f6f0c7c7c8c3c705f92fe60098015002200fc4fc85650c2e005400880130122007483c8bf91ef33d3c3ff8ec780b625025fcc0150022004c83c809117f12e163728b8e933746fc344409193f2005400989b300222d6c502899b063e37dc58791ff05fa2404471829f078e208483c86b70dc61f2c7b281e50c9e3ab44a38b490122247450c84fb1099266e4fc89b316b62814009801500223d3c4cd8b8520be162c3da8b570dca3d94480864f1d8e41e47e88f4e9d8f00540098011007a40ec0078a1911c614043e88f78970b16047db499b80260054008894713f226cc5ad8a0511f2241c0628f4f060a2e1482f899b0bce004c00a8011128e286427d89f913662d6c50289a31752320485c499b80260054008803f13f226cc371858513352e1600980150022251c5c288f9120e27e44d98b5b140a00fc2a18f911d8e1dca7c8d0790026005400889471eca179c50c85fd1f2203144d1845311613e462f38a190026005400889470b86171c7c84b8593f226cc5ad8a051e9e23e44838305134600540098011007a40ec0078a1911c63ba41b189410a62457482f49a3970a268c7e98d59120d3f4600a8013002220047e84fd38022004c00a856913463edc2b9905e9fa30ce44a04fcb8e1a24524d1c013002200544a389a30ad6417a4d1c011002615a400a8b8513461ea42bc9203120d3f1e2f5853a9f6f142c4d14fab8e2a24527cdc80b1e9d2e166ff8013002a004401f89f9239215dc2be8947170a241a494c6331251266e4cd86b09f27202c7c8c7db12813e16281865d11993d86532880914c13d4e25b84bb0c8d3cc62c68de69beb2cb46fa4f258c861924790c17503693996805853a970317ac7328b810fc91e5e0bd86710d1e12ec20a879700cd3c5e50b803d14653c462c5860886cb0d9c1b24f0d838e1c2e4b080a50e153c2e2fe8e2e9a7334e401e8cda9c671b5471984729ddf118c8268eee99b7336c6478a929e131fbc2fe91c09e072ad455f871515713c06796852b1deb10cc5654eef8eaa1e2a66dcc8f19b53b9e54785c714fd3b363718c3e9d8f2c143aa86cc9d6b18642c285609d673cb4737cd450229391630b86429c831f1c3e48ab8968716042858eb316853896285853d213a029400c8b432386158a58fc721163d38761808c5c9bc703ec8894dbb96de2c5a6cfc1ef00cd359e0e38d669b3b11342288afa9a371b446624d198742390268acd350cfd340605b896099c743d42954cd78f26126a668caa31a7214aa651cab5193b1c7c55d402f807a00ba647c4fb09f22a925aec30d054a2d72608c1d916e619343404bef89ae138c3244ba39fc22fba57fc4fb15811a562b080f915fd07560ea869497130c141bc85c710512dae332868f03de07b47f284b500cd2376540856d14fd20ce55184331599189e4198a9e8c2329ec53b880d14d100f65b586110fe600f42f38d1b06aa2ecc8a98e5f1a02189c7d5867911b92dae5d1861116d6338c72f88d920f527264e4878c892300542484b6b97462e2457091f516d52e265d18b8915b52dae5d18b6b0c4e37fa5ffc7d324512e8e3088b9717fe30445d14c4b90162a225ffcb6b17fe18445cb86271e9d30468fa8ff097ff202c5d14915802a00440098914976b0c5451d4ba39cbe2e8c8fa861124592e8e72f8b6b0c4e3dd25c4ce5f22292dae308920a8c4f189c64e441b8836118a5b4c8710a912cae459916e960b198c36f86ac95ff004458249ab991e248a4cfcadd15c61b0434c4679802a19e248dc66f12c1241654e87f716660f648ac425384a6090246ec3d92232427c8a8411f855603dc08f48c5806e00cc4d589da906710cc564482d8cc63f1a1b2c36516151b5e36690b913663dac48a8c991de91b363708663106519e600880131fb918960198c3a8c4329a48ee8a528c1744e452b4243a2be1a220f5c6c90dae2b4208ec405023a10020a4c3d704020ad417f41439cde280a06fcacb182e2b52058cadd0ca22b2a01ec0df1d8e00f2056c3c90eca1fe201ec5d7015a18440f582430c16037c01e850d028602c40a4414381be184428681eb1fa2175c57f803d0c162ed47a28dff0eca050c0a4c03d0c16314486c40b19e8a16dc2dd848f027e052403380b1123507ae30580df007a3c940f58f931bfd182e30880df11b2314406f803d0a1a175c57f9210828719940a145519562304456543d394e20e34536429383de369a0f5c763092a2d0468a419998b223320b9c45314d9047e18c82f881bf1844056811f02e614342eb85b7176a483c2a8824301bd) (q (ReplayFast.packedGroup 6 0x21ce1a188730b413a165168e849d53186c00742c985922da2742c10713e1029682c8019014a47648d942b1855e0ac403b4b6b927e1cc2005cbbb0fb61f74005817b16d522de30d88b69cbb029c1704e5797ce161430b83d90f721fcc1778b3d0ac924163bb8ef301e6003c30e89049c8b05c4201840904ea0a725b4c6650fba1f6c0bd806704b61e5c6e642c98fb62ca425d82c8916f1874007487390e622da15dc2bb00ed137e26f819f001d1ac65b4886e8ceb19d412186b08ea31d3c3a8800e9c631a04591895b0f6223e45744e298f4a386638284dd0e1137fe28b851500ed36f61bc8f5c9b6b0f347954dad80fe02041ed4d818e3e2ad26a8c10721e13496315800e964b162c5fc853b1bce034e069807692073d1459280768adf15bc4818dac9a1f0aac18d8e6700fa0674104809499c313ec2bc8f2d0a4e0b5c06180bb1cad2ede28c8bb6995308f46704c798cb23602091c3cb0792048a63bc3ef20c1080e007820304721d841424c2b9f7a2abc2b98a4a98330ee460c8a4b191a142c7574c1987723ef42858c8c97f33fbc82b4bb981ba17b429d4b4b8f522d2a1dcc3b9149615e454f451b877e003a03cd0950d6a01e442c407b8a36146403b4079834231e203bc07700f601e40074b559dc2003a595cfef0c952c5680d83bf080928661948e30941316445ab4a05953e171c55e47578eae1d5400749b38b2619124d1cb150acd25ee2fe8abe919f381c4678af8929715fc2af49498cd63ada4a3c7cb0fa22acc01e8aa4928328fc549805f154d0946128829c922b0c646bc49139c8a2f0c30b85ed020236d2485c6170ff1241e79086429203096c6d1400d8b1a3f1a003c1df000e003416581611aa123d63e587d1152200f45414895912a205c45fc13504551ece28092228cf33bec7be860b801e186c5dc45f383ca17ac7e38539016e109c754443789f617f447a44238bfa46f220fc6db16de235c5908d0f08e50f4e33283138fb61a240c8c4bb12ed02461ec800e802b0d8c4ac85f280231f6c2f789970bb61f7412c8255081a1d443a7800f07a6004420f8fe10122299c02a8a5100b6294c3ed85db14b217ac52a85ef0be21f744cb825904aa10343a58a5d0e9e1d442e187950f661b9452d80150c1603962fe85a4802b003c02d8fb10c9206b421b819101ca349400a831287a7176c2f584f719b6161430c8eb5083e064432440118fb617bc2ed87dd132e096412a840d0bd6015400882a1064229ac51c841f0f2a1b94176c05f14e100463ed85ef0bb61f744cb825904aa10343a78751001e1d2c399809106c217ac2e18fe100aa016c20f87950d6e1ecc00886e50e12126421087ab06420bb44fa8eb51a7623343d1884d125622bc4768e8507a6108c2f9d19d152d108e8168959141100463ed85ef0be2176c3ee899704b20954206874f0ea2107c00785eb1fc2004447c80e4802319c4339801100b6386432481ad086e0644692441f8f06107a206c7070e0a1e4421184f1093102463ed89970fba09542ed874d1de61f6c38287070bde19c424c401d881a0b8200ac5150ac1004603d807900ee0242007c011002600540488dff0be60074007880f1e9d003e45f90b900260054008803f1282003c7b2866316aa1f6c3ee839b073212ec4bd403f801e3d9400a849120f20044009803f0be619e400e48bf892241e40098011002a17cc00e803f001e3f2c7b245f3892241e401e8a1900260054008803f001e3d9401c80911bfe268c3a98b050dba24043d88957173e301445f8941120e28143ed85f30b8631dc4a348bf9366124483c8013002a004401f800f1eca1d4c58289011ed63eaa248c0911bfe268c009801500221f9c3fe880512823d3c5aa8a050616124448a88bf12021b4c0f286510f62255c48f8b491316251a248c0911bfe200c248800f1eca004c00a8011007e19ac3a58d2a917f003c7b2866300260054008803f12261b7c4a54773859e0b2c0b0824f117d1b5e020820c801f02446ff81231e9e003c40290788247004c00a80111d8e003c36b9078801f02446ff86c9134627e400a8013002200f450c80390f62255c007850109f6417c5e18946807302446ff89f913660c440918f4e801f0054009801100722404327803d14321dcc7ba87c3119a003c50280911bfe27e460d8f9a8ee7301400a8013002200e448080911bfe1dcc502830b120f003c0f28ca88ee72d543b948e38f9a2522164c6651c5100e60488dff0d92238c7a789b313f2048c16480388d9b0f043fa42c9812237fc36489a3002226cc009801513f2048c3d88957007a28643f38c1b078e28140078339172e1fd47ba8e5d1012417c24885010e9a261c48a412386023e4201cc0911bfe1b347ba880909221b244718f4f134627e43d889570072306c5024039802600540088947007a28644d18b9f1e5a02dc46585c70f8613ec0488dff0d9200e44fc800f186e261c4668907122a19340d9874d02461c0c2c38479093212c425a82c90b351b360488dff0d921b34471c03d143202446ff89a3002a004c00883dd0622202c4a08f9300aa1dcc2e189970bd61f744718a05128e096c3e8800f0f6213ec4ab8b9f1b7a23323b9cf4f012237fc00a80130022202c595402998060314014467993663dac33c46d781221ff46ff451d98a2179a048c01300220054048801d0a3a) (ReplayFast.packedGroup 6 0x2bc4230855d034201e43d392028abb27442ae40798b122bc42308d850342480c59e82b5056e01e22aed0950aba334a628c1a119251ace3ab86b296872d0c01e87c12266314405a4b439686304a1aac7f717620d541eac3d5001d304e6098d4715b92d0e02a8f5c934f390456f87cd15811d8611e8e28802b00540218760906f1ddc87647618b12142c28b83211bc50bb653582ed147100562c28b8b0029156e90487dc8aaf1d8486d42ef949a39dc550401596be05d430a8619001e02bc2c289a70a16144c28b85151bfe13dc0da82ef00221b8c3728feb13ea47148f3828300290bbe2ab86e7106e0bba2abc1750c2a186405785570a2e14546ff87a51a5641dc66942ef934e43b20bac585134e37fc0ba8b5f0ab62d0c8f3846105dd156e3718dff0b0a334c2ad810118ae12e4483cbef09ae241a5a1c6e30b0a36b425c8b1983263fe23efcdd90b922c6442f41b5836a28ec1818a36836b0c241878a5282eb161428a8d770aca04040ba84b9002213dc4d3850b0b0a1ee43da85151aee1594080817509721b944fa800f0602144c6ff87a90f4a3fac0da806103ee34b486480159686373462980151f521f7c4008e7794ca017c56547df89ee3b6c51c41b5836a191432484f30bed12e67fc8f2b036905d62c289a702ea190c32284f120c21f7c87641758b0a1ed44d3850b0a2605d40da864909e212e437388370bed05d62f881750c9213c48764dcd94fe28ec2bc8be49aef1194269807f1e49269e6ff89a70b0a185c3f9911909c20bbe2b282ef0f71005600a8a989a8f1f3455f4be594fe28ec529909715052d0e6ff82392029269e28b85150fee18ac31480af238926663b18765001d241688c846118ad20de3d2850b0a2a1f6c3ee85ef132e096c6e64531934e002c164451d9cee01da23ec47d202d09ee335827b1c2a106c0a7401196862e2c2c588f90a3a004454a8be514d61f446a38f45152e3d3c3fd8a550dc62a64507899916860f7429886b70eee28f441b8905154520de18480410542193c6a7884d111624ac48e88a5043e1bf43408d7718920a44218883697cb2f945a14d4796860c7c5c5839707321f925a1cd47027201546a38dc7002214c428e8f4f0dc63d147d4858116853ea67de8a6a9a8f015400885310a3a3d3c37186b71e8a3ea45348a7114de29cc5358a6d0c9e356451c8fab1f1e3ec47c98d469f6301042b984531322273c50385fd1b161514399888911a6422458b4fab80223f2c5354fa9802214c428e8f4f0dc63d1419c8a950fa23f847d54edb9486356c7e88a369c63114c76d8c3892df25bc56149e585f20bdc4f2801704110e6631e83988023016c0084d438fb62e762f7839a8be7003c07b83c5011d004600880f30be61fdc59980908be7004407988b6802b29745618a8714e60c0c87e40119fc2147c2988f450be6371c0088a5b150a449c521830300aa031402e8015170322b45d68d430a5100462f98dc70a6214747a786e312de004452c805f148125be52e805f148900467a285310a3e17cc6e389f50f923e445c08a371e9e1adc29887c9173a07744c689cb1406193c02a858514a21ee41d880111f66297c38b8e31126225bc43786fd0d2e1fbc15486031b3938c61878579008210cc5d68bdb045214ac6ec8ea520d92e762bc864f0866350c5d34b8180be3f4402a8a388be7147c298851d1e9e1b8c35b8f45170217cc5338acd15222b5c8c589f510660794181864f1c612e0655a8a5900be23e452045f380aa1f247a786e30a623d147d885fd11f2474c2b5851f187223ec6028fb714b629c4542801585420052298c51d0be6336c29881391f5114c628e85f319b6371c5c08f4f1e8a3f4c3d0879d0d6e0c240f2853116922e7449145319e9e14742f98cdb1b8e3fcc3718fdd1e8a3f4c2988aff0f421e743cc86b71332283c4eb8a9514fe141c02a858514d61ee400a83b1002222ac4528a9b245e2cb45ba87190e2e391c6aa916e9fe714742f98cdb1fe316145c54fdd956e13ec54c4fd3956a13ec54b4b81947a13ec52045f39ab23d3c37185f30b022f545a1ce25168603fc5c045f38be63f2e2c58bd48be7162c3d084f70a3a3d3c3718f450f720c047e58501156a29642f98ab69f971e8427b8aa7155217cc52b4fc7956614045604fc38ea21e427deca950fa23eaa7dbcd430b493ece7a786e31e8a3f0c91080109a8f299c5668a7d15222b5c6a38fd09f632a9c5368a5715023f445544fab952e29ac54c8a551fa229fa28ecf4f0dc614727d4ca5909f629524a0c94114ad01765288a6b00ba29c27cdc07f00fa1dd27c9cef31ef203cc0484f919476294c02f8a7e9ef342947bac8b70fed3dae3fa81a10fe53d961e5840481fb29f41508a66807703f401d4f5da06229d43e88ab895ff2bfc5514ea39d462ad27a7c7db0fba05ec3da85ef00ce096431d87949e8b1b947a287b70fb61f740bd825907ee019c25c9234832306443ed4f458dca1e543da863b0fb53a068638e809e573fe403181751f513c8615583c705ee3c8445b87f920ca1d647b88209035e071c203910b142a1e1c2f486469e43483c763863907453aa60798ea89e3f0f241e58ef3001d0e664cb83991f653b1e14b90c4858f213448e88ed16920b1c2954ea9972e3bec7544eb783660c8c1cb840905323abe4cb8bf28383196c46681c10d35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb242c88be102163b342c28a51220e0bb40858ecd14a200ac51c8be114d616145368da911ee22bc0088a7b196a29a46b7ce231b6932d60858c5b8dc620825f0c10b18b629c419c810b17c2264453b4c5b8dc22e3a4c8c58b16ad245e18d82ab040a0bdc5ad88d9833a040a015c10b005629ac2c5833314e22d5c53b88d914fa454c6df48d991b229ec02d8fb491b3042c0158a6b0b160ccc5ab8f8c85932d5c085418b838e07c2015c2c90b8600ac0c58bf314f5062e015810b05920c944c18ecd1f1900ae08582c9005616142e18b5f0fb629ec2e38a6f0a26183448b855f08be062c1588cde89d30ac43d5402b82160b247668cb50056042c3708c3e883f0c3c020866316de107c6b78ee4805729a4538843302160b247668a77051e29b42b5851f220e0c9c51c8041061e00ac073831b05562d6c0fc8205043a258473a888a80570b2446c8a6d0a3e441c2b5843302160c9c51c8041061e31f47668a771322281c4e78b3f02c613a447f802b1dca222c48f87231df21a02015ca6d140e273c762802a91b3173c2e288d914f513a60208b6f11ae3b9462d8da509d200aa63ec0e901762cfe2958d4502210b2608582c90dc229c43718a770b861c7c3ed8a7a85930b245af8a6c922706c47c542c985921e064108a6885931ed42c88a390ad613e428f878114f60176528830507ba01741648e571f791e062e38a6f007a3ef2085c9130bce29bc535810b14e6281c4e7878114d2377c53e860b11f21b2c53a8e57147229ec30880410b8e20343728b5f187e29b45288da911da2e7c5a68b07a1521a823c0c10b0f0237dc53b478194e63fc45368453122629ac2b585e714de1e04785834f14fa17e45cb478194e63fc43618777021623fc59687811cd2182c53d87ff14f9244e756810b0b163cbc4898a7d0672182c85749138216162c7978a77100e29a2315c7a7167e0352237c66700ed042e315858b08de2e2c5ea8f8f021618443058f6c82172f54528862b1ab228e42378b8b14d21ee41808a7314e21afc01e8a6f1322281c4e78777002229ec6748041021607f40fd81730d4229b428586171c4a244c2af84f1163905ce35f891f0e523cec0b946a18ae6114c28088d511f615245c180eb041905ce602872b1e8e3b0c583410b947201045388a5114e61afc31590cf021622242138b4d1c4a05cc607446f8c563ab4350801108dd236672f8a6e8d433e3453d83390c5718ac2f38a6f14e6236418f8a7d14d629c43508bd114d923667db862b94e218ac53b870d0c1629d2315ca6b14e218ac2b48579190628e2315c5e714de29ac0088a7b0b8e3ec421984fb0a4e1c544768a75111a22e446c874d0bf21fd42cd904108f231f431546a18bfa193c35e85a5128a171c39c86a114f52dce5b991e49f7b377c53e4fb794fa3ed66ef8a689f67077c3cc8ece9edb016c72b4f4f83660c742034e578bc229e45348f931e9d17863ed85e114e23f845288e5714da004453b8a750b8617bc2f58a6b11f228e46d488ed169a3db453986630dc225da7d5c677238d178600885e09f533ec47d58f5d9f523d727d8ca7b13da00f44e64fab9f56182c53e4fab9cbe34ea315c6290c563f8a7d4c03d22653cce2198e4a8f331e643ce87a1169d182e30587649bbf0f746ef8fd9100e1a860088a7683171a847994185830a062c8be4eed833e41aa73bc58d0a760adc06744f589ea134c30a80569cdf161c6c24de78c9e38c268cce6f0a511f7e06187de814b37fc05247cf8f9e4892002c0051a310f9690a83e49b7b054473b40298af600a2211c6570845268e6ff89a2964b05445924db5860a36f2357c1470d5d24566ff91b28d5701ec8bb41d7855e075a038c03d00e105560aa8dfe8a2b0acc6da45118556245215bc50f1bcd054628782b681ab0ad40a8407781aa01da0a0c14100ed04ee09d8076828f051c03b40ff81fe01da067c0cf00ed03360668076829b053403b40b3816601da054c0a900ed0ade288807682a30adc03b40198032054200bc01702a1040e00b810287cb291456883e5150d02be30b82ab015e145417c81011ee21fe228ac3d910b102be04081491bae0aac057851505ea1aac1044ee795c60f9454745179dce2a0a28ac14900fe375c15580af20b6399a0a4c2ab015e245407d8a2d07b20f5c858905b13e20822057c7a91bfe02bc17d82f90292446485885151a222f44599901e8a2b37fc3d480af05f60be488c80150a2e14547768dff0f4a3bcc80f868a9f0329844078a529e9f203c53b40af820203ec057854f0fee37fc1e39119120f241c3f94f45953a203c53f4f2b8cf244c278dcabb157e1ffc5604f058576212a76dca8309f629fa73bccbb082e1a22720c0b701ce049a6f1c101011d182e7c083d90c15075e0f681d68ecb1fdc3fa8765116d27564ea89e900ed30ee2048c3b080527b680489ed14f5004e0098239029d3766672907716810aee15c82ba9b9b37341c98f1b05ed373617b840104e6413c16f4d478da63ed20e9c7a705f6074c7334c3b84ea413a04fc79f0ad6114c27d88fb12560d3c5c1854911321a6c2ff809f04de30ea695c0431e09324e57187c31fce00f455d4b5381b63f7a586c133161928d651a83d10fee1fd430e861b1ee127463708d488b1f1f5c769455d8b1e1ee203cc32101f601e43d48b531bfd01e619085891b0a) (q (ReplayFast.packedGroup 6 0x1746f3cccf0d1b22dc85a44c58082084c8f983791a7e114c26a8c530662277438a81e5144605cc44588d51256087c23a868d11310a2e7098de71bfa13540c387d3007234fc2298c530d3624cc40c8e71057a050c498822917b6084c8f989dd0eee010476c8181043a131414586d69bcf379c709c5731bfb23e490c4de789aa061c3e98d3f18a6084c8f98e310a023c0c6efc03d0aa936fe2c08c069b6b301c7124d258c52349269fc4d522c934a67f78b6684271f4c10990e10ffa43dc75489dc95ef14042b88af684273ab447c90990fa613542f38f0309f648642bc8d29074a084c6048715086640a45678f9511aa3d32694c4d5042642643e985e71e06326627d805e98b706bc3c384f3162913be30e855c89ab1f4c26a90f709de326462d89dc99331f4c26a910499231ca438d8ac489ab27743e98c91078e47cc26a8c4699232f7c4ee42f598ae03fc17a866d0d69311e40590e08a671e345e0877489ab1b8c6fe875317662f7c3c583d909aa3262109c9dd0a661b8c10945339d5a061c2994bd1973e3382299d0990fa6179c78185c71fa623e490c8ac318a6277418f91270a6643dc86f8437154e30241d28039018a3ba40208529005623dc58788651c2514ce18f9099243227746238a3517a20e94299805c988f0c5c790489d808234622aac80121ed14d614c8fee87d71d5c77083ea8427084c6b48b8f243242644ee8ecd074a031481487d300720104299802b071602d487b8ea30ade039c18f8b0e8a671f4c01c902906de0a843ea8828842727743e98533042611841f58535113a155462387b521c1311e4ee821308c20fac29987d30aba324244ec7d313ba157487b8eb509dd15761e590648a6b27743e98dff204a2d7c69444ef8ffa4382109c7d31fe2438427787d313ba14cc7f890e10426159a299c6150c320faa277c9dd0fa614ca109c9dd09de084a299cdff204a3242277c19f0c2a0faa109c9dd113a277410983eb8eae3ca401f421393ba1f4c0ce90651921045e0428ac50e5648ea042c71d0e2a269201cc3eb09de15741558301103a436c10983c718360bdc2998393010a045c76385350071045e60d81171fbd14ce2018401022e0a6429942138426311c6944c918ffa43da623c55d064e0faa2aec21307d613bc1d2830b1dfa4382109c4ef07d60c040588acb042629943f8830b21c22d0c2ae86d515423bd45a4892516462eb40278aa1156246042b5852b0582212259cc1b31d8d1e6e1e183c5001d0d4615583508d9b41c428845358eb229da109c2ab09de0fac1808213103a14d457590490d9a003a29ac3eb09de436c18083270086084c7308ab1055620743ab90e1016214d42228bc505ee003c0738205030611743cd8aa101b625823cdc4f921f643842b880b109de0c0486d84f118be12148b984e51e0617e477888fb0f36233229acab10ae20aac40e875719d60c04565907109e21e441f68edf1542460487f4533810a0b9a109c04307d613bc7308ad521b60c041f584ef15960c9c37490e119d60aac0588add156215c4229821315422d4c76f80db03b20e4c04285331c02109c83a8f030a02108c6238aea8a672ac4229891d124a2d3411485511132083c3998d3f08e9084e56a8ab108a62b2c77a82130aa2082c1078b37243d084e4958931123e08a4700821308e513be1f584ef151e0c4418190e1064e2992277c3eb0a6613bc542453387d61c5454484ef86220c0c870832707490fae2779219061e47cc277921906120e9418a90e10602436c62e83eb1b7e36d21f5c3c3078a003c62e8b8b05560faa277c30121b62934184830f062a299454790e1055631745ea8c9120e20f141f5cdbf1bbe30c41f5910b142a0fb427785330a6a2ce425e4ddf855607cc04281cd16b6040c2a787aa9b7f31741558065221607a47338ead0e153246526830f151e436c1848a65060236fc1c98c909b7f293418a90e10612299486d830f151e0c0462e8db59d5a02540428a1498bf40dc201840103622f8614c806694ef22dc3fc479b8b2a33ac86d87a1053e1e6c5658add0e321c5c05889b9145e27dc47d88ff118221c4465896b12ba1ec4180830b062a299452681b31d8e29dc56a8279103a29ec0078757054e0aa425f86cd09e243dc3c88be105f20bdc10281830816355440b85a31c0e1bc43f74be1854e1e8414f879b15961c644dc8a2f13ee0eb41f687ef1dbe1bc45508ef51ca6112c2084a778f420a7c81e8de715d607e462346cda1b60f1c30d906487171d4c366427987020ab41c5831707762c3c17b8a5106b609e40e7825307c529465288197002d29460558197003126162bf84610abd1e060d78f648c233dcc17b45e18b0e2bc2164c745110d042e3a891b080bb042c2f08a7d0f0200ac53b8a7117c229ac085805d0b0a01e451c82ed171629a4187871f14f61f745ea836114a22614164405d94da23e451c861114f62f84535856b220e016c7f0805d14d118462f08a7d0056317a2f0c02b14ee042c8a98a751eda3eac53886e110421842176c10b05da29f42f08a710ca2454c53a45e18216274408586e105da29f44108db514da30fc5288a69007a29bc3cf8be114d628e45c491530bc229ea6dac10b196b1b845af42ed82160bb453887818dc2377c3c042ed8cee1e7401582c91f1a3f8453d42c997c2294447c82ec8057) (ReplayFast.packedGroup 6 0x2ae418d823714be017415081a9822e1ed435b84ab0e661eca0b3c391022e1ed43dc83330f3e059c0d4865715562a245238add063608dc19c8a5f00ba443c1b18efe8353059c3cf879d022e0e443dc830106663cbc01e8aa913ce26a450f8ab7159e2b545228a87008215cc32e80551fc20ce402e8a5d15320d8c71c92370fbe27720b3c11707221ee41998f2f007a059c11b82ec82cf1e7c5a1830106360da47b486570cb2196c4f58a23135a2ae456c8aab1512291c52f883f1046204c44d87250e4e355441a822b035203042e68b7502cd0eae0338fef0c8612dc29c43918956045c1c887530ed21d9c1aa88b7001e01fc58c43918956045c3da880d0fee0a0c1d587590f060e4400743ab822e0eaa406c1170f6a12ac45b875b0dcd1d9608b8f7b243623e44834625850646522ccc8e709d5151e01e8cdb06722ac42808abe895732f47b58ffd001d0dc61098aca846f0f4451a90b50fea2f9c190861d046d0d2e76690da851b1eac4b08b4b015241447244223855e354208bc117069606d61eb83d9116e2ec400741178b0a06d42c88a3f0b162a4c01e8aa50a8e01741a583ad0fce34e42b483c70c162a045558223187e0a3455881170dca40ba146c5690b0a162c3f38d3906960eb42a3805d036a00f45528a930b2228fc1e38a810c162aac7f08223928e276c4ce8a1314ae2bbc06283631d0622944568b7511722eb48b7833b0a5214ac2cb85990446089c84941b586960f5c45b83710fe61ccc00883d9001e12fc3058b43078e151c02e87e70b0a162c69c85910ad200f47f092150c4a1d940da828d0f3e195c32c89eb144626b455c8a4714be2a240208363108e20fc91b87df105235fc2558deb14391d9601e858b0a8e01743058b4306960f5c45b83710fe61ccc0088fe1242a18941e38591036a29145438a5d05420d8c8ae428d836a114c44c9223126224cc15082a9045221c440c8a3714c2294c4c68a0314b20104239828d22522c82312ca99152a443c52a82a10f650dc61a583d707b2003c45b860b078e151c2c2858b0b2215a4599805d0fce34e401e921519e20dc456a8a8f149a2b74571914708a61f3c499828f14ca20646e58b1686e318945cf8bfb06e21d944068abb149227bc513886f15b11d9651d8a8313a62a24505886e8c4b485446a892b222e385c4068555a42a2b4455d8a4913de111c56c454787a20d2e2c285910eca151c1a587f515e21fdc90d8237916e186c13e82b3046e3fea2a3c5470aaa189402e87650b1616442b4803d0e1e212245ecfa314ed212655c8a9b148e212452f4547960e155431288bd0eca162c2c88569007a151c38788fb173e23fc5678ab91536291c2e38c7508662b144c186e1064a107c5444547917a1f9c2c2858b1a7216442b4854697a306bc201840707260a722a3c09506360aac5f580e71e6a151c0e385f90e161fe44c18f40960f22f434985550c4a1ddc3b287e70b0a162c69c85910ad2025418d82ab17d6039c79a81c71a1e082404082810ff217e46b2854711fe2cb44068e168aab18943bb805d117a1d943f385850b1634e42b4803d06aa2c1c2aa914715ba2afc495893111c6114c43882a11fae1522583c3550aaa2b524eec83f115610bc5b78deb07c9189602e862513ba0d5456849dd8eca2b6432b88bd144e26c44f78591149200f455d858b153a1f9c2c28d390ad22774471886f05422b8c581cfe114c1277634988fb125630e42fc87f90e66485444c486f8b8e2c0a312c05d0eca16442c58569007a00443128add15722a6c52382130dca1edc1808ee9187e297a312c62517be15a42c5859100ba00f455b886f14ba004456a876521a634fa437ca451532004456a884986123ba2312c01100ba22f43b28b430fce16142c58d390b2215a401e865713ba0c0418d831f17ca2c1c15091dd06c6229446982cd10921b2c34991170c49212652080c51529189632b8849165a42a44378871066a396c46684531872111c35885ff012e1892583c9cb131a280c52c8a6514aa28dc2e386cb088e2c0e5cf88e3054e1c7467049dd8d2616142c585910eca00443f38d390f6e1b944ee809505562fac7868a1493bb084c17748bd8eca16142c585910ad200f45528a93147e22f408b89dd155a1b943db830115e201747748c3f14ad2bc66678f7493bb16143b2901d117b16145588555a0fa1fda1aad0211ee90d2e1aa834b116d135658184ea87ab0f543fb4447808224ac58343a58a0217fc0758546866318647b74213842647cc3e98117188d09be34d826f0d2d0a2e18c8ede822f045c81484d506622f541458015074a36147588af0874b084c8f98331022e40a414584d513ba1f4c2628447074a185c2aa44c580c613cc25d8ed0874b40cc2098d768663045c2c290288517320c5ea83a50fa60a2c78181172052084c8f984d5243238941829099018a15e4765805d100243dc30b90b48517084c8f987d31bbd045e14583a50636384c69f84530a86084c8f984d518a632443e9832717aa486401c81870b16010484c85e719b6285478181d90fbe0cc42fd85ff022e07f445e43318b8e13546298d3f22d60cc42d2834f1c622b1450d88fb03f61c745e8428b9c2634fc5a1821323e6135462989dd0eee1f4c01c8187051600d40fe81fb11f2486402084c51436200487b803d1e06140435088cd0542))) (q (ReplayFast.packedGroup 6 0x16445598d39149e14c456b85e70d962b042e3873514ce30fc18d86e5142a2b3441981d90c9e2e9a39acae500222bac2e384530d96010451989fb106e36a454888ed173e2e245a686a10f3e09ba298c591149e1614551821715ca004457586e31d9a299c13b86630a6223dc45788211ade2a42298cab31af6299a10bc777042e203456685310efa162c5b64725968a0acc4f48151047a1cd471487248efb1ddc10b880d159a14c43be858516d91df63bb8217101a2b3429890ed1a722acc5518823149e15e40208777042e2034566853115d61b6c410831f0dc22b5c2f38453158220dc53382ab1bae399c073854911fe235c3be8474906f171c18f83091dd236a402e88ed161e223461948238eee085c4068acd0a6216446a68836901b1c7c575805500b63f8402e8a9114ce07944ac88ab16de3b943dac8f9149d1ece40d83e4851b0c6c155891705191de60d78b148e6b1c1438484dd09311c9667a846986ae0f3c1e6800e842f085c551833922790a3e07580e915f5085e28f8ae503fe450c3bc8aeb15822bfc02d821720e61adc548851f15be2d0c02a86e100ba2b5c14788f9149e11a418d8bd5142a16140ec8ab3162e2cec6574469949e01041878579146626f44fd8a6701fa0d8c0629193115622944568b6f16ea2eb45ed8ee50a5214ac08a81db03c2171421483e12165085e560805500ba016c5af8ab315222b943db8d490602085c5278a33137a27ec61f8a6706c620a441f9237051e1b6c8c985c90b8a10a44558deb1b75085e18d80fc83ff085c392811715be1c3c2348217022e1cd40ff87330ef23f1c6a48b8f187e27d43318d610cea1a24102841319751de601e8e5f15d51da67178e5111f51cde3d3866f0cda01dc48d47358e4a085c08b87348e4b085c392446983fe2d7a10bc21708d22b8c8b688f923221f9c0ff8c3f10421edc6ed8db906022e3c5af8bfd10ce2ab402a86630e4f01741b182a11dad11a60ff88211f310d265bb8f98842f1ecc41081ff842e07fc19c8348842f0d2472f8727042e464437084fb0a02219c2348175155511a639383491cbe085c27d88670a024644370873702ea2ab210bcabb0e6e2ae20ffc72710ce1de447c81ff0f6a291a0ffc72710ce1de41a487e70ed2376c5dd805d054e1e7c8c886e108d210cc3498e5f0d6e2d0c39b87431362289c8b68abb0af2010418d896d073e0e5c24f8db9061e1f7c3dd888b11aa130c47288eb00a622040ff82168f77247c5cf8ce30d011ed639387e723221b842348ad90f3e0d2435b8b430af2017c6ed831b12da0e5c3d947798e4e219c3f391910dc211a41a48e5f168623e43da8ad913d626b45118ab9148e10cc2bc8779173e2334391852b0ca6195405d881b0a4e030c2e288388ef31c9c8c888f9148e01042bc87e70dc211a42198ad90d6e23543bc47b58e4e219c3f391910dc211a41a48e5f0d6e2d0c39b86511362289c8b68abb119a15e4020843311aa1c6438b89c30986172472a47698e4e219c3f391910dc211a43b4873700be291c39388070b2235346dc47b3900e36e23b4c8f912c91c9e08b8726831b03ac0c6472795ca2b7c39a86e10e1a11a21a4c3490e4d1d960738c1a8e6b30f456b47278e4e1c047fa811718791c9e8c88725822e2b92341c6830a791c0656a8ae30e6a2b722fac58b166a1eea2abc2b31e86155a2d5d14d15a9155e2868b451c3e240c0a685150b7e2e6c00790cb0e0115563cd8445001d151e33582ab19bd14de29b8c710b7616fc26d800e8a6f052c59344f58d92238c08c429d878e0c740d98f4f0806096414e8e7b1ff912e66378f74896f11bc83d4337862a15f4020833685db0bb40f789bf0a7a0b8421d82b085db0bb4171446f8fa606a21f2c5fb0bfe19fa1eccebd01690e463338aec846f17d41ce823686d319a423742378bea07bc11b82e505db1e9c57682b0846f17d40f785370d1e3f0423741758a1605d47d286190c2a003c2c28bcf027223e47f886e7046e17a42f685eb05da14f477585571c290bb640a8a21122908de47c85851ae2398c7e4864b218e13d20bac5850a1623e408b82371fe20cc47e481751d0235c211bc50b0b0a325a0d4c11721d905d62f590ec822f23e408b41678c2e157c2d58ff8822f045c5c5860b02ce185c1c881170f723cbc18d817506623e9425c84d31e49059e08b83910666059c5548acf0722045c1998a871e5e2b44522803d156e1ee4180831b046e297402e81a911160f940f081db05da0ce485042ed86c60a842b980410a02287c4d489e7153220fc91b87df212106a611b805d022e0e4419987b9063629741b182a1148a3cbc5688c050e1e38e456a83391531059e0b38391022e1ed435b83331e5e00f40d48a8b15062a045448a3b0e6a114c28080410ae6231c19785f909ce3c9403e921b07b229da0d4c391022e3cbc0d48aab155a1c3c51f8547156201547f0833900ba2bbc52b8a9306c638e40628579170106a60d4823700b906a60b382ed16860e4408b87b50d6e0ccc797803d06d2151c0d484b717aa045c1c883331e5e28dc79f84ab0bf21d943fb44b785da2d0c229803d022e0e4479783330f6a1adc1b492250353045c1c88f2f007a2aec5718fe103520a84530436988a60da43878bd514c10da615083690e1e2aea1b4c5011f0e261c513855485db2d0c08b87b9007a) (q (ReplayFast.packedGroup 6 0x26c44f7803d157630145a882a11b0606543e2871b133a233427b85010a1213ec5568a9d0afe059c0d98a49189237aa4cec7c50cbe1c744ce49c1938227ca312d02502a1186e01e83290542186c255875313f22b4c4d68987007a2af43ac84fb153e2f0c3128be693f312ac3ac875b001e1d4c30d803d06520a844058f790c4a0f2c54389f9130e2f0c4ee8501150126b64d68abc93f32a1c76d898693eb27cc4da8afa93bb2af44058a829383202c4e9461b8652186c31a89a98e9a12aa31acc4b15b5186e30d86350425241e27783ea8c6b1d346f7461b865230141b782bd0c36076461a89c106162b6a30dcf1f0fee368c3f38c050f8a0dbc15086170c3622dc3ad83a3052e18c431a8639080e1e3418086b7059a02dc4d4868f0a82193448349a9807a0ca445987c506de0a84213890f13522b6c55c8aab159e14042b88ec8938319943a6894f0e0926fe19489b513e60654459826910fa08940988b0c935b2abc5698501130d26764598d830dee26724d4c707044232ac19d499d9aaa0d024a3cbcb18a1241e69c88cc86530ca4341c117005511be3d2868286530ca4756846f065220044838947170a2a124a3c3291002162c60289670612356a483cead0651148e6fb8a828653241c29185e70652251c54b898d8dc220824a3c329120e148c2f38c050e3e2a743718d69127728f418489668653241c29185e712761c7c602832905420dbc3db86e322e924ee48385230bce3014194898312761b8c81f493b93060dbc1508d691c72290a194c36f05420c041948b51059a259c0ec80c5192a290a483c5230bce20046028b9f14fe241c38f8a8b0dc624ec3de830112cd24ee2c2859115023ccc51d490794fe179c3498c0506de0a841968a851b1a198c4838a8b0e1e2a240718ee30d15241e62e8a09060230b451d45239002148c4838edb150629fc23789471276198c5424947900226544e9867a920f148c602836f05422634483830116a207644b38c95128d241e291898d06de0a844c189470e3e317454e8907136227bc33d4947928e2a5a4c6cc05131a0ca46b489830dc6328a4c6ca9506de0a844d44523900230141b782a10a46263454a8ab5150626744d4ce39148126766b486e50ffe2aea4c6c5231002263453f8a971bee2e324c6c8010fce2e7c2e384fb0ffe353c326893b08de45b46d489819fe20dd249dc36f09f6171c150893b150a251e6028b9f008638e45218591009e3a7455380b70ad63cb249dc36f180a2e7c37286890d16109c0ec8527186a15a418087bc8a47148c4d48a9913ce2adc7ee867b8e2a1ca43958195116630143e2836f0542353c76786530cf635541158de51f75148e40087c506de0a8432788cd1db6241c54a8c05123e079435f852305a1241e66d8c0506de0a8415e84fb0ff630d41688309016e049451e41bd953a3a0c8b64195837a28ac0ca890394161ebe4008892832b065450781bd1456301448187af16a207944ce4903837a28ac463ca27117f1ffc449c11714651ebe6a9830913fd06f66028049008a01ac036804700d206f48cd89a48abb1c7c51341bd837a240a197c4530e760cba0dec1bd1012289a0dec1bd1016282a0dec1bd0a02284c0ca8a0f0afe13dc602836f05421ebc05b8e630a7a3fbc14c87fd14662f0c30b8bf1241e015c4fc855d16391ebe18582cc837b1f1415088cd0cee2704036806b00d201244c08045008e22cc602836f1012289c1858b5103b206f46d18d8918f2238c3968939112622fc40941958f8a0dbc1508907128e28ac3fe88091e2e13ec46681951436231c50d84fb119a289c4e0806d00d601a40248981008a011c5cf86df1b1215dc63c88e30cb63784396881b1275065660281950f5e2efa463c94714561f1415089070ffa3c5c27d88cd0c9a0dbc602868b0d1207642138c350f5e231a4a3c947142e13ec3e2806d00d601a40248045008e0a8408b8a3310021ffc5058a27131a3624466864f133b37dc50d498d822e28cc3ff8a271002282c602836f05421b8c6b48e3913fd251e28f8c050b2a179c78b88010ffe282c51389470dc603146b489fe920f147c60285c7142e241c51585e7128e02dc06289ff0b2226341998a1a931b30144b38959060234ac50549478a3e179c036806b00d20124022804706de0a8416682d106020c244ff8591179a07944d249078b8e240e3fe8f16918f2e7c29387fd09f63c5a261c0411b4a12a426141c5844e071244dc02b06162ba2440c02b15d11aae03d86ab1b4216fa437c6df005d219e155910890931954153884c881f209c41c886d1036103c78c43a7888a0e9c17c48478bae052c3098c26906f057c0b081149047033c29e480d81aa1eaa3dacfeb016a27b23bec07b0f5514c64a9870a84df2e846d241738b022d5c6da402b8a62162c5ea82170a62299c01587b515ca264456b8ab308a62e3c3728acd0c9e07940088aeb0d9628cc4de89fb008215cc1848ead15220de439a8427168e2b0435082cb054605cc495826e8d43114c4558c05165a09be13786a08e6b1b2c59b8e008057299c10b8ae50a622e3c3728acd03ca0044575899115ae162c28587b9060223e471284271c02249c4578ead12ce13140158eeb168914c610b8ae50a622d5c39a85e715fe085c57285311e5e23e44fa473597aa14c6551821715ca004457585690b0a) (ReplayFast.packedGroup 6 0x1b4022800d134a1c7c517805b05d3282c0eac117100e00aa0a1c255132d02360a1895b16de02320a1c6b70f6215c42bb8a13141e302c19c85ca811b00343d686b70116021c0a1821d03f207543d8895b11ae1bb435b866b010e02343a58e0d0d6907560ea85cd163507562b487a9056207542b88a1283ab19ac22f86b50abe3bb42b140f58aea15b450780db13fd003607a86df0dc228ac35b800d14060c2c1748a27145615a42b885cd1426157c30b88031465003607a86e114561adc0ea82e90ad230642bb85710b9a283c50980db001a157c1768a2f0c2e0c8c5198801141507563708a2b062a07544ff42e9945619ac043808d0f62256c5b788d71b86366c23b41d581ea1b8451583010622282c155881d05d21a9c102820703aa003c17182e103de0e0481b823f09121c1a174c66b0d6a41ac17d41d58cd61a9c1028207019a003c249870281eb1aa4352844900861b8435b866b01ea280c0ea82ab098507563048a2a81eb1124515866b0616186c2b485770afa15c42e68a0f13fe284c3d5845f03aa033c07a88230a7624a4174467b8b9a1eaa30dc087011a2dc423a46098d6e021c04681ed13e2173423a88d712b61ec418083151c8627fc06d91e51d0917362bb85712016283a2e5ca33099f1ff451744c38f5637fc20e8cfb08c5114655f8cf91561076e575915b01bd06ee29f8427182106661558e6c82cf06bc31f8fc2824b0c8c4a84025846a0d72002c36f054230140b381bb11360b3405b8451000a31246d58a4f146e2a8a002c451180a0dbc150816703760ca4574919b024a076c6cc89f913f600940ca8b9f0f8a00140cc88391a6a23344ce8bd28333165444d82cd016e12b42e584a903322a8c57f85770a4d066636e80430332293c248c58d1d3906662be915719090016602816703760ca4574919b159a04940ec8ac1000a1c6c30d8ade800b059c0dd8c0506522ba48cd8acd13f22b94560886f06de0a8444d82cd016e04940ed8d9913f600940ec81950f8a20d40028aa30c1215fc3458ab30c9a0662002c025107a24f441a81db1b2202fc46680051bd51146194816717ad0cbe21385408377059c19481bb17ad07862c685871ead06ee0dd831d065204940dd89f90ffa2b843e981e51592076c0f089f3004a065446588b30f8a0dbc15082bd065a08ac5578451137e1b7c55e804315a626b428085fd065e31e444a84bf1c0e173443e859b09463552228c36f03760ca44fc87fd15c21f4c09281b3045600940ca82a1057a0cb4021832f09e22f0452e82990b1a2caa197c1b31d8e1e6c2488f4f080603dc14c8ebb024108ae0218e608377059c19487d3226204944fc8329032a1f141b782a103761ff452581d903ca2b246028e3906120b3405b8ec319fe08aa130c6cb0cae0cba115c2610e3608aa130ca9f03ca2b240f089f3004a07646f58261157a30745578f8517a5098663c8e2a8457220c56d41bb8ffa06ec1948a4b065204944df8abd0d6e065460287c506de0a840f28309159233fc76186df0cf62b4c25680410952128c11584510c021d1426788d308e108ae1948125137e3014150836f03ca2b243e28abd032a0c2467f8ec30cf6076438d8adb0cca1a3c48781e1004a27cc0ed86df15a631e440d8897116608ac099881311ca205c02084ad0d6e27e47038d7f13ea09a412f82610e8e0884007821d0e0e06bc444888f0f062e5411487ef098617e42b48648937f21bc0f28ac88b9b0ca44f98125004a065445987c506de0a842e685cb137e0cf483482471ab926fe2e585cd065204940ca87c5054204d433dc9f3004a07946f58ac90dbe31e456941bb89e219ec3fe8329149627cc35b84bf00fe04940128195180a1f141b782a10faa281455e81bb026604d409889bf0e361ca456d8ac90ea21b7c3c88e9515a60a1c1848e39008231e41668a9f1afe02dc7f7821d1cc622245578c2b111a01ca0ddc125004a065446588b30f8a0dbc150833d20d21fb41da83b3037634542ce49bf824a093419489f3004a27e40ca8d5d137e07945e94a0590de00bc68982128cf71ff41948c0506de0a84525867b1c722a7a33dc329024a13c40ec81e5159228fc2788bc10d220a6421e8fef1f4e019a092c329180a0dbc61a830b024a0c2452541258cf6059c19482a10f8a0dbc6028c3505a202dc50f830b15d227cc5eb8023060206544658b9f036628d40928ec701ee2abc24884bf146e2a7c27c88cd14ba21bc36f8abd140a2b4c4d685fd0b3615ac32c865b094635042414a5d8f8a2abc54f84f9119a13c44f98b9f17820a642b582d714ae2e1c88d8abd133a1e2c3a78ada94af13c451fc4e30f1528de2c680431d39288e3a587048cf70a84194816706de301461a82d1016e287c1858ac915d227cc5eb802306022e7c1848a4b036604947638a3501ee12442788a230e2a2b6c3a88e950cf528d602181208cf7446c7f78abd153e336c33d4a238366192c32385690b1a183c54f862719b628142934a218ea21c1250fc1670652420a4fcc16706521f4c3bb91308c3719948f2416786521f4c30d816720f502b630b80ad143d059e194861b02ce2b8438789f88ebb1d746f749f98652059c56d803f9efa00fa0b3c9f902ce00fe6f78efb0ec600fa50fcf7f1df6003a0b3c61b02ce2ffa4fcc61b02ce1f4c7be922882cf0c2c30d836f0e1e)))) (q (q (ReplayFast.packedGroup 6 0x1534114c5fd0d05085e00589f30dca27bc35b8035006600dc08b82170e721a7449888710432275c59a89df0a0217f42a642198a8615ac462402f93c6193c35b80350062433c738830903ca2d246f8400b8ae2002c4e586930f5a00bc4ef85010d6e0c2c0fa400b8ae21a4c3d6802f13be140435b8035006600dc76e86570c9e27ac4f1800b13ee20243fe89c113de01a44fd41f58f6231ec72d41cb9b5a0f6c141827a832b3ea44e687d1157d05ce2b885771525050611e8235028e04f4246806681eb2aec0088abc811b25ec558408b9a4a230a044c7671979021e2f48ea080d7050403340478b8e31d2006c047001a28ac03584ce810b0acc807406d85560e5c884406b801a28ac02388050329011e51980471f26289a034c3171e422e5c027cb39116d01261558c72808f03d4006c00d145e016c0068a2f00220212006c00d118d01160628579173100363d78a0b00d201ac023806d008a01240068d890112021c501808b0d9602347539117084e013c0b989ff141e179c0628a1717323514796408d80d201ac023806d008a01243d78a0b010e280c46a88db000a2064503831f1bee0eec8ef89a503f20862045c5691715021e3d78a0b0fa601a4035804700da0114024800d1b1220846fb8b8b0d6e26942b4864f01160eec1e38a331812284c506808708a6234c0fc888d16b633e40738a170a9617e4351408b80d201ac023806d008a01240068d891bee26943278821171615a435b82ab064a02545f581f9010e14446df8530810f284c506845311fa234a006c229140600345158087001a28ac045808594160de4513400d8116282c006880f144d00360458a0b001a202c517400d810a003436f87a7062500361148a03010a011c036804900d60114034800d039648ea045c22914060214023806d009201ac0228069001a48ec0458a2b05da289c04681cb934a1c5451782e9039607d2046c2ed144e1b7c114808b145602143d38da3039607c4032808d12ee28ba176c0f5011702143d3804700da0124035804500d2003491d82ed0115021e0088087145d022e0458a26811b20243fe808d144d08a61558084811b024c519408b8e1a1c3c50d8a2f0dc20c4a042c04700da0124035804500d2003491d808b134a08a41ec8a2f011602142ad83d9145e011c024806900d601b4022808b134a0d1c51586d3010a07640468a0b072e12c46e18b6f12b63c4c3f28eb70bd60ee2258c08d14160c5475b89fe87b3011c024806900d601b4022808b134a003491e4347801a011c024806900d601b4022808b134a011c036804900d60114034923b0e2a28bc00882298e1a289a045c08503b2022c51583d9144e1b6c1148dc30602260a114c6e10cc6223c11483330d1215a41a343d9811628ac176c0111d9a28bc5018087810e240a045c08b144e0bb436e808503b2370c5b7895b0cc619ec3d842ed8dbe0214331830b06220c545018a0b13fe07bc40e80d70eae308c3c54237a25a07c207aca2b011720244078195145d0216023806d009201ac0228069001a48ec0428a2f0e2a286c023806d009201ac0228069001a48ec04280f5145d02160428a2b0116280c11b8a2705d30c2c023806d009201ac0228069001a368c4d281e50da6370c445888916de256c789856900aa011c036804900d60114034923b0ca2247c3408427180a281c7ae82a123ba2d3c16784f71b0e283a11bc80f032b016c5054085808e01b4024806b008a01a4006923b010a28bc0088236810b011c036804900d60114034800d010a48ea043c8bf144e387445f8a270dc6021c0448d69132227fc50780c50af2045442f8b9f032a3cb450380b5142d0216036806b00d201240228c950109022e0458a2b1d9a289c45f8a2f05da0ba21bcc80711250bb61cb90e8846f289c3868c951435022e006808b145e084c0458a2f008e01b4024806b008a01a4006923b01eb313c36f82ec811703d405b808b010e02241bc808d14160e5c16f832313fe045442f8bdb173e25747898a1b0cc634dc50b8237141e1ec427d86b71ba108de11b87e486f30c0418882df072e282a07ac08d1e6e282a046c80b0119022e07a808a85db1c3c51340f581ea284c7f08a2f0ffa20245199047144d022e045808d9fc228ba045c5690f5a20244058a2714160b8c172917f06460e4c1fc8ea11fde0ee2006c00d011a0bb40454347884e3a9a176ca2f05da282c25b880b1d9a28aa176cb7705da28aa045c08d145e01b4035806900920114023808b144e0d1c38f89a4868f12c4006866b0d15022e258808b1b46286a045c34714061d2c0468a2f001a25240fc821907b2282c1bc808a87b30234517800d129207e410c888b032a281c159866b07160eec8458a330ffa28ac1ec831f161e0fa66868a5081172dbc464808b01120c0c1f48801075a1fd4519434788ee095400689491b9e0d1c2618bdf1465130e006808d145e1d2c4008a0b07fe406a10cc1e50116021c36a82188963253c0468a2f08ee289c40488bf145511de3358a22811b0234513805b1416203c403889314550236006866b0e961c14381878d0f16272413884b121020a6a006c08d001a016c7f08a0b0606280a006ca2f011a0034515831114160bb63ae87fd14650036023804900d201ac0368045001a2694371855c811b023451586e3144e011c024806900d6) (q (ReplayFast.packedGroup 6 0x1c62eb807084f706b42c881290f7a1e0c0cf864884a31c545658aa101623bd4340404d809a0ba41288fdb20f607a40e381ed055e09ec2788f4b2232003c3ad890a84f748d4374875312161e44895829a84a307a48aa404d9fc201320e6c2fb11b20bda0dbc27b0a710136174907b1fb607a40e681c7003601343a986b508c64134879404d85d207b47ed907b135243841748fdb20f607b41ec811b10162ac42b8800d001600f44d48c1303da314c6f38187038e07640db825121c2013440587b1157e2b2c53d895712b625542808af7123e2dbc596888d05523cec01687b32355094615783011de609421ecca8f135247ca174c13905d10bb67f78e6285d3071c138427b898a1102138cb5b012a23e446c4251a2320bda0fac27104a100de55d85c7153900d655882db154100ce00d8fe480632a843fe8aa2805f185430c800e801700bc4f9803513ee20244f781f513c600bc4f9803513ee09ec4e9800b13ce00cc01b87fd13f600f46f3875d0062277c4e689cf13d6276c28086510ae21ac41508069139500c6018850b04f6274c00589e709de185c4c2821da41e003a0fac00b13ce1b7c01a89f704f6274c01789f307d613bc174403584f6274c4c58031806200bc36e89f2806308744fd89d7005e27cc01889db0ada13e40fa88030ffa201418a830b13de27dc4e989c71d6e272a018c02f13e6002c4f38031062a0c2c18889c71396274c07d86cd145a02042308205134500c64eb802f13e6300401a803112b62dbc10d81d905da272c738800b13ce08744fd802f13e6200c6d189ee85db00c401a895b16de086c0ec821d13f600bc4f9827b13a601b4176427b843a27ec017880513e5087601789f3043a274c4078f9313dd087600589e704330f1c25c417580d20a72017c219022e27ec01789db043a15cc0ba421d8432045c4fd821d02eb271c0ba8d5304f5087608b89fb02ea00bc4ed8031006600dc10e85fd13be2d1c7888427016e0f6423988db10ca044418085f487b31b6c10c421d805e276c01980370a9623fc5b783d9139608640ba803500620dcc4e9830f04390f6601b802f13b600cc2a588ff16de08640ba803500623ab44e98305043b1b6c590421982ea002c4f3899113dd05d601789db006200dc4eb856b02ea278c2198e33043105d60ba89c7001627444f341758016279c0ba83011306278c4eb843302ea0c0401789db0ad613e400589e7006200dc10e4175805e276c4eb856b09f2002c4f38031006600dc0ba89d307b2278c2198b3f018a272c192821d98ba27bc3678473043a234a1ecc9d7005e276c00589e70dc20f645bb89ca82eb00bc4ed89d70ad613e400589e702ea278c37083d913963b344f7841f11fe396a1ecc4f9006200cc062811110ba08764468e5a82eb00bc4ed89d70ad613e4018803308662cfc06289cb13ae10cc01789db0ad6002c4f38035006200dc36a847311b620645908ecd13dd00be00589e7006a00c401b802f13c608744e383d913a61b54187817513ae15e4219847311b620645908b5913dd05d600589e7005e16045ab817487b3161401789e30daa08744e38c0713960c24738888b123e0c7c5ec89d7068f15e40628b2e843b002c03c89e6805f002c65a89e680171b2c00589db043a00d401b802f0c9a195c32789eb13c60f6434e8733068e27ec39c8c8113dd00be10e800b13b600d40188481125624cc48f881907b2278c1f3802f1ce2433c18489d31432271a1f3c21d139612041ec89e31256247c00589db0d260c6c1db8bd903b22d244eb43d99266206400589db043a1a4c01a803107b2272c1f3821b03b20ede1db831b17b228521f3c00b13b608741db89c7061e30244e943d9926624c45ed83d913ae087400589db006200cc6e389c7018a15e48fe43d99032087400589db006a00c45e78bd90dca0c044f78b21063e274a079cb9701e6349210ec9f3043a27ec7c983d887b718a47ea43d9843a27ec00589db13de203c66189d2868f1fcc3fa8f831a4908a63a788a8843b002c4ed8229068e010c10e83111cc2274a1e9c6151cdd0d1e11485690016276c349857713ae402c2c18ca70c2a2c7429c85eb05d908763648035006200dc10e4229938e0c543648035006200dc1a3821d8f62256c5b788d7165a0874114869d050e27bc3998d7c868f15f44e343138cce2d82114c035006e1b0489a400b8452002c08b89fa845327cc3638228801708a400586c713e5085e0ae8e04801700dc01a821713be140401985fd0a9a23fc59683e713d6002c1e9869f0c9e0c4c1a389e287a700dc01a821713be140401985fd0a9a23fc59683e713d608a400587330e7227bc1bc86bf13c50de633291d50f1613c448787028627193c4f187ff100227bc6fb89d28453085c4ef8501001600d40188033006e0c4c4f982290a9a23fc46b8b2d181e1a6c34e89e30c9a1ccc3448427022e27ec39c89ef0f16139c238434787a627da189c21713be14040058031006600dc2b88b7d22d623fc32b864f11ae27ac4f18f0708e50bb63fe89f6842f085c4f9803d13f60bb44fb880512fa274a176c21713e600f4174c7fd13f5085e0058693042d09ee40389d2842f2e3c2f3400b8d2600d401b86b7001627cc10b89e3181e24c4438821913ae09ec6ba89de84f7002c4f98037006a1adc10b89e3181e24c443880330a02) (ReplayFast.packedGroup 6 0x2b2c1bc8ad50c9e045c46787771ab2293457589b907c23f2c53287f10daa01042288ab123e215cc39a8427085610c45a3801d011a14042a28c431b16234c15182a50e8a11d42e5859888a3233c0388acb06f23ab45478fcb0fe229942c58d5915aa142c7128427098a38047758927115e25645a28a7a87c32d0c4b18fe90566155c423850d1e8640043a88e1f046a05343838515092a003a1bcc991119d025602988ea80e302541bc8095035223bc5588aa10ad601c433186e1012a2a3c7668a0914ca29342288689084e2fb447b886507c20112228c07113060c045048a4d1d9a299455086630dc2025454788ef1562114405a872688a301c45048ecd11de2ac4550856b022e1ed433186e1012a2bac00e8675040a1a2465d842708262fb46b088ed0e662e547844071812a01c41bccb85035101c62b7811715d6025403889bb13da23bc56a91f115622a842f3856b003a114446090ed12d61b941bc87331e1115be08b8aeb15aa23bc5588add22b6195c2b786e5170a35248c085e7149a02343b9456f812a06a2038c09500e215a43e2407191de2ac408b8071003a14045758ad523e2025422888fb21da2e7c47c86e5170a30fc3658bed118e204a038c5e7168e01c4286843b0aae386c3554095812a3ab45504095931a045c41086e50b562b5436588ef23e223f47f58aeb011a2ac41a788ff11822cb44b587ef0d3a0eb40fc831f11f2025417e8a4d14ca0104062830901ce15ba47ec8fd12072cd45c748fd931a179a477cc810b0a045c5b648db8af223bc29548cf9d5a06a240fc6030fdd204e213881e8f8b3cbc0d44559838e082220ac667082a1a22157c2af1eb50d4e1588353176e1564201416d82da29423d7c0bf018e1f12197c0b7065d1c7e55e8a83100a3e4c56043ff9b263faa07ac117003b243c01587ad0e3e03d455f88cf0e3e2aec1ff89030a462ad47568a95003a29646048c07064a3b3466d8569156e193c4b6401d8e3e3ab454a8abb0a462ad400e8ab70dc624a46b488ab14822c8c3bfc309068d007600e805d0f5a1c7c07a8abf06de0a842918ab51d5a2a546ee83091dfa290238fc3ff0a462ad438f87dd157d0ffe2918ab50efe2afc64e8523156a0ffc3d78373152a10cc60385691812336c5528b770d6e0c9c52083251d9a2adc3278f4d0f7623523d7c77f157e0ffc2918ab514b2079447e8abb0f5e22ac591881314820c2475683471529204e4878523156a354c6b48a950dc6375455b47af8efe2afc00e805d0542148c55a81e507fe0d845a882d106020c2405b8d2b14811dfe02d83ff80561eb4541881311b509ee18d8ecd1f9645c200ec055157e00ac4678523156a015455f8c9d0f5e406c00e8a59126624f43bf83f704f60ffc45486e3052e0824042427b8086148c55a87510f0a09ec5c787bd14822a542c28c8f00bd1dfe27987910ea206bc3bf493d877e0ef41f687510ef31e4427884f30ef2003a3d7c055157e00ac46783e9863e2c3c1dd83e9211500760158523003a01543d7401d855a0c941c08d1d239e0dcc00e493380aa148c78149298a462ad40f289910dc62a546b48a41061248cc491490f8a461b5455a490380563fac02a8d3a91fb148c6c048db8f5e00aa341c8010d05074e334866303a523664a78f9c8e4b19943924523822e00ac2918a830f5a23644098abe91b3045c0158523119f20045414523822e0f74291805b1e351d863b08dfe85d70ab417548c98cc6359c34546a79b9e1c1c3538f40918f114c21148c59f9a01da461cee714990ad618d81ef1b8a0b7a0e6c2b5039922fe06a80ff1ccd22660a8853e83a7199c0c181d290332064486428b85560a2a44bc2270d3d1326755878e898313242608474912b214c24043d79b3e442a048c3d701210f962ad83e488fb04c423e48938d1e38f4348488f83f20122444c7a5204e0542441cb6510df1d5c7d1800e90db10f425e485d80a62daa420c57f15611aae0a686aa907b2b548f881da9073371463848358a1a10ec78290c2904f01ec0a685be90471c7438d8470903f475456e42338466019a40dc5cd10d9205e6798a989027201c07a47af8f5e2a0a3fac80100551f162a584708f671ca423847af90022afa3c1c4c308e11dce3658d8a801b00344fa440f801a2f4a005c00b001a103a1f2c00b001a0f92350c00d00161a82147c00b001a0a3a223c00b001a111a23ec00d001611f204fc00b001a027a086c00b001a04321b2c00d06c91d760068b1e800f00340034739801a002c467472f801a002c6f5470f801600346ce442d8016003421646ed801a1dca36bc00b001a1b5a367c00b001a3d7a366c00b18b11aa6006872e8d4b002c67745d3801a174a263c00b098d0836006800b04191a8e006800b12fd1a7e005800d1aa90e8600583a08d37002c0068e6a8cff002c69a4545801a002c2a2467b8016374a314c00b1b21186e0068e2c8c13002c0068e068beb00340058d5c8013002c00445cd8016207a2e5c00b102d1606006800b18511576005800d1ae5156e005881a8a97002c40945318016003457c44cf8016003433f44c3801a002c420410980160034084406f8016003403744b9801a209a258c00d1079014e00680528903003441c4473801a2c2a238c00d106911060068d7e883f1d4438143e78ffe00aa1ecc4530ad622c2174c6cb1131))) (q (ReplayFast.packedGroup 6 0x389a00ac51f0026023408b802b10021f4c370898306660c042b485910b0a00544c68be50dc2199433a82b3109608146de4015822e00ac766834880271bbc08b802b0ffe1f4c28f87b5002a0c9c0e58c0718122ddc2b486b7035a3b343358a49158e004c1ba9111086603d401b85fd21821da447688f30896113c45c88d70b36369425084d5090506b60e58c09180e0c9419381170056147c2f380f50b8e06b45618c0d1d460f6405b82ab1a66254c0e641ad83962ddc373851f0bce03d42e38c09180e15a41928433218223b4479888d164606b407a811700562aa477880e704f60aac51841ad886606b470041cb864e045c01588010fa6147c7cc8a8503aa3b3421986d50bce2a1c76d85170c9e2e9c0d6c1d904f5005608b802b10021ffc10381f3002a041477e8a85150e3e5c6d98a80802b147c08b802b0ffe081c0f985e701ea13ec400896f002a294c52d8f971fe2250200ac11700561f4c3ff820703e6147c2f380f509f625bc40087b50396449c52180c500820c247808ee911da23dc02e888d10ca01cc0888941181a039c00a81ad0ac6158475a80750c2a1d44793800e8397193c28f85e701ea13ec219822314760794700891d109a0a7c15081cb00b9088e28f85e7193203d2103ca6111f229245638965018a15e40f283090f42365459741f383e631720ffc793083507ce18f81170056200428f8f9914a62a14371894903ca1b540fc83211f2228ec3d08a1c80f319bc33680cd1235004e2f380b5180e473c192801300f230ec0d8863706a6468c584877c80270e4c81b83952236123c85f87ab00262ef403e911d17a101e617382df00f20ac20eac579147506b63d290cc82f305e43254129835a03dc09441cb863e0eec1f482f905ee0e145288ce50a2a08220e1c11707cd06f66678ccd1a4a0f520b8d0391a4904e648284611bfe04de17a8566824f1f4c25b408d8bce198c04640e38132056c09b408d816a2dcc8c480e280f339240308e44803b00740ea8078802701ec335860f0c2616bc009407980f201340088b0280f301e402e801d009a045c0158011024e19dc72f852303aa0ce48b6830513620d8c15083b10f962a740de808d09f603142bc88a5115a2e945ca8b75175a45bc19d852b026604d42cb81c308521fbc2e5800904da1bec29887450cc1049e00e81170056201c00e807900ba0d8c150804d00222b1c8b6830506722a740de88ab16460d1a046ca9d037a13ec5f4407980aa013200ec04d00aa013400e805b0099007672f8fe1022e007447c801100f207fc54487dd11f228ec1b0808d024e0ce453f4127950a017452982a1132a045c01587cb09f615e471c88a5172a223431086570cba197c5438d8d13062d7c1808a81107e17f479185cb0c121fba046c01121b901e65298a3b0fba321c19c8b691db629fc02f8a8480e3051c1ac404d80e20c9c026407194ca01340388acb00861fc403c8dc715620de4550856b009a0c8408b81cb003a01c477a8aeb0b22049c3de86e3243d01e60388acb0daa010c026832106f22a8408b81cb003a13ec77a8aeb13722b8c2c8808d00f22ac42b581270e421a0479d87230caa1ebc5d4852b060623b4547888d0366382c778412789f624741db8924811b013403884d0809b0de455081170396007427d807105de0de45508a4d0af2045c0e5801d09f601c477a8acb13720c6c0938ecd15c62f24020808d03b201347f88a8f11860c3c3ef888b123e2e7c3dd8f3b0a5619543ae80bb0a950136026812700e219ac1bc828c811b0aac09380711d9a2f2408b837903960074571831b154229342bc84fb1dea1ed45758c3118ce262479a80b702ee2c241038beb0a56236c1d688ed11e611245ca88d713463694046877b0fdd049e08b81cb003a2bac1bc8aa1149a15e456a807115961af418d8ef509f6193c3dd88fb00e604e4558404d86f22a8408b81cb003a13ec0388acb044629ec159834b15aa049c52682ef0af20c6c13c91fb142a0e2402681f2824f0de455080710162045c0e5801d15961b541a58ad515d6456c21b8ab10086088c53d82b30642162407d8d79196e399c17d8127079a05c42ac8d4b04f625e21a5c3791542045c0e5801d09f601c41a582ef07c201e455843e186f22a842b5832100e22b2c36a804315ba045c0e5801d09f63bd457587f104a224744928591076f22345d68ef11c8214aa111c07115961b5411181d90fe20f8455883b7069701c41a543e180e22b741bc8aa1022e072c00e84fb15d615ac463834b15a9088e0388acb0daa045c0e58add06f22a8400e84fb1dea094448e8925169a2eb41f0829f0542299418d8139156220f42b582231a0214aa1f0c07115961b541bc8aa1022e072c00e84fb0f6a0f820e5c11706f21ed455080711596179c05a805d0396299415087f10daa114456e8251124e22bc26280791cfa2932262d18107c111460388acb022e0de436a81cb0fe202d402e8a650542179c5508ef50f6a2bac3358451151e26ec1818363124222d419d88070442288c571445180e20de40e58ff111f224b20e5c3790bce3b3457180711596072c2a38f7683970de42f38ecd15c60aac0388acb0396245c3868add0cd61df20e5c11700860c6c15583790bce3b3405a80710b22473c6a5866b0efa081417b921303950f865658add016239cc128437980e2) (q (ReplayFast.packedGroup 6 0x37fc5ee80cc86a70a942ad43498ce21c0a035c06b0e05048e18b82ab05ed03d607a8abd02462a0c40780f502461c7c55d432986ee368a193cdc5087a1a3c0f682dd11310c862be8b1082db0acc234816d06bd048e09180f5157a2aec40483e084eb0c7415983a682830684271800e82470c9c52c80f5157a09d455a86d102462afc0a08ab70c9e0c840f283290bd62a545a48b3118010ca61938a5904ea2ad40f2814101ea1ba40918abf06422af436887e5210a0d841c384f314de1e5461a83fb180a3ee47504321864e0c820a0c32714b203d455e830b02821d2c55c8757035e1d4c4d3827502462afc07a8abd156a1b441938a5906521f948428361070e3a8453785690f620794644432981ea2af436889a10b8617ac4cb8a95048a15dc21987b112ae2e7c7d987170d450c166839084824703d455e8ab50da20d240a087530e9a2adc0918ab884eb03d455e86dd07c209d455c814101ea2af40918ab70ea60d22091c329028203d455e83050f621ff42b88ac1154a185c3ac81230fed0c160a0873301ea2af41938a5912ae256c0028b2d14de32bc55287fd060909d60a080f5157a39a43a68349157d050613a805b157e03d455e8375156e1b241e5827502822aec1a9805b157e0c9c52c80f5157a255c0028a6f0ffa2b043fc8a7707330e8c31c8ffe86eb050455d837500b62afc07a8abd0dbe0fac7b5834886eb2ad41a981411576016c55f8275064e29641ba8957000a1c545378ab9076e2b0407a8abd00b60e621dbc7f9107629da1bac35300b62afc1948141157609d407a8abd1e261ff4560890b14ee2a9414b857506ea10121a9c05b157e050455d8275064e29641a984f3203629bc0028957076e0f2e19480f5157a1ec43fe85711582242c55243b781ea1b7455e4375836629021a9c1411576016c55f827501ea2af43c8829714ee0d22199c333073617bc279864707f61e42199c3d909e63eb48428789231d05061a983e080d708ec11a8141001e1224708806a84eb09d419983b706ea0f9c560433386ea2b04199879a87930ef428d433381ea2af4278833286eb09d41e583c9001e016c55f8bf107bd09d607a8abd04ea0fb41ba83e90796003c2788abb0fba202455f43e995820dd407a8abd07d21e247d6839887d32aec1f3c0f510062af21bac37507c3016c55f437586ea0f7e1a98aba86eb0dd413a88b715820fb407a8abd0ffa2afc1eccfaf0fc90e663fe8abe86eb0fd41f880f5157a19243238399157e33041a4c7fd15810c9e1ba8abb01ea2af41a487fd064d0f5627884f3001e40dc90783c9052e46ba1dbc79115750de6394847286eb0d241a9c0f510122af21a5c0a721150d267f08abe868f07bc757433390062aea197c1b30b1a010c65c4329864203d455e88090ffa277455d832780d22b02190ca5901ea0c2c55e4305837a2b02181c5cd10f50ae615c8d2685eb37fc2b3428d851a0d6a177c75710590a3620c824084f70f0c202406f911a132c03789430e921b1c2298c8507be1b5a13cc6c7195d09b615889d484cb1f4c00e4223854a03a405c8dec842b004c00e4207865e0b4a0f9c7cd109e16020eac3111769072e5b1867e836f06cc18c83810776100a0d6c6830039043614c8b1481d711ec2e2859a811b0c5c27984f10f36317a00ac11700563e6408b802b0d062a1c4ca80150b161ddc5c28a850f72356c0c38301008203ac08691f30b161ee418081e50c9e23e45c2811700561efc15e895f011a03d402e83290542259c445892b114a086c16486fd16ea21340fd855d10f90436020864f021903ae2c58d5b00821ee41808b85150a193c3bb8117005603ac086c4f70a1614340a88a8101ea17f422985730d42362c21189670e662a24454805c81d7162c6ad80410f720c045c28a8503ca193c3bb811700560af4109872b011a017419483b3076a222c495821f0592131a046c2b313d2023447c858b168a06dc2f48fef1dd608d429e8e0f06be0d741e782590ea21032046c5d7168e3c442868557235900de2c585d7168e143441a82b716f2053200ac1170056419c009c0130426045c01580150b0a3cbc3dc831f1f3100560098117005620043e9851f0f6a00547cc89951512470479786e509f215ac2c887b714760c0401b86631d9a294c0628675008207e43448205084e32ec7258b3f18fa102c20988ed11e623dc0758d61172a223445c8b6f10ca1ccc7918b99011a0cb405a80f50a2e17f4784859b1d32043423d815904ca1cbc10a408d802a045c01588011f321f4c0098a8923823cbc2c88a3b006e3b3452986e50cc61a242138e4b11ee22bc02e8ce9054238e201bc56b09f2147c2f38a8701ea1b2c4634015931a37dc28f85e7191e045c47c8375226e045c01587ff00262b6428f85e720224854877842301e9004e08b802b0ffe1f4c28f87b50dde004c04680f509f6171c00a8037064e06b489b81cb142229244d89011242a0dd402090ef0bfa01cc2a288b10ed223ec47f88d3017610bc21488cb165a166c0e084c10906156c46f41cb806e0c9c0d691370026045c0158801002a147c04680f50b8e1f4c7cc91c1150e47542fe8453084e1da20d6c0370026045c015858518123cbc7cc4037802a147c009808d01ea045c01587ff006e1b945308f9911f2292480880c50af23cb4476888d00e6260201bc0130a3e) (ReplayFast.packedGroup 6 0x19c40684007862e001a001c2a30005069e27d8f00831b069c0c64037915200da075c7cd01d514de30a85368b2b165431645bd8b2a17da00bc595002d00662ca8018893b165424e44998b2a12620a9c59502a503d62df80f48b6f16dc07a45bb8b7603d22dad1b901e905360a680f48b5f177c07a45ad8bc603d22d5c5ad01e904fe09f80f4828b051407a414b829603d2245c48b01e916662f280f48b2f188c07a45938c2603d22c8c60f01e9162e30680f48b13177407a45858bb603d22c0c5d901e9144e2eb80f4892b125407a450f8c3e03d2243c48701e9125e24b80f4891f123c07a407b80f603d2286c51301e9008e28680f48017008c00544478d96111a068c50f01a1001e1558dcc8007000c0034579803623222b9c6d5197d119e7778466831b17fc0c6456f8a02231a01ac0350571157618e85f28aaf1f2c39c442d933e0ae2075c4fb01d50c8618a8320851f008c3d7400180020a3a19bc6dd066d009e013842c8a8f00bc88f42758f3609d2197c323065d14f6336908c88d30acc23445378a162612291c57d19090d4618b83508a37198c39b45198a1e3cc20a7c66b029d145e369888083af19a40eb43ff87fe0f7a28acf6104a1135646e832489a7465c15c44d1a4560eda265d22703fd1316914831e860f0c1c44044b799d60ae2209c41321ad064e0c98c76894316f407a447b8b8203d2228c56709a61192225c6670cd203fa008c0111be5108e0088892801b004400641e180220782210c0110c69106e0088b00881b00447104185802206121ffc0111e550fa600889b287cf004461543b980220ee21f0c0110c4d0f7e008907a87b700445c343d1802244c21e5c01122f909ae008826a86e700447ed435d802239321a6c01118490cae008832a864f00444da432580222a3218fc01115b50c6e0088ae085730044573428380222aba138c0110b2509960088a9e84a30044531422f8022292a10ac0110dd507fe0088ad28397004456441c380221ba20cac0110d71061e0ff86ac82db173442d411b8022046c5694141901629a208bc13108e101c62ad88a0807b1a3403e808107a20acc01e8d931ff609f40b6406b8022438202ec0111d1900ae0158c13007a1f02026c2bb00e100ae008802b01ea1f0c7f5804d15ce1d346498999101e3bec547404d80560ffc0ca403780d61c12015c03d13da00dc026814d047a19cc3828037007a27b4026814d0576052c0a2802b138a16d43398919131e019c0078ced1a59013601b802b069900de01e89ed006e38ec01b8519092e446c2df4037807a27b415d803706ba32a411a807b223614da01bc011007a27b401b8fdb2036123c5a085d9104d00de008803d13da0aec01b84950dfe0d7c1e48fda806f00f44f680370b82271403d4037807a27b415d80371bb2446c4134037846a3b5414187090f4a05042e0402b807a27b42d68037029a19c4381803d13da00dc0a686710b5a052c117803d13da00dc0a686710b5a0514270802a806f16b401e89c513d900ae39f84bb233e019a00ec7c90b45005648583db0eb6003a009c57b0a4e14a4061842c802300540088373003a004c0088015064a00ac62e898319a900ae01b8011055600740098015022e00ac8e78b77064a0e8c38586e5171900de00882ab002a473c604832512a609c2008c01d063e004c08b802b171a061c00a898d063e00440268013002a061c3718d69147a010452a8309006e0174002888b152e1fec49d86d5043622ac0fc8b231292094454d4187830e240c2f34187863608540c3831f1531061e2c28015042a0c7c0e18a9d1e5e3bf40c381ca8387070c00e41cb842a28f401b805d003a2954002888b0542005407a83dd05722a747978817152e24ec3fd80410612229410d884d03f637e40e582648637085400a831b1d5a295218dc215002a0c6c7568a98863703d408b802b042a0c6c01b805d003a001447d801500e60c7c77e910c863f3ab400a431b802a3ab454942b9806e01743d687d10f9603d401e8880856b00f407a40798f4e01e20d6c6630ce906a6099833e802b00743e98013035a06a453f89910b1600543dc831b14a5094e100802e83930724129426591423962068c70315ea12344ec8066816b12d43834037816a034401b85d70aad00de068826501a200dc05a42659cbe084c02640d1822e034400e41078ce60ae2068c0d1016a3ab43e989910351034605a8ead0b161f4c00a81071e5e034439290e281a302d42c582b306362c4c06882651fde2c940f6832705bd099615980650569041e05a8ead020e355c01541078fea02d4756858b17aa294c00a89911ec502d6132804d022e00ac40080b507be0f840838265009a004c53f831f010a2c3c1f381830ce23c3c05a83df07c2041c132804d002629fc18f8b0f07ce060c15986710f56108440e83ca87cf0994026801314fe0c7c5878085016a0f7c1f08107022e00ac78e8515041231745c643e184ca013408b83e087bf0994026801307be0f441f38af115390f9e0098cdc87bf099402683df07c300ac00988011fe229fa1efc02b04ca01340098a9b016a03d466d8a9310021ffc53f8a9d10422e2c35b86e30ad2231c54c4107820e387a1eccd0300cd0f2e8358702876f017453c43a385560bec4a98e6686ef0acc5a28b1b0cde19b435780ff20b60bfa1bac20512c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c0ff804302760f0c14b8f4f028a054c2b483b90a16073c318835b02ad073e15b853901aa21a20a9c2b901721adc36f81ff008604ec0a2858b11020f0c14b8f4f045e17e40e7835b011a18c4128830902a5073e15c80b90d6e1b7c0ff8043027605142c5888107860a5c7a7822f008217e409182510612054c2e18633080a05ec0ab82650b7a031427d852921a223dc159908682af18cc1e1850b1fde44b41c88e1b0a39054e128862d045e0c7c32b871b0e3a0c9c05583b706de00141508ee9125617dc13282110bbe15fc28584490bea398c2b181571d2d0516440862d07860a5c7a7822f008201f4040831f0cae17e4141859507ce0ba44a282610b6224ac13284e701ce144c1ad80ab05fa0edc18b800504a104ee18f86570bf222dc0178881050618b44a282650276003c278859109c63a542b78fef0ad2345c1f3413b8b2615bc2b483e7063a04a205cc2b9063e02e40ff8a570f3604ec399873b0f1a220414b8a768277295c3cd831f057202e40ff86570e361c7401585f9064e04ec00782971e9e1e543c6822f011a18c431c875b04a202ac763840511020edc1808361000a1b2c49589690d320ba410885df0fde0a0c22683b50bea162c22080c10a12176209dc31f03fe01fc03e861d0b26186444082830d9615bc2ae83e68173198c1f58947035e067c5e28cd3046e1a2a059c6b70dbe35ac0ff40598fca0ae41db8f5d063e0c9c02c83ad078e1e6c44084f11f4e191c32183d700ce06941fa856904a23a545e080050eaa1adc42f892b12d207fc34c82110fde391c0fe830900822e640c080b90e1d01661db831f00b202cc2508103001e126c0d784050c8e1e2420a410389e213747d3918281671f9415c80b3001e13c47d3864307ae019c2b4825105323a5400284010eaa24ac18081ff1dd2195c17482650afe0a0a059c777035e1014201864703460c5c3c3810105e209444168283000a111c0ff4059876e016408181af0166101432388810f0e29da081c00f02a613c47d340b38fca0ae40d784050806191c322829906020c5c3c4856900ce0944774800504ca23ec2bf90a30506413409d807318aa07fa02cc059035e04fc12e4059801e13c47d380671f16016474a87551e7902ae15983bb0fc201ac05580b30cba422c1ab81450206019c14c822d04621de4007807b09c613742db410387760acc05983572116197403284f3032e090400781d10b22121c17f86430b6e153c78e40b3807a0eec159901b09e602cc1af814b02063c742c5850d022616dc1ad8487001d040e27982f905fe0fdc1fc835b039e191a055c7e1057200f4440862d00d602ac80d84f30fc20f8c12882b9045e0c24081811306b600bc3238643034a15a42bf826500820314759435b852e0a043c84113a03613cc1dd82b3010a0bfc1fc8ea10aa6191a081d01b09e600f4440822f063e0a0c28085fd02060a5c1c78baf03fe1adc79c410387c609441178309203613cc3f0803d11020ae418f835b0c8e06940d783f907f6044c0818b0e86b7406c1dd82b3039e0fdc58789e5033e0a1636f83ea839f13cc5d7879122061b7c3ba40b3a03613cc1c183bb0566065c12080b3039e073417f83f90206067c3234197852e09f43c840b38706090401781cf0c8e0fe404240ab8fc201ac1f1803d11020eec159822f063e422c1ab80ab05320a5c12081d106ea0bfc1fe81971e3a003c0178b92815709441dd8405036206bc00b801901660eec2008301080a06bc0d881a5022602ac3c884f300ce08b41ad8285003207e417886390f1a139c36f81ff0cae3b642288282815702041598f7104fa0bfc1ad80190155044e3f082b907760acc3bc800f0eaa135c2718bc103fe082432186b705fe15a4073856f00820a0c089857f10be09945cf883087c70eec18b838107c610040f781ed052e090417546678296164c0d785bb0a1a0fa2330c4f10b22191a32ec14b0b260d643d485ba8c471974311465f90020c92325cfff001d18de0a381a28c6b08bc13283b9113918b602e8213063e0c9c39980110dbe0fac3c6878b02fa0a64279869b00ce055c41146279b5209421a1c13f094104c627d885d0b9204c426188b512120d0c37c85a08c47197c14744c389f636c4427865f0dee1bd434f8872867b22d44b5833d067604cc09886f3044a11c43f786010985188614c82971fde019c45b81b10c89183e36f89068b07329c8e18582896b11ec2dd84b519ad106615d800f183e10643074597929a165c441461f821200344708d1e8c2741343c546118b86149a307c14d06bd144601e83b68627323418988be86eb0eec1ab8085224610040e888a6844f0894113800c84ff0aac18c851104fe28b407d8bf506e916663ee87db0b320e6a306c309045d17de3e387ef1f4225a428388b3067a225c19d45f38b6e469c07a45e78cfe12022cfc35d04a111fe3e387410e861bc42cf813302621e0a0d4c7c70de606a434d41718f9a232c0b8847f0b3505c646588cd1d320a9c34f413981221d9c0b881388bcb0c7c18d870d039506d60da835480f30c6403c45e3a41a2c122eecf930bb9177e32b873d110d17761288f810cf23aa402d90e48bb71d6466042ef90b20bba2ecc2a11b2d01e633180788baf19bc10286108b9b26a410945c5856a2e8a13fca2d04fe14422e0c5850fb516fe47a8c6281a3) (q (ReplayFast.packedGroup 6 0x13c42b482510f3610142018299052e0c0418e8067001e08bc05583e9076e0404774813f0345045604281130fca01ac15c851f002a06c40d781b3045e02ac1db8285022a0f1c1e1879b07ea0fcc29984f10f221adc32184dd077209c40ab825105560b7c76083d6822b147c08a8251011a08c41ed4115836608bc0d287e50572001442f8044822702143ee811281731e545e0863f0171044e2e180850a3e0054015806b0572044c0e886630dbe183c1f5879b110206bc202840305320c0418e831702a608bc12880c5022a0a0c13585fd1b523ba445888ed076e112445c8c551d3204b41464115835e1b7c080894d19a6305411b869082270ae4035802b010a00540898ea9022a05143ca85330c7e09ea0a2c115110207fc2e1851f050e0a6402181530d96398411783b9028a094418b8d110301045644085c30a3e1adc0218e61045e0ee408a82870532054c0a28251062e0aac16f81ed030337fc189414589f6010418f81ff0cae0ae401580c50612055c1db83bb1e5a346447688f3034a21345b78403043e0b0c0c941158086398411780410a3e0ee435b81ff0b860c7c0a280c50612055c1db83bb080a069431e8635022a13dc6fa886082af0c240628041057200ac002836f10be09720a2c251062e0aac63282df03da066431e80a482270c7c0ff86570b860a0c2b5814502261adc0ab87330f0a0ba44958b9f03020f1c1dd8881076e15bc00285810b120f5c12841819e9e100411783170c4d055e6608e95110215bc0a9c5810b12019a0a2c4f309e218fc3cd840505321e1c3658067198216242b78880822707fc14184530ad613e418f86570b861e543c582970e661b2c1749223125624c414f8b9f10e231d42a4842701ce1a442ac81130bb622040a2856f0b11044e3cd82fe810b00540a98113173a01ac0ab8ea9110200440ff8b9d00560ae41b0851f00861b2c730822f07720104042838307260edc128800503e20c2442f8969076a06043f740858a3e06140bd80431cc20ee411781ff0d963aa44408011173a0ae42e18361063e019c2c0818b0326285412883a9018a021479681f911da2d3434c419389f60104365832706020c5c12880c51e5a2e9468c88ed11ee0a941518b4d10ca42a4108811102fe1c3a0c5c51f008639841dc822f05720d840ec86850316064c180831704a203144218f2c832713ec03384f30086398428f819307760fbc1d486490746153c5b041938086398411780410a3e0ee41188407018a0c240d28d1883170a5c1fb83ed0ab2048c04283a8830b05ec7548b9d030a08c415e819300ce0ea425d8e8705661a441fb818b05ed064e5ce817b00ca0a6412d8c210f2a2f04348863b2175055e5ce806b0cc6055a089c1530a3e00540e782610226198c44183c5035e04043238bc519a6253427982371d71044e1308ea9022606161e183ed0a65044e130815302261e2c3c684f1052e0fdc6f1800e8227147c0a98231057a3aa44408011063e1f1c0ff826106c23e6c0c9829705023d3c5d78113045e42141db80c506120ae415082cd0d96001445281f112d22dd40c28cd88327073c0a98015001e28a4055819284c3073c0a983610a3e005435b86df0086398411780ab077201047ae83b703261e6c11882a1018a0c2471c88ad17b60976022811102fe07c61508e39115624dc596831f03fe195c0f884fb09fe13f407985df21522204008861e8463094418b808d0b72048c1ad855883270edc117831f03fe195c1b0808109e23e9c323864303260fe41fd808f0f223e2c225854f09ba128427d81f116c209420f8c0c5061217620e7c01500d60e6c18284f3035e06cc0c983fb06661e543ab81c282a7147c00a815309e20f6c00a851f02a613c40e785db11020a0c0bd81d103fe00440f8814597820a640a2806683e313e435b82e9086e24ac2c0901b206e0edc6a7825083a313c43aa8faf0f161b7c03541cf863e1934206865707b6055c0ff41538a3e005418f879b003e1934206865703fe054c0abc17b0dbe368c658899282a71b7c1ed84f3210a0ae41f581af07d23d3c40e87870bc6035200fc28302a613e400f41538506005418f8265172e22040a98157072e0234197903700d60f9c2f48cc7087a191c0ff8889035e1b2c29f856f220216ea0abc26502a60edc00a8283172e220412881570bd63fbc03589010275055e128826502a60edc00a8283172e22040ab908500d604ec36f8da30af2096c0f84157867243420a9c01520360e0c2f48d29015504ee00881ff0572001449582e8803f005400f90b500d20edc09d8250803f147c14180151102007c1288397011a40dc03582b90c5a0f6c0a985691f7e09aa0a9c881063e160425d85fd199202cc5d7878b052e1dd200fc8810a3e0a0c1b08015063e04ec1db901b070e01ac15c862d02a608bc13580ab018a0c242e18581097636a42fe88f7016622bc00f415389e609d40d981ff0c8e051636584370b0104ee15e83610f36005418f832d05424774452813b1c7208bc0d9831d1e9e3b1c14c800f075203dc68681a282770d841cd84f30bde191c0d98e39045d005600a806b1a861f944cb86330c623ebc14c84e301731e6c202401580b61ddc18f82b901721adc36f81ff008604ec03e83c3052e3d3c1178145056a00f40348015076e09441418005088d051615c80b90d6e) (ReplayFast.packedGroup 6 0x8bc1dc83b701ce010418480c5054237b2098c58509f617bc4cb85c306361b6c30a8687097e150c28f8327084e462421f8bf7081617845a2855f045e0ee469183b70c76149c27288f311ee1dac46b88af0d26289422c88d10c36094415581ef2045006e00f85e50192185418f805d057201b43438131003637fc2b382f30f5504c600f85e50192185418f805d057201b4343851f023e04e402d80551b59047e10a899a80db0c6c224846109c207fc25586c3083601542cc83b709f61f3c128834700d903ae22280ea822f158c17f856504a637fa064c01f00ba0ae4064810980b6106a075d23105f103260488be6817339bc19890610c89007e00a801f1f261f6c1b940ab86720992052c00f0eae385200fc0150b86007c27880ab0bd616144cb85ef0be2099427d80b90eaa02943c881cb081a096412b80c9050615ac2b98fe104a1032613284fb010200bc682846109b212746ff853d07a6159c1178e4905e2017c1738250817302ac2c285eb04ca13ec4cb831f1f2622043e3801f09e212fc2e18015064a07fc00886570172180c02a83b7076203241b0839d04b209443ca82a11a9e1adc427892b116a1a5c8b7833b089a04d411340c98fba02aa05cc657048a0c9c05c8055076d02e627d87c707621fbc4b488cb01d605c2055cf930191029604087550cc61b7c3c784c90535009e2fe834e803f005400f8631004e17ac7f783730b4e22da013c01f0c6218bc2fc85c3002a0c9418f832704ca02ac2c58617005e18643e684fb110244ac06489970bde091414a87910e661d5c13e828103fe195c084829f05fe0bdc07d80a503961c5c01340a581720cac052813a819300541b940ab9f260c7c00a8325003e17e405587cd04ca0a0c27c85c3064e22042ca817d034204c44cb80c9048a072c2068717021201541db83b105420aa4153817104a223ec4b4811f0fde09ac3a187411c6e0032055c2b50b0a045c440402780aa0edc1d881711f3d007e013801f1101016603280610b79009e0558059004e0324098c2b9002a197a08bc8010571032633b8265050613e42e18015064a1ddc18f83270fa63e4c2c2899700aa22043e68245076e17f41d88fe104a20d8c1508131021203ac37b890d10fe0cea013c0ab04ca016414184f90b860054192831f064e01ac0e5840d1f2616144cb87170e3222043e685fd021201541db83b102e20a8415482a712d21fbc37987430e8211fc484890d11e221fc013833f0352045a013c4f906ce0d9424080270a62214c296818d019104263e6884f121216742cd812d0de23e841d683b1076e0acc76a4059815609942e18015064a0c7c193805900d6072c7c985850e2e1c6444087cd00aa3f843ee83b704a20d841d882a109860cf2059c6d51449016605580590166042436f8cc9129a3052084c00f0202265c7c9877502121e4431d83310aca1074232410984b21f72059cf93110200541928055076e0ec44cb824504ca161427d831f0f9a17bc3e986770b861ddc03e825f052a02140ff80110cae02cc2b4863b0b0e04fc3ca822f0fde1adc3008603021224fc39884a9095a09bc29340b39f2601f404281ff04be22042f789970b0a170c0a28e6f01f61ea46ff80b30aca3f04209912a828b0c9402a83b70762091413284fb0fa619dc3bb8327077204fc3f786010c06042449f8731094612b44e1852705520a9c479870f0822003209fc26512d625a4478884f1a9e14a414f8251016e04ee1cf8dae8173075c19540b385fe080414082731bfe158431d879080b3005402c40858cc60212055c0150bd60162042c6df110501661b9801f81221fda00ac015010a099402c85eb1fde01ac15c829901563d3c09d80b3003e2e5c3168880816717b42f483d70bd630842bf856102260cc474b82851c69007e09d808504ca01647f7829901563d3c2f5806b0a26005418f828307ce14045cb88810bfa02cc05c825b1d16007a09dc08504ca01647f7829901563d3c2898015063e176c27881d11782220474a81ff0d6e1384089828307ce15ba089c5e90bda17ac610894a8157021413280590bd601ac2f685e907ae094418f82b90e363fbc14c82450a261f3419383ad078e0eec3cd8881076e07445e0862d000a0dbc15081ff0d6e24ac19e86570bee1a5c72390a9109e180c284870e80b30214132801516ce08bc0558113035e04ec1e1879b07de0fd427888850f2201ac3998b3d09ba357c06a886d00b104ee04282650672044c0d7808504ca005403582b9050a04ec2bf80570c860adc2788464827704fc18f806b022606bc15c828503fe195c0428265002a2d9c05583b7050605140078b97052e2204200813b062e09420a2c283027e0c7c0358113035e0ae414281ff0cae0214132801516ce02ac1db80810bb6220409d8251062e219c0cc855903da231417e413f863e01ac08981af05720a140ff8657010a099400a83fb027e190c3ca87910ad215fc35b8283003e176c26e88810ade008c2db413f863e01ac08981af05720a140ff8657010a099400a84f10c82007c15b846500ad044e0428265002a2d9c055831f0c8e1914182808d09e215fc03582b90f362e5c440862d0226007c32b81ff022b1b7c6d18579046d044e32384f10f3613cc5b3822f080a0a5c3c4862b00b1021600a851f010a044c3f282b9022a191c322808d09e6))) (q (ReplayFast.packedGroup 6 0x24b43fe827684b7008487b402b804200aa12bc4f10f35073632887b112ae30147d981cd1a9d09561e4800f035e100a04dc1e50ca2247c60287190d0230d4167843106da225404d42378cae1b2427a87b10a12141c4ad8955165a2e5472386972152177c2e5870f0c12207a0ebc135026600320cac1af078a101a0c8c3c9080905ee1868e8e82db1e6c075414f8cca053c24a84ec82871e6c1d340fd892e11ea074c5fd1de236dc3f740e382fe186c73c405b89f63422010c05b004101560208321022206ac074830280430644010816d00aa0ce407e40b9973e038c6f0881a80ab050c7f08021056a01543ee8c870172006c0bd81919f2600820bdc17b1fc200842ee8d3d02860ad419c819114fe2a1c54584fb00aa1f7436081d714d20d843d882a112ae23344718b9f180a3b4c54481d903290646010817b1fc2177469e81430cee0ad43e980550fba182c1b08f6d0542064427d880f13622b4456c865723ba176447688a5018e03141658a491fda0934556826110b902e633280b90fb645543b1825504b506566d387db084e18420c8c3391e8905ee0da8020828700840a1816d8c16006a0a1c0211fc20ce469e8f93036a06540b687b101fb03f40a1416d80423f842ee860b00aa3db415081b518a63e4c7ae82b50672255c46684fb2031050e26a8f450ada203c55640fd80420ce47f683b881df05b407740e389f62e7c465852901c63a6205cc7db0fba05ec33287050e060954594806680430ce420d8021064a220413280b902863f840e58251051a07fc02a83b704ae03f40c884fb1fa106462c282370b1614343f2807516f616ea07ecfe104a20edc12b81ff050613e47e840b98036008619c80b9154615dc01080b902862b3428b8fe114ce0c1c54887b112ae301402a895914f902e601081431fc20ce407e82950ad2064402a8805150a2a1c5348a531a7a135432786bb0542079405c84fb0b7e149205cc5850a1a162c05c87e4852b008407e81431fc2064402a8257100a2a145438a6914a634f435d864f20960a844ab81e5169d064620d828d004103f619c880514fd008619c8021154615dc19c80211546170427d805515be3f8418380fd032213d456b41918042106c0c8805514fa2a447f08a67060e368c0ec8c45180a322a0e6c7170e3236ac314847083230084566833915462a445f181cd0aee1ec44ab8c0500aa29f44ac8fe114cd008619c880514fe15dc402841b004201542e0833914fe13ec0c88a8715123f845348a53054234f427a40218672008462985c10f9201544028a7f150a2a1c53486bb1fc2294c69e82a1198909fe27d85c920a9008619c80551eba1704010880514fe2a245428a5314d234f432882a11a35008620d82950b8201543bb83390dba09fc0ea83b90f62255c4ad895d173e235c5ed8021100a29fc5448a85147613ec12984330a563d4438c80c301290a562e080551eba0ce47f0880514fe2a245428a5314d234f426a84fb0542351a0a1c7db0286161213ec5931441050e7f080550cca1f743ed8143190e09f44cb425b8e12126412d8796851b1d2c335870502871f6c0a187dc850315dc789427d84b6386438487970931064636f86630322332213dca9b0ca22a5a139c14b0b2616ea137c50d0b16157a130c4ad095e31d212fc91f173e23345008b4884bb0a3c2e98dc884b3164c00742578f963ea2129c4fb086a393a11bc58b0b0a14342db423185460d4a113c9a9003508560968ce484032d143378b4506ee19b41e683cf01fe418c2b341f3891e03d40a6c14d02961d420f8c6631689073e285857f0c2e073a0ebc7d11f51074622785fb19ed073e7c48560839b0c4454841a9891601da008c011071a07fa0d0c1b30b1a021a0cdc3bb03663d3c2c68e9d010e0a643b691f8832708140e6418d801a1b2c72341798972244206bc06701ae0b841388178831716040a990370532059c2044185891e1c220c0c03715f905360ab88a90299055e24b8348823f04242478fe501ea16dc0cd811e829f08d48cf83c90b5616ca0a2c495079104e62c381388193125427689c5019104fe7aa866b11521c0c24a8497091e0f24007901b00990426335875f021104ee3818fc5091e019a09cc02f0d2904c62e38660823f003c11c814e8213125438140fb8cc62d92064c15300f602ae24a85910b6d01b61c1838517f1007e01e8a7a8037007c02e82b90156007c02e82b9063e0c6c389801b050613e403680c902120c7c0ff8657064e0ad402d80550fb612ac7b68fe101221f3419285c30ede09443fb825f06c60a842fc884f03e624241d78e9908fa166a064c06d019202441aa40898ab623a2036c01b003e017415c831b00da0224064c01f00ba042415c406d850613e40ff84530d860324036888081930c7c02a8f6d1fc21f3c128406d80b604fa00dc31f003e179402e82b9019201b430a851f06361c4400d8be7026204ec2139189028a0604128811f01ce03ec117804102ae03141dc8b3e823f185434385670272105c08f418197ce2fcc20d4157861e0c241928bf304a1051627b84fb0b6d04ee5f388810d0e147c18d84230d12076410a813901ce03ec1178041077204ec1288bf3027f201c192413b86120314088885f180a31b4169413999a60bd2098c6150d0e147c4cb813108463f040ec81ef1bfe09442f08b450ace) (q (ReplayFast.packedGroup 6 0x454c1e8874b06e619ac01886dd008601443fe8a67013629f47e28fef01062acc805853700e215f40ae8a4e80e300842bf81e50ffa26f41b983dd07a21ddc789895712b6247c6028b6f1e76032c32a8ed306c20dec09c8071149d032e7898957180a247c0f286810fae081a041d15303ca15c47898957180a163c010802b0ae23c4c4ab88cb180a247c3fe8a7d03ca0f443a583730cd61a0439487d50fae1cac041870305960b4c280847905460a942d0815b0015026e01091530ffa0dcc00289571e26148c2b48571149e05845594051804202c48a9803114ca1fc401084b707a20dcc57587770086032c2858537013629ec09f80510a4629340aec1a102b901464ab895b123e30144658b6f1e76008453d83dd1372058c02886ec813700842bf809b0afa059204dc0210afe0f743bb89b91e26255c4ad891f180a2dbc79d8d99013619540388165949a05860d98ca080e301045ae80711cb1032e01083dd0a3e2ac42b88f1312ae256c4aa891f180a2dbc4468f3b02ca29ec0f0879f1da60b3c09f802102c215c43ce8f230caa26e42fe8ef11bf60e8442888bb01960dfc6978289000107862b88f1312aa22344ad8b6f12ae247c340809b049204fc10f846b19f105960108ab10ae23c4c4aa888d12b62dbc4ab8c0507ba1ddc1508d99059e02dc04d879d02ca15c479183371a5e133413184c681373c4c4ab891f0d0212b404d40b181622024405815f0bba00c4579916903c2255c27786dd0f6215c480986170a6e08720f0c0050e2a0782058c0210162057c2ee84b721b600ac01082b51bce29ec1508af7208e2ac20afc0c10ffa096a0aed01b027103060108add00422bac532837307a200c43f884b700421c5c38c804301361ec429185711d25026e01089b907ba1ddc28f895712b625544ae8c0516de2f6c0af809b02ba144c06081070afa29320efc02103be2b720f0c9a91bce29d20efc95523ba007a0bcc02121b5058e01089b907ba08c4450804b149a010469782491cb103060108513020e03045268c7f008220da026c04d001d04e60d98fff0271026641d802e80a300ac02884ad095e128c3408e9f0f3a19543298f190b4221ac04c855a82bf00844dc816302f10576015802112ba2f6c4ab88cb180a030416982cf02ba057c3d0859d064217f474940c1804202dc06081658922293204dc02b180a247c28f86a90962120432888a31cb23cec02082310dda026c426416382c60594169417982f217520c8c1b10321041e18e81b30b1a3b1c3308129001d031e14b800e817f16d40d14031806200841ff90da810704fc1094031820e0944132808300620ee42b5828304560d72018c107044e00840418107039600c41f0837304ca15ac14181ff0772094405f82a100960eda05fc02b0c9e07947008345123a14844264083820e072c01881ff0c9e099412883e10d7a031c1138083017e13dc27c84fb0506162c737860c817f00ac1634083804207fc35e864f05720c9c3bb8881010602fc0f081df03ee079c10b41f786fa174444841e19b2a2d2205fc0210eee0c9c15c8881010613ec27c82830b1613dc062822f03c23612041c02b0d7a193c0418f1503ee213410088d51256173c48e872b017e0b245a481df00a5031e35e864f04ca097c063824f1101097e3d082bf05822eaa063c6bd0c9e09943d0808312560b2446a87771752008415282a30f421af4327826505720c9c06382c51966173c3958052849f0a8428842178c521eca0fbc37d0ba2031c5d2405380a611c4475854b09d610ac226846c820f00840838aa1039a173455141cd80420a9a041c02b04bd017e0ca8750806300c4113805f010600840218e6106e5020e018808304ca15ac14140838062099412881cb00be07341f0802100561d2c377828309f2220415c832703ca1b5413081f7016e14ac47688f311ee1cac394888d11722c8c45780831e462d2479d85c70bfa1e7c32a859d0b360b446f4821683ef010c3a584f903660c74763812101ce03dc00781310a4e23b44468ef1010504c62e18130839b006c018c02b00620ad42ee89a91bce1d4c1858107152e09ec53586d105422bdc64d8a92820f00c42ee830b1bce26a415a84fb0b9a008456e8acb016229ec8ee8955050100c601080310aee0a5418586dd0f62255c083829b052a0c2c36e87b112ae041c6028b9f123e07945a48dc10fb23b4a083c021005630145cf891f15963ecc01087f1165e2d246e08f3b1da612bc127828e810704240ab846301aa315c03d8b1a80bf017c4d4801b00be0ee44d481f7056a379c4d485dd09f6084c010802b159602c45268a7b061a0314150867c80bf020c0e68265045e0af4010825103960ae408383b70612017c150836f0f3a20aa15ec1cd003508060158e8883ef008484d41cd8042020c1dc82950062073407686dd0f62255c083802103ee29c40028aca83ef247c10080051f1e28e43cc805e820f1d2c33587e31f8a37fc0fb8205020d0806010877f14990736010825b06e2084c015802113722b745268ef5061a03143688281039a255c53d8b9f0a56069c27b858b040106461c28190854f1ff4550429f95960a6e3fe8acc852b0084532828d8ffa299a09fc74b027d09860108372810709ac13081cb04a209941178283018a13e4041406b804201aa13bc14b0cce3b540a942618042) (ReplayFast.packedGroup 6 0x39840ae8045008205ec073817f0ace06ac2248877144a10bc239405780ae0982038c13f026a097c13c81c480af144c001802300e2026c04a83b702c6094444081ff0506001422988d512561b2c108831f0156015c3328513004608bc1f38a25084e14fc3478e0f129e09f42dd40958006026c03885130eee033c0f9813902be04fc09a805105d21b1c2b887b112ae256c4aa8c0511ae010c6cc810702ba01042a28c49144a11d430284a5012a13aa067c003013601c43fe8ad714ce02965598a7d0d8e15c400281188137010c04d8513004609cc00782970322041c1dd82b3014a13cc21e8197214e14fa052d01b00ce08b4234409b8a26008c2c885b7090e040a02bc58d16ce146429d85930216033a026c6610f36101a016c01508ee253c6d1400b829a339438287030276055c11d8495070a0132001c003001626a4035400b8016000c36a81ca8017002c130400d9f8a0f62005c0031102096c005802d001a0edc04d82830a0217f412881cb02c600c41dd81e5018208bc020801b0cd61d2c3ea80b10e060a1c23c821f1032079a006c00301360a0c280800302c6094400288fb1116072c01881e500ae010c1a686550ca600342c681b303423a7418e80d902523b1c051c067225e003a04dc0310a6e15fc28580030396058c38a831f0cd60cc43cd80a5001e117c4db829701aa0bfc10180fe805b000c00d8003039607fc440825b0016058c3ff8251006200b40b1864f0506140402b83b70086066c14184530a0217f40f2864f02c60c9c11783e70082362c2a281f70d42088c3a288d305463d1c395872900a5015e1508967115e085a016c57f0a160cc404d400b8006006c01885130046000c128800b01460edc016805703fd0036141822f07ce010479184cd0436087c11182630019015e3a5866b0156072c0b187050e06088473f8967114a2dd4834812d0b76164c052402d8006072c327816304a20edc002892b0506115c44582a10ffe0f7419381e512ce00b44528b75040e140c2828057025e172c0fd8c68825f058c12883b706de1824298812f049d015e4b388a516ea0794394872b000a222c02b85f508e2227c13486cd052206fa074c3bb1959028e28980a2801715fc28585130b16002c32285bb12261582015c02b046d02e601580e880b300ac05c40218042016217ac0210b790bce010884085e300ac42442e9804247c20edc02103b500d601080348073008401c42e780423fda170c02b15ed0b7e010870085a700841ff42d180561ac20e0c02b03810b3e0108514834f00840d342cb80563c52163c0211de90b160109180858700ac7c242c1804210b215fc0210aa1046e010811a857b008490f40e18056038215cc02b0d490a9e01084d2854b0084268429f8042132a144c02109890a0601083de84f700ac626425f8042456a12dc02107a1093e01583ca849300848d541558042055211ac02b198908760158e98842f00ac3d1420780562132100c02b119907de0158c4283e700844dc41e78056166a0f0c02b0b4507160108adc82cb00ac3f7416380420ae20b0c021151d057e0108a6482bb0084526415b80422a820a2c02115c504fe0108ad482730084575413580422ac206fc0210751032e015833a817b00845654051804229ea005c50b001605341e4850f00a1015e3958378800700840018acb00ae202456340578042000c56585cd00ad028e011814d0016051407a40718a2615fc038858b0c8a190c5b381b109e22c7423288150a81015e0108003053d002e005814d203616cc1ac82350576019c24b85ad01e9014624a847a801716bc0f940038016000c3058178803f0084150801e8007002c4d482130006002c0188051019600840158a8f13522b744dc864f0d76177415a80a309ee1e8428085071562210430b81bd00ae29ec2248ca512b20d8c49588a50e2e1c6460b8b75038a1a7c3798340814700840158a8f0bba3f446f38a7a8007002c4d482130042002c01880510bba032c35d87f1000624ac4ab904b0ad215c4558861700ae112406f87331981000e01089a915ba26e41ee87770196193c35d82b50fce147c48f8c050e321c5c79d81392096300c2b8881100062ac44b8897312ea2f0c0de854b08e608c433f80e714f604d405e80a28273008456e89b9056a25540ef87a105961bb41b681c50bcd032e0108ad51ece00842e68ad481631e443bc84f310ad020e2b8807280e315fc137400b80420144018807102be020c1b987fd15ae002c4ab904b0ae22acc0218c031cc2293a005c02100561ff40f28ad706e60f4448f8c05119600143958e0114fa1f543eb872901620b2c63f87a105460a940058f47149e0306021819a8163008c28982730137070c045c7510f161e3427880c681070a34038c02100a200c45328ad50fe22bac1e88373100603040418071004215fc2858a7b06621d44454854703863ca2038c02115aa2ac4045895700e1022e0108ab115aa200c04188051372247c6028e01095a1bb43d085712096256c4aa8b2d111a0e343f491aa81070084377808312ae412c2b88ab10042010c7308c031499020e01089b9123e30147008d99186a12b41b686a880e315c48254051804200c40288acb14b61ff44058809159a2a14563838b0c4a1b74538800512ae1ec429185690ae2290c553808b0c2e483a028c0210162)))) (q (q (ReplayFast.packedGroup 6 0x150c805857f00da2dfc15b8e65001e0f2415d8465052e04740c88e97022d00ae2bf86650132022c026875105aa190c3c48778802b098400a83b702c6094400288fb03fe2204015800b035e00cc14185fd0a02114c039854d0ad20f9c07380ca80670354285857f06610056130802b002a2b5c09c8a6714fa00144ab86c7012a1ec455185690ae200d45594015819e00ac0d783dd02fa01fc00580150542038c3fe81f3027e056c27d86c700aa02542bb8235026a255c32686570c322e7c0e2827f01e205742c380f90c8a1594010807500661192078c09512ba2f6c4ab8c05018a00a449182cd085e092c239887703560112071c7fd027e015409a82f3006b402c198402b80560edc130800b04a2058c00288fb03fe220401a8265004e0a0c06ac22b04ca058c11783b91dd100d6005825102c6001447d81ff110200d414185fd0a02114c039854d0ad20f9c07381b30197010c64f40358006002c01a801b009b3fbc33287511d2a13c48dd800e806b15fc2858e630a720adc5bf843d08ca126401a801a8057002c02685c3019604e40af813f00a20a843638055026a00ac0ad84fb012a15dc11a89570cb2196c5cf8c050a4e14a42178d99051d00ae001800b009a032c09c815f04c23fbc02882a1027e07cc06a804301c60d84730815d0afa03c412f802b038903c614c875102ce3a5412b840481c715fc2858051054239840ae8c0312ae301461a82cd03b202dc1c8846f101903567f7829921461e545e0863108ca044a065c28d0ffa2b5c53e80050d8e255c40587b118062a442b48571149e06cc5598043194102963638a72809b002c0268295017e2b5c0528138817f1ff402bc13f026a0156363857110c601ca026c261052a000c02a8ad7027229f400286c712ae1ec460180950ad2293c0268aa280ab0f7400580030ffa07cc09f805100aa056c27d80950aee255c4ae8b9f180a2f6c13f80431cc20574062802900820c8421780e302f5015609f82a103e6142c2bf8e630a720adc5bf8b1d087a126401a825f038a01540ae857d005501562bf804d856e160a01ac7510e0e08e448a40158ffa0142005c003001601340b18881002a015432f4015809a000c0058261006a0052026c00300160134130805580ae015405f83bf056609da05fc6df0eae02fc0d880ca80ab015436f8663036602fc06a8581021a054a06ac14b0b260f6c2508c5b030d02fe36f8757017e032e3c5878d09e62f8205fc589070a19843254057804607c202ac6df0cc6162c2868b650b2e01540a58273096a16243a5813a80ab1b7c33182ef08310136130804d0272299c53e800512ae01540268003001604e45338a7d000a255c05f8c01154501562918a4e809b033c005826100060f7401a80570ffa07cc09a8051038a032c0ad82c5054e01340ae80c50542148c36e895712aa257461b8c05058622345ed8cfd1c12133402a404d8ffa000c02b8135006a0144065815b054e0b140e286df0cc630044ab8b9f180a353c6cc80d50b8606cc330831d1d8e096402640d598d631d42178622809b0c740d98661009a191c3cd83a70f0e1ea40c385b68197000c065815d0dbe198c0d681f91ada0cda065c51300461b7c0d98b670a3239dc33085931b46118c0e386b2817f144c36f8b670b260faa02bc057000502764ab8c0080af1b7c3318b650b1602143cd8597035e040466980be806b1b7c23b809d0651002e1308057006a000c005801480af00d402b80030196299c1308aa315ae002c56f86570d9203545598d390ada1ec44ad8955165a22348548335069e1b3c0c48b7c81ab1b240058adf137a04e4551877701aa0ee45278095018a01044ab895b12ba301446b8b2d17b6382485485df008a04440bf820d0a62133c226867b0462261a065c0cf04c2032c3fe813e8197000c01a800b00ae032c0e687fd00e22e4404a40c9877606cc18e8f491d8e0484201820902ee25e2005c665029a03241e4800b19ca1d4403d82730b02053c0a940cb806a015c2c5850d039a032c06a83b90ffa07140ae8c0300821b244ad895d165a2f6c108882502f503562c581b320fe161c32284f309e2054c80d83c91d35032e286858b029a47e42c085ba806b015c01a8ad714ce29f45518881027200144ab80958d8e15dc3d8403580ae00d41db8261012a099414184f902c6094400288fb0ad607fc229854901ce0d3c2fc892b10be0dbc15087e9019608bc13888290b8619140d28044819709940d984530ad6058c18e8a350d9602dc34e8dc903f204c43cd82fc812b0054132850d0b16150c0018251076e058c002885f06de0a8419386770eee1bbc04a80cb1cde08bc06282cd114a22b45ba8bad049e04b42dd85c302a614bc122842f081e1cb40ac8939021e215407840cb8a1a162c0b1800512560dbc15081ff07661fac1da8e6f013608bc2e180c5174a1e7427e84ff0d960b240c640958ad236141dc403580ae02540b987fd03e6057c09f815b026a0b1402882e90d8e1ec44ab895b12aa2e7c60288b31a9e235c44684a71b56196432d834f0fda032c1b585d3051e00d2065cdab054207cc61a825d048e032a04ac261012a033e3fe815e813714342c580ab0b6e01d424b85670202042c07f409587ba14342c580570ffa07cc09f815b00a21b1c2bb87b112ae256c4ae8c0511ae2f6c6d580431b32) (q (ReplayFast.packedGroup 6 0x23418b850b0afe2ee40918c5f00ca0eac1ad802e800b000c1558e1f13d201dc699400380060a04002800302c60174002801f007e058a002c01f0432001200fc00304b50016002815f0616000c12d82b5005204d4280801f027e0b4c14e828902ba15d427a40298006330c12d40058006096c40482cf053e00a40168957000a00f4152402d8006300c524402980060a7412d40118a1a162c737400d84e602ac007400b8cf205e2001c0030016167c0018d3d0017000c00580ed0c1a0942005c00300160c0401481b300623b1c2c681a1008604ac09480d90eae028a005c003001626a40068d3d0035003600585dd000600b4185860c8017000c02582510c1a0984005804b050607fc440825102c6000c18087770022074c021804d04ca013c00283b7001a006a027c4f90ad61b2c22988d511f624ac7178f230c0e1fa434e81fd041e0832006c003060206cc76383bb0192100c07b8385001e1d44006404d83663b1c2c681a1025204ac00780d909e22fbc8c140118016012c141888104a2058c00183010062072c2c680c1076e0014495804303860044094808a80970a5418580028017000c005825106ba0944001822b0c19002e14a80031a7a08ac186889b0ffa0572001c003044e002a022c663002b1b7c022400380060052022c7530089000e00587530006198c36f804586aa251c3f940378ea62c1436f8663117a119c0b58090802b011400585dd13520ad400a8135038a007c01b813e802b011400580150bba26a415a803d1016046c2108a8114d21b2432b82a105c1011600586171766002c2ee80451352071415a813f0cae012c0ad84fb03be0252022c00b037a00542ee82b5008a012c1dc880b14fe29a47748a3a8097073c00540459fda002a01bc6570d8e0b82015c4530065005600589a900360054005800300561d4c33186df160a1a24209878a8057002c15a80150056016c4d4803d0bba00dc09f8051054e071415084f4806f0ad402d89a9007a00b41358037054201147748a9909ea2a6a022ca4509ea291a01bca7314d63afc51c402d972e0c74027402b81e6002a00ac00b1352006c00585dd01e600b44d482b5005604fc09a81c50a02195c0ef80150a460572016c00300160f1c3a986630dbe41945828bcb048500ae00585dd01e626a401e82b50fce1ddc00a83e700561ec43648523148900ae1f3895712b625540028b2d111a29cc53a8a3914da029413c83a50a0242a40374015878e16340d086211e9d002e130800b0006005401583c5035e0452015c6df0cc61d5c7d18b05001e1174309402983660c74763802900fe0f1407b8195080628d414c817704ea037a014c6df0eae2d52005c261000600540168003001600540148085005600dc09c8a671546171c27d804b149d00de0678003010a18640d786df01f600dc1e4894d0089012e36e8c36808b04046698636806f000c04286df00521ff40ad857709f60144150802b02ba02740628b9f180a26ac295402b8dbe03ec3cd80ca80531b7c07d866310de15fc28586df0cc606bc30c86450ac23fbc345819d2259005600a8260804311e40f34015805207fc4408251064e058c00a832d0016000c01082830bfa140401582650b8e114c2b5834f0ed223ec47f842911962cb40f384790d9615bc0e0831f00b219940be841e8057002c01480210506140444085fd03fe0054001877708a6030411783e700e623ec47f88cb16de235c596802b02fa0efc36580410ade2894019831f084e130415986650d1e078410a88d8805722040ff828301820f9c03988ff11ae08bc22986cb0ade289418f842705660eec33280750d1e08a446c4021805207fc440825102c6005400580030eee00ac13285c7009608bc1dc80c51e5a23b447988f7169a22e45b788d710ca006c33282d5006e00bc0be81af077e035432380210d96010408880e7034604b409e8155043a3f3c033860108f23d4c01989c5089210940a340378cca01d43a8800d006e0e14845402b8006005401480870056006a014c02904c100d603e8101079e023a015c57f0a161d4401588a905da2fe406880d2805719943a88fc480530054005802914ce00ac559850102722b5c36385710f62255c4ad8955173e2dbc46b8b2d111a2e0c5be8c3901ce17fc01a8aa30b8e0b6c3b880b703660c7451a403595ae2acc22987770182293c019c6d7008207f4133869c805700a4533813915ae005400586c700560efc04380cb1546293c2e38c60805700a456b8003001600543638a67027200ac55185c709f630dc0258a4e80572b5c3638a670a1615fc019806d1fde013414c8adf006a195c5278055180618cc31f895b1d2a2cb439980990d2d00a6067800b017e0f7400a800b005605f41df808701961ff40ae81f3027e056c60186c709f6257461b802917b6172421480b1008903562798c5b006e47e2065c619035e161c07c907f0c8a068c279816f05e9021e30c81af0afe021c3228535162900ae1ee80150016000c3fe81f3027e00ac0ad84fb012a15dc4ab895d173e2f6c13f804b02ba00a42148045008205ec0bf80b1835603c41188878805704fc363854320160bcc036803300563fbc0e28299006a057402a8c030c66256c59682110133112408940758ea2003c1e48297016101561dd8404806b06cc4a88fff080a003c01784b28067) (ReplayFast.packedGroup 6 0x2f436887b112ba2f6c4ab8b9f00b20cbc289815d032601044b080b7064200ac0884059826a056c02c82c70b8631d2027c01504c2096c027800680ab000c2bb857d02b60cbc0ae404f80060aac00f831702b61b74600895712b6247c5cf88d7009e1b7c07d816c809f08ac00f83b902ba056c05e82c70166112402a81a704a6030c027405580060154137858102a618f481b829918c9013e16380bd0eee07cc0ae80bb1ea2239447383a108e609346c7402b81ce06943308350802b001c02786630056098400a81268057001c015821904b500ae003804f0dbe198c03180930ffa2a8c600857712ae2e7c01584fb00e100ae36f86630d12462401540718faa3d62037c003062e00241e2840280db067c1a8400980061b7c3318689206e308c21c878b0eaa00243ab402b8dbe198c3448049050a164c0d7802b1ea6019a031c003000e013c36f8049198e40dc03380dd0331013e027821280c3000c18b82ab05f62f142b383c5136d016600182ab062e02341ed85930b22155202ac0030b1614341558317011a191c0d7875700aa03ac62f84871a4101568378136809f001c02a804f13520982027c007009e01568a9825a809f01544d4804f00b205cc36e87b112ae2e7c3fe8047954620cc0238ab280b3001c02a805780060c5c1558d310e960cbc0468193071e3a54699823f00ce01dc246870680ab007c4d4804f0ffa2a8c41984fb1802171c2bb85a8809f013c15a825a809f000c2e2800300aa001c02781730dba1ec44ab8b9f0e960ad433587030e0a055c247845b056240dc17280b70ffa20cc668404f8e96000c335804f0e0a055c22d82b122fe0374119807680ab000c003850d0e9619ac0ab84e88077000c18b82ab007604240a1404f804619ac03285af023d00ee0018317055604243cd8351024611140758f1d040a003c03d803b033e03f2024c0030cc647b2015c1530b260d0a005c1af0b260fa2004c03b06a1001e003800b009e04d4004802b050205742ba8003028a04fc36080490cf207e416f90bd0581013e003800b02ba00ac0048281000615f40a2813f0d8202b416f87b112b62cb444782c0801700ac004829d0501001e01581270016001c0158009009e07ac1dc87b112aa2234404800315a22a7402a8aad0eca475a02ac003062e02bc024400b8056049c015800b0011013e015829d0011001e0158127000600ac004829f10121b240198a490afa1ec44ae8bdb062e0f1c60d800701ce30bc0d28e0280670cbc001402b9f260022008c00306320aac5a9828b01b607b41738e6702a214fc21d81828013098412d80330022002402a8139003a015a008c25b00060024019802b02b604fc046802f00220f5c0b98135058a013a019c03304b5014e00185c7033202dc7968c6b0af62acc1158a4e8067014c3fe8055154613ec2e38ad700121b243bb89bd003a2acc8c590e705b60254229842912ae256c4aa8b6f11ae2cb444681c1170633dc8eb85ff012e00cc0774055807e0022029c25b00061ff40048ad700562a8c008808d005e2acc69c918b07ae013e04a858112aa3bdc1ed404d8006018c03081b1072a035a025c003011a0c5c1ed84bd091a136c3cd859500fa00ec43a403f80060aac18b808d1a620f5c21e85e911121b6429f84bd06d201dc242868f0f360b742018401035e031a017c003062e018c0d8858918be19843cd402b8006023418b82ab004634c428983d7087a1b6425e81a90a7d007600182ab062e08ac6eb83a31bfe112c3d540118006162c18b8011011a0e8c50a8dd7117e07bc0a98fa707ae3e2c24584a080272d84001400984c2000c01580bd027e1aec3278013026a04e402881f3062e00bc0ad82c5054e1ec44ab895b12aa2e7c465893504022cb45ca888d05e20aa422b825b011a012c004855b0b962384304803f0bfa094c0b287470e76133c2418133003900fe001813f026a193c22b81f30b96002447082a7058a01340c5803f0491013612f81c50aae089413d404b88aa02843f48e2e805f000c01580bd027e1aec3278013026a04e4028825b065e05742ba87b112ae256c4aa891f165a223422b802f0a0233e477882f108aa1bf4000402f827e1aec017807080571ff45668ad70d76004c559802b1a722a8c2b687b112ae20cc7ca402b8006096c3fe8acd15ae1aec0098ab3065e293c2ba87b112b625545b788d7165a223401580030ffa2b3456b86bb00262acc12d832f149e15d43d88957123e00bc109403f8bf20f6a015c00315660cbc5278575074a2e0c001832f149e1ddc0158ab2805f000c011851301561e6c18b82ab18be000c01185af091e17cc0dd82e28053077475280891ea1004e0148013027e014409c80bd02b61aec130825b100608ac0ae857b0f62256c59688d712ae2e7c48f89550456057405e813f0c9e04e40f9802f09f6094c17882010552069c15e82c901860934029402f8456057405e813f0c9e04e40f982c7057a00b412f81db038a0b64226871703720ae44728f50805b000c18b802c8027098414d8029200a096c3fe822b154626f453e8a4f0af61ec44ab8955173e1cac017857b09f6171c79682f10176004a018c003011a0c5c0ca8fc3042500be0018317042600b60c5809a8053098412d801f8006142c2bf8bb90662007c3cd83c30c2a2dfc89083ab0bd207a4885401f8006))) (q (ReplayFast.packedGroup 6 0x13c0c9815100250016000822700660982001c001044e0984000801b00160084006802f000a004400380030ea21d3c0d78c5b1a160954324801504e1000e0088665004200bc3818fc500ca1de41e483f507e213c42448002800f0014003800b84c200040058881001e0a0c2fe800d04ca13ec1db81ff002e15ac01386cb08a62304417896b03f205941d68060802f002400085fd0b8e13ec3a287470ad6009c365845311f623fc3b488cb165a10a410e81c103ad003e002801d001b098401f80048017000400682610002006c00580050cca008c70f80630876125c02c8fe4800b0984000888103fe001400780170002002414185fd04ca171c2d281ca802f000400b801b0386010401a808a802f0004004800503fe072c440800f04ca171c00b80e50505005e0008005001e0edc0008009002e07fc0e586bf04ca13ec2e3864f0eee08ac1f083b9045e00646598e3f055223cc39488d700510066000826507720b2a007c001000a220400f82830a0217f400081ff03961afc0198283045e193c02f81c31ac6362a002c001000a006c005c0410062017c034802d0016003c7e1400d801a006a002c0010036008c002401780020c9a004c1630003002414080011bce00aa004c025007a000401583c100ae00240fa804d00420ad43c0840502d2005c00c81510092011c7f786c500cd0026000802b0782015c0268021007a002401789a90072029c0298037008e332c0e483990ff100e601589a900020f0402b804d056a00f401c8169031e005c00c805b032e090402480468073008401784051ffe0a6467381c9006e00e44d7402b807a098412d803f004b0004010800906960152003c0110cca004c3b08006801b0034015802f029a0094006403d800200f41308001004203a422d805080230ef411d80568013002400882808007035c00140698316000a032c1810005018e136800280c3048c001405f811a000a02dc3d500050166149800280af0bac00140558332000a029c2af000501464338002809f146c001404d978e000a024c0770005011e2218002808734440014041862e000a01cc0dd000500de1728002805f0ab4001402b8712000a010c381000500561918002802300046f38014801b054c00182ad029a0044006401580120982006c07b01ea003424788388023000c0a6823d195219cc0c28dc48013000c0db8001800200540ea801505021b7400180091352000400a8011060200ac01c802f201a0ad401080430b8e13ec15581050282202c2108995006e010432b80631e5a0b5c05b8e4300a2399a01cc1490005004600a802b001206d4008402b802a00e41404015800600240008047005601a44048014808f000c0ba80088073002400089a900710026004825a80870c4453f4015862a2922004c26100060aac00a800106020234025804f0012198c36f8049009a019c658878b07b61d5403687568013000c027801500020c0402582ab008604e455980091a722a8c0a180310aee1d5402388ed111a27f4029820518ae310417d405380060aac000830102861d54046805301ce060c748845d092617e4272405380060aac0a187550366023417d8a35019a117402989e08087000402187fd0055010e001804f002a0004180804b011a0aac03c8143036600c40b987550ffa056c09a85fd008623ec7178ef10892039c3568c570d6a28d4066803900a7124c74a86a68087000c0ad82c700020c0402581350062016c15581430eaa02040218173011a2e7c02c852b18ea02dc2e183db09be315c699404f802a0004180804b007e015c01c404b80060aac115801f009601fc3aa84610c2a021462b8dff0e160182025c003055605b200ac01504c101061888a86805f0c4426a40218622058200ac001002a0084015c31502b900860018015027e000418086c702720aac19781b3011a08ac018805502b63b1c09a82c5010615bc47d88ff038a247c5cf8b2d004201341eb8065005e24bc36c802b047e02d43c2805e805f000c21384390a5602dc51a8e43030500ae00186d90095008609f82bd04160afa00ac0010056000c04682ab005e00540008301020a0cbc0d9805b1d8e1b740b9804103a601341eb8065093e1ff456b89bd14fa2acc55185c7004212ec65886d90d1e08fc0278785016a2b7c32b806300a60b7451a80518e3a0142031c8ed173e027c10340518cae114c073818323ae3b74168840b11f607f40fd82a907ca05c2027c003065e2a8c0d9808d032a25443c882dd0e661d4451a8adf01ce09e442291d68043114c32385f9069e1da447d84271196008425e404182e61b740e187fd15ae2acc5668aa3008e03845cf809e805f0004180803100571ff4004400f800600c401782ab052e0a64015815300ce0fa400583fb001e121c72e84a08063000c04681b31d8e00ac323858102a640dc14c81248057164412c401580060004046801f003a070c01c80310f160a5c3a7800680130c545274007800648c41a84001800206d400340018006001c12d801500a2098409c804f00021b7c33182ab062e175c5b08cc90012105c05481988003000c09a8571017a1b443d88955111a2e544ad8b6f12ae2e7c1558317008600ac05c85010bfa074477882f11c6e039c02c815d0082099c000405980060cbc0d9815b024202dc0d3402b80060c5c15581350ae2) (q (ReplayFast.packedGroup 2 0x1b7c0218285035e01ba002c005000606d41304005801200040208003000a099400385c709f601ac0da874b11020f84025805f05061e2c74a85fd0ad631d43b488ed0892223445c8c5703c63bc40f380e708f22c3c3534007856a098400480010396000c38a803b063d0016000822704c2001400180410096) (ReplayFast.packedGroup 0 0xc14080030012000402e867904b6000e0018005008a09840048003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463063 : (runProg 6 (evenMask 217) (s2463063,get4 s2463063 0) p2463063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h20 h36 h54 h58 h59 h64 h84 h91 h100 h112 h122 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3268 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z935 91),Z3980,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1635 u128 128),Z2396⟩,⟨⟨(R u71 Z313 71),Z3498,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1155 71),Z4092,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R u91 Z519 91),Z3722,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1375,(R u57 Z2076 57),Z2745⟩,⟨⟨(R u7 Z695 7),Z3899,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1508,Z2252,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3324,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z4004,Z1004,Z1004⟩,(R u65 Z1684 65),Z2420⟩,⟨⟨(R u1 Z383 1),Z3547,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1223 57),Z4121,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),Z2623⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,(R u91 Z1411 91),Z2121,(R u54 Z2765 54)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1528,Z2301,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3382,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R Z1053 u69 69),Z4023,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1742 u100 100),(R u112 Z2479 112)⟩,⟨⟨Z433,Z3610,Z433,Z433⟩,⟨Z1272,Z4139,Z1272,Z1272⟩,(R u7 Z1962 7),Z2652⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,Z1453,(R Z2169 u122 122),Z2820⟩,⟨⟨(R u1 Z806 1),Z3939,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1564,(R Z2328 u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1113 7),Z4059,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1789,Z2511⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,⟨(R Z1318 u122 122),Z4162,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2003 71),Z2675⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R Z2219 u123 123),Z2845⟩,⟨⟨(R u20 Z856 20),Z3962,(R u20 Z856 20),(R u20 Z856 20)⟩,(R u64 Z1597 64),Z2361,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3275 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z947 u84 84),Z3988,(R Z947 u84 84),(R Z947 u84 84)⟩,(R Z1639 u128 128),(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3508,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u20 Z1164 20),Z4097,(R u20 Z1164 20),(R u20 Z1164 20)⟩,Z1881,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z533,Z3737,Z533,Z533⟩,(R u20 Z1389 20),(R u57 Z2083 57),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2259,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1025 u5 5),Z4008,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u36 Z1695 36),Z2425⟩,⟨⟨(R u65 Z403 65),Z3566,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u54 (R u6 Z1921 6) 54),Z2630⟩,⟨⟨Z578,Z3784,Z578,Z578⟩,Z1420,(R Z2140 u58 58),(R u54 Z2770 54)⟩,⟨⟨Z751,Z3927,Z751,Z751⟩,Z1532,Z2307,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4028,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1746,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z442,Z3617,Z442,Z442⟩,⟨Z1290,Z4150,Z1290,Z1290⟩,(R u7 Z1971 7),(R u20 Z2656 20)⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,Z1457,(R Z2194 u59 59),Z2831⟩,⟨⟨(R u65 Z824 65),Z3944,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,Z2336,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1122 7),Z4077,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1797 u100 100),(R u121 Z2523 121)⟩,⟨⟨Z478,Z3691,Z478,Z478⟩,⟨(R u91 Z1349 91),Z4166,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u36 Z2023 36),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u70 Z661 70),Z3882,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,Z2223,Z2850⟩,⟨⟨Z876,Z3968,Z876,Z876⟩,Z1608,(R u112 Z2366 112),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R Z3288 u48 48) 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z963 20),Z3994,(R u20 Z963 20),(R u20 Z963 20)⟩,Z1661,(R u112 Z2411 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3515,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1187,Z4101,Z1187,Z1187⟩,Z1889,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z551,Z3746,Z551,Z551⟩,(R u20 Z1393 20),(R u121 Z2100 121),(R u54 Z2756 54)⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,(R u112 Z2268 112),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3339,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4012,Z1035,Z1035⟩,(R u36 Z1705 36),(R u112 Z2463 112)⟩,⟨⟨(R u65 Z411 65),Z3589,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1252 121),Z4130,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1935 70),(R Z2644 u123 123)⟩,⟨⟨Z590,Z3791,Z590,Z590⟩,Z1434,Z2154,(R u54 Z2779 54)⟩,⟨⟨(R u112 Z781 112),Z3931,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1538,Z2315,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3412,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1752 36),(R u57 Z2493 57)⟩,⟨⟨Z453,Z3644,Z453,Z453⟩,⟨(R Z1294 u58 58),Z4154,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1988 71),(R u36 Z2661 36)⟩,⟨⟨(R Z628 u69 69),Z3841,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1465,Z2201,Z2836⟩,⟨⟨(R u65 Z832 65),Z3952,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1573 91),Z2348,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3462,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u36 Z1822 36),(R u121 Z2531 121)⟩,⟨⟨(R Z500 u27 27),Z3710,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1356 91),(R u112 Z2045 112),(R u54 Z2703 54)⟩,⟨⟨(R u70 Z670 70),Z3887,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1490,(R u36 Z2231 36),Z2856⟩,⟨⟨(R Z892 u84 84),Z3972,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1618,(R u112 Z2371 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),Z3998,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u65 Z1676 65),(R u112 Z2415 112)⟩,⟨⟨(R u1 Z373 1),Z3522,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1204,Z4117,Z1204,Z1204⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z557,Z3763,Z557,Z557⟩,(R u91 Z1404 91),(R u121 Z2107 121),(R u54 Z2760 54)⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,Z2285,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,Z4018,Z1043,Z1043⟩,Z1725,(R u112 Z2470 112)⟩,⟨⟨Z424,Z3596,Z424,Z424⟩,⟨(R u121 Z1260 121),Z4135,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),Z2648⟩,⟨⟨(R Z602 u5 5),Z3810,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1448,(R Z2164 u122 122),Z2811⟩,⟨⟨(R u1 Z795 1),Z3935,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1559 u27 27),Z2324,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1772,(R u57 Z2502 57)⟩,⟨⟨Z460,Z3658,Z460,Z460⟩,⟨Z1306,Z4158,Z1306,Z1306⟩,(R u71 Z1997 71),(R u20 Z2665 20)⟩,⟨⟨(R u6 Z635 6),Z3861,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),Z2209,Z2840⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,(R u91 Z1579 91),(R u112 Z2357 112),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3471,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R u54 Z2547 54)⟩,⟨⟨Z507,Z3716,Z507,Z507⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2067 57),(R u54 Z2710 54)⟩,⟨⟨(R u70 Z677 70),Z3895,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1494,(R u36 Z2238 36),(R u54 Z2862 54)⟩,⟨⟨Z898,Z3976,Z898,Z898⟩,Z1625,Z2382,(R (R Z3262 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3269 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z3983,Z937,Z937⟩,(R Z1636 u128 128),Z2398⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3500,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1156 71),Z4093,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),Z2570⟩,⟨⟨Z522,Z3724,Z522,Z522⟩,(R u20 Z1386 20),(R u57 Z2078 57),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,Z2253,Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4005,Z1013,Z1013⟩,(R u65 Z1685 65),Z2421⟩,⟨⟨Z391,Z3550,Z391,Z391⟩,⟨(R u57 Z1225 57),Z4122,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u54 (R u6 Z1915 6) 54),Z2624⟩,⟨⟨Z575,Z3780,Z575,Z575⟩,Z1413,Z2126,(R u54 Z2766 54)⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,Z1529,Z2302,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3384,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1056 u69 69),Z4025,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1743 u100 100),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z434,Z3611,Z434,Z434⟩,⟨Z1274,Z4147,Z1274,Z1274⟩,(R u7 Z1965 7),(R u36 Z2653 36)⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,Z1454,Z2170,Z2821⟩,⟨⟨(R u1 Z811 1),Z3940,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1565 91),Z2329,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1116 7),Z4060,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1794 u100 100),(R u121 Z2516 121)⟩,⟨⟨Z472,Z3680,Z472,Z472⟩,⟨(R Z1319 u122 122),Z4163,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2004 71),Z2678⟩,⟨⟨(R u6 Z651 6),Z3875,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1482,(R Z2220 u123 123),Z2846⟩,⟨⟨(R u20 Z858 20),Z3965,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1601,Z2362,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3277 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z953 20),Z3989,(R u20 Z953 20),(R u20 Z953 20)⟩,Z1640,(R Z2406 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3509,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u20 Z1168 20),Z4098,(R u20 Z1168 20),(R u20 Z1168 20)⟩,Z1883,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z534,Z3739,Z534,Z534⟩,(R u20 Z1390 20),(R u121 Z2093 121),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,(R u112 Z2261 112),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3331,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1027 u5 5),Z4009,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u36 Z1696 36),Z2427⟩,⟨⟨(R u65 Z405 65),Z3568,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4127,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,(R Z1427 u84 84),(R Z2141 u58 58),(R u54 Z2771 54)⟩,⟨⟨(R Z763 u48 48),Z3928,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1533,Z2309,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u36 Z1748 36),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z443,Z3620,Z443,Z443⟩,⟨(R Z1291 u58 58),Z4151,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1977 7),(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨Z622,Z3837,Z622,Z622⟩,Z1459,(R Z2195 u59 59),Z2833⟩,⟨⟨(R u65 Z826 65),Z3947,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1570,Z2337,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u36 Z1803 36),(R u121 Z2525 121)⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,⟨(R u91 Z1350 91),Z4167,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R Z2035 u48 48),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u70 Z664 70),Z3883,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R u36 Z2225 36),Z2853⟩,⟨⟨Z878,Z3969,Z878,Z878⟩,Z1614,(R u112 Z2367 112),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z965 20),Z3995,(R u20 Z965 20),(R u20 Z965 20)⟩,(R u65 Z1670 65),(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3517,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1191,Z4113,Z1191,Z1191⟩,Z1890,Z2594⟩,⟨⟨Z552,Z3749,Z552,Z552⟩,Z1394,(R u121 Z2102 121),(R u54 Z2757 54)⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,(R Z2273 u100 100),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3341,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4013,Z1037,Z1037⟩,(R u36 Z1707 36),(R u112 Z2465 112)⟩,⟨⟨(R u65 Z412 65),Z3591,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4131,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨Z596,Z3792,Z596,Z596⟩,Z1436,Z2156,Z2806⟩,⟨⟨(R u112 Z784 112),Z3932,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1549,Z2317,Z3098⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z4050,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1754 36),(R u57 Z2496 57)⟩,⟨⟨Z454,Z3652,Z454,Z454⟩,⟨(R Z1295 u58 58),Z4155,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),(R u20 Z2662 20)⟩,⟨⟨(R Z630 u69 69),Z3854,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1466,Z2203,Z2837⟩,⟨⟨(R u65 Z834 65),Z3953,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1575,(R Z2353 u48 48),Z3158⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3467,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1823 36),(R u121 Z2532 121)⟩,⟨⟨(R u91 Z503 91),Z3712,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1360 91),(R u112 Z2051 112),(R u54 Z2704 54)⟩,⟨⟨(R u70 Z673 70),Z3888,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1491,(R u36 Z2232 36),Z2857⟩,⟨⟨(R Z894 u84 84),Z3973,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1619,Z2372,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z975 20),Z4001,(R u20 Z975 20),(R u20 Z975 20)⟩,(R u65 Z1679 65),(R u112 Z2416 112)⟩,⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1210 u84 84),Z4118,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R Z1901 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z559,Z3774,Z559,Z559⟩,(R u91 Z1405 91),(R u121 Z2109 121),(R u54 Z2761 54)⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,Z2297,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z4019,Z1045,Z1045⟩,Z1727,(R u112 Z2472 112)⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,⟨(R u121 Z1261 121),Z4136,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1949 70),Z2649⟩,⟨⟨Z607,Z3813,Z607,Z607⟩,Z1450,(R Z2166 u122 122),Z2817⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1561 91),(R Z2325 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨Z463,Z3660,Z463,Z463⟩,⟨Z1307,Z4159,Z1307,Z1307⟩,(R u71 Z1999 71),(R u36 (R u20 Z2666 20) 36)⟩,⟨⟨(R u6 Z638 6),Z3862,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),Z2211,Z2841⟩,⟨⟨(R u20 Z847 20),Z3959,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1584,(R u112 Z2358 112),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1860,(R u54 Z2548 54)⟩,⟨⟨(R u91 Z510 91),Z3718,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2070 57),Z2713⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,Z2239,(R u64 Z2867 64)⟩,⟨⟨(R u20 Z902 20),Z3977,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1627,Z2393,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3271 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z939 91),Z3984,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1637 u128 128),Z2399⟩,⟨⟨Z315,Z3501,Z315,Z315⟩,⟨Z1158,Z4095,Z1158,Z1158⟩,Z1879,Z2571⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,Z1387,(R u57 Z2080 57),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,(R u112 Z2255 112),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3326,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,Z4006,Z1019,Z1019⟩,Z1687,Z2422⟩,⟨⟨(R u65 Z396 65),Z3563,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1226 57),Z4123,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),Z2626⟩,⟨⟨Z576,Z3782,Z576,Z576⟩,Z1414,Z2132,(R u54 Z2767 54)⟩,⟨⟨Z739,Z3925,Z739,Z739⟩,Z1530,Z2303,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z4026,Z1057,Z1057⟩,Z1744,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,⟨Z1277,Z4148,Z1277,Z1277⟩,(R u7 Z1967 7),(R u20 Z2654 20)⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,Z1455,(R Z2191 u59 59),Z2823⟩,⟨⟨Z814,Z3942,Z814,Z814⟩,(R u91 Z1566 91),Z2334,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1118 7),Z4061,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1795 u100 100),(R u121 Z2519 121)⟩,⟨⟨Z473,Z3689,Z473,Z473⟩,⟨(R Z1320 u122 122),Z4164,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2005,Z2684⟩,⟨⟨(R u6 Z653 6),Z3880,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1483,(R Z2221 u123 123),Z2847⟩,⟨⟨(R u20 Z860 20),Z3966,(R u20 Z860 20),(R u20 Z860 20)⟩,(R u64 Z1603 64),Z2363,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3279 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z958 20),Z3990,(R u20 Z958 20),(R u20 Z958 20)⟩,(R u1 Z1644 1),(R u112 Z2409 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u20 Z1174 20),Z4099,(R u20 Z1174 20),(R u20 Z1174 20)⟩,Z1884,(R Z2591 u122 122)⟩,⟨⟨Z537,Z3741,Z537,Z537⟩,Z1391,(R u121 Z2096 121),(R u54 Z2754 54)⟩,⟨⟨Z709,Z3907,Z709,Z709⟩,Z1514,(R u112 Z2262 112),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,Z1701,Z2434⟩,⟨⟨(R u65 Z408 65),Z3569,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1249 121),Z4128,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2641 u123 123)⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,Z1428,(R Z2142 u58 58),(R u54 Z2776 54)⟩,⟨⟨(R u112 Z772 112),Z3929,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1534,Z2311,Z3052⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3403,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4030,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u36 Z1749 36),Z2488⟩,⟨⟨Z450,Z3627,Z450,Z450⟩,⟨(R Z1292 u58 58),Z4152,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2658⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,Z1460,(R Z2196 u59 59),Z2834⟩,⟨⟨(R u65 Z828 65),Z3948,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u91 Z1571 91),Z2339,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1126 7),Z4080,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u36 Z1820 36),(R u121 Z2528 121)⟩,⟨⟨Z487,Z3707,Z487,Z487⟩,(R u91 Z1351 91),(R u112 Z2039 112),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R u70 Z667 70),Z3884,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,Z2226,Z2854⟩,⟨⟨Z880,Z3970,Z880,Z880⟩,Z1615,(R u112 Z2368 112),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z972 20),Z3996,(R u20 Z972 20),(R u20 Z972 20)⟩,(R u65 Z1673 65),(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3519,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1193,Z4114,Z1193,Z1193⟩,Z1892,Z2597⟩,⟨⟨Z553,Z3756,Z553,Z553⟩,(R u20 Z1395 20),(R u121 Z2104 121),(R u54 Z2758 54)⟩,⟨⟨(R u71 Z721 71),Z3913,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2276,(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z4014,Z1039,Z1039⟩,Z1710,(R u112 Z2466 112)⟩,⟨⟨Z417,Z3593,Z417,Z417⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4133,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1940 70),(R Z2646 u123 123)⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,Z1442,Z2158,Z2807⟩,⟨⟨Z786,Z3933,Z786,Z786⟩,Z1550,Z2320,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1091 70),Z4052,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨Z457,Z3653,Z457,Z457⟩,⟨Z1296,Z4156,Z1296,Z1296⟩,(R u71 Z1993 71),(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨(R Z631 u69 69),Z3858,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1468,Z2205,Z2838⟩,⟨⟨(R u65 Z835 65),Z3954,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1576,(R Z2355 u48 48),(R u64 (R u54 Z3172 54) 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1824 36),Z2537⟩,⟨⟨Z504,Z3713,Z504,Z504⟩,(R u91 Z1365 91),(R Z2060 u100 100),(R u54 Z2706 54)⟩,⟨⟨(R u70 Z674 70),Z3889,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1492,Z2233,Z2858⟩,⟨⟨(R Z895 u84 84),Z3974,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1621,Z2374,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3322,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z976 20),Z4002,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u65 Z1681 65),(R u112 Z2418 112)⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1212 u84 84),Z4119,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R Z1903 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z565,Z3775,Z565,Z565⟩,(R u91 Z1407 91),Z2112,(R u54 Z2762 54)⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2299,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,Z4021,Z1048,Z1048⟩,Z1736,(R u112 Z2474 112)⟩,⟨⟨Z427,Z3599,Z427,Z427⟩,⟨Z1269,Z4137,Z1269,Z1269⟩,(R Z1952 u118 118),(R u36 Z2650 36)⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,Z1451,(R Z2167 u122 122),Z2818⟩,⟨⟨(R u1 Z802 1),Z3937,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1562,(R Z2326 u125 125),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3432,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1105 u118 118),Z4057,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,⟨Z1312,Z4160,Z1312,Z1312⟩,(R u71 Z2000 71),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨(R u6 Z641 6),Z3863,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1479 u125 125),Z2214,Z2843⟩,⟨⟨(R u20 Z849 20),Z3960,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1587,(R u112 Z2359 112),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3473,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1866,Z2557⟩,⟨⟨(R u91 Z512 91),Z3719,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2072 57),Z2726⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,Z1500,(R u36 Z2243 36),(R u64 (R u54 Z2873 54) 64)⟩,⟨⟨(R u20 Z905 20),Z3978,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1630,Z2394,(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3273 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z942 91),Z3987,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1638 u128 128),Z2401⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3503,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1163,Z4096,Z1163,Z1163⟩,Z1880,Z2583⟩,⟨⟨Z532,Z3735,Z532,Z532⟩,Z1388,(R u57 Z2081 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,(R u112 Z2256 112),Z2895⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3327,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1022,Z4007,Z1022,Z1022⟩,Z1693,Z2424⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1920 6),Z2627⟩,⟨⟨Z577,Z3783,Z577,Z577⟩,Z1417,(R Z2138 u58 58),(R u54 Z2768 54)⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,Z1531,Z2304,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1063 6),Z4027,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u100 100),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z440,Z3615,Z440,Z440⟩,⟨Z1283,Z4149,Z1283,Z1283⟩,(R u7 Z1968 7),(R u36 Z2655 36)⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,Z1456,(R Z2193 u59 59),Z2824⟩,⟨⟨(R u65 Z821 65),Z3943,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1567 91),Z2335,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1120 7),Z4062,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1796 u100 100),(R u121 Z2522 121)⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,⟨(R Z1321 u122 122),Z4165,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,Z1484,(R Z2222 u123 123),Z2849⟩,⟨⟨Z863,Z3967,Z863,Z863⟩,(R u64 Z1607 64),Z2365,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3282 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z959 20),Z3993,(R u20 Z959 20),(R u20 Z959 20)⟩,(R u1 Z1647 1),(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3514,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u20 Z1181 20),Z4100,(R u20 Z1181 20),(R u20 Z1181 20)⟩,Z1886,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z550,Z3743,Z550,Z550⟩,(R u20 Z1392 20),(R u121 Z2098 121),(R u54 Z2755 54)⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,Z2265,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1034,Z4011,Z1034,Z1034⟩,(R u36 Z1704 36),(R u112 Z2462 112)⟩,⟨⟨(R u65 Z409 65),Z3570,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u121 Z1251 121),Z4129,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2642 u123 123)⟩,⟨⟨Z583,Z3789,Z583,Z583⟩,Z1431,(R Z2143 u58 58),(R u54 Z2777 54)⟩,⟨⟨(R u112 Z775 112),Z3930,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1537,Z2313,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3408,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4031,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u36 Z1751 36),(R u57 Z2490 57)⟩,⟨⟨Z451,Z3633,Z451,Z451⟩,⟨(R Z1293 u58 58),Z4153,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1979,(R u36 Z2659 36)⟩,⟨⟨(R Z627 u69 69),Z3840,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,Z2200,Z2835⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1572 91),Z2346,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3451,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u36 Z1821 36),(R u121 Z2529 121)⟩,⟨⟨(R Z495 u27 27),Z3708,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1354 91),Z2040,Z2700⟩,⟨⟨(R u70 Z668 70),Z3885,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2227,Z2855⟩,⟨⟨Z889,Z3971,Z889,Z889⟩,Z1616,(R u112 Z2369 112),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z3997,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u65 Z1675 65),(R u112 Z2414 112)⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1198,Z4116,Z1198,Z1198⟩,Z1895,(R Z2615 u59 59)⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,(R u91 Z1402 91),(R u121 Z2106 121),(R u54 Z2759 54)⟩,⟨⟨(R u71 Z723 71),Z3914,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1520,Z2280,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z4016,Z1041,Z1041⟩,Z1718,(R u112 Z2468 112)⟩,⟨⟨Z421,Z3595,Z421,Z421⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4134,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨(R Z601 u5 5),Z3806,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1445,Z2161,Z2808⟩,⟨⟨Z792,Z3934,Z792,Z792⟩,(R Z1555 u27 27),(R Z2323 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),Z4053,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R u57 Z2499 57)⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨Z1300,Z4157,Z1300,Z1300⟩,(R u71 Z1994 71),(R u36 Z2664 36)⟩,⟨⟨Z633,Z3859,Z633,Z633⟩,(R Z1476 u125 125),Z2207,Z2839⟩,⟨⟨Z840,Z3957,Z840,Z840⟩,(R u91 Z1578 91),(R u112 Z2356 112),(R u64 (R u54 Z3173 54) 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1825 36),Z2541⟩,⟨⟨(R u91 Z506 91),Z3715,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 Z1370 91) u123 123),Z2064,(R u54 Z2707 54)⟩,⟨⟨(R u70 Z676 70),Z3891,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1493,(R u36 Z2237 36),Z2859⟩,⟨⟨(R Z897 u84 84),Z3975,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1624,Z2380,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3323,Z35,Z35⟩,⟨(R u20 Z977 20),Z4003,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u65 Z1682 65),Z2419⟩,⟨⟨(R u1 Z382 1),Z3546,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1216,Z4120,Z1216,Z1216⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨Z569,Z3776,Z569,Z569⟩,(R u91 Z1408 91),Z2117,(R u54 Z2764 54)⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2300,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z4022,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u100 100),(R u112 Z2476 112)⟩,⟨⟨Z431,Z3602,Z431,Z431⟩,⟨Z1271,Z4138,Z1271,Z1271⟩,Z1958,(R u20 Z2651 20)⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,Z1452,(R Z2168 u122 122),Z2819⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,(R Z2327 u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3433,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1110,Z4058,Z1110,Z1110⟩,Z1786,(R u57 Z2506 57)⟩,⟨⟨Z468,Z3665,Z468,Z468⟩,⟨(R Z1317 u122 122),Z4161,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2002 71),Z2674⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),(R Z2217 u123 123),Z2844⟩,⟨⟨Z854,Z3961,Z854,Z854⟩,Z1595,Z2360,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3477,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1153 71),Z4091,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1869,(R u54 Z2560 54)⟩,⟨⟨(R u91 Z516 91),Z3721,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2074 57),Z2742⟩,⟨⟨(R u7 Z691 7),Z3898,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1505,(R u112 Z2250 112),(R u64 (R u54 Z2874 54) 64)⟩,⟨⟨(R Z924 u27 27),Z3979,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1634,Z2395,(R u64 Z3266 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463063 ok2463063)
