import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389501035) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 3408201) (lf 2617548835) (lf 2617548835)) (node (lf 11584834534455804051482) (lf 138553095848026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62128917192783)) (node (node (lf 1679533) (lf 141303419363561) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145800) (lf 3457393) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691372703) (lf 119311441666201)) (node (node (lf 100615582834835) (lf 141304224686273) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 11275395112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 918844288368394372) (lf 53332690001951)) (node (node (lf 6241394717) (lf 3244321) (lf 6241394717) (lf 6241394717)) (node (lf 4094107685) (lf 16644243480) (lf 4094107685) (lf 4094107685)) (lf 12175256455500821782594) (lf 6644342821))) (node (node (node (lf 1597587) (lf 139104396091597) (lf 1597587) (lf 1597587)) (node (lf 2751766563) (lf 3424597) (lf 2751766563) (lf 2751766563)) (lf 35738222026781) (lf 132506252353741)) (node (node (lf 1695919) (lf 8892402629997261095088) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 3441021) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 12765561280206010400794)) (node (node (lf 84626873552489231146975240) (lf 3260675) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11745452199) (lf 15436144742) (lf 11745452199) (lf 11745452199)) (lf 113812943986883) (lf 122610245099679)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 109963377180726) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1679437) (lf 128108608413863))) (node (node (node (lf 581639) (lf 61030076833871) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 3318163) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187741) (lf 6241804309)) (node (node (lf 5570224147) (lf 141303956185305) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 11275378728) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 53332555816989)) (node (node (lf 7969822186296669536392) (lf 3195149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 91882494582086001678942224) (lf 12483436602) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 12819095707) (lf 3408183) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558569) (lf 131953878499386) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 136904835670185))) (node (node (node (lf 630801) (lf 1080995317913600174) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 3424615) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 1540278906820018198)) (node (node (lf 86321931657363) (lf 141304224653501) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 15436128358) (lf 3288703013) (lf 3288703013)) (lf 97322144410151951708749891) (lf 123709890977949)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 8855301943827497287824) (lf 16107315312) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 87046200935750735069642768) (lf 3277119) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184537) (lf 128656283091016) (lf 136902151184537) (lf 136902151184537)) (lf 7449731143) (lf 13355938164705535475754)))) (node (node (node (node (lf 286727) (lf 7584194637) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3162443) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559979) (lf 16644833376) (lf 105016045559979) (lf 105016045559979)) (lf 62128917192777)) (node (node (lf 647185) (lf 132507191877809) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 3391859) (lf 128104447402149) (lf 128104447402149)) (lf 864796144299327646) (lf 136904298930329)) (node (node (lf 118209782161559) (lf 141303956119745) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259887) (lf 12483354682) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 6376087639)) (node (node (lf 85837127663781805736280084) (lf 3457315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1387141674337452068) (lf 105564391079976) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 113813212455107) (lf 195719646969892))) (node (node (node (lf 73733) (lf 1080994218401956012) (lf 73733) (lf 73733)) (node (lf 335909) (lf 3359063) (lf 335909) (lf 335909)) (lf 8389107771) (lf 8855446076609906966672)) (node (node (lf 270353) (lf 811091) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 3383707) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 10330428900450345598984) (lf 3350935) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452263) (lf 16107233392) (lf 16040452263) (lf 16040452263)) (lf 127007486189767) (lf 1843297)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (lf 7315497035) (lf 1071984270166769830))) (node (node (node (lf 1630343) (lf 7449927759) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 3440993) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472877) (lf 1531274456344330260)) (node (node (lf 10134659219) (lf 1153058409375531192) (lf 10134659219) (lf 10134659219)) (node (lf 129204361715875) (lf 12483338298) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 68725718605901)) (node (node (lf 32437539397651) (lf 3326221) (lf 32437539397651) (lf 32437539397651)) (node (lf 106114751783085) (lf 13422960712) (lf 106114751783085) (lf 106114751783085)) (lf 12101424440460528091144) (lf 141302345490641)) (node (node (lf 14966841503) (lf 3522871) (lf 14966841503) (lf 14966841503)) (node (lf 4362543129) (lf 117660629778496) (lf 4362543129) (lf 4362543129)) (lf 15906480325) (lf 1117020816129196200))) (node (node (node (lf 368669) (lf 62129856946225) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 3359083) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148527) (lf 122610110881943)) (node (node (lf 30238247673875) (lf 139104127525053) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234853) (lf 16107217008) (lf 7315234853) (lf 7315234853)) (lf 111063963566275) (lf 139103322218653)) (node (node (lf 120409073901723) (lf 3473689) (lf 120409073901723) (lf 120409073901723)) (node (lf 417827) (lf 16912621692) (lf 417827) (lf 417827)) (lf 128107132035209) (lf 9445746396616225063072)) (node (node (lf 106113677910169) (lf 3408193) (lf 106113677910169) (lf 106113677910169)) (node (lf 1116994424628641944) (lf 119861129461846) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 14966989007) (lf 130307900137643)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389501005) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 3293515) (lf 6644129827) (lf 6644129827)) (node (lf 104466222637226) (lf 16644882534) (lf 104466222637226) (lf 104466222637226)) (lf 114912858317001)) (node (node (lf 1302673) (lf 141303419347153) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 3539315) (lf 128105521160359) (lf 128105521160359)) (lf 1581121) (lf 1117012018962432152)) (node (node (lf 118209782210711) (lf 1157563658807279808) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468971) (lf 13422878792) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 6376054815)) (node (node (lf 14832345243) (lf 3260711) (lf 14832345243) (lf 14832345243)) (node (lf 1387141674337337364) (lf 123156577386536) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 129206375243971) (lf 61029808365639))) (node (node (node (lf 1122437) (lf 62129856929895) (lf 1122437) (lf 1122437)) (node (lf 92370051022980) (lf 3490135) (lf 92370051022980) (lf 92370051022980)) (lf 4362575901) (lf 680003)) (node (node (lf 1319057) (lf 2072825) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 1106053) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744817) (lf 122060556427418)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737416622121) (lf 16912539772) (lf 35737416622121) (lf 35737416622121)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 4228112407) (lf 3309873) (lf 4228112407) (lf 4228112407)) (node (lf 104465954168982) (lf 138550679928886) (lf 104465954168982) (lf 104465954168982)) (lf 6241755205) (lf 132506789404873))) (node (node (node (lf 79791760533807327459983364) (lf 132507192090831) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 3375461) (lf 96218610196643) (lf 96218610196643)) (lf 1135012671898730652) (lf 186923151294484)) (node (node (lf 1220629) (lf 208915598639164) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 13422862408) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 6510321693)) (node (node (lf 10404224882845128286226) (lf 3260687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607919) (lf 14630920282) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 141302345474265)) (node (node (lf 35736342749209) (lf 3359035) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 128655746220096) (lf 106115288719529) (lf 106115288719529)) (lf 5436465227) (lf 61030211084363))) (node (node (node (lf 1286289) (lf 13577312605488510795824) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 3506539) (lf 26940786663461) (lf 26940786663461)) (lf 4228341791) (lf 122060287959190)) (node (node (lf 47832447000599) (lf 901182) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992683) (lf 16912523388) (lf 12684992683) (lf 12684992683)) (lf 5167947843) (lf 1135028616763637916)) (node (node (lf 981886983818403986) (lf 3195163) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3691405331) (lf 105563317338136) (lf 3691405331) (lf 3691405331)) (lf 8560262138234951729288) (lf 811043)) (node (node (lf 123705863938201) (lf 3547567) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (lf 16040714443) (lf 1071986469458493610)))) (node (node (node (node (lf 1204359) (lf 132507057873101) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (node (lf 104466155389082) (lf 138554169589866) (lf 104466155389082) (lf 104466155389082)) (lf 132505178595529)) (node (node (lf 1433735) (lf 132506789224625) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 3219847) (lf 128105521160357) (lf 128105521160357)) (lf 35738356162593) (lf 52232909905947)) (node (node (lf 7896026205551422750854) (lf 3195139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702699) (lf 14630838362) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 12684861589) (lf 3424553) (lf 12684861589) (lf 12684861589)) (node (lf 31339772698647) (lf 16644374568) (lf 31339772698647) (lf 31339772698647)) (lf 129207314800843) (lf 1612349146650951718))) (node (node (node (lf 1105927) (lf 62129856897071) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 3440987) (lf 30239321546787) (lf 30239321546787)) (lf 8389107757) (lf 5839151123)) (node (node (lf 1543675923) (lf 17249018041) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 1187973) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728441) (lf 1810525)) (node (node (lf 119309428072601) (lf 3211529) (lf 119309428072601) (lf 119309428072601)) (node (lf 62125695672361) (lf 11275477032) (lf 62125695672361) (lf 62125695672361)) (lf 8486466154191170060422) (lf 12986944728738600452128)) (node (node (lf 10805829783) (lf 3473717) (lf 10805829783) (lf 10805829783)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 128108608430249))) (node (node (node (lf 7379382255801213173892) (lf 131407411994831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3506533) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244535) (lf 52232641372183)) (node (node (lf 1946361877) (lf 17249050861) (lf 1946361877) (lf 1946361877)) (node (lf 3288703019) (lf 14630821978) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 8389369885)) (node (node (lf 87421711769747) (lf 3522835) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607913) (lf 15436226662) (lf 132504104607913) (lf 132504104607913)) (lf 114912455614601) (lf 141302345474209)) (node (node (lf 53328528777241) (lf 3522875) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297257) (lf 117661166649416) (lf 136901614297257) (lf 136901614297257)) (lf 5302214727) (lf 61030076801099))) (node (node (node (lf 1417349) (lf 132507192107241) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 3309935) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405495) (lf 123709622509769)) (node (node (lf 84022336846697872777953286) (lf 141304224751857) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906250925) (lf 1187975) (lf 15906250925) (lf 15906250925)) (lf 5167980613) (lf 53332690034767)) (node (node (lf 4093878299) (lf 3391773) (lf 4093878299) (lf 4093878299)) (node (lf 3825623061) (lf 123155503644696) (lf 3825623061) (lf 3825623061)) (lf 50032947060803) (lf 7181459523)) (node (node (lf 8264866511433774596240) (lf 3211591) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638576115739) (lf 126458467762266) (lf 34638576115739) (lf 34638576115739)) (lf 8781650092566125297862) (lf 7584194667))))) (node (node (node (node (node (lf 286725) (lf 7315742797) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3424585) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455803985946) (lf 126458870415456) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750395977)) (node (node (lf 918828892453732484) (lf 132507192074449) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218129416) (lf 3482023) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 105015911309487) (lf 136903762043033)) (node (node (lf 118207768879251) (lf 141304224555201) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433647) (lf 12214255623) (lf 1433647) (lf 1433647)) (lf 109964384813188) (lf 6510338127)) (node (node (lf 4093878293) (lf 3277089) (lf 4093878293) (lf 4093878293)) (node (lf 4094107669) (lf 138548666662936) (lf 4094107669) (lf 4094107669)) (lf 12175328513094859710530) (lf 7315431461))) (node (node (node (lf 1597603) (lf 139104396091565) (lf 1597603) (lf 1597603)) (node (lf 303139) (lf 3473749) (lf 303139) (lf 303139)) (lf 68723839311931) (lf 132506252353737)) (node (node (lf 927837191354318982) (lf 9445818464107209818288) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 3473789) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779502624) (lf 12765570287405265141786)) (node (node (lf 10330320810210796666888) (lf 3285391) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819226795) (lf 15704342535) (lf 12819226795) (lf 12819226795)) (lf 118210990497987) (lf 1008928926708908190)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947542) (lf 117659958689846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436448843) (lf 131407143297191))) (node (node (node (lf 1122439) (lf 61030076833839) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 3342687) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472891) (lf 5570600981)) (node (node (lf 3422773267) (lf 141303956185273) (lf 3422773267) (lf 3422773267)) (node (lf 129204227498147) (lf 12214255621) (lf 129204227498147) (lf 129204227498147)) (lf 141300197630113) (lf 6241869901)) (node (node (lf 7969822190145161576584) (lf 3244301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 91882494649641645491191824) (lf 12885426193) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 141302345490653)) (node (node (lf 14966579355) (lf 3424567) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558553) (lf 16644522042) (lf 35737953558553) (lf 35737953558553)) (lf 14832771277) (lf 1117024664621465800))) (node (node (node (lf 237573) (lf 1080995317645164718) (lf 237573) (lf 237573)) (node (lf 127005875364007) (lf 3457383) (lf 127005875364007) (lf 127005875364007)) (lf 4362592311) (lf 1540282755446259734)) (node (node (lf 85771907383428) (lf 16980484317) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094042157) (lf 15704342533) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 120409073885339) (lf 3375385) (lf 120409073885339) (lf 120409073885339)) (node (lf 8855301943827363070096) (lf 2031633) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 87046201075363972919820304) (lf 3309887) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614182553) (lf 131954818023496) (lf 136901614182553) (lf 136901614182553)) (lf 7449862223) (lf 13355938164155175485482)))) (node (node (node (node (lf 286739) (lf 7584194605) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 3195211) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559963) (lf 138553498501216) (lf 105016045559963) (lf 105016045559963)) (lf 101553310987325458780586000)) (node (node (lf 253959) (lf 141303419347177) (lf 253959) (lf 253959)) (node (lf 101716705222823) (lf 3424627) (lf 101716705222823) (lf 101716705222823)) (lf 864796144299262110) (lf 136903761928345)) (node (node (lf 100615985488019) (lf 141303419248833) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449485359) (lf 12885426183) (lf 7449485359) (lf 7449485359)) (lf 47833655337027) (lf 6376087631)) (node (node (lf 10805813403) (lf 3522851) (lf 10805813403) (lf 10805813403)) (node (lf 1387141674337452052) (lf 109962437656616) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 120410416455883) (lf 1603340847549022244))) (node (node (node (lf 172037) (lf 1135037413930401964) (lf 172037) (lf 172037)) (node (lf 368677) (lf 3408215) (lf 368677) (lf 368677)) (lf 68723570860077) (lf 8855446076609906933904)) (node (node (lf 401425) (lf 811059) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 57349) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421857) (lf 122610245001371)) (node (node (lf 10330428900450345582600) (lf 3416479) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040583343) (lf 2031623) (lf 16040583343) (lf 16040583343)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (lf 5436448837) (lf 127558852591782))) (node (node (node (lf 1122313) (lf 7449927727) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 3473761) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472861) (lf 186923151409172)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 129205167055019) (lf 12885426181) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 68725718605853)) (node (node (lf 50031738724379) (lf 3162383) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849709) (lf 14362001425) (lf 132503030849709) (lf 132503030849709)) (lf 1477220814650114056) (lf 123710025113761)) (node (node (lf 8191210140627843104918) (lf 3178809) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3825541145) (lf 119859653066816) (lf 3825541145) (lf 3825541145)) (lf 15906611405) (lf 1117024664621220008))) (node (node (node (lf 630813) (lf 62129856716849) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 3391851) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 34638576148511) (lf 119311441649815)) (node (node (lf 47830433718291) (lf 1153060608667254972) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315365933) (lf 2031621) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 1135030266232520908)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 417811) (lf 92369177608216) (lf 417811) (lf 417811)) (lf 8560262142083443769540) (lf 843875)) (node (node (lf 123705863954585) (lf 3440961) (lf 123705863954585) (lf 123705863954585)) (node (lf 1116998273120665752) (lf 123159664394326) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040730831) (lf 131407411765419)))) (node (node (node (node (lf 1204357) (lf 8389500973) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 3342667) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104466222637210) (lf 138553901154406) (lf 104466222637210) (lf 104466222637210)) (lf 123709085573325)) (node (node (lf 1433745) (lf 132507057660081) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 3252619) (lf 128104447402121) (lf 128104447402121)) (lf 35738356260913) (lf 1117015867454455960)) (node (node (lf 6715326495144419672198) (lf 1157561459784024256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243495) (lf 14362001415) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 105784551419033653416149022)) (node (node (lf 10805813397) (lf 3309863) (lf 10805813397) (lf 10805813397)) (node (lf 1499191) (lf 126455112319016) (lf 1499191) (lf 1499191)) (lf 129207314784459) (lf 1612349146651181126))) (node (node (node (lf 1220741) (lf 7584211051) (lf 1220741) (lf 1220741)) (node (lf 94569074278532) (lf 3539287) (lf 94569074278532) (lf 94569074278532)) (lf 8389140541) (lf 679955)) (node (node (lf 1450129) (lf 2064632) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 139269) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744801) (lf 999920078253801626)) (node (node (lf 101715094446217) (lf 3547567) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695688745) (lf 10200743953) (lf 62125695688745) (lf 62125695688745)) (lf 127008023109831) (lf 1585320401457348688)) (node (node (lf 6375596055) (lf 3375413) (lf 6375596055) (lf 6375596055)) (node (lf 101167352037526) (lf 105565599039546) (lf 101167352037526) (lf 101167352037526)) (lf 7315497029) (lf 132506789404841))) (node (node (node (lf 79791760605864921497911300) (lf 132507192090799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 3391845) (lf 100616656707747) (lf 100616656707747)) (lf 1135011022429847708) (lf 1761367)) (node (node (lf 1677893651) (lf 1711436585126035516) (lf 1677893651) (lf 1677893651)) (node (lf 1053944579064430763) (lf 14362001413) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106114751766697) (lf 15033171985) (lf 106114751766697) (lf 106114751766697)) (lf 110514274869385) (lf 123709890961569)) (node (node (lf 53328528793625) (lf 3391803) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719513) (lf 131954281152576) (lf 106115288719513) (lf 106115288719513)) (lf 5436465223) (lf 61030211084331))) (node (node (node (lf 1417361) (lf 13577312605488510795824) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 3539307) (lf 22542605918217) (lf 22542605918217)) (lf 4228309039) (lf 118761685827734)) (node (node (lf 47830836371475) (lf 770110) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218155) (lf 139271) (lf 15906218155) (lf 15906218155)) (lf 5167947843) (lf 1135030266232406172)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (node (lf 3959840803) (lf 109961363914776) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 123708011454621) (lf 3391811) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064487963) (lf 16644751446) (lf 33539064487963) (lf 33539064487963)) (lf 14966972615) (lf 129758144315562)))) (node (node (node (node (lf 1335431) (lf 132507057873069) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 3342673) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 16644964464) (lf 1548349) (lf 1548349)) (lf 132506252353743)) (node (node (lf 1695879) (lf 141303419117745) (lf 1695879) (lf 1695879)) (node (lf 101716705222793) (lf 3375485) (lf 101716705222793) (lf 101716705222793)) (lf 35738221944865) (lf 12765570287955625001034)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 15033171975) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 123710025162959)) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (node (lf 34638307680279) (lf 138549740404776) (lf 34638307680279) (lf 34638307680279)) (lf 129207314768067) (lf 13208364209366475784230))) (node (node (node (lf 73735) (lf 7584211023) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 3490139) (lf 56627600613411) (lf 56627600613411)) (lf 8389107741) (lf 6107586627)) (node (node (lf 1812111379) (lf 16712016089) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 10200743941) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557105825) (lf 6510321755)) (node (node (lf 6789122479188201341064) (lf 3227913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446957) (lf 12214255633) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489772093574) (lf 1585320401457250336)) (node (node (lf 12819112095) (lf 3506485) (lf 12819112095) (lf 12819112095)) (node (lf 4362543159) (lf 123157785346106) (lf 4362543159) (lf 4362543159)) (lf 13758980293) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 131407411994799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 3539301) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 1540282755446358086)) (node (node (lf 1946361877) (lf 17249050845) (lf 1946361877) (lf 1946361877)) (node (lf 3020251173) (lf 15033171973) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 105181121531399715726917660)) (node (node (lf 102815008792731) (lf 3162391) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084346957107568115856) (lf 15704342545) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 53330676293661) (lf 3178813) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297241) (lf 119860189937736) (lf 136901614297241) (lf 136901614297241)) (lf 6375989323) (lf 61030076801067))) (node (node (node (lf 1679493) (lf 141303419363565) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145828) (lf 3375473) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691405487) (lf 136904298930391)) (node (node (lf 84023517438318590189256710) (lf 141304224751841) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992677) (lf 10200743943) (lf 12684992677) (lf 12684992677)) (lf 598085) (lf 6510338139)) (node (node (lf 6241361947) (lf 3440925) (lf 6241361947) (lf 6241361947)) (node (lf 4094058533) (lf 126454038577176) (lf 4094058533) (lf 4094058533)) (lf 58829979623499) (lf 7181459491)) (node (node (lf 8265006124671624773776) (lf 3227975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638576050203) (lf 128657491050586) (lf 34638576050203) (lf 34638576050203)) (lf 1712209) (lf 68727060930667))))) (node (node (node (node (node (lf 548869) (lf 7315742765) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 3457353) (lf 3422855203) (lf 3422855203)) (node (lf 11584825526706189451290) (lf 128657893703776) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 62127843418185)) (node (node (lf 253969) (lf 132507192074417) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 3506545) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 136904298930377)) (node (node (lf 100615985504407) (lf 141303956250849) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719403) (lf 12214919222) (lf 3288719403) (lf 3288719403)) (lf 112163408068740) (lf 6510338079)) (node (node (lf 6241361941) (lf 3359011) (lf 6241361941) (lf 6241361941)) (node (lf 3825508373) (lf 100066832859176) (lf 3825508373) (lf 3825508373)) (lf 12175328519692063703115) (lf 195720318304324))) (node (node (node (lf 873787397950718084) (lf 1135039063399416012) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020234789) (lf 3490133) (lf 3020234789) (lf 3020234789)) (lf 4094124077) (lf 8265082710607389065360)) (node (node (lf 1187857) (lf 9445818464106941382832) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 3506557) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 122610379350219)) (node (node (lf 10330428900450345598996) (lf 3293443) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452267) (lf 15704580202) (lf 16040452267) (lf 16040452267)) (lf 127007083520195) (lf 1008928926440472734)) (node (node (lf 2214846487) (lf 3244331) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 119858981978166) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5167996997) (lf 130857454854342))) (node (node (node (lf 1237127) (lf 7449960527) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 3375457) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021037) (lf 6241689621)) (node (node (lf 5570256915) (lf 141303956054201) (lf 5570256915) (lf 5570256915)) (node (lf 129205167038635) (lf 12214902838) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 8389369947)) (node (node (lf 7969822190145161560200) (lf 3260685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 91882494649641645356941328) (lf 12886089792) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1477224663142154308) (lf 123710025212065)) (node (node (lf 12819095703) (lf 3473719) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 138550948364346) (lf 31339772715033) (lf 31339772715033)) (lf 15906513101) (lf 1117024664621465768))) (node (node (node (lf 368645) (lf 1076488969238724782) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 3506535) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4362592303) (lf 12617996332616565440534)) (node (node (lf 85772108734596) (lf 16980484285) (lf 85772108734596) (lf 85772108734596)) (node (lf 7315267629) (lf 15704563818) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 102815008776339) (lf 3408153) (lf 102815008776339) (lf 102815008776339)) (node (lf 450611) (lf 2031761) (lf 450611) (lf 450611)) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 88521357631641) (lf 3350935) (lf 88521357631641) (lf 88521357631641)) (node (lf 864792845495894168) (lf 16644636744) (lf 864792845495894168) (lf 864792845495894168)) (lf 14027448523) (lf 131407546245323)))) (node (node (node (node (lf 548883) (lf 68727060930637) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 3244363) (lf 6644097059) (lf 6644097059)) (node (lf 103916399583387) (lf 128658296356966) (lf 103916399583387) (lf 103916399583387)) (lf 101553901283135817486237712)) (node (node (lf 385055) (lf 132507057856721) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 3473779) (lf 97318121824393) (lf 97318121824393)) (lf 864796144030826654) (lf 1117015867454570696)) (node (node (lf 118208171532435) (lf 1157563659344281824) (lf 118208171532435) (lf 118208171532435)) (node (lf 3154468903) (lf 12886007872) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 6376087583)) (node (node (lf 10537361557) (lf 3211559) (lf 10537361557) (lf 10537361557)) (node (lf 1387139474911428628) (lf 117659019165736) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 129206509478091) (lf 195720318058532))) (node (node (node (lf 303109) (lf 1135039063399170220) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3424599) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 712787)) (node (node (lf 663569) (lf 679987) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 1105925) (lf 1400875) (lf 1400875)) (lf 106115691389105) (lf 122060556427466)) (node (node (lf 101715631349911) (lf 3449251) (lf 101715631349911) (lf 101715631349911)) (node (lf 8781505959783715651750) (lf 2031751) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 4228112411) (lf 3211569) (lf 4228112411) (lf 4228112411)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 6241787981) (lf 130857387475110))) (node (node (node (lf 40134926082057) (lf 110620845065368920025317422) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 3490145) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 864795044787617948) (lf 186922480205844)) (node (node (lf 10403111059) (lf 208915598770268) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 12885991488) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 6510321741)) (node (node (lf 50031738740763) (lf 3211535) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783081) (lf 14362484822) (lf 106114751783081) (lf 106114751783081)) (lf 1477224663142154248) (lf 141302345490593)) (node (node (lf 1318945) (lf 3277113) (lf 1318945) (lf 1318945)) (node (lf 35737953443865) (lf 123158187999296) (lf 35737953443865) (lf 35737953443865)) (lf 8707854109071898132676) (lf 1925227))) (node (node (node (lf 630829) (lf 1657386792662171728) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 3441003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228341815) (lf 122609976533143)) (node (node (lf 30238650343447) (lf 7449862207) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686315) (lf 2031749) (lf 11879686315) (lf 11879686315)) (lf 4899512387) (lf 1008927827197264028)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959873587) (lf 100065759117336) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 876643)) (node (node (lf 123708011454623) (lf 3473729) (lf 123708011454623) (lf 123708011454623)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (lf 13893198023) (lf 130857723322570)))) (node (node (node (node (lf 1335429) (lf 110016824881924623630434348) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 3490125) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178595533)) (node (node (lf 1695889) (lf 141303419314385) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 3449251) (lf 101716705222821) (lf 101716705222821)) (lf 35738356260897) (lf 1794139)) (node (node (lf 7895918115861830975622) (lf 3162371) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449468967) (lf 14362402902) (lf 7449468967) (lf 7449468967)) (lf 47834057990211) (lf 123710025195735)) (node (node (lf 12684894365) (lf 3375401) (lf 12684894365) (lf 12684894365)) (node (lf 34638441930791) (lf 128654135607336) (lf 34638441930791) (lf 34638441930791)) (lf 120410416439491) (lf 1612349146651181094))) (node (node (node (lf 1351813) (lf 7584211047) (lf 1351813) (lf 1351813)) (node (lf 94569275629700) (lf 3359067) (lf 94569275629700) (lf 94569275629700)) (lf 68723839311917) (lf 6107619411)) (node (node (lf 1712273) (lf 17249018089) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 1187845) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171377) (lf 120960977551514)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446959) (lf 10201735192) (lf 62126769446959) (lf 62126769446959)) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 6375858207) (lf 3391797) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552431766) (lf 109963645616186) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315628109) (lf 136904835915977))) (node (node (node (lf 110512261243017) (lf 132507192058063) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 3424613) (lf 127004935774371) (lf 127004935774371)) (lf 1135012671898615964) (lf 52232641470535)) (node (node (lf 1946329107) (lf 1711436585126035516) (lf 1946329107) (lf 1946329107)) (node (lf 1053944579064422562) (lf 14362386518) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 10404369013426501156891) (lf 3326223) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 132503030833321) (lf 15033573472) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013063) (lf 141302345474257)) (node (node (lf 53330676293663) (lf 3440955) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184567) (lf 16644571200) (lf 136902151184567) (lf 136902151184567)) (lf 6376005711) (lf 59930565173291))) (node (node (node (lf 1679505) (lf 1657386792661942320) (lf 1679505) (lf 1679505)) (node (lf 31339370061861) (lf 3342701) (lf 31339370061861) (lf 31339370061861)) (lf 4228309023) (lf 999917878962077846)) (node (node (lf 47832446984211) (lf 7382745150) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 1187847) (lf 11879686309) (lf 11879686309)) (lf 565315) (lf 1826911)) (node (node (lf 2214830107) (lf 3277083) (lf 2214830107) (lf 2214830107)) (node (lf 3959840787) (lf 117657945423896) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 123708011454617) (lf 3424579) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064422427) (lf 138552827412566) (lf 33539064422427) (lf 33539064422427)) (lf 16040714439) (lf 130857655943338)))) (node (node (node (node (lf 1597575) (lf 139104127639757) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3375445) (lf 1351717) (lf 1351717)) (node (lf 4362575931) (lf 138554572243056) (lf 4362575931) (lf 4362575931)) (lf 123709085556937)) (node (node (lf 1433759) (lf 9445818464107210014928) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 3391869) (lf 128105521225897) (lf 128105521225897)) (lf 96716463925156082222497824) (lf 12765570287955625000986)) (node (node (lf 18143619768341) (lf 3227907) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 15033491552) (lf 12819243183) (lf 12819243183)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 14832607389) (lf 3506473) (lf 14832607389) (lf 14832607389)) (node (lf 30239992635415) (lf 102266795671606) (lf 30239992635415) (lf 30239992635415)) (lf 981897982156300482) (lf 131407277777095))) (node (node (node (lf 188423) (lf 7584210991) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 3195229) (lf 30239724216359) (lf 30239724216359)) (lf 95509714830349899919622172) (lf 6107586579)) (node (node (lf 3422724115) (lf 16712016057) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 10201636888) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 53332555817037)) (node (node (lf 7969714099905612644488) (lf 3293449) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62126769446953) (lf 12215001142) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489704943750) (lf 1585320401323032608)) (node (node (lf 14966595743) (lf 3522869) (lf 14966595743) (lf 14966595743)) (node (lf 3825655849) (lf 126456320278586) (lf 3825655849) (lf 3825655849)) (lf 14832738507) (lf 136905372803241))) (node (node (node (lf 237585) (lf 1080995317913796814) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3359079) (lf 100617059360931) (lf 100617059360931)) (lf 4362592315) (lf 12617996332616565440534)) (node (node (lf 204821) (lf 17249050813) (lf 204821) (lf 204821)) (node (lf 4094009387) (lf 15033475168) (lf 4094009387) (lf 4094009387)) (lf 6644359235) (lf 123709890977997)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855234388183685070992) (lf 15704662122) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125705) (lf 141302345375905)) (node (node (lf 53330676293657) (lf 3277117) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288604825) (lf 123158724870216) (lf 106115288604825) (lf 106115288604825)) (lf 7449731147) (lf 61030076604459))) (node (node (node (lf 1417373) (lf 132507192107217) (lf 1417373) (lf 1417373)) (node (lf 10920688686960707141640) (lf 3408241) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691405471) (lf 123709622509721)) (node (node (lf 84023517546408279781031942) (lf 141304224751809) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906218149) (lf 10201653272) (lf 15906218149) (lf 15906218149)) (lf 630853) (lf 53332690001999)) (node (node (lf 2214830101) (lf 3178785) (lf 2214830101) (lf 2214830101)) (node (lf 4094058517) (lf 128653061865496) (lf 4094058517) (lf 4094058517)) (lf 58829979639883) (lf 7315677253)) (node (node (lf 8265006124671624741008) (lf 3342663) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 32439015923739) (lf 131956025983066) (lf 32439015923739) (lf 32439015923739)) (lf 53331750412361) (lf 62129722712141))))) (node (node (node (node (node (lf 155655) (lf 8389533805) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3490121) (lf 6644080675) (lf 6644080675)) (node (lf 11584834533905444192282) (lf 131956428636256) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 62128917192781)) (node (node (lf 385041) (lf 141303419363537) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 3359091) (lf 101716168335525) (lf 101716168335525)) (lf 864796144299327662) (lf 123709622395033)) (node (node (lf 118208171548823) (lf 141303956250817) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719399) (lf 12482723847) (lf 3288719399) (lf 3288719399)) (lf 112163609419908) (lf 52232909938767)) (node (node (lf 6241624093) (lf 3424547) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172407341076) (lf 102265856147496) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 12175328519692063694914) (lf 195720318304292))) (node (node (node (lf 1089541) (lf 1135039063399415980) (lf 1089541) (lf 1089541)) (node (lf 3020234789) (lf 3539285) (lf 3020234789) (lf 3020234789)) (lf 4094124061) (lf 8855378520966094717072)) (node (node (lf 139273) (lf 9445818463007429755056) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 3539325) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 122610379350171)) (node (node (lf 10330428896601853558792) (lf 3326211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226791) (lf 16107044871) (lf 12819226791) (lf 12819226791)) (lf 118211393167559) (lf 1004422578034032798)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579116744491030) (lf 123157516910646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755211) (lf 130857454854310))) (node (node (node (lf 1368199) (lf 7449960495) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 3408225) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 186923151409220)) (node (node (lf 82814444134824463330082835) (lf 136904835801273) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816082649251) (lf 12482723845) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 6241869853)) (node (node (lf 1269787) (lf 3293453) (lf 1269787) (lf 1269787)) (node (lf 97318524526761) (lf 13422362641) (lf 97318524526761) (lf 97318524526761)) (lf 12101424440460528091144) (lf 123710025179345)) (node (node (lf 14966579351) (lf 3506487) (lf 14966579351) (lf 14966579351)) (node (lf 4362543145) (lf 109964048269376) (lf 4362543145) (lf 4362543145)) (lf 14832738501) (lf 1080992019110232232))) (node (node (node (lf 630789) (lf 1974385) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 3539303) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4362592287) (lf 122610110881991)) (node (node (lf 1237015) (lf 16980353213) (lf 1237015) (lf 1237015)) (node (lf 4094009381) (lf 16107044869) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 120407194820755) (lf 3424537) (lf 120407194820755) (lf 120407194820755)) (node (lf 483379) (lf 16912449553) (lf 483379) (lf 483379)) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 123705863954589) (lf 3375425) (lf 123705863954589) (lf 123705863954589)) (node (lf 1116998273120780440) (lf 138551887888456) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 14027448519) (lf 131407546245291)))) (node (node (node (node (lf 548899) (lf 68727060930605) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 3260747) (lf 3422904355) (lf 3422904355)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 101553901350691461298487312)) (node (node (lf 9961593105864873607174) (lf 132507057856689) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 3506547) (lf 128104984289447) (lf 128104984289447)) (lf 860289795624386718) (lf 1008925627905540248)) (node (node (lf 118209782145171) (lf 1157563659344150720) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243499) (lf 13422362631) (lf 4228243499) (lf 4228243499)) (lf 47834058006599) (lf 6376054863)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (node (lf 1387141673934684180) (lf 119858042454056) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 120410282221763) (lf 1892455))) (node (node (node (lf 565253) (lf 1957999) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 3473751) (lf 774711505958748292) (lf 774711505958748292)) (lf 4362575917) (lf 745555)) (node (node (lf 1187977) (lf 203416228479026) (lf 1187977) (lf 1187977)) (node (lf 32438613270563) (lf 1089543) (lf 32438613270563) (lf 32438613270563)) (lf 106115691323553) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 3482023) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 16912449543) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 6375596059) (lf 3244337) (lf 6375596059) (lf 6375596059)) (node (lf 104465954168998) (lf 16644489270) (lf 104465954168998) (lf 104465954168998)) (lf 7315529805) (lf 136905372803303))) (node (node (node (lf 79790579942186610048679940) (lf 132507192090855) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 3514795) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1135012671898730668) (lf 1531274456344330260)) (node (node (lf 84672462880915) (lf 208915598770236) (lf 84672462880915) (lf 84672462880915)) (node (lf 837765199746654370) (lf 13422362629) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 8389402717)) (node (node (lf 50031738707987) (lf 3244303) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030849705) (lf 14630469649) (lf 132503030849705) (lf 132503030849705)) (lf 1477224663142137864) (lf 123709890961617)) (node (node (lf 53328528793629) (lf 3309881) (lf 53328528793629) (lf 53328528793629)) (node (lf 11511056563710617518104) (lf 126456722931776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1695823) (lf 61030211084387))) (node (node (node (lf 9887797121271134814212) (lf 1657386792662171696) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3457387) (lf 1384489) (lf 1384489)) (lf 4228341807) (lf 122060287959238)) (node (node (lf 47830836387863) (lf 901214) (lf 47830836387863) (lf 47830836387863)) (node (lf 11611234469) (lf 16912449541) (lf 11611234469) (lf 11611234469)) (lf 4899512387) (lf 1135030266232520860)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691405347) (lf 102264782405656) (lf 3691405347) (lf 3691405347)) (lf 8560226109437932765320) (lf 811075)) (node (node (lf 106113677893785) (lf 3522881) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638710399019) (lf 128657222615126) (lf 34638710399019) (lf 34638710399019)) (lf 14966972619) (lf 130857723322538)))) (node (node (node (node (lf 1597573) (lf 139104396091627) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 3178833) (lf 11476967587) (lf 11476967587)) (node (lf 103366643761306) (lf 16644915306) (lf 103366643761306) (lf 103366643761306)) (lf 123709085573321)) (node (node (lf 1302663) (lf 141303419314353) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 3187075) (lf 101716168319113) (lf 101716168319113)) (lf 35738356228129) (lf 51133398278171)) (node (node (lf 7896026205551489900678) (lf 3187075) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449600047) (lf 14630469639) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 14832378013) (lf 3408169) (lf 14832378013) (lf 14832378013)) (node (lf 34638441930775) (lf 131952670539816) (lf 34638441930775) (lf 34638441930775)) (lf 129206509461699) (lf 1612345298024710182))) (node (node (node (lf 1613957) (lf 62129856897103) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3391835) (lf 1368103) (lf 1368103)) (lf 68723839311901) (lf 5839151171)) (node (node (lf 1204243) (lf 17249018073) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 1089553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 122060489179290)) (node (node (lf 101715631349897) (lf 3178761) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416605737) (lf 11274616849) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 1585320401457348640)) (node (node (lf 10805829787) (lf 3424565) (lf 10805829787) (lf 10805829787)) (node (lf 104465886920854) (lf 117660227125306) (lf 104465886920854) (lf 104465886920854)) (lf 100344827939109294114947140) (lf 136904835915945))) (node (node (node (lf 6198790635083801870468) (lf 132507192058031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 3457381) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 47834326425623)) (node (node (lf 172051) (lf 1711436585126035516) (lf 172051) (lf 172051)) (node (lf 1417261) (lf 14630469637) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 8389369933)) (node (node (lf 10404369013426501148690) (lf 3358995) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132504104607917) (lf 15435874321) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035271) (lf 123709890896033)) (node (node (lf 35736342732825) (lf 3473723) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107875993) (lf 138551351017536) (lf 101717107875993) (lf 101717107875993)) (lf 7449747535) (lf 59930564976683))) (node (node (node (lf 1286277) (lf 1657386792527724592) (lf 1286277) (lf 1286277)) (node (lf 31338833158153) (lf 3285391) (lf 31338833158153) (lf 31338833158153)) (lf 96111964126363120197550110) (lf 122060220711062)) (node (node (lf 47832447049751) (lf 7382745150) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 1105937) (lf 12685025453) (lf 12685025453)) (lf 5167980613) (lf 53332690034775)) (node (node (lf 1946378261) (lf 3326235) (lf 1946378261) (lf 1946378261)) (node (lf 3825623077) (lf 119856968712216) (lf 3825623077) (lf 3825623077)) (lf 1663051) (lf 6913024035)) (node (node (lf 7084274890716363292816) (lf 3162439) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576115755) (lf 123159932829786) (lf 34638576115755) (lf 34638576115755)) (lf 16040845519) (lf 1941613)))) (node (node (node (node (lf 1335443) (lf 139104127639725) (lf 1335443) (lf 1335443)) (node (lf 2751766563) (lf 3391829) (lf 2751766563) (lf 2751766563)) (node (lf 35738222026797) (lf 16913465468) (lf 35738222026797) (lf 35738222026797)) (lf 132505178579145)) (node (node (lf 1695903) (lf 9445818464107210014896) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 3416479) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238779568176) (lf 12765570287955624935450)) (node (node (lf 31338296188951) (lf 3252619) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040468655) (lf 15435874311) (lf 16040468655) (lf 16040468655)) (lf 98531217821735768159698950) (lf 122610245099727)) (node (node (lf 8117414157133615939732) (lf 3522857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 105565330604086) (lf 34638307581975) (lf 34638307581975)) (lf 1053955576194228418) (lf 131407277777063))) (node (node (node (lf 319495) (lf 7449960551) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187757) (lf 6241804357)) (node (node (lf 1812127763) (lf 16711884985) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 11274616837) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 68725987057755)) (node (node (lf 7969822190145161576596) (lf 3178765) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91880723694654925561987088) (lf 12482723857) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646665) (lf 123710025212121)) (node (node (lf 10671579287) (lf 3359031) (lf 10671579287) (lf 10671579287)) (node (lf 3825655833) (lf 128655343566906) (lf 3825655833) (lf 3825655833)) (lf 15906480331) (lf 132506789159081))) (node (node (node (lf 368657) (lf 1080995317913796782) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3408231) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211759) (lf 1540282755446358038)) (node (node (lf 237589) (lf 141304224653533) (lf 237589) (lf 237589)) (node (lf 7315234859) (lf 15435874309) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 139103322218715)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827497320592) (lf 16107044881) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 9445746397716005191888)) (node (node (lf 87045020344130017658339344) (lf 3162431) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184553) (lf 126457259802696) (lf 136902151184553) (lf 136902151184553)) (lf 6375989319) (lf 13355938164705535475786))) (node (node (node (lf 1679517) (lf 132507192107185) (lf 1679517) (lf 1679517)) (node (lf 10920724715757726105608) (lf 3441009) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691372719) (lf 136903762043081)) (node (node (lf 87421443301523) (lf 141304224686305) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 11274616839) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 6510338135)) (node (node (lf 4093911069) (lf 3211553) (lf 4093911069) (lf 4093911069)) (node (lf 3422855189) (lf 131951596797976) (lf 3422855189) (lf 3422855189)) (lf 58829979607107) (lf 7315677221)) (node (node (lf 1335331) (lf 3375433) (lf 1335331) (lf 1335331)) (node (lf 11584834534455804051498) (lf 16644784218) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62127843434569) (lf 62129722712109))))))
set_option maxRecDepth 524288 in
private def p2178986 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x233a681c61b114534062098ac699ff18b43264cfd8846234267dc9b904fe266e497899a99ef22bc4d98aa9150d33be38f85990d6d000e001845701ce2bac6778acb19ee2b0c67cc3d5076133de08f81ab00c62acc016802b00020e6c236815112de245c1c6897d1376078c4988a2519eb00bc0158cf391622bbc678c6cf0ca133be0d5806300022aac22e846302a203f44b88a9912b933b637a88ee99d32a7c54e40038006047c0d5806300022aac67280fd12ba246c4b8815119d2054a675c3d919cd33a6016802b06ce0e344dd8931144a329a673c25b0765329e017802b194d32ce4828cb299cb00b40158365071a0e84671cc3d1365338641a8a530f2a337e4958a5e99bb1bec4794cdb8e4219da66ac67119a31bd44794065905e23c2001c0e700ca000c0788ac3157e08dc5758ca587b20eca4dec59b0d6d264649989bc92470f7c1ac82a88c931124041400380ca047c0d580631566000c0008aab194a03f44ad895d12c2245c48d892312fa25c44c8815102a6092c189830d06ce32dc4d989bb126a24c44e88a2507fe10743244ca595a6019455f8237023e039c1ce8aeb194a1f043de87b7159e2b9c56f876b19aa334456d4cd98c9a335e4988a2499ab00bc01680290c12153c5008cd39256294c3c44cd18cf600bc01680290f12294c4958a010a9614243394ccf8c9a333652b8a831445332e1c68cc9944a331e52789ba998b2804661ca9f143d32966618adf19462b3c017802d005600a41c689b5125628046524cc3805e00b4015876b071a1e24660cc65137132fe3b9883f0f2532ce5738cad906a23c2652ccad0a9532862888792931f1dac3c4449b88ba127a1faca93131d0e1e4588aee80cb019411b811f0356039c0318ab3005a00a40008aab07ea03c45618aeb070e0a0c4cb892b136a32dc5638151194225c41db85cf1236115c4a6808f062a23c21c3c237158632cc183806315660004555849b011e253448d897102a20d9c6528387197b0ffc65dc93513a1126e2e78ca109362b1a650ccbb076d126e2e78cbd1596126c24c8367070e2aa46504cbd956a2ab41ea83b5090211fc0514cbb956a2ab42428483014532e64958a1f0c9932d632d85e111dd0fd6032811f0356039c031802d0052000455583f5158603f44ae895f1236247c4b8894f02a22bac65b89b51256265c65a8282996f0d9c6554cb5846e0d9c5598aab060e023c6528387126a3284659c45709320ed41ea8aca994b0cbc0e6841b093610a45658aef07aa23f42674ca1865e07344e883ff0836126c56583d5194a133a4fdc8ad0c990fd65698065046e047c0d5839d073e090411e8adf07ea2bac6518acf00c62acc0178029000a00045558ca1011e252c4a6894f122e246c48f897d12e227ec0a881530a3e152c4ff8a01126a24ac4e88a1f07fe126c3244ca199422804657c92b136a32ae016802b071932964838ae7107623c264fc931140d269e28c865b0bc61e4a4cec52b0f550fd65698adf156600bc0168029000a2aac141899d1262281c1fa8acf1942152c047851f0e0f253c1feca9313f50fd66518aea80cb06ac1868c9f07ea0ff41fd811f00ca018c559800300022aac4d38153194a32ac5698635195e0e1c49a8a29150e1c1c047894d1236268c15c8cb18ee622ba383c6350e0e146432d4387805a00ac4d98386995f0c3455980031556093c4c7891f129e023c38388f2995b14243d54cab861a0194559800300022aac32980fd12ba257c4b0891b123e248c4d1894f13220ae4047824f108223c2654c5090f2532960d5830d046e047c0788241194a2baa653c62f0c9932965698adf193e0fd41fe8ab3005e00b40158029000a2aac6518acf194e023c4a7891f13f6147c652854a8c93078c479802f00561cb434c8648994f00b40158ca1194b280449589b5070d328601780291949269e18680651566000c555897112ea246c491894d12ba26344d3808f057208dc08f802f005a00ac0148387136626d449a892b14ba280465080f104822b4c56f8aeb19462b3c652c54b0ba6153a651c52b0f6a1eaa650c00300022aac07e824f0a321dcc4208792993f019403180030002054415b8c9d92ea326e53b89a699330d9c2148388992f0d941de8241071a1e5c64ac9b319272aa452e4c9189f61e22647c76b0f0d323631788ae98fb17d463e4c8b859a1fd2644c76d0ff21f82643c2550f6e1eaa642c84f0fe9320e3b688010fbd32063b68801186a1f7c63fca9b14d32aa45344c7d8656028a63dc76d0fc531e62df86b498ef0af420a4c7581ee03d46364c7381ba2de2638c3a10f2a31be4e28a639506298a636c247049230ae615801098d7056c2094c6982d61ac2633c47d082531964978a5698c708a45c84c6181e20e8a62fc2410741317632f864b18ab31545144c5b925626d41c54c599236035c62bc9190021315649a8a1c987f00441158c3e98a71b8c0414c51888e30ea627c7ef0fea0bfc2df8082989b0c9c10d4c4b929a3126037894192362502623c8310f29245648a8010988b166c3f94c4381be31060088c3f80de245454b893e987b2aa44df4c3b903e20740414c3988da23c261bc807186b10cc4674c338a5619ba618c4fb17b930be2908c2d8b2a13a2615c08f12322a644a64c29929a023a613c8cd184b24b45504c2389ca1fb2610c1090ce5) (ReplayFast.packedGroup 6 0xbc014868b0d121a0c5678adb15a624ac6834ce5877223244588aef00022aec3418ad30d122b6c6848acb0772039c69e8429158e2acc56183971add32ce1c38aeb1ace0ee407383bb078e2b0c55f8ce519662b4a684c4331a7932ce45883b107662bbc22b825b08662b7c69e8cb315b533960008abb01ce2ad455686831a850e1e5758ce500022aec6b08ad31a120e1c69a8aca9a0b22c4577802f005a341269ac0e7005a00ac4588d0715de289449889bb071a32641b28ac715662b0a1c3cd091a8e0e1a495ca1f144624ac4978a0114ae34d42a74d47805e00b401588b115de10cc6a38390870f23241c3868915b534261ed8ac306ca34226b0c0011576039c017802d00561a0c6bc8d4511922b0c458836515de0e346a3c9b9125e295c682cd470f1a201c5734ce595d6039c6728d6315b6242447d890515962bbc5738d611a09358e1c38acb11fa241c6b14d53954223321c3cd53070d35fe54f899699cb000455d83db07c20f8c4618ac315962afc2318ce511e208dc120882f0f4e2b7a6bec6ff1aed354e21986cf1aa534d66a38d349af72aa45284d53805a00ac6a94d7980022aec34180e707b60f845618acb0ce21bd46bbc46311e535d654a8a2c9ae7315432d4d71955228a26b7c6891a3a2b6a6b5cc9314a1351e3d78d6a8003000457549e1811e11dc4a88a7713c134e63b98cf58a261e4a4adc95b152e25f2678c5d51a7133ae1a684c493a300bc0158cf092ab290c494c08f12522552000c0e7000233ac0788ac319ea0ee41e48acb15662b1c6a3893513a222c41b383b115de115c6b6c4290801356e52e8aa913fd33d667580f101ce33d2685c6350dee1a7267acac319ea2b2c1ea8ab3158e0d9c684cd09195533d6016802b1a1533ce22b83b099d72b4c0738cf31ab619ec56d8cf514460efc1e5892f15862afc52b8ceb1ad733e456f4d5b877235141df8ac29a7f34fc3284d33943e2a7c5234cf395a6356c699867b15b633cc565802d005600a445888bf19ea2bbc50f8a21144a1b3c495892d1262259455089bb025623446558c99039a106c1b28ac7099211e45614d57936e100449689d49a672b4c073802d005635ac5658d5715860d941c689bb126228946998cf515b535ae0738ad3005a00ac6b58cf3805e00ac01481dd025625944958a1f19e535ae56d88b11a662bbc5128433126226ec1c84d6188ae118c1d88ac29ab700bc0158d5b1596242447e890715b62bbc6b08ae69ab7356c22b80e708c62b0c6b4c8b90761356e6ad8d679596242447e890715b6358e5778d6315cd359637a86769ac700bc0158d618d9e1944510892d1abf2a846aec8071199356e56980e7005e00ac0148d5b0cf619fc56d8acf03ba04ac4b2896712d224ac496892f143e292450286510d9e2bbc47c8ae70c121cec2a386f50a1219da6adcad319ab039c66a4d5982d610624cfc933133d355e1ea8d449aab21244774999952a26626a9c3911a5b35444684d0194a21e22000c00115d533e6017802d131d001641088a6800720846964001800600140788ac301ce000422b8d0119f22b2a6a8cc25136d340622b8147079232dc20d83f11a0134f63678d3d1a0d353e6128a208003039c0d58003000a03c4561800107720f245658ab3158e351c49a8a8707960d9c55f83b304b618b456f876b115d353641a8d4b8ed61e4a6a4c76b0f2d351e50e8d0687e71dac41a8794800300a4015812b196e259449589b5005a000456583d515662b1c1f9838c956711e41d8406384b61e9a000c029005604ac4b3892d13d612940318ab300022aac47988f10e1e1c24185894c92e3212c478439d8a561e92002c06303560004555839d072603f44ae891b12e2054400180e7000a115c1f88cb707720ec265bc02d005600a40958391123f34344b2400595d6018c0d5800115560e741c980fd12ba246c4b8815302a2257c48f894f14162b4c00180e7005e00ac65b83b91a8a19ec56d86bb0c5e194450e8a1f126a24ac51a8a4700ce2acc0028aab0df61a6c39a85d1011e160c42388f69a8b2ad45568d438ce219cc1d983b1039217cc6a0c327014534fe510873d125a292269eca2511a224c45524cb7805600a40958965125626d465b4caf9a1a27a21cec003005600a4561839d072e0e6c6574d3b8e7634e62eb88ee93b7276c21e4d0d953e26d21cec003005600a46868399073a32be0958caf12c934de33c86709a6b18245734d33994e2b5c698c7150ce134be5008a53953e294a696c823010534ae61e89949a1b000c686496b949e25aa686c3bf005e00ac014812b12c6259449a892b137e287c6864d298a5619d2693c41b0825349641f879a9a4726fc55489e692df2a5c4b74d1b8392123268ac8f30bc623c2686c9fb074125360478153129a047e54c8970800706ac073811f000603c46868d1515b6346c690c4571a39347e4038c8e9a3b1bfc4794d1b95962b0c67c8aea9a33110c2094d15839a018c55980010e52078c4be891712de054c68a87091a2f115c4794d1595962b0c016802b15d60f5448484c9083634241c84d13907623ba688c35909991ace38b85990d65343e1ec83b09a1b000c08f802d00562bac685c8b115de342421983909a1326ec4988a251a0d3416016802b08660e444da8d05136d341e017802b19fd3416495892d13d22a84478849f10d2)) (q (ReplayFast.packedGroup 6 0x2d9439f86b91d8e1ca433d8d8f1cd2242459a8b45116a10cc06e83c91b822a8454a89b7072238fc10e8e0316713b1e03880750de5397e3b58e5e9d8b201c6a68e791199280e54a8a029d871d9c3794ec18ee620fc7274ebf9542270c1d14d05905e34124e4c9f113913af601080cd1c2d3aee22b84ca9d7311b41d14eb7804214c408986769b8f1dac4038dc69d6b20bc3f74eb389f61942758c3dd09892a7654f8a9c9d5f14243374ead8a263aae32d87931d53298c5174ea7816a02cc417883f1146205c5ae4ea5816a02cc3fb88011142213c5ae4ea384aa1e9a750c457075d2a7654e88cc9d3f2a0c5404e9d8a26331e3048544944b2894663838a9d3711744784e9980e201d45b288b10de13a5e3fc8e8e9d2b03c41e18e3708c63a4e71283a29d2330f450e4e8f8eda1e1a746c3a318ea0e824a7c94f011d3a2e41788a29d1311b44794a4d949e2932743c7fb11993a16010816b1c2d31fe63f87e09d0739f439b4e8187aa133273fc42911a139f66b88a449cf708641684e7999262a6a73bc8d1045239d65538991071139ce5548a7a9ce3218c3f64b4188f22d02737c4331cdb1cdc4688e6b99d2291a734c0b1015e0424733c3db0285399641887730f25398e1b283889af708a464749bf9af626fa730cd671145397e11487889cbb02d405988f90f5e229272dcd670fd9396641a88ee9caf1fdc3c24e558c8e324c50e47078e0e023a729c0b5015e14ac3da867f0ae5394606e838c9c9f09043ca4e4d8c121cca39fcdd90e7d392e1b28e49848222bc3ca8cdf99be2a224e1ca951385298654a8a609c8f08a41c48cc11921390608483d3028524c608481428e7f1cfc03a80710de61c54378473f812a0244392873f126138965188c5d949e271a514ca2b153e2a2249ac62d0a2613ec32d8c550c8d24c65b28b4d015e3174058893102862cd431686f50d7203747108a1d126a28a471b8e25167924c662e8b4d0dea1ae405880af0772390459a813d07c60f840688b39168a24c471f4e45871a24c64dd8931144a3882721cd731c4139061dc862d01ba388450e8a25126a24c451489bb1c6e2cf41ea83d9168a2ce471fc8b116d210cc114839098bb2d9435c86f501ce2d343168e3f166a037462e4e3f816202bc0388ab91c7e04041ed80e3028938fe0738b4d0c5a02c4057809115f22cf408c8365019205141dc83e1168a37c44e38e3d926228c432f4e3b98aa197a71cc8a516c138de078865e9c6b15cc5a44e33943a03c449a8a290cbd38a6714838a9c630cf44374e2f89f6191a716c62d0c8d38ae05980af07b2368a714cd711365389e41988ee9c4b345c1d84e238dfe1cca710c62d0c95387e0e9873a9c3b09843d64e1b84c21eaa70cc59f0d59385e2cf86b693df117466e4933926627ba70ac59f0d69384e4198e0e9c2320bc707c6ff11dd383631686cf0c96353c46a4e0b984a37ca704c463074130966128a549c0f18244364e058c1221da701c0b3015e0f641554e0189f21e126ffc6f50d5937f640088d49bf711641d14df98d9e23326fbc6310c6631026fac9bf1552258a6f9c801119d37c623183a29bdf0db44574ded905e1e926f5c76d1bd31fe43c245438cc2150c09349199532246262bc1d90249246e48d84f518ad312e625808e9bcf03c43304de586ca0e8a6f1c7e30fc216a42c04de1907e24ba6efc0d9071533fe06e8cfe9bbb20fc3ca4ddb883a1282496c92d1bb322c45b24dd78ff2371a6eac7b90f49374e12d83b6927f24fc0374dd18dea1d926e7c229192136de22b88f0925b36dc5aa8b690d9e2d743b6880116ca2334550892d144229546e78dc71691373e33f868b169a2cd46e6c62d1b9703743254db79b6e22dc5b24dc988ae10426e3c4fb0f09371627d862d01ba245e6678784922b245c48a4db79b6e02d405887650dea2d74059807500e623bc417883316c220ac4514dc38a26196a6dbc07500e21bcc394873f0ea236dc5b24c27984e28826dbc07500e2363c3168db69b8310cc4684dbf86ce36f606e838a9b7713ec6dcc785184e29526dbcb5d0d7222c43798b690d0a20043b68b491b6b13ec6d9c7851b6333343234daf811e21344a98a4114f136b615882b50d3a1a6c0a5814f0afe15ec6204dab99821e1a504ca971411114627285bb0a09113e228807d089d36a63b5876d1822213c60b4da7871a0e3c1dc841b099d36961e88da384b60aa2324c44b0c91368642b8d9f84be1e9a6cec3d1075d366e0f986e90ec534d62998d349b33172c04186e91055365e2988d970f4a19dc42b88550222028a6cbc0230a621e943d5885704c936566ca8bdd0cf62f626cac67f0d0a2faa6c9c5c70a09364642b88a49b1f02c405a8b4d16aa19ec3b34d8d879601340954d8b8df62ffa6c4c6710aaa19da6c3c1b9038a132a629c6e518a536162f885e51149360e1ee8d8183ea050a6bfc6870ecd35e629487a4936b35fc4da4d6f8dea359e41788ee9ac71ecc4534d6186b2131a6a3c8a7063e22726a2ca470e6d350e12983b2940b2a0c5024d3d8e36149c33a4d3590aa1e92684c52b0ce5341611b87ac99cb11b468e4cb390022b8a52bc82f125f118c4784387846e1e9a000caeb070e32cc000492b906a23da000cce51a0a295c4978a230002341c569400181ce33940008abb12560ee46a2867115861bd41cb88f29257) (ReplayFast.packedGroup 6 0x25ec0c440c792b2031a4a4c957018d023e4a9808e928b2544047406f929201ba4a1c94300dd249e4a2806e8023249c0084925924a0042490c9210021247648e80109f171db46464ec9900e3b22768c76b1da1365e00e8d9698eb00f463a4c6d807e31b2776c0491dd93ade00e8eb69c7f0f1c71f4d258ee63492797c3e31e5d3bae0248eea9e430f8c7904ee787a63b9a6cdc9031b3503ee01e80fa868702ac1a1434181560d021a2c0ab0689077e05481de83c702a40f141e18152078219fc0ab067d03f601e80fc81f300f407c424d807e0932125c03f0495093e01f824e8a37010428d451f8082147a28ec0410a39182e056860a80a300a4028404f8052013a307c0ad0c1d1836056860c80a700a40294f2b85de3caa7c4c0b31f113b8e05a8ee29cd31a0c7344e2b8f6e38aa6c9c0371b2518ae05a862a8a7b012429e4535809214d229cc0490a7114ee024853a8a6f012429b4503806e140a02dc04300b5189605a86248c5302d43144627816a189a071c03301c50d76059835c86b702cc1ad436181660d821b1c0b306c507de05881f683fb02c40fe40578086015a02cc04300b107e605881f898fb012463e4113808a044a08ac0450229045e022811684d7011c1354265808e099208cc0450231039601980e486bf02cc1af4235806a08d20fdc0b103f509a6023826884db011c1364267808e099a282c0370a09140601b85008a0f00dc2834233806a08ca118c035046108be01a822e9e1f02c47874f2d80663cb2769c5bb1da5114601b84509f130bb41af4f8783ba0f242504f85833a1bcc7c1c08108a93e0602a81429eff14cc3d64cb18eca1d7c0fa869095132a7c5448cb09efb07bc2674f7b8bee17a44524f79913e17ac4534f778b3221643f64f758b3217e27b9c3bf18c129be5418a6e9ee314ac33b4f6f864a10427b6c47311e13dae02a81449ed31fa435a4f6782d2104a4dbca95136d29ae54f8a6a9ecb062c2644f638386104a7b0c6210ec93d7e06981249ebb206440d80829eb70b14208494b9296023a7acc2f305a13d5e37a85fb0e753d5636a8f53887623427a8c317062a0e827a7c4751e9b1c144794f4b81b210ec1c54f49830a0e2a4a3c06f1482251a7a3c7090c6a196a7a2c8a90f093d0e3fd88ce8eb71d6c4534f41913e17144524a8195022a0c5254f3f837a133279ecce914550e7e1cf81249e773c0c4364f3983e6132a6eac52b1ba9246648c80109acb35944774f37867e2506037894113593cd616584109e67106c2084f31906a383a516ca95145a197a797c7c10d162322796c0cb031a038a795c21704653ca602a813a9e4f08642084f25905e3c8e28487a49e43015434581429e3f1afc4664f1d848e1ddc3ca4f1b8f8219fc4644f198df63c5e41f88ee9e2b1bec4774f13859a1042788c5230ce539ce2848e729e1f06dc0c581f89e1b073439d4f0b8316104a739c5fb0ad929767398a5c9e131f044644f079216188c4524f0590de3c0e4678ce914f93c0620c8411031e313a413c08f129624da412c8250102209a4fbca9713ed3bfe12d83ae9dfb096c6ce4efb86da11b42004ef9987223c477bc45d173d3bd613083b6891301fc03e8828890f122404e84869de72a8452486d511a205fc39b4ef188ea3bbe38888f289372e446038bbb067a126a776c5350bce17d44504eeb890a31f2774c6e70dd2020a14bc299052e15d2226c07f01021132773c481020a0ec2772cbbf08462f42771c5c50c4936d63b58db49dc30f041b68459074136ce3178db29dbf2a244574edd89f62f6a638c77318e134be697854a9a83011c6a04edb976a2ee4717c62f1c5d3b661b383651739323627d8c8d0f0a31945464ed584523b546bd4ed7838a19da6f7c76b0eda3032514cdef145238da66fc513115e337c3c9494b952e252a76accc107113b4e272859e9da31e4c6b587849d9f22bc514865a998b14246624ecd8ea22d9274cc08f01f2254453b89609c730d9c1c44e358c8e33343c44cc581ce198257ccea90cb5287e27d8545198a191a08ec11d1c4124b640088cc8ea331744968b590e7e02d4057807100ea1ae44588b690de6287c3a888b5120a2d8476285090a2638d250fc76b016a02cc058876711761a243428b35169203742898e21143a2aa452e87931a9a20bc71c492d80e201d449688b10de524b650f80b5015e2ae403a892d16921a142b985750a4a1412496cc5d125a3a6436f8b690c5a287c32980b5016601cc57c809500ea1ae429f8ecd109e2d84761c8071d85288654a8a209d9b1e9429a859b0fda20b448288a4943f317435c87af0f6a2d845a48a1f16d23b2e403862d1d8713ec613cc270c8d2d764368a9d14f9287e3da8b490f5e317474c86b90dbe2d5431684fb0c8e287c54f8a4716c21bfc726492d98ba1ae45ae892d0f5e1ed45b08b490eda1fe43168db4925b24b4038807511623b0c76589050de53b0e39f80b5016201c403a8ec29d972d744588b6916c21fec03a80710d721bcc466890915462d145418833150223c42318b3d1c5638c459c4ec9919a363e612878694ab2a5452a4c5d96ca22c46c74967952a259a503cc5d140d363e6c78b65169a01c403a867b0de5363e39f8b4d16ca19c40738d8f167a2da405a80b100e201d435c86f30ece24245a28ec788c6380e1b28dc107763afa6c7cb69169a))) (q (q (ReplayFast.packedGroup 6 0x3fde69986469feb3e6c7e14ff3867a0f1c24f4ff18bea14d27f7c5e70c49256e1f6895a9fdb11c42378c4a9fd7039c1d84fcd829e3102383c04108de23bc2f087070a39391605680a90e75256e4ad84571c892d465a8801d0032006c51b4edb86ce2852722cfc511e5256e7228fc512b62eec5638b07167e2ee45db86bb0c5e3fac66189f51db6191c710869d0d3614fc27a80df01ae3fb46b88a4511e623bc39b81a70bba0c5c7e681509fdb196c32f8fe9035628540a88369123a25ca7f5cbbb177218bc35d8b3f160e28ac523865b0cbe1ccc39b88f311de174c0d28317125225144fe8a1b12ea3fb434e8a3914423b6c3238feb0a7e13f441a860c9fdb069405f817502a13fae5dc862f17761aec76d86470a7e13d428e4fe98ed61dc47f14fe588de3a627eec95f129d256e7ee895b1fbf22c45cd495b9f8a3f7c4ad8fd79162302a4adc62f06ce1aec7f28a2b148e196c32f87330e6e174c00081a51fae0ef41e383cb12b61a7451c8a211fc2261a4adc1a50296053c0ef895b01f13f5e05685d3008208a43178fe90ede1dc47f08a1d144e27c44c8869d0d3638e40a5814f0b463f5a7f0c7710ede1dac02086471c4213ec06b8fe09fd302b4114862f06ce261c4c488af1472335c4c8869d0d3638845728e390296168c06e84251fcf077c49389829fcb1aec3178367198634344fa8a15194e191c7108ae50d3a1a6c3b5876f0ee21db427d84fd01be037406b814d1fc6196c6b88a450e661cdc2e88a0f83be160c50789829fc701042ec8fe18a3a00444fe4fdf91622fd27eec8b118013f6e1b38cc31a1a28541c68e390ede1dc406f80d7084a245449f8fd98d9a3f1e27e86469c8b3f146048b9917fe307c5f98bc31f9e2f541b386bb04522d8c5958b6515da2bac7d78fc707720f4c5c080dd1c893f2e3b78fca9faf10946204fd592fa077a7e3cfcf06ce18bc35d822911e623bc238846f1f8e0f2c7e98a49148e28846ba898713ea192c32d876f0ee21a7405d85e118553f4e31786bb0e661cdc67889451306077c0ba817d0d3a192c7e8ca2114713f1e4798fd11492291c4db89f51f8e38e27e8c8f308de11c41b387330e6e33c40e68c290992282c20d86491c7216844d989f1130a1a6c3b7876d0b053f3e22e88f29f9b047c6144fcb8ee230aa7e4ca0b0b053f1e1f8869c95cb10745724fc59f8a2fdc3848bea9f8b1bec37f8be89f870db41d04fc198121afc5ff4fbf8bd217cc2b94fbd859a3c027ddcaeb18122cac5b18c1b17021cdc39981d903a63ee6303860118953ede4008baa9f6b06f40fc4fb3864a0ca410d4fb184be1eb27d7cbaf1d122f0a7d6cdf3182d3eae1668f5d0fdd3ea67ae87ec9f4f02842f787f515620b3a7d2c7b10f493e8e02480450ce5045e0e381169f432dbc7448b6c9f3f17cc29e4ddd8ee637727cec1130ce53e3e77b8f8e9f3711742368b9e9def23cc7448ef69f332eb47138baa9f2f20c43ef4f95838605b27c9cdef1f2320043c24f8f976635dc5ce4f8d8eda1e127c4c80710023052795c09d0e493b7e04d80970e493466440888b0fd92cc60e38114965b02bc02d4b2996522e141e18b6a96530f341e08b6c964b2bb45b280829643007c19082cf00e6006258ecb7701e22e9258cc10f07612c561ae82f916230bb43f74b0d8852201c57b8b099aa2233a582c07f02d92c0602480470f59195e32b83a495fb1fb4558882c845f085c1174af784523262572c367078e08a41c44ad988b20f0424f4ab98b3613a2558c7ed05e61fd2556c1dd079a129a117c2ef045d2aa6691849e953f089c647402595d20092549cad515252a465668a90951f2b145474a8d95e22a32545cadd15152a1e5768a8695072b945414a7795a229da527cabd149d29065708a40947b2b0451e4a3b959228ea51bcad9146d2a6623c8d1881472ae40514a35956e28d2021c031008500e6557803893cb009c4f24a97806a3caa54ac3191f11016e018805a80af00c402b405980620162028c0a700a1013e053804e80a7029c029405180760142027c03b009d014e01d805281472ac4051401d803a028a00dc01b0145006600c80a2804b2ca40124a93962a0092548cb0d00492a3e5828024951b2cc40124a8b963a0092543cb2d00492a0e592802494ef2c440124a4f95fa0092520cb21004928f6580802494772c240124a379632009251acaf70049026604c8024812f025c012404980920092023c0470049010e0218024807300e401249e5955a009204dc09b00490116022802480df2794037401193ca00424bbc9e512ed023e520808e924b29044924a119482284249eca411279251653b8944924f29dc493492194ee2482507ca77141d2476549891c92bf2a4c4af493b952624ea518ca991479282e54c8a0a93472a644d149df952e277a4d0ca971341261e54a898692f32a544bc4959952a256250aca9f1dbd138654f84e083132a7c0c449f5953e28da4e9ca9f13a52616554898492a72aa44a94949955225224f8caa91469255e4f88956818f27c406349d993e227624b6c9f112d916de52785b693e7293c51d498b949e28c2109ca83042522be54888ae93132a3c4574987951622ba4c2ca87115d25ee54688ae8b6f28542db44e193e613824bcc9f509c1084e4c4821292b3261c10949579316084a4a9c985042506264bc818892a3) (ReplayFast.packedGroup 6 0x3f6c515865ea04f1a545cd8c1f084e0f845b48aef16ce2cbc1b388a90c5a18c43198bf50d06232484e909f1762421c52889b3204d421e61e8cbb074223cc4788f4f04721c0c843509f9dce0424338867307620ecc38f87a108fe006c133509d88ae11b48008bb08427084c4ad509b883a3e1a84cc985212f29443c342139162084c5cc4fa782123422109c213077222c41de83c707962f547d38baf1702425c4794d098d02342284bcb6515da1bd437f8e1717e611fc24081090cee31f447883b3212a3044133883f0036086460b85990fe94256130853320a13e9e5c08b6515da2ebc1b383ed08ae385c477882f1dce0ec41d780e7021204045f9862d0cbe28ac50a876d0ed6305c608826104c60114828859b1f4e1fb447186aca11318b47f5865ea08f24a44a789fd12be03e406b851d205b13ec3264e178dfe40045f942139162385c1098b989c77029c05582828427084c22b847108da11bc5d78b6515da08a484a88ef105e38ec6aa883b108a304460d8c17102e1fb42c9864911d61b94629904706ae03941e984c69c7708a484a88ef16c62cac57583670d2a252c047894f1852264c53c895f1c7626e44d989bb18ca266c6b88cd712d62934816862d0cb626147f0908b207d40b665d8b63165630a408f808f14f2264c4a78baf15d60d9c5f9902d211201a4212908b0c6218cc0a9891d211b0abc202508b930a1db43b8876b049e213419c827aa113252c50b8937185240fc840908d21221ccc03580510c1a21ac1414e3b975e2d8c575836720ae3ffc1c69089211624fc06b80dd17e613f407c862d1c7638b284acbaf16c62cac5b28aed15d60d9c37a87030dfe023c5f98993211626e44d989bb18ca266c65d8cd712d6400c5c0908d05ae109462986b1028e101416c82af05be35ec849c24f04f5423606e894f12be30a481f90812056076431980fd0249422e1b3838d205b0374816507d87462eba109c22911e623c468e86f50e061c145b28aed06ce422c84689b31976084c16b842518a6100462bc1470d61084e84689b918ca26ec66b909117ca25ac4d98cbb187a2fcc5b18b2b15d60d9c34a90930fee35ec608852b20fa19bc33b864b0d02039c45486310c662e0462b8212a12720bc5b18b2b15d60d9c34a907d0c9622a431886330426109c1ff82ad06221fbc4a78c17056a2472109d08106220c541099086a0fb2fcc5b18b2b01ae03745c08fdd0d0241f2848c4fb0c8e22a4648508d97e62d8c5958aeb06ce415c7ff838d01ae03745c0908d132e27045008fdd175e042433886770d0214245f284fb0a8a180c6248c29211f0c2c18a827aa11b2d8c5958aeb14a640ec7ed508b96c62cac57583670d721b4436686b1028e42244d98cbb0802101c21283111895422635c8b6316562bac7ff8e39207e106c61488eb108e20f460b88171835421e490891d12ea253c0a98311080d4216328902909fa24fa841c41b028e1002840c94b185224fc81f84fd0ca1385e4588e1717a913c631884f10c8d385e4588b9920f21bfc38187050dea1a541b3845d083a23c47c390810fee2b9476a8b8117e641ec5d789b31a1a30440848cbb13d219dc20090070a6214cc0a388171042385a840c36708ba10747c3869511622e64478882f20f21bfc38187050dea420471c89b31a1a32ec4f4840107fe128424f814702ea0c44054832f067a0cdc60d8aeb16562e045f9907b1146252c5d7893f0d6e04242d085e51b121892840c8b120ff08a45cc507b86ce2cac5b1907b136630f465d83a31fba02fc200507b86ce415c1c580d716562d8c7ee907b13813f761d18f511fba03ea83ed011175d41ee4e98401129a0ffa83cc8f320ef11745ea507599e21cca839d061057141c606b864c9cd32cf459a8e69169941be27d878ca0db20d45e7506b97a220cc5e9506987c20f545b65067846e3772832c67f0ae9418e437886d06663ee2830c6310ef2261a7c3c0dd1f0e417e657838aa0bb0b0c3f7505b8c5a197a82cc62d130d415e1b3842720ab037c1c55053837a132a828c01d0032011a827c11f13460ae4202904d8176054a825c04d0a9d4126404860710d9406e114876b1af6212c80d504791c6314c3f687ef0d5216642cd82ed057e0b0c58080191b0e033a822c2290f19410e60e883518252536188894c9faf17bc769495b92b63f5c6044fc78d863f1a820c52b0f6240be42787a49faf256c7eb5023906630e27edc2291fb5256e4ad902f204540fe36886cd18913ffe1b38ffea07b0e3481dc8a90c861e22817d02f1802307c37d88f31d12115c22e83f117622f5c5c183d5200140be81786fb206140e641a8c38a06f25b45335035940a25a2819cce315c940be817903191622ffa817c8f308ba115c1f688b11f5e2f541f8902da0062e021f8c6bb0c5e0d9c1e580dd1b96287451389f113221a741f8838aa0570f2c665c0dd1996372a814c6310c662452813c7890c860e32812ce4d16fd408e5cd88b117314086084813ea03f03745b5501d8c7a247280dc789185216cc6245019902a01bc53a501789a6147a80acb57163e312a809c5f31dce1c8a808c1090ce1403e31d8a14a01b077c39e500b847e08ec61546bd8d7a40263018732a00f2e647f98c1aa00b0cf424f500387a6400608483b09fff10947fec22507113fee14182810402093a7fcca09127d)) (q (ReplayFast.packedGroup 6 0x8940a990f381ae0e3a878cd1521d30d9c2148945129625d48748e7f119e1b5c36c893f21df3ffc16f8cbd997a26ca874c36715422a6c4db8cbb209a100285dc36708521b3c73f8a9b197610041ff88f111e60c4485d90e2a1bf439c5e450bb8d9e39fc54d88f30e061c14478842906ce32ec1ff831108022a945268aa1136e2884674869513a242dc85d8b3715fe2514614897502a6037c1c7864b04063c3285dca21216e23cc38187050dea23c41888d1d136e1a541b390bb077a0f1c1e590e916662bec86f50e99cd242dc34a90e916062cec4a2897502a643b611490eb81be0e3a874d0b70d2a43948738b4b21bf2514614897521bd439e3419010a1cb2c2c84f8b12a177288485b88f30e0a1bd447883111a3a26dc34a83671c72415c7ff838b209a087c06e897312ea42ec85e8c9b0d060ae466a867120c20424581891ca1c71c0c3828b9921c31a54870504d86ce415c826838aa1c31b3c73f8aa1136e28841b3842913a22cac5b18c29023e42dc86fc15321bb037c86bc38f0c96433610f8f0ca16f18cc06b864aa163084c22b847108da11bc22e90b721622d545c88ba7179a43341e58b79213e435a86cca6312f5435e5f5862d16f22f345d383d516a62b6c58d8367085208a486b86b90dae1b6486c8aa1136e35d44c3838f0ee21dbc06b891912ba30a407c90db8e1e197a86ccb79179a0f545aa8add16a62b6c58d88cf1be6204c602893f1296173c1d883af1dce040439286ad0b36011412e801aa1af08a41b38e7f15422954510898721221dac5ee8c0321ab1a2c869c7b5119143463b58e46a19b2f345c88367085243345bc80dd071626cc4dd899119ae2a9c73f88cf0dae1b64868862d130a1df432650d188520d9c1c589bb12d62f341ea8b5315b62c344098c07189225fc0f18d8d17ba3654867c7bb119143365c88b5516a62b6c58d842915ee26cc4c88d71154e39fc46786d70db2204c49f894b213e2fac3168cb58e1e32d2865c5e10cb5431e3878d54a1631174237846d08e210a43678e7f15422a9451089b7149a42c486389cb95fe2afc59b836720ea252c61489cb079e03746e5838f2193088c78650c795fe2afc59b846f08e20d9c71c90570716035c111822b216542c63678e7f154a293455089b708ba11bc2388367085242c4114838f01ae2b2c5858b4314aa41d486350c59026204462050b1a1860f2c3678e7f154a293455089b714422954237847106ce10a44e8907521622ccc57d8c2904520e3c06b90c4a1632a945269075154235d44db846f08da11c41b38229071e035c85886ff0c5a197c722803d1fc942c67348aa114aa42c45898b4b218f30a4862d0a32076261a858caa114aa2a6c84f8b03167642c461450c38d9e430673f8aa1217f26dc57b50bd96262d2c85950bb96662bec85950b7973242dc60450b98572101285bc45d08de11b4238845711960fb43678e7f154a293485a83b907962cac5b18bd5175e2e0470b85d78e6e23bc39981cd0bae1324266894b05ee25f4229817303bd385e22b8e16a16b1b3c73f8aa5149a2a844db8a2108de11c41b384291c72415c7ff8cab0716087c06b8b2b16c642ce85490758e0641d2854c94b215230a2858d03b214942be27d854aa15b1ec41ce50ab8ed63242854c93f09e22462853c52b0f59429685189850f120dcc48d50a38ee21dbc48c495b8dfe416a109c21312b6302a69dc83f1809290e1e3841d08ba0d9c4d989bb1a1a32ec66b89e908020ffc47888f30942127c0d783110bc605d419b894b185224a44be893f023e290c0f081530e26037431c8e210b6219324adc8b1181109e660388331809084e1b3895b04262e6c69d8b83079609e45eb845d213509e61148278a14340fc6e58f0d8c6218cc48c427981ba0d9c1e58695183e09e41c589bb12d626cc65d89b913362d9c5978f0d08020ffc68e88f311e206bc1888bf50dea1c0c614811f214236340928be701ce19fc33850a1835e076439681530c6640aa84ec0bf01f93c361e5845708da2ec41ea83af076208dc0738125039a1334197827a8e6326ec4b58cd71372281463280dd009a13ec8488d8d0e62153a13cc229084a109c20d80dd07962bbc5b38b2f06ce0e344dc89bb1336335c5268f0d1a3a23cc4788bf50e0a1c0c4179081109620f418583151826307413c87af009a0e745f34f0d95de2d9c597845708e211b42378bb121020f543818cf11e1a13227edc219059d34ee5cd8b691fb60ee41de83c71762307c5eb8d3b213e3b9c5fa82290dfe34743168b6915de2bc45b38b2f06ce115c238846f075e0ec4073865f1456343450a838f0ee21dac3b780d71232304c84e8c289fcb11c47f24d3b97363f6c60f83bd17620f1c5eb83b916d22bbc5b38b2f0836109c2128383213e2fd469d8d1ca13b098c843c2610b9e414269dc62d0dfe115c238846f09920ec40e680e70cbe28ac6b88cc3148a34ec8404fdb97360d9c60f8fdb17ae117457290279a1a34744798bf50dea1a0c3388cd502122ec27edcb9b0452409c7ed8e38a04f2e6c60f83e106ce34348138bf50c5a421c68e502787c22da4341909d213e33545d84fdb9736307c1f08b6915de2d9c5978367204e421c68e8bf50d06427c5d88fdb19ab270466a83a2a13f0f84341909f1191421e5778b67165e115c236909d17622fd41d886ff01ce) (ReplayFast.packedGroup 6 0x1bfc3818705183e2bac5958baf08da0ef461c907b083a10945ea903f120230a441e8c1aa09b1cb437f86f50d720d9c5c08bf302121ac433881471e5a1a04596911d209a2f5420e84011976279c1e384a0a09b04241e9813b205712cc8004277840e0fb413b8faf173240ac1e587030e0a0d9c06e9119183e2bac5958baf08da413461c502b96c61bfc38187050d2a0d9c60f8aeb16562ebc23683bd187241ec20e8427084a2f544808c1b107a252c7dc897d03be3eee39e8a491442270c85b8fdc84ef1a541038277211a2e641e588f308ba11bc23888ef06ce037488c8c1f15d62cac5ea8901183620ec861811f1f7610941128fff205626cc3198f0d19760abc202806902a53eee5958aeb0796037488c811b1f76292451089b72142087c1c6508da11a2e626efc367084e377a846c3cb0e061c141b380dd223242744788c1f15d62cac826d08117aa240460d883d209a28844db90b71ffe415c1c6821f215142061b3909aa09b1bd41e580dd22322bac5768b651656275438287031852423441783671066305c8408173084e30ec82683fea1032cac1e580dd22322bac1b38229071a26ec66b9080a23302b405480a70e7a04ac4b38a48a13b117406e83cb0e060d9c60f8aeb16562f5486189011836427451089b71b9643341c6509d8e061c142378b2b129e257c06e83cb0dfe0e4c88c842703b2415c4a889bb213a25ac09251198dea1c0c5758aed16ca2cac86189d5211a29fc4769118a11b0d9c16b8425044a314c81586b11e1a051c846511995d6412462450b386ce330c68690b71ffe0e3410f90b284ef2e64103827716c623bc41788f308ba11bc23884570726307c5768b6516562e045ea83d31202306c713883b182e252c4be9119144235d485b8fe52002416c5f9511986ce2754524873703be05cc2138175187643e6202904d855a1fba13bc20721f223c45b186ff0dea0d9c82689b71406307c5c08bf3021219c433b86810a122f9488c842701be415c1c783c704ee2f542a689010c12306a88cd04d136e2b9482686ff17e62e0437a81090ce21a045f286770a122cac5758c1f144242dc50187030e0a1a541b3911917aa291c48089d3183620f43048c290a8a047c27b815318921094200504d905e1bfc37a836713aa413421383ff0802307c5c08bf3055a051c08486b10d6e19dc46f86e309ce17b43f7859ea09b2e0452489eb13aa1c0c382869506ce446420e83c7093e10041988b2b1852047c0a9904d199242da88cc6ff17e61c0c38286f5021219c43408c1f16562f545f28901183620f4304894b2231447622b900107a641da87cc45d17aa43e45c0500d9f72403288dc67102122e0288cc97d2019444e21588cf05be0ffa861c47108de30a2860c813153d3ae61b68eb89f9723cc237847111a223343999075085616bc62543f995422a6c4f8869d0d36053c1fc85dd1f96261a858c5b90c49283e21181dd0941175e61488111891084e83a894b220a25f42d7900c840f42c41f682131196081c5078b91166e2bfc5c786bf19ba39fc22b847108de11745508aa51712288452686fb077218bc6e585d6941f081c85883bd0796283c8618ba7181243045bc50c399ba2e945ff8b77218343044794a0f840e0f2c1de90b106ce084c238846f141e2c6c56d8b5317ee2e9c6048b7921821b143178e7f15422a6c4c389f10d361a7447785dd029e3f2a507c20707960f1c1de83b92162084c237847108ae0fb44658fc10d9e39fc5508a9b154a27c452690c30df623bc37d8a2108e20d9c31789870d361a742ee87d909be052c32387370e6616ac50750c3962e2d3c5d28bcb16ee175c860c6f521ce3f127e0c46f08e20d9c5ff8fc116562d8c31786fb1cfe2a8454d8aa5130e27c4526869b0d3a23bc2ee87d909be052c49489451426260c2c181df0b461ce2103d0b106ce084c21490c117222cdc55f8aff171e1afc37d8cdd1cfe11c42378aa1153626dc4f88e39071623bc31780d7130e1a6c1039112a18342c410990c317ee1b1486050c3a186084a88bce4520ea1cdc7eac94b02fa3f5288acd8b11e52bce2c18a1300de2bcc00851138bba137c6155111835602fc0a949b5844a3ffc17289b50505443e00d8a3ca21b006c543510b8d063352877c36721dd44265528a4d0e6d40263699008a20f3094467510598923d7c614510386ae229a880c83f182143fe4778d55105e30443d8889f0f4e1fbc18d835704c20b3a87ec225071d3d7e381907519e21b4c7f3873a8fab1f5415c4cb788de11b423883670e061bfc3968945185232dc4ba896118920b7c2028153213a3d7a87dc109028143e61e98e16a1eb26ec4b58126a17f087c620420d841a093a85dc1a70e6d42c610990b121762d545c88c0921ea42fc1de83c707962e9c5e68b79213e3bbc5f550bf91e60d9c21481af217e100287acc09172243d487c83bd078e0f2c5d38bcd16f223c41818b5515ba0d9c214882f107a212c1888c0718060ffc3d787a50f4e27641308aa7119e3b9c3fb90510bce227287cc8f121ef0d9c214831107fe42fe85f89d4a1eb30245c88b5516a62b6c58d869521e20ef41e383cb174e2f345bc909f17d618b458d8adb16a610a44788d15128a023c4a5897513521f6c73f88cf0dae1b64409893e8fb70d9c5508a9b136e261c65d840107fe08443ed82b900d2)))) (q (q (q (ReplayFast.packedGroup 6 0x272e68a88f1043e06bc18889b5985220cc83d4007844a0d9c10389b5119610a40038b3715fe1b3c73f8aa115362a9451089b71aea32ec52689cb19ba10041ff88f31a2a23c40d783110dea30a408f8b8f028e1ac435b85bd0de605cc85b815293970d9c238846d08de11745c28b89120e2e5c7a486f50dfe2e348738b6b01ba272c1c54f4991de3934417883517162e4c82387b5171a3d243d2500d99d22702003c9b5044a081c0038cdd08520d9c89688f30dea1c1438186ff0d9e39fc5508ce9138623c485a87db16662d2c8068683077a335285ac03d007e2bec58983a721ce2c0a3edc367153632ec1ff831108022a844db90fd011e251461489a912ea1f6c3198f0d02a6087c875400788520d9c238846f08ba001c7cd8acb16862c2c3678e7f15422a9451089b7149a0abc5b890752186435c88b86f50dfe437a157c3cb1b79001e2368907000e1bd437f912d0d9e40341578afb1606439c589500d96662cec8738b4a855f11b437a86fb0dfe42f41b384291cfe2a844db90fd153632ec510870308de11c4861894f023e42d406b80df02a6101480682af1e1a24744c384d70c8d40361b38e7f085211c406f870308de25144c18aa1136e43f45528a4d08ba403285ecbad16fe439c5f850b5a1fa435a7afcd510715001e236912d20d2001a004d0471625001e893836708522a844db90fd154a29346ba899914422954237846d08e2115c7af8041000e00f4004803b007e2bec5938b030d9e08a41c7903b04fa400406f8665067242f27afd127154a293455089b708ba11bc2388f5f084a1b3c88b4f5fa24e2a9452690b506ce10a455089b70d9e43b47af512f84520e3a7afc367085226dc87e845d08de11c47af90930e6d42d636790b4a25b10a41b383cb224e44ae5509129936e36f2893c6cf1cfd09d613a8874a24b33a466a51158672203c43750fd805600b41c750b5815a02a439c470791e611c474487071fca1992859ce7f1cd61cca840c0ad1f71409e6b889fe9f770f2484049b5844a3f7c1128367040e22c45978b67136a2f5c22e841d078e42045c18fcf0df61c0c37f8bf5204e42d43419057176230e466a89d307e13d262848e178c5a196a4dac907183a12445778b67165e0d9c4da87050e061bfc70b8b83216a2ec423683bd1872409c41e8fff20ae30a47dc903f21263eea70bc6ff17ea1c0c3828907183a2d9c5978e1711e220bc41e88351252304c4fe904717ce18247a48a011a1a43f2823c7b50739385e06e83cb0dfe2fd438187050dea241c60e8aef16ce2cbc1b3846f11da430c70b8be70c1242ca70bc67f0cde08a4284852b071a304c4dc8a631a9926d64838c1d09222bbc5b38b2f06ce23cc74488ef08ae11c42378bb11c2e20bc41d8835128a304c4c1912517ce26d45c1900117ea18b488a8a49144235d44c3905b0cb61374823512596d22bc43da87a50f4e1494294826104c62a34828810b0761447e4fc851a9ccf04243418e66a233137428e51158c121cec88f81dea1fb03741e5836704520e32859d1150c1203741e58a4914fe21d419c903f0e7a07648598c49140243f24dac609009a0f2c477883b218626d488ac9b71406438487ec4f7209526d63048a4914fe393481f8339136a21da871c67f186543861e58ddf1ffe31227f9c45d083a3fca866c5e70c5142d637a86ff216910961b3842521f942d68738bf4a13b17b42cf4fc1a13a1ab270bc3d511fa2ec2112c207044a232c48784911732302485a83b907960ef45d78e1717fe3f0466e4e1798121b3c73f8aa5149a2a6c65d8aa1136e288421483671c2e23cc478840107fe3454382831121c1385e5c08b6316562bac604836708e211bc70b911720ea0e3c32590cd218542d66048b9908520d9c85a91150d9e39fc54d8cbb08020ffc47888f30622438a360c6c12231448e3b68c16a24317cc391511f8c1239340c0873aa23b20cc60347fd8c0a1ff4436511982961a72854c04d0a9542760e186b4a127077c846c9451305422e39d85ad0e6d405e13187ac9fa709741d74f49809a153480b854e9b170d9c7a44225844a30224a6c46d20222e9a1f8c367071610041ff80d7035e253213bd00117d5089610382251b162e6413b88f307e22ffa13bc277196f1aec5ff427791e61174237847111de0d9c60f8bff16562d8c5ea89011836389c41d90c3141618bc7e98a49148e28844c389f50c8e1a6c26b85a50b0508961038277196e2e6484683cb11e61174237847111de3a2434a83670da2307c5758b2b16c62f544808c1b107620d4614894f011e047c81f83f514f2109411283391ffe26e44d9899b1976422c20281530016424a845cb2b15d60abc786908a9e93109c7a4508d91de23cc22e846f08e23a241b386d1183e2bac5958b63175e2e045ea8901183620ec6148945207e260c88e8425044a077c5f9862d211a0e3c06b8fe50cbe28ac8518a14a11b23bc41a88f308e226cc4dd8d71130a293432d873b09ba18243834cb7996e2e62826d03f185132de65b904c9aaf16d46244cb796c60f2c38187050dea1ae434a8367183e2bac59586b1028e32dc478908117aa240460d883d185240fc2128d571ffd32de5958aeb0d9a1b441e5872b0e0623b48619077207e24042128fff183626e44d989bb06723a7c65d896b196e21ca83dc9a30571413634a904d16c6) (ReplayFast.packedGroup 6 0xb5c8b689a30b0e109c87589b91366319465d8985214a3a5c8ae8771029242e22c3ca0b189220248a784fd14a229644c285b70eda1dbc2c34a318c5a24245778b67165e0d9c3949169137226cc4dd8c65130a335c4b5914f22ba1dc43b78c29123228c406b9175170607d43b186b91c4145d606b8dcd01d645d4092516995de2d9c5979168a2ef2bbc5b38b2f0e521a2433d868517062fd45f380dd0e221c3c8ae8c29128a260c81a89bb19ae25ac6e68d8d0302078a81ac0dd0796415c87081e30c0a13dc6c69035209545d60c086da92ab0374816471392aa1c4a8b9c76d1c8d4566106915922e322c48b7cfcf17ad135e026862d01ba0f2c1b38a2112ce26dc4c3864d024e0e346ef8fff09ee135c07590bea2d7139c2f68534a2cb1d8c3b485e90c4d45661068007116240145b48af112120fb44798e8911de389c22b8bb1105e20d460c83d518260ebc1319147962a133426381f308a60bc46274e9784523a5a8a0c3cb1ca141de664864ca0e323bc7138835181940164588c1c841b08345cc49cb8e3a1c6c828420d841a41da3eac9cb2009083610691411836307c5968367000e41c45f2916517e645643e582290faa305c419876d1922391c5288a6919120fbc47847d597ca13ec1b38b6316562d945768aeb0dea451c5ff870d0c5e45ac385916f137226cc6328cbb130a453c822915d11e21dc44058c291fda268c213814b0faa10128b7cb6316562bac8b4d16922db30a4861913ca2d708a45b18b2b15d620bc2f18835107a30443d38237185245a44dc8c6513364114434827aa2d308a41b38fff20ae0e3462480d7229e428c8b3cc6512f5451e36f91470d5a1d942c981f30c9230ec47551658dea194c3848bff0dbe18b465885fb228e305c419876d0ff225ec74f886ca28f451c3565163807600fc8b0c22904fd457e05680ab10e94576237913c9c7708a471d514b83ea0f4c2645071a0e22fcc5f2822909f6452a8acc3cb077a2e047208baea2972f945968367000e0fb44778faf105e20d47208c111702452c1e5804d01ba14241c6854b193e26ea838cbe509f618b45b18b2b15d60d9c47988ef08e211bc4178835107630a4608914b0a12196c7678a2b2146330c838473fa2b202c405a873f0ed139060fa867d1c81083683b914106ce001c1f6820d0dea306c60f915d17e619e48ad8bff0c5e19bc284852b18221dac86c8d4ca2bb2d9457686f50e122ffc36f82290c5a45743438b81079603741c689b3130a1db43b58c1718221ac435685990b26166c32488eb18761f940c5816102ba1d9454385551f62006a8aec22916ca2bb46cd87630ebe07d430e8b810c920f2c06e88eb071a30ec4d98c170eda26128adcd9b0dbe455435881ed02da03346985159816202d43b35157808200f43305153906623c2106d1411836307c00383ed041a2e040fa9152a2ab1b7c38a8762a2a72d9457688f311de389c7d78457105e305c1e984c9099a112c6278319162945460378a1aa1d70d9c21390eaa29f13f44049044841b23cc477846d08de11c45b18b2b15d60f2c1b3882f106620d441d8c112186253c4d183f501ba08a41c689b9136631944cd8cbb041a453c5f9852b0f5a08dc13d8869208a1e1c27e877121463fb415c8149084e10128a7cd710c5a416c07590a4a29b19f4808514b8f961e928a3c5990b26189a8a0c007228241de83b91471a1a27a48035149878e2f528a3cae517a9272e4f589e9136e274c7ff8e390802272c1ff5005883a40128a2c2090571450e33c8c32a00f2f5420e9006a283240c60f513f8f2622a432d513d907a23c289dc6d5085a234289cca491de6402449f5137885644d640788ce823b35d4510811d20b544b63998e6b9cd6233288bc94b129e26ac1fa8ffb22130d0c172842b119d43de3bb823b0f29083619c880b044e09ec1068786a1e713942dd8500a1bf39ac39c508da21239fa813c5130a89290e49d89428c0f409c2a2449b8c0e16cc43642778c5e191a112c1db030a1cda103c0b901f5001e1b38207044a001c58d8adb16a62e4424d8c0b085209dc4838bcd08ba0f1c4798d1511e243dc8798a4315422a6c55389b7197624cc82b8401094206bc84681e094872b6c5a98b1b1cfe1b145218ae484ef001c10382250936302c2148b9116a62b6c58d8367180e09dc4798d1511e220f485a8aa1153626dc65d8401035e30a43ed862f21bd43ce214836707960abc4d9899119762a9c2008e7f035e1b1487450ed84221f524a6c9b7071509de1038225000e126c4888c0718162e442368ba707aa09dc37a90f316f244b45509117129a26dc8768bea929b1a0c4a650ed96362b6c5a990c308520d9c876513381be13dc7f651318dae1b6488a8feca22f1bd488b512d8dea11b45d3842916a62b6c58d8e7f119e1b5c36c880f1fda445e873870f17d543ce1e58b0c84ef001c112846d174e115c103849b181610a45c88b5315b62c6c1b38f49055e2de485a8aa111de20ec861827715b62c6c876c62d21bf261c86bc22921e6428a212c36708520abc23686d70db23fb421280d71fca416a85ac42920f7201c4674f498852264455388ef1cfe233c41d86d70db2203c7f647fd88de11c48618fed0ffa413a24dcb9116a62c6c1b383ed11fa23e45e68c0708ba10741e3849b13d627a44db89d31ffe38e420083ff11e6)) (q (ReplayFast.packedGroup 6 0x4a455089b7055e2bec383ca2d16e915e60548b330ef22d1a26bc02b0052000465590f5157504a673f8429119e1fec89b8579101a11c47e789270e0e260c01e803b15f62c4c0f1905b025225b4519442588520d9c5938ae716be2dfc5f88be307960abc31684d7009a26e44d989851542266c6b888f31d1223bc32d847108de11743c885e1222d0fe64798425216a2a8c74f83f9015a02ac403887687f3109485a836708522a844db90fd1aea2c341e5846d1f9e1dec362862f07f2010401e8b0b16062bec332822903ea2c4c1c780d10b0d0fe6477846f08e20fe23bdd0b5154235d452a8b0d079611b47e7877b00822bd401e8b0b162e2c0c57d89090452201c3c390e5115219923bdd0b511de20ec1b38429154226dc87e8a5508de11c46148229100e435c3c347079cfe44dc68991688af311bc236847106ce362c0bd89b91366266c65d840511de20d441d88690af20ae44d489a50e0e023a2bcc21f041209ea212c8f304eb2d7c573845708da11bc22e8bad17a60f5448483af046e09d41e58b7f03ea1334264831b05ee0d7213ac22908522bdc4dc899113362a9c13d8e7f119e0b9488486d90dae2502108c20d0852001c2128c1b15d62cac5b182110ef615e413a83cb170219f45f987110e1e1f6c4da457996c62cac575842906ce1c2462c8bf3154219f44db82af170109d63bd8b6316562bac214836704ea26cc157857917021c4433e8bf28ef72d8c5958aeb11da1ff43bd83cb17021a1c33e8be517e61c3c8ba8aa11546288474f9115226238b48998e208ffb1174237847116c62cac57587290e161c24861894b17e625f433c867d17ca2e0481a8d5122e91dee4768b6316562bac21483670ef62a845518a9b136e3a7c65d8c9907163ffc10f82af20ae2e04343867d17ca2fcc38787fc8ef711742388b6316562bac21483670e5239fc4679137101a45d436c870f124e2fcc4c186790cfa078c5f28b810ef30374157891f1b19084637a82110ef60f2c1de8b81175e2c943848778964b306c1de8baf07962e045b18b2b0dea10a48088bf30e221c3c59287db8fb623c2592cb6316562bac4dac4291cfe233c89b880d0db22c923bdc21118362d8c5958aeb08520d9c3bd870b0e1a31645508a9b136e32ec64c8fff07fe4574478821f13693166386870b1cfe44dc36486cb164b31248b6477b98362d8c5958aeb08520d9c13a89e71366401c1c582af01a22e040fa8579035e1c440d9840117e627542c389c320f915e68ae90f084eb10a41b38cbb0802457468a81af21d1084660d86f508da2ebc2bc83cb17023d245509011136e2fcc3848c1b07962e047a48a9b19762a8c74f8aa108ba2f540fa846d175e23b45b18b2b15d61bd4214836720222fcc3878fe50c5a2614108886d101a203c7f6827521d508463168b2b16c6430c5ff8a2108de11c457583670bf61d8437086dd164a0b5c82785ab0422193c830877b18b1413e861836721ba3fb2108c11f06ce01ac2d5864f01ae413c0a9821108093f965b18b2b15d644c27efc80710d93d2673f913708da2ebc5b18b2b15d61bd48b4870f0ef340445f9457998362d8c5958aeb08520d9c3bc89b3132232ec5538e7f119e44dc40687fb1e922ffc38585789e931ae42368baf08de2d8c5958aed15d61bd436c9169127e1c3c4d08bf31a6219bc35686b1021e139c0a38045080a07fc15c477988ba2f542368baf08520d9c64c838b043e03447a48a9b0ef21c248bb477999760d9c1c580d11ffe11745ea846d175e11bc2388b6316562bac157905701ae2e040fa858717e61c3c31690c3130a413c3bc89189e933ffc2368baf16c62cac57586f508520d9c73f88cf1b1620347f6870f17e60abc88d44dd87fe1f4c4784425841a001c83c84dd183623cc5b18b2b15d610941e58b810cfa2fcc516cf490c5a11b4477883b225e45d406b8aa11fca28b2212cfdf08520d9c21282af17e619f45c044dd841a001c60d88f308ae11b48bc83b907962bac5b28b2b16c62ebc5c083b103ea04245f98f4909b945e6236842906ce3f7c1c580d1175e10948bbc2af17e62e040fa85868e0f0fd401d8ffa89bb18b41b388ef106a20ec89780d101ae05147f2805b0a7e45d45508d75130e199426e8706a2eb39fc89b9168a25f10a41b3912ea2d31b6436b8fec8af31b243658fec884b2cac212863516c615e28accce90d8a39fa2bcc8ef1076326410f8fff06ce10a41c58cab2186415c06b86c51fda246473f857920432a6c4f8869a884b2cac5b188ef1076389c23784711932087c7ff836708520e2c65590c3204228ac82b8425209e39fc87cc9d9154d40861b38429071633a44e98e7f1b16413a7efc42906ce26cc4c88cbb154e23cc4778e271cfe233c89b882f1076305c3fb880d15d62cac5b18fed02f643e22c3c3d32041083610685871fbd42e63268dbd99ae26223eac3c91b79161e1068367000e45642c388b1165e2d9c60e8bd708ba10741e387d4a14b179431345878dea0d9c24888b1183a45dc114858717ea19bc2848a3117060f2c06e838d137228145318d4d182614ac5f38af1809a42ba518c90903ea0f843b187671192170c2ab85e70c4d16de2a884e30a01161e484849122ee08a45b48aef15e22d9c59786f506ce1c443878709180218b451883cb170607d43b187670d721b8436e85fb0106) (ReplayFast.packedGroup 6 0x33a453f8c8f119e457c436818705ce01bc678872b143613ec3054275906a23bc3b58807008209d42ef84f914fe29f452a8a6119d2323c3c28cf907e6233c2698fad13f2146c32a8f489f5b080448c86331e930dec4c34a5d80823eb227cc83511de177c13a804111e229740da876b100e457c436894b1252285c4fe84f90f0a319455188cd0b5a1cac30544f98bbe134c2d5851b0dfe182a13ac83511de20d413a915f14fe29546e342758dea144c41a880709f221b44378f490bf6182467c8adb15a6319455188f1119a233c2498aeb0d722b2c33d827489f3010441a876b100e29fc53e8a5519d2323c3c28cf9119a233c47882e709f2061c52e8fad989232aa7a4c041106a1dac403886d10de18142a0878518ca2a8c47888cd119e2974655818705c6312252ec835100e0c4c18483f314ba21ba781c4290d8a33261c58cc90c9535460df81129957177c623c1b5185128c61d1831307491ff612d83d9054d1f6e069836b07151c1e21983c9136e29541c8838901b2034c45583690f0e1e24408881309de310210fc773188d016e10f8429119611bc236847108ae04a41b3800707da1c1c227890b00b62bac5768b6516562d8c5d782290fb62e04343867d03ea0f4c5968be5099a13ec17b835108a606740cc813b01ce04140808a3118b229444d985cf0af21e223edc86708521174237836707962bdc4c887db0ff9316600d801d008928c65f9862d17ca242c6b8865f0cc21bd428485131962304444c88890f49016e094800707da087c4658707089e242c23684570e7e2ebc02d821f025228c4003405b80b62e02592c1f502892afe3858d548e0f087c214845d08de04a44338367000e2afc38382af17aa26443fe890b0fb72a9c31188cf0fee1f6a383c45d08da115c3834abf843e117423684570252001c3838a3188521174237846d10ce0d9c1f682af15d62cac5b18baf17aa26443fe890b154e188c73f88cf1f5a1ae436b86d90fee204c3af8fed0dea43fa383cbd512161c1a516c84f0f4d1ff61e5842906ce26e44d98991133632ec5538e7f119e16d45758b6317ca01341148df3102609fc1419109135626b44d08c4902f645142024707975e452c5c0421f88ba11b40948367000e087c4588bb117ae1c1c20d87fd0d1219ec3428b8317ea2f9c4dac0dd055e18b44a0c9bb19ae40b23fec90507aa23243d787bb18262cb45f3822909f61dac4c78e4714a20f2c4c28b830c5a39045fa4707916224142368bb108ba2f5c1ea845706ce1c1c26481cd01ba1ff433d868517ea2f9c3168d8d12ca330c81647fd81ba0f2c1ea88c90f762f9c1148d8d123e0e323c8ccc1131d087e0948007043e1e4460f841b08ba11bc236847108ae0d9c47f8aeb15da2d945958b63175e2f5432486e70c42208411487db17021a1c33e81f507a63b9c5f28bf3196213341d883af09f618b437a835101ce416c5158a531a1a28544c78579210e30423edc3cb055e03744d989bb19ae1f6c454862d1c8e2fcc33c8be48fb72614326876b1b5213ec608889d0f622f923c8cc1f08ba11b422b836711fe2bb45b28baf17aa452c5c083cb01ba08a41c689b9136631943c88b6515da23fc47587f7102e000c6bd8c1703e630443b684cb130a224c43f888f0c5a1d943d2866717e51e463a984cb06ae3ba210fc45d08da115c0948367000e2bb45b28c1f17aa23fc10f86490dce1884410875f0ed21bd425d8e60843f23fc5d78b6515da452c5c083cb01ba087c36f88e31dd208a45ff8357071a18bc26589b30eae26146d488a280b707d41e984cd05ee114c0ce81990ed20514311805a8ef718843b4421f91fe1cfc475800303e6087a3bcc62f0d391c1e5d88bd71706242c8a5442586ae228a10fc4cb11261da2106c71522b504a6003820d00122e5c0948aff157e2cdc214836711e645744788d15106642d45508a9b136e32ec1ff8401035e25140478c2912ea26a4108838f21d6035c0a9862f2146261a108c20305b60ae2094cb9715fe2afc59b842906ce0fb422b846d08ba2e145c48b9902521a2433d868516d62e345c580dd042223b43879175154228844db8dcd071e45a440782e11e09084631680dd1a2645d45508a21205904a648483d5172e2b0459c88cb11920ebc11b8807119e2a8452a8a6107e62e4c3da82630f3e2e2c27d87850eda451c5ca4009841a001c1088129043e109421483670e0e002405680ab100e3c0c43b4707a1fa26444038aa7119d002621483670452201c4678aa1153629544db8d751976323c3c68787071e10048ae88f11a2a13ec32181af105e15e4020803d163e2c3c33080088af3435c61444dd81ba049a212c12911da087c21483670e5242d45508aa314aa26dc74f90fd0452201c875915f229e44544369045189233c427d8a190c1509d6484875e843f04a45938ae716be09d4212868916fe0f2c10f442596be2b9c59386f50852087c1e383cb17a62dfc48481f50ec628c435c866f1cfe2fc4388870f0e121f6a10fc42906ce10945508a9b136e32ec64c838b1ffe0ffc20088f11a2a087c06b81af0622253c047891d135241ca212c42906ce39fc46786d70db243bc6248af7136632ec1ff840111e234540d7831118510fe64ea84dc82530fe4344867b0d0a10944798367085215e409483cb15f62aec383412986ce10a42bc872909ae))) (q (q (ReplayFast.packedGroup 6 0x475435c88b1151a1b148cc8a36a3ab01ec5668013002a005c4588a8d08662b141b283bb01ba46561c589b722172a846e050cf8f76475203dc017002a004c576807b23a538ce3178dcd0e1238ca398c0dd0e61431600b801500261eec3da9190a10b19ec3384213824e37d41d2407b802a004c00b8aed158a0d942488ab7155e009c03d8a5914b631945298cd7149a26445519085147a0ef4114838d0712037c06e8439157a0e7c56884fb164a2b743678f4f1c5a23341098a9308e6442a842c017002a004c1ef91ad004a201c13a88cd15c21b3c8428add164a2af203dc0150026005c5768ac500f62af41f0839f15a213ec8628ac1235a0094403878511523b0c3678add164b1a2459250c589f60d9455b8aaf004e0ef41148c9120ee41143b8876f01be035c862439f87c2005c00a80130d162c941108025219a09d48ca4221920e433a03dcac5002a004c00b807b15da0d9424883bf01ba08845709085147a41dc53b87b5073e1fdc403880115d22a0c42791e90fdd41de1149076873f0d941df80dd04520e344d98c3d23ae26dc55089bb12d62adc557802723d613e458488cd047a10ec36786d7124e31244c18c2903c60e7c68a508581ba0efc1b28ab7155e00c400b8015004e004c01a83df0f6e0a9c8d48237004a201c584843b087247ac1c6822323da23345508a21210a192a8f6cab7155e009c36786d715ba24fc4849029119219ec3428ad515a203c427d8e90a3d7005c00a8013136626dc61e8aa1074a233407380f10d9e1b145498add146e19ec698422184ea2ba41108ac107be46b63de91a8844309d4574876b01ba0efc1b280370062005c00a8013045209046bd8c9719220e3440988110a1229dc4dc89b3137626dc3dd8a63187a261452685710f2a0e84110862d1b2a21248d651e98596213c8f3c2650f4d479613287aca3c721144a551e188ea0e8c0d988f2a3bf204482285b11199477605d8150a3b705a435851d988220c841685135887244d28ebc47501da0e8a8eac0370062188c33c857493bb1bec479869d08ae051c209443d887a249c4ee4d619202358203dc017002a004c5438013002a005c03d91d391622a328e8c76b1d9d2c961f08b24a39f005c00a80130cf61a243428ad5149e2b448c9c4fb222901ee5648ac5232601ea8e6c6d71199464e00b801500262a1c8e6842908da0db400b80150026464c33d868915aa293c07880dd21dd464e48491cd08da0db400b80150026464c1ef8a3d0012005c00a801307be28f41f08a4f239a0db445e8af7136630f41d183a101ce03c411b824115262b843388d350f4e1c7442b80a2a32710a4464917d002e0054009919300492c96019803116494736019803107720efc55e8aed19bb1a24592407b95922b140098017002a11b456e8cdd146e10a4465912708da0db403b807b153632ec74484010dea051c37986b089ab13542c051cb93920e92781c62f1e0542ee38090baa39303dc32f51c782d21adc3f584189e0703747814f4d88e23d328e2c70920b5470e317864aa3831bfc39b51bf894a05fc24f51bd8b5616b4716417d830e12840c0817d1c41061e0c381831c4146ee3408670a3731c0c47751b7866a3d444374d138e1e344a8dac34d065942960fa87630eca1a1c85251b384ae11fc1da51ad956e2abc01388ed062e3bcc8d68736a3630b2c3f7463f99d246c4466422191522adc55780270dae1b6431f87850f12204c1108df6a363330c50a877d0c8d46be1c687830ca146b60d38c4aa35300c401a91a8a357039c0e6813aa3530d6415551a7905e30e2745c7a50f56215c13242818ed609047e189c1138a294c4cd8a0514c61e14140854f0f2a1fdc19785fb1d1546961148ab7155e009c8a78c411921468e3b7877112291cc61148731071946866618cd4a0ef13ec648838d115241da8cfc017002a004c3d787bd1482397c51e519d867a09ea8cdd0e5147943ee019803121f546468c88024a3331c543588d511a61465e4098c418ede1dc46204b0996120e2a8c9d19302512b6619e8ad8a32b1ed457051938f6e464613a8a409c5318b406e8e291c6d463e3848d76a19b00dc018807b0ae243342ba518d83ba37348c5cd330e6d462627d82291c69461e3da8534a30b09d401251838f2e03bc805518183821ada8bfc807004945f600b801500261ebc3de87bb148228f48688ad0a2f7037c8bcc4fd09ea31028bbc985153545d6316916d9c6e31546e55169820a04ea8adc1bd03f5452e37f8f8e9d1f08ac747514780fe01f44154ea98cc23aa43cb4d5b9ab615328a2c7bb0ae944de28b8519185544ce22c90f1074544c6317912f8d76372a88dc9c1197318b406e8cb89d230e94748864ca22f2a8446751158c5a0374884ca250c9943fe3118572a1fb138c29e50f58c461da2878ca15138143be1d18c5b98b62702874c41305e21062670c76b1af6090467050e588660f1c11490729d7f118c1b28ebf186943763b688330f0a435e718908794a629f283ec76d22ce3a5a839ca55136e1e1c827c8ab071140d60de81f6a00f459c3c24fe596aa006c00c8a8a9f5b1ac435b819d0b7a020a7a4c77106d2261a762c43307920e443ed8c3f844630fa750c3f311e208dc75044f98872204c46744d38ee20da450a4275900e1dac41a88ef04ea1e4c7688ec514be298401785b114a6) (ReplayFast.packedGroup 6 0x2902914c83f11e1487e1148017002a004c8228789131e1fdc3b68ae11506213c81787a70a1208dc2a2827b0bf60cbc45044ef89de1dbc3c44aaf955e009c1b58369122900ce00b8015002600cc54340a380f6121424180a2a39f08dc15350278bf6188c56884fb204d46ae44d82aaa33701ec00b80150026039c0849229149d45f60ee81249d8b24dc0274033802e005400991d323562b7400a8013002e2b34019890523360092019d1ab15ba005c00a8013006629dc34290c5119100ce01a8acd23562b7400a8013002e10cc55b8aaf004e13ec01991cf0d1219ec4568a4f15aa03743268a1d1446289c5108d71140a2644550850f1b8230dc27c86d70db201bc7628a1b0a16183c2a2403389f600540098017086600cc01888c923362ba48cf917d0f5e294452c88ad148235c466b864d01ba2af487d81412482487a8cdc017002a004c13a8807186e2b845509243233549163679244a3570054009801723a600540098017159a00d43678dc115422a945108d75149a46ac54990fb149e49168ca88ad1b9546ae01980310dfe37344ad873723562af2679c0e719e53a862338c4a8d6718d437b865e806b1acc5508d7514c22bb401a8ea0a1f743ec03d4ea1802a004c00b83b90d662a84576807b14c23a82359c3b900f6005c00a801315da1acc52f92451d43293c1e583c915822a4492191ad1482009441a8ea0a48b1acc52f8a2b15da00d61dc807b002e0054009924508ae00d45928add1a3a2a4c87dc68321f500d61dc807b00ee00cc0188acd078e2b049278034a48b00540098017077201ec1d883af01ce042411b8ad512b62b745928acd078e2b049218a41248e0fcc3de8ae8806b01e4018803505420a9c3de9236a3531b3c71646b387722bb403d8077006600c401a91a90d662b341e383c915822af492282a7249f0eb409d814103761a240fd46b3a3520054009801715da01ec03b847908fe1204564816d014622c454684291cfe37cc35c86cf0d8a2a0c56e86b3146d46a600a8013002e2bb48d48a3d078e0f2c1148a91157a474c5928add1986294c1cf86cf21222b428d4c07b15da0ee41d783b1002e00540098eff248a095c52091a9249b0094925c27523a546a600a8013002e0ee403d91a9159a0f2455e88b1020a2a340518c351b821fdc40086c5150628dc924c59910a21fb2923c62d006e00c400b80150026256c3308add0a12144c53b86850ae1491600b8013002a490c5208a530f7a1f040128ad11b8f371c8e9524380f600c401a87fd8f6e1ff2920c07b002e005400985090a262a4c91fc1090cfa19ca91ec62d0cc148ee35685f70fd948e60d381a911e548de18e835ea46b0f4c0848ab2a467042433e8d30a46307dc3b3522f813a0452916c32704cd48ae5308ddca453077406e8124a44f04bc08a867b03f1489619e84331e09488e467922199d227a290fc0e70cc22b5290ec3d303ea131290dc237076d486613383b6a42f01ec1d783b702120faa90ac1b513c1082e10582010711484e1b88633142948461fa89ae9ba307346e851998d721d7a562c6c511a108f631786c50c9501ee03d8acd047a466456a8ac51afa2b72907c60910e93ff62178ffca41b10bc1c482e1093d482e4ab842f0575480606b80c6a333466455e8017002a004c9008683150d480603d9199157a08f4900810700ee00c4019813d22b619c2900c017002a004c9008a86a4131b3c6e0520180f62b345628463047a01dc0fd9199157a0d941dd80330062005c00a80130d0622c409e8a8d01ce48041d1520785961062902c66d0ad9480e521804e8663177c3c9423d80f62b340098015002e0cc4546843323322af411e8a930cfa2b141b283bb156e2abc019803108c648041d180e7027a073425089eb136e0e2c4788d1523c202e47ee520188662adc55780271382270c6748d0d13d630d46e0838923f2128447988f11a2a0ba42da8181061606a462551ff91622a1a8f9c3210fdd37c633e867094f30fd4126484d85961fd22bcc32b091908f611e8017002a004c8cc8abd23ea194c34491f307c628f43168ac506ca01ec56683bb08c60cc45468d151de215e442683a08af32adc5578433004e270468685791429213600b80150026466455e865323e60f8c51e8ac5048208e455b8aaf00f62b342318d151de2023c53c8c2911e210cc1b283bb006600c401383a31be203d409e8919039a12844f589e920c233a461b884ca3fb26dc4e1893307120e8413891f8a3f71c244794331916247d211ec017002a004c8cc8abd23ea194c34491f307c628f4562836500f62b341dd845f066208f41d089c313d6474c8fcc433093d47de1688416a0ab10c482a450f8e1e143c32d4ddb877611646ed4df1958a0d9403d8acd0776039c6f851f5802e00540098a86a3e700cc0188013028205140dc8118a3e32a844685199802e00540099199150d47be27a891ca3db23cc68a87129957246465551eb88c632b28f4c45508254666562807b159a118c8cc5195886603743679194a33301ec5668013002a005c4588a8d0866466456e8ac506ca0eec7c351d5864a10622a1c62d01ba44541c589b3137635c44b585429d8f1ae47634a2581ba28946e65199958a466456a80f106ca01ec56683bb002e005400988b1151a10cc06e838b136630f46f851998236005c00a80130cf6)) (q (ReplayFast.packedGroup 6 0x402c614827b05ca31226e3c23f211e1e52586c84b0f2906a6077865f03520492574c65f1ba20492570c1cd0ec92b7611390be830f18b43268229158213d41c6839111560dac0c38787123a0bac4a14ad187a211e477f4ac184460da41c64abd87a20ed203dc62d0067037455b40278d0a088200bc111076100563de88c8802701ec00b8015002600cc0138b0d15792abe42d91b0886b204c21a88ce955b213c3f643879ae2471219bc1bf022901de3848e26806f21f43b24035954230d2018c7b300c5009e019807b002e005400980271b8e2a42013c0dd023601dc5708033006a00dc0188017002a004c2488027085e349c4dc8d0d1d3e266c4f48ec9147a0fac19b8aaf155a2adc56e8a770d0a1ed42ba85fb0c460e1c01240278922037408d8033006a005c00a8013158209bc11483eb004e289c4c883910866474a013c03500ee2b8406e8ac1092200cc08d826f07d62abc013864c956f13ec667921e955f08a400b8015002622b4316838d152626e45578c6520ee2b42013cac1092200cc08d826f07d622fc06e8035158208a403b8ae1092200cc08d826f07d6005c009801509f629dc3da802714fa265c01b80310aea17ec1c38ae90c462b7492291d2870f08a403b8ae1006a0cf443a827b105e0e1a557c7b5006e00c4295867f0ae1009e55b8027198634341c68391115a10c432684fd155d2b065608ec9802e0054009807b1d9200ca03bc03300f6005c00a801300ee3b261ec8a869a4f10bc115839095ab144c566c6350dee196a51bc7210ce1231e29b867680f318d43848dc280ef005c00a8013150e01e456a862d00ee2b7400b8015002628f47648acd006600d403d83db149e03740ee8a3712ca28ac5238d8d14ee1bfc01980370062196c39d85090bf615b4463856e80ef005c00a8013006601ec03b8b0d87b62a1a578c337044e09ea03bc01700260054527807915aa28f47648acd006600d41f580dd146e28045768a770d0a01da576c51315e101de01a8ec9159a005c00a8013147a293c06e8a3714fa280401983eb00f22b543c78aed004a0cf403b85fb106a21d203bc077006e00c400b85750ada230c29e8f9f013e48c2576c0370062409c8a24ac98c46451203cc03300f600d4764807915922b7438a9233002e004c00a8a4f147a2b341f5867b0ce219bc06e80e70a1228dc4b28a5f024e35340268ae9219e29da564c07b002e00540098a3d1d922b340198035006e00c4564883515d22bb41ed8a4f03ba037451b8965148e466c6c68a770cfe19c47ab9144959333b46db807b002a3b243c78035161a028413383b702122b22586c78f1d9200d4564807b002e042480886770d0214da564c0150026005c03d8a3d159a1dac52780dd146e259452f919b24361e5251bc22914a634346bd898f07220e341758431219901e600b8015002628f451b807915923b24566876b15ca0d9c4d9862f1309028e1b38ed480f3004c00b8015146e28f47648acd00f601e458684570146120c1ad82291a4e323c6328aed154630d48e94d278fee47d447988f10df620bc41a8add15d224146814b0d802601dc3c78b0d02de005c00a8a37006601ec69389bb19ae2bb41ed8a4f01ba08f48e94d27802e00540098a3d006600d403d8229218a0f6c52780dd1a4e0e42866cab7004e16cc557c4f5155e24fa862cec90f1e005490b826706421062764c03300f6005c00a80131b8f0f545434b2588362b12586c07b002a02740889218873f03741c840d9887603641c840339d9200cc00b801500260e7c5438017002a004c92191ad23210e7e7648b25006600d403d8079002e00540098a3d073e0094403827515c22bb48628b0d147611e455983af01ce098c1ae922712122b7486686cf0cfe233456a8aa118ab35d44ad4a259b8e099a1cfcec9164a00cc00b8015002628941cf8a86944b3b24592803300f6005c00a8013149e289451d8ab301ce2a1c11086850cfe2b7456a86cf12b631546e64a259d922c94019803515da0884342867f06ce10a456e8ad50d9e2892764c017002a004c8ff8a8c964b005c00a8013164a2a1a6e3c32923e5225e26484c5112e2432592cec915a200cc01a8b2515ba0054009801709f6371c51e924b21f6296466b92410c8d43ee27d8017002a004c8cf921f208a009406f80d7101646926e3cadd002a004c00b9243235a290401286091b8e13ec00a8013002e296466b8c9f0a8a144c54990fb149e037432892418d9e474a592c0150026005c5688b251212293c27d80dd2482296452d8cd71322194432686b9115a18bc316838d146e2a4c11487150cf62b04337875f2486179c29b5241802e004c00a8b25149e037427d919f004a487c56092431b8e290290fc22920ee22ac6484ec995a200cc01a8017002a004c5769241147a3b2448388c909f6491c56e8b250cf6293c56a80dd0c5a1934661921ea48f00cc76484fb0026005400b88b1151a490451e8229006a1b3c92592471c69492e00a8013002e22b43168731152643ec55e524789f600d445488ab0c7e191c90fc9971402288c632921e9d93004c00a8017006622c45469241147a08a401a807b00f200949238ae1161a28ec23c8ab3075e098c1ae922712122b743678ec311523b22913c0770026232426681b9244d491e00b80150026492a920c017002a004c92191ad249a) (q (ReplayFast.packedGroup 6 0x22843d28b690fee142454ec6ff0c5a1b3c54e865a812b2d942a18b550dfe194c55a80b5015e02543c7883500e22d845b486cf126a2d2434587bb21fb451487e8572a53f1c14922c46711e54826510823c956b2ad45b24ea78ed61e5255ac03507262ad2752c23504352ad62a18b5511621d445b48aa11442383c73488f987924912460c3db02291d462a18b55116248245b44093900e2d843d78ea48123202c49f4071906a2d8447c8ea6806b376459e84630a862d5424880b50166024c048809516d22ad401a880716c2019445088a3121e23043a887af0f7646446be8d7716a22d3437a86ad1f7219ba01acb3d16d200d40388b38956b2da459e803516721fdc038c3c104520d942198e75186900d659e80b5016601c45b0929f105e2d943de88a5114223e43fb8b6908c62ad401a4073816602bc03988b9258b0aac15482150465464637d8d769f73139c29b4ab5938626dc05980af07760d948cf8237054a0aa410e83e31ca22cd2038cb65258a2ad459a83e30d0601c255ad2c5167a118c2a18b5515ea02940498091156a02540ee83c31aee1bd438187050df62d448c889eb1492128425282e3066a30a481f873d08623ee28c8cb3d0786150c5aa811b0ea2024450191910c1213ec2a285090cee044c06686b0a32326dc4b38a210a862d541379190a58b2cf42a18b551afa2d32961d03f12714b064008c34a57705bc2094315862a30a239fc01f02d9150e2a192bb0e7d4afe47992bd8362197a766c71118512a7654e8a2a8e7f3b345a2873f12122d9295dc68916c94ade21b929b8db223427d6c6d709ee191a766cb650162150c3448751016a1d8437a807107b64a6a038c0b1015e01c40a281430192038a75dc3351f5938fe34d88cd18bb15dc95b45439c7e1cfc05a80b30162150c5b08ecd0eca1bd4477882f114a2d9462e8b3515ea029455a86850f7a1ebc5a48b3916b22bb4289913f13fd2d0622b80648a872d944338dd916d2317471f873f166a02d405887510d0a1d945a486f51cb22d6495d8b450c5a02cc0588b41167a03c471b8365077e28cc2a189c908363aec6304b41816602c471583d502522d0426652bb966a18b45a486f51cb22d641e480dd25722cf47158ab7167138fe62e8b351bb22da45b28909168a38fc59e92b987860374219836518b64aaa71fcb6512122d146ec8b69166a4ae45ac8e2b1672037471f8dd916d224144038b609c7f30d455089b71c7d4ae66ec8b6916ca241413a8b609edb20f47b650cb8bc6432a65acd71196949e6232897098bb37645b480b50162024c0488095169a31745b2867b0ec21c545a886c50c5e49e295bc7f70fd94ad636280dd25673704941cd4f047949e66ec8b6924f224145b0928316b2394c7618b48a56335bc45152af8846233a2eac5d50bc621b2956c8331d354aae2318c60a553166c35652a7859e1fd2952c3cb22294a8e6b388a4a5431eb43d282910f954a7e4978b3ca53b15dc356529b9aee2cf294cc1d30e6d4a5e172849ea52b0edc14883b0a52705ac20b529190021e1a947c811119945468a8860ca51b201c6dc4c278ff6309a945c6c511994a263168eaca50f488425052858d9e3a1a941c8fb04ea2da2940c16b0d6949fe30484fb10da421c3c2527d8d9e36ea93dc36707963b5293cc67b0e7d49de1b690d8a4eb28544e08c60a4e702cc057823704822ce41ef87bd055149c67938264a4df046409e526d8a1240ba935c473107a23d2934c1450286032408c52679bda23ba932c4e30a09498e3c488ab071949862b990fd0ae9497e1ac889ea4bb112c61d4dab845236ac572525b8ff21f7a32bc8ad0cad49665ce8ec1177d48b61d9922d0761495e16687f2989b1f9417e8c4d1e01460e184913ca27f324c6b8913f0cb6198c42488a90c6e18e48c1513f992635c489f52559b9a41a2929c32b091e027c43052518b960674041501d8c764072927c18b02dd49364fa869b0ef223cc2ee81ad017605dc18b8945129e30a44ba891d214605441b98a14a49729544db904f0f11491e3d9924384b21e9a4efc8111c0117f6214843908ee277c49f417fa0121ccc39b85fd02fe312a920cb3d0036006400e8a8ea46324041ac88a6a44f23c468a9239061630a290dc62312161da290bc02f005a1e328fac7a723ea1e928ffc525009147d62928261009147ce3bf904ea3a311b461c8d05074146c606f919b1a6638828d6cb350036007400c8a4ea34b0d948e8519f86ca0eec1d0519b83b61b4439b4fad8676312a009c0131f59272e00989ca98b3004c62c509580264252828c01320a13eae0098faa9f7b004c7de40998026026276fc0131dbd3ea60098fa8812f004c04b40458026011204dc0130135011e00980469f47004c7d1404980260122580c01316013ba60098ee89e03004c7804f5d80263d726ccc0131b31000e00980028c93004c3244c538026314a041c0130105313e0098c4e9877004c61d4c51802631428c8caf5014a2ad487dc0dd03ba2b04693812b214224e402950cf905e1f7a866c19d03221052862c18f02d942fe17782ce9f3f004c7cf508f8e1223ba83bc1930995409e0cb81f8988f17546234f9f905e20d45808a409eaf1c4423388f491af10cc46b4c3f89fa13d461f4dd1862632aa56ec76b15ba2a7c6e38dd0953f323c54f90be9d9303bc388865e9ba3) (ReplayFast.packedGroup 6 0x20c370815d0d6103563db87a6818f312448c80d50292031a4cec7b913394e1e04e80a10a6a008408a52ef837e4bba9c2c76311221d829c1c45719a21ab29c0c163082d4dfe38d92d0a6fb1efc93e537b8392070435853799216497a9bbc3591ef54dd60fa8766a3bb268449f46a18d421a6c0d791dca6e71efc45353718e8a132a9b7c45711ed4db61ab84cea6d71c2447b536983921d929b3c03511c610947745365806a227c44e83570c423ba432488eaa6c7043404b5361838a033a9afc7f70bf62272896c8a5113e17ec3fb912ca1fb43f49aec0350536015a9adc3e31ed54d6644e90b18bca42c29abc46d06da3a4a9aac5fb10d94d4e236836d074d4d464548ec281ff03fc04b534f917622d43af534d8c4e1d7a9a5c3d52693071c0e483b0a68f0bb41ad5345806a1d2c0f98f5d11454d0e12b8d9ca68322fc154533f8cfe3ee299ec76d0d9e36e299dcaa1267329543c25337821a059c06753358cf619ba999c4fb1da14cc613187a6a65f11b447b532d8aee320a995c1c90f4e1e94994c5f31a8146d610a91b504694c9e17d8410a64b083c15c53238e2223cc0d88664a64320fc768531f806a166c2c9816302d6020c6268098a63b13ac3c2531b93e223cc477869b062e17746d7531987aa0eba98bc25f04353e463b68f909b030f846c0531580e62802989c513197d4c4601a87bb0c461a14110875f07c20f7c02b930fa28a4c362b984e31b254c2e27d93098a263b42983c7bb0d0a15aa982c5bd0b3d4c0e37b87329bf70eec6fd53018c5a4bfe8bb88cca5fb2f045c38bbd19c22e7297dc229170d4be657b8b84a5ef0eec1e38b84a5eb1adc356819102d94bce03e86f2a5e3201c5e052ef819a05b2976cbdf198f13ec66352eb806a006462c52e98ed61e12973cc03179e23e45bd52e58d9e1b145fb45538aa615642e652e38c62088c62152e1858e104296fd2dd0d6e1ab40c885c30de54b762f285b90c514b6e22886b70d5a06442e386f2a5b34364732518b83ba462c6e552d784ae0eba8bec0dd079245f20fec1fb03fa064c02a8140a41700d41658f0098eb066422a446187760d94316876b234a22bc4bd8a151d1a146428b899114c628ac22c845f08c2416c4a7808f01ea31d448e89a91d4e088c418920b07113a363168ecf115e146428b89c91d194b561f084c8a5a718b428984fb0c12181c6e152d18a4e19ba967c3650c5a03c406e83bf18c227044e38cc312d6262c32586b915d1316e62d8c60951b00d400d801d00322a32966c5710ae6170428252cb8d062dea964c1c518f94b1e2758570a5570154155527d80aa0aa2939c3291ca5496e0888670a48f3ff45ba4e53806a394a8e8d0e51725452e1b691d09fc318b47f045fd886617f2670c80719c1002613780088e630f2c39850dd8ff243727c9c49122953a3e1e192aa9c530d94714485f8f9a3e4a42ec8051d1d1bbe42e80a110bd1bae375807f0ddd17f621d85fc80b709bc02d4dbb8ed636ea61fc02d187d44de0209136a01700fc8054f0386ce3c0a75fc3bb1d7d38a61df8e28a12702a4849501595be40528cac76d24b53ff61e491949fd30f1c7fe4fe389b23f8a26fc4df1fd1375e3b68dd6a397215c9234c47815a311a8d9c3d1236543b616f90ec9fb70c847ed4fb98bda3ee285fc217217d35460668d50a0a300d400d8019003a2902826cec317413f5601a801b003200745484d799af23dca19bc0cd066d3dce01a8019003a006c5804f45838e0eda731cbb111622eba72ecb9904b630426a0c0351a81394e00d90509c57256c5fa4dd992da289a695c46d1f8533ee1dd8e6299531bec35f8732992b013467d8e5096d320e48264b6588522c225b0c0dd077e0e2a56cc42315b12d6637a8d1696ab1c0c6aa4b4d8852233a5a4c463233d195e32b8e36968b0d9459ed1cb14cd2ce63b5927c966b32a42b64af5859a1fba55ac4330ea3439488b40739986294c039454384a60eba184c01f01c502d625084a706120d02059c7c10ae902c6367880700e502be1b283a4814b13ec367928c812b008c29a409391e20c4c7534035806a2d9203ac3a51a5609fa038c3651ee500d601a854316aa2bd4052807116b222c45b480930d9e23345508aa514aa288452680751692394c5a686ff1a3a383c710873720ea42ec18b811d1fa901d627d80739e8a191a038cdd900e200d45a2827516c2241c03983b907aa0f7c1f08b3d16722cd41b2822924e6394464a8ea680e702cc0588db7099901c63b58035168a150c5aa80b5016620bc41a807116c22da448388a3114a1fdc3dd927d169100d605a80b3006a2ad44178b6500ea38ac5ac883516c21ef403988a480eb2ce404a8b4d16ca2ad405a80af00ea1d445ac883516c239745a4867f0f764514734d2650ae539762a18b5516ca2ad43a88b5900e22da4367883516c21dac41780b5016636ec3fb88a3116a22823a8c03507262d9404a8e69169a2ad4417854316aa411c5a4804d09f61d44825854b0c1214245b08a4b8f5e1e923a8cb650ea22802141c04d079a077419e86090e762924525899914063a7c141904b0f06381204ac54316aa025459a86ff16ca46343678dd991622da23a8cce90ea1025655a8b65105e150c5aa809516b239745b0862d1bb22da404986cf153a3b0c2848b490f6a1e9272ec54316aa02d405987af1cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30645d88c131d822e6aa0bc367282d538633b866f0d06354292ccbbd24b22e1aa6fc8611ee5537697786aea9b72f0c1b38400a9b304a45e254d782522edaa6acbbf0ff62f02a69c367083a1002a68ced309ca026aa67c83f11ed533638f801d00323e8aa65c52d009153265b28bc0a98f20fc5e754c5819a0452a61cc19107e304aa60cfa31dbd5266a4c88eaa3cb1edc8f254bf80320092a5eca831c4e0092a5dc4510d5952e65d783bb17a92c1600e8019160a1412a5bc3670a264f32a5ac901114552ce0c792eea90f18b483e40cb8196521aa58cd6d13b222baa26cc1f17e618b4a2654af819a3544a4381449bd330646f48c1ca95b3e2446754ab982209d460d54a98a06141c0108b04a94f15842e08506a94b170445154a38aa2138c28154a18cce14d2a4dcf892935527e193949d858e086aa4dcc190ff23072a4cc40b0d6943766078c0d21ba2f3aa4bc32b292b0c8c3f75493973200245e154919216228aa47d485291b001ca45cbbd291309d45e05487831a05b2a42c0071789520e0038bc2a9030d9c6b6547f8282050c0c980e2a8fb1dcc3ca547b97822f4c6038fbb16fd51e63168bf0a73f4e7c5c854778c5a2edaa3aca5528e737bca38c78910be51be1148b94a8db23c4880d101182d51ae3dd8502a8bf517c60e5071a0e24c867c48c0f182a2fc4a2e9320a8d32cbc5b38c1317362ec4171c36505c5519e5fa86ff1815519613a946398061bfc5f6546197e21bfc603545f97ea302c7988c12a8bb303c2898be2a8b730745fa8c191c26302aa2ccc191e2e304aa26cc1b182e5134604545797e61bfc604545586a60c029c1c4512705514e13a8c02a8a330747138c18a89f1b3c5f5544d8d9e309aa25cc35119a1b3c5e65449888e020aa23c1630332105aa22c5cb0fd9510e2e384e8a883020c2c98fa8a87f07140df8418a87b0c9c246543b837e033408c543998261b145fc45458a2618b42a28c9f131150de03f808108a54dd611483c704fd11ae485937488d311a42358c28908708fc42187948ef7242c3bd54358b82171c3b452d98ee64b62a19c34d286311fc266542f86b21ecc15452e3992242dc32892e30c8d50b662984490dca1b7c54c847902d2131c26583d303f1195e51589c10cad50ae428885325d550a671686470c5e2fa26bfc6231afd509e1ba8984a84b03440a25423821a19da901c1db03ba480a7e6c14b1f994f4e29593d2a84311442b7541f82020faaa0ec7fb2449506e74b87f921ad50660e1841909260bc4168541788522d34a0ad0f90801504e084941187a60ed2a07c4291e85503612b83b4a8174f8c3d654098cda0edaa03c105076950162cd87eca80714c4024540188661282775c5331dd6120c2428f72a7ff49cc3d553ed8a66120423f93eca7fb14c43d653fb87a2339a9fcc47908254fde32488eaa7eb0c7445153f38bee0724195801aa7e3043c33b53efa5d60eca9f6c01b27c54fae42d885925d54fa642a885725d54f9e452889d05f20d6a9f2c59b27294f8e298853327c3006402453df832a07da9eec01d0032006c54953db84c6425433b45898b1217e42e084e8a7b3252c49b8052a7af0aa415382f506bd4f563d382631af14f4e3dc87a8a7a3179c29a53cf8c2e17e4228856ca7131c649c4443da2ea03c47288e290d9e1b44366917d045610f29e6c62d1d9d4f2e18d835ca7930f7c26384c906a6065c04151e3908e478a9e3c3d315654f163d99230a44f1ac435681630b26020a6abc43313d62a848fc84a1186a370417292270302355a657c49f195e0e229e1c3db07b2015a9e0c4451eb540d63b490350ebd3fde35d84fb1fee4c0a9dfccc115ed4ef6572876b19ed3fc63d38ff10f550b26164801aa77722543b153b9888210fc04153b7888e111404153b58af6312a63fc76d1be6200463f53b388f20eba94bc2eb252d49761e0836f0472382265bccb7181100d601a925c989b00d46265251806a4942009c0350025272e01a89ca98b300d462c509f806a427a84ac03521293eae01a8faa9f7b00d47de4fa9806a3ea200dc0350035006601a8018803b00d400e4eeb806a3baa774c0351dd13c0601a8f009ebb00d47ae4d97806a365a6ccc0351b31000e01a80028c9300d43244c53806a314a02bc03500ad016601a805898fb00d463e4083806a020a627c035189d30ee01a8c3a98a300d462853b1916230745c18be717ae2e6c3458014a75f18c43198c6ca75b00d42088413058a058c04153ab8f62215429487a8a75300d47298019003a006c02487a892630f5c49852918eda4a429d3c2fb04654e961eb90008fb70f243ed510d806a007488653a3900236ea9d0c46317a5045e3368116a73f2e9c1208c02a2a31d8c3b385c30c4d0896399822522a14e76367892ca73700d43da856f0ad61a2c02b52c9806a30ec3f7510f8cde19dc340811290f700d40418c530b1e1ab201bc87b006d3d8e01a801d221d371e01a83b30f564b243d349db83224bba249c1c91ec50b8e1de82410ed608a43c48a5114b6324c61e899f13223a9c3cb83a1074a371c13d8389071a17840d882e30926060c4a589daa7330ca413253978042007c282808104654e563f987ed064a0b3a9c9c0350036006400e8a3aa7230c8c167538f84821e5a00ac3df120e00529c6c5ed09ce16729c5c0230b2e0b429c4c0350b26) (ReplayFast.packedGroup 6 0x1f043dd850500fe11446c985652a1654a497ed5cb02524bf2a94c3d52a51542e58285030f6a1f043dd85630a0a01fc22894a71b261594738950b2b8e54a61d892ef0d6949665508a5514c254a461c9258ab972f146098c1d20722ec2a85d52b02522e1c5de8bc11766542c5df4e71aae248ec73855c988520abaae3c8c307b640d2a6ed4dd0ce157165c98ae5179d1e46114879115c9570e3168e34a89f513c5fa55c1983a1b3c6035573aae6304aadfc8351d353b861208ee0ab7b23442148dc117653a766098bf5183a302c74e8be6ab7710a4ac055b9820a4baa3fdc8d1119a3b943fd8bc119fa2f4a6ffd5a72b4a20cc6ff88eeab6f1c54356506d9f9e41b447755b581e23ae2ad9c899099956c65da845d178d56b660c8bef23523012a74c8f32b5a53a2ad7ce5325d60ed2ad6c83f2b3556ae3fd886eab5307cc97786b0ab4f04a45e055a582522efaad1c0cd0089568664f8a84ab3f001c5dd559d978a1b3c5dd559b977a11745e75543838e550aacccba70dfe2e8aaa1c1bf0d5d541eaa18e9b2a0d5516aa288f0a477166491d5597857e56561a48300ab270b2410d5591808a011c55e506da0da2f4aac7cfd51f9e4e4aac6c2f708a5558e04f95630e421ac2ac5d5890e32558c35855898b321c5c35654f98fde49cca7c8862ab0f21d4172886cab0b2fac67f8b78ab071014200830f057156062198bb2aaff0a7c09d4f65831e3d92abdc28f098941de0cc9076aaeb39145a9554b898e132c1ee8f0e9f632f4c22c8bac9da73dcc7d88b00960b364c582809f1f823b4c2c985049d2b18b41b68e94960b552c58240c981920112aa5cd9308a2552c3564b059b262c142b294bb0dea55d438b87151da61ad4abd87c518b255f64798f9908da2efc7138bc0aaf7140cabcc7b9292555d66c994bb0dea2c14aba955caaef38a45c055758a061ee4a4155738d9e300aab8c7ed064a1fcaab7c8ef2adb55ac41a8bad1d122f02ab5cbbd1d122ea28c2c019151a414400d9184aad30afcab48098aa97364c282845100fe0204aa5556984a2086aab3cbf519fe2e0aab2c22d0435558e04e88632a81558673f8bc0aabf059c04b4c59a98a3162aaecb5911dd556e6128b4ca98b095c1d783b707ae5312aacc7150cdd555e13a8bacaaab09d45e95553869a131aaa8c62d200d514ea298c06aa932eccaa2c46317392c166c995491609547e0f6921a960b547caa2885310a22c12aa2d5452a3d553e2148404aa9b0b243f7554b8d6a3e5400f9394aa9311447e0554182ba059caa08082aa8f24bc920554588a21fb2a0fc3b7075e507c02255439792383c5e655398d5a54e435a50f3a1e62ab43e45541a0ba025aa9fcbf51826370c5f3553d97de3014a748d1caa770ec41d7804504ba4baaa9cc1c30195547ea8f85030f6254de37a9535982e3c5c6084e6186a23982a99c85706a25242a98c263076d316600c8c591ca60edaa97c46d175d54b65e2846d17613e46a94846d1f2115862b185610ebd54ae5e28c1318322ec441f8c389f233e445df552997563edc7c6551f9b2652ea280d0f30a02171c356551b9a3a48a46025515978a11745eb54f197862f5422e946ca9d32efc22e8bd0a70700640b64db991a224b47724b5996b220d44198c0c96b3303c41f8c148acb53a4a8a8b5929e2138c27285652706171c35c84eb0a0e529c3dd87c10f6a1bbca8d807d11621bcca8f84831b71547e00e94e38e2e17e26dcd49b1bde36e46f48a5f29c5546e22b808302c6334435b55018f761402a7bc323063a0c02613cc1718362fcc6138c1ea3ef120c8fb4565a9d254542b28b5989ca1fcca4b8c23081e1adc0e494f68acb4e0c2e385070ac6529ca8f951509c61394a7486b909d653c42b28b590dde54046f5951b08f6007438f85f8aa37314c222848d064619bc3538416aa03120ca8d8dea96b32d646f5d4eb182e37ac60d53cf998638b25acd5010cdd1596a74951529e24e0c2e385070aca158ca53951f09c6139435c84eb16b24b6c37080830d6e102c2078457279e19bca94847b003a01942fc5529891a0c74180821d2a5153be60b876d29dd54a6a4d94eb0f194f3e22b8483003a01949e755278f0a31945298aa314fa21bc60e892d18295496a4d94eb0f09548e16287f2aa43305c6088baf1bc22f52a8fd3830b8e141c3d894e92a2a139422b8b590d6e103c622946caa3b2fbc37f8c04a9e30724a78551b890a19bc38f951980365332a8bcbf5176201c45c155159b264e0aa89d497058a54463f787f30b32218aa87c40f0d6d54360e292eaaa171fec4189224aa131a943f685f710c5541e5dd8e0f176d54160039392a9eb10a4a7a8e7eaa071b84041550183921c7c6a0801d06561eb2a6ace7f29aa2332a7fc62d17e9309e3168c26a9fb2f0c60b8bf3182218b4716877306ce36f2a79c09f29e553ee5db80f116dd53e610d8098a59f2fcc5d792cf170153de2fb801ca9eb43e41ff53f586564fd2a79c0a1091d37a6a4d8de8a9e3027c0e08ed30d6d53be60f928d183553b61ab94b4a9d7296466b8e2d17e553a622b8cd129d1437686e8b92a9d34e0c2288d93004253a435b4db99bde36e26f4ca5319d223346f454e9832207040b654e78f761ed443154aba956307a582c451160a1ad2a68cc6929a21ab2a72c0190bde4a02a07cbc3182e307ca078c1aa9c7)) (q (ReplayFast.packedGroup 6 0x1cc45c14d459a8a514428084e50d6a058c7e08e610dea3d6c346856520e23ccc3e087b722b60f6496b515ba93623ccaf295e304ea55da799c0a10e4a456c271802109d6587c27f87b50106577415e8f32ac3f141c5968081117622f433980e308aa051420881132b8f0c841d7507189ca3f04275801d0e3e41c437a84e51f8200742fb871f0d6a058c8ad80230042571c45d88bd07620ebc071932104ce0514b08c7b51659516e01182310f8e13fc98c4d45a8a2140427286b502c63f0473086f51eb61a342b2945b01421c94aca84e3004213ac45d88b5117a19cc9df80e308364ee4aae84ff2a522cb4a4d8d51028a07346a296112aed58763678ba6aaef30645f395771815586e3678c049a8b3054ae08c070eda37a46a2545b8dea13ac00e85f70e3e516c838c7c10f6e41c2a2dc02309d6571c1ea83af04ce526ca2d87b50a0e0204168841108365846a5695ed95422954a7455c789c6008c8f2955cab5b2fc45d68e2916fd514628084e51f821c5c00e8f5b0aca1a34730945109ca3f0438b801d0d6a058c37a94a711765574ae395f4a8a31bd4a2895958f6e5572a28d49b12121bd427588bd277e106ca748c65154652b4a2854e99f1a41145ca53bf88220c64263407b97c22e545f7807b16f94c669dc959501053e7e1a884ca9cc314042728e610d1a1eeca744e618d1a22c434687bb0a0e020428084e51f821ad40b193bf0aca398498c871f003a22d47cf9610a6331ef439280a1116a57b2730d3bf0d1a1ebc28084e51eb63f043de8023294e1bd42b284eb120e4c6438f8e6100394c661f686f50e4a028413395ad263251a2ad6cdef28ea2a84477947114b2335cad6883f273a300a9dfc68d1162140434693bf09ca1c643dd957ba9521ad29dfc5010e321c5c00e868d120a139435a81631f3e15943dd86f5277e1d2c28380812af6584622a8410aaf7241473053bf920a529c45d8768a77723bc41f94a48d1b1404272868d0d59419e5319066a18b0f44abd8d9c9bff4eec3b0468d8a021394010868d2c221ad47e08f5b218a23ac7e086b529524efcafd87b91bfd4efe47f93beac3318b45f95615978651b402d8b98ac2314042728f5b0dea581c2b285010d1a13947ad86b500423e540c58fc1218a13ac44b96110f6253c2b08c5010d1a1394a74c6b500423e5403f8506912f1bd4b088897277f1efca414897912e0ee4a7487b31786307c60b8b9910024efc7c6561192161c5c2658351003953a63e48359098a0f447d751d9a9d223ba346c50109ca1ad44598f5b1f82138c01185652c22020427f91d90f86585420d84432c321a32b0bc7f92aef1db4419927e8d1b058c8ad86f50f961f0c01080e30d1a1c7cb0b468d8f961f0c37a87250d1a52f412d82932aed586628084e309ca584427f91d90f861bd43e58fc10e2e585e00e82591ace1eb2b0ac4112c270b44a9bc321064a1eb28ecc5012c22020427288b3294e3d6c7e084e300461594a9b87b323b2584c42b87ad06362374451561388862374af651d991d622048ec87acac2314042728f5b0dea141cb0387b12a6d5836b0694a4ac1f2f44602917d16f9583647788f3107e578aa9bc50109ca3d6ca9b560b8866391ab04c41b0601581e60b8e271835581621f9594abeb23ccafa94a4ab2b0af4aca5603975e118c5ea4dc38c5a370a144c2bd05120c02affcbd72bf335dc5d855ed803a0d6ca5d4f9f86323e7aae9c2ed0821540615e8410a97717a42fb88a2a94b2f446bb8baa9f3f0af419294a501053d6e7e0923b2ae20072280d4bb1f3e1404af686f51eb65572a35cbab17de38a45be45018a022c142288fd69eb751ac7cf45019f3e2c142b288b10a023d6c91345018a0215945828f131f3e57e494095ed2b9d14067cf87bb0a021bd4aff95009f3f574c7cf5601a4ae1aacaf055ff80fe02046b39440abf31aac2094fd78d6a10343f94f9f9fae3e7ca9b4fd79f3e2c147eb85650d5a57e42bb82c10822111421f8c17183e2f54608883f190157f612983af0532086aafdc6f52ab955dea1d813d175e55dc5f955f98d5a1ac42dd8163010553465d5846317a13f5e7cf8b0529a21bd47eb9281289b290478b8a829f3f2c142b2944d1eee2abc8798f9f059a006cafbc169083143ce3d887b321e53e7e58295f70dea3e7aafbc6ad0b7614127cfcf9f08a24a027cfc0251f3e23baa26d44d0f62140aa5ec5f30bee1eb2a26cb050aca13ac282850308a2528c04087b925023f0435682350dea52f4af986f50e3e1c5c2fb944d0f5a38747938443182e23ccaface272bc957cea4e825f003557c6160821aabdf0d945d68e97170957b63da850285130a2419655eb84522e6aaf4c0990136025ca6f55e790663072af2d3a1175932c64858cb0abc72f3c2318ba8abc30b3420c55df90022f42aeecdef29361e146328a53154629f4a568b9b1826307460c8bd7106238c2ae9cb0508a24a04ae94e0b9c16217aaedc83f1c1d57666028e0f17dd575e00d825d293957565f68bc917de37845d155d3a4ae2a1aae8c1690e321abaaa1c83317595276a4e801aaa17495c04d94658fda55c44314b05960a22c4a855321aa860452795c0a11e5541c6a2f932128ca41c2ae7c0990136025c8c255cd9826572e60e8bd723d62ec2ae3d5c72a53098c1d7550b960a140c3dd87c10f6a523c58285030f6a) (ReplayFast.packedGroup 6 0x4a3a144c4eb1cae0a22750d2b71d415a16007823b0a361e5a7fcc4fd10221e124f1d03f03b61cf232ac5db09a9136e7fc84d488ef177c02081b5011e253c4f183fd08ee136c28d897b09b20fdc3f144db8bbe195426d851aad07242cb40c1f51afd59fe22188eaacfb10c4250567b8d0e59e60db9677831607dab3ac6230cf21d7ab39d4ef0ebd406e424901aace308a4948529d94d633a4496929d190559be0878523009159b63108082acd72ef441f8bbeacd31c6435856678aee1f7a894d1291aad599661c8baeacc7040402256618eea1e4ab2ec5d50bbe29fc5308cbeaa232894b2e825d2a21156e33b855b0ce1597e3fb8eb4acb324a450d96589d6b27541ff88f1055a3ad2b2ec2191449596e214836707fd59662a5854d0b56183ab2bd3b927f159569dc86b50fd2105ab29c8f311de579441a95e2aca357f4543564f96b223c2990c3b7075e0f4c990564d887e592e1798410ac8f591c5f34f3d9e7a3702b24c6ab09d20262b23c6cf17b95396a728c68ac8b1214241801a98df0904760836518de3822a8ec8f328c648a4a8e564388320cb40b4801aac83525c0e4910cac7f166c27487ed0bea5192b1ed257059a086c2cc87ef0652218ab1dc5090ac958e629184e8ac6f1ac435681630b1e020a732c5091cc94a7635c929cac6b0ee41d7563382d631a487484130d6e53bc0ce85bd0de558c60b49579a1d255e2b17cb591b6d58b6a77952aac5310fc79395f0897f1d7c25f8760aaf3004c209552b8eca159c3b15527985e026a886c01922195496a779226aa07525c79a54f188e6252aa77c6dd2a0553ae33e846aa94f525ca2dc8532415231e00e92eb118d504623c94109f3f11ec7cf52f388722342958c84b129549664a589ab068543ce4258792a1bb165400e4de981024bca64ac3bd06ca090464a4d6f884a020a582cb5b16462b8c6ab8c188d1b0bec22a45b78d6e05ac16082bd009214b42a8456594c214066088cbf182d139628085c705121a342724551803a05a435b44e5851214042e385070f721ec4a49850109ca314c14485510b8e1ae427585b708a2141ca9185630f6219bc6f544e58512154428085c70aca2c1427290f32af2141a461cbaf18722f0a272c5c70b6e139435b819125de00840b68cdb0d7213ac28387b11bd5159628085c70512154435c84eb08a2141c3d892db0dc2020ca9194ee868f19bc33e8eb685130a2445888c28513114428085c70a0a154446186b70dca008428385630b6e1ae427582890cde05b404f8d6f28ca37aa144c4510a02171c282855111861adc62994a70b6e1594222952302d235bc3e286ef0bf200741a382889adf14042e385510a0e158c2db86b909d61efc3378d6e85c72cac5b18c1105c62e626b7d4eb1a33304472f8b98918735bc28085c70a0e34643e092b10a0a008c0108563294e11442a886b90aca13ac96d86b70dc24bbc0b6809f013a06dca3282670ece230c48483b52a562d6492c8db89adf14042e385071a321f049588505294e11442db85510d72159427592db0d6e1b840b480832a461bbc2fc801d057a516c377949b1bde37a45ac90dd14be1e5411b832d065e549a68cc5010b8e14142a892db0dc2114435b80210a0e158ca5385b70d7213ac6b7816d0cde027c0db876729e23464a3254f19bde549448594f09adf58a428085c708a2154496d86e10106548c35c84eb183e53ac6b7562b88662f52b14c5010b8e154428385630b6e19bab13cb8d17da2fbc5d1824128f958964688c1eac471d5c26556219b822f42b0fd47d0f32144c5f055dd8ed633d26f0cbd7182630646f08bb0a9fb01240228674a8a34ee41628f1304620d5c9dc83008d1b1ed428345518d1a140435385c70aca53f4a2887150e3e1c84aee85630aa21f043da867325d6587c458948eac3f587c63b8c52ac3f1bcc0ce8412abbb1404ad2c5c70a0d55ee9dc8414a8a31a344589450a8df51bc71a5451a9fa1a3428085c70aca55ec79585050a0e1bcc01187c10f6a01f4a8482d1219a5142acac4cb11861312abdd4fd0d1a140435286f50b8e364c83885072ae21ed4aae54fd8d1a14042e392b18f76141a7cac2292495309e5da8b8b17be2e847708bc698472eec44bcfcf17991a366118f950aca1404353889718a61a34a6b8c77184e138cafd86f52afa23bc41790169f2b14046138c230d7213ac6f54c279846159428086a7112e314c3468c2729ae31dc1a586df0dca138c37a85c70a0e158c3d891d91202192426584c71f6a04b43394c77888a31da613c501112e314c61186a70b8e1ae42b284eb0a0e1ec487494fc85c70b8c5d748979846140435c84eb29de14042e38c270de606740cb8c230d1a1a9c2b284eb1f2a1c8428387b10826225ca784f958a02171c61186b909d6307c28394eb0f6235be42f8c16984f13ac28086b90e2a35bc6118c269adf14042e386e101061a34838834b0e861d049584d45a1ca2a82611c68d1ade308a346cd930a031404272868d116235143564e6187b64c826a2cd451cc214042728f5b0d1a56547ca957b0f821ed4a475577a93655dc60e4f95ab2a139401094a72af6158c35a8f95031622d43b4557b813a55ea99ccdef2671565637a907129ae5654a2854d78e3e1c8400e5451800e535cad295a71c262eea8adc5f710c141c638b871900393cce5f38b9b1816))) (q (q (ReplayFast.packedGroup 6 0x1dac46886b90dae4b8c3c48a5114b626144c88641071d4b8e5b1928f15d624fc4d0836708521f343b58b2b0dea088c814898713aa315cac15215983e036c3df8be518222d8c5958aeb0dea024c60492e31117222c446881b242a3d72971d3612a49024e27d876b0e061c14b5286cf1672024c4098aa114aa288497140938ed613e4947893f1296212ca168a5f012550b627d8a5319864b8a9b0c40301b61efc5f284fb18221dac5b18b2b15d60b5c1aa9325087e2f549b08dc11542295451089df25c54f96328864701be37da9b0c4030d721b3c6348c09150e41747ba8881110605a43b281bb21d14ac695888f0a64b0b1494982c3150d49ee4668b4d2b394856a77876503161ac27bad2491eea006a909c6930cdd3fa601193e49eeb214caa64cab9cfe2eea161c22d05860c02621c2bf0fdd2d16027854e953f0f740fa84ce943353f4081867092f306bc3894879977a33f45e748438b26495a306d63326c20062201c59b2492529c2a8422582c61ada06dcc11044a036c40b8c17107e23bc06d82251046314c00188170dea5854171c1630d61036e06d82e31786307c11288790fee30443e4881b1eba2064201800717863f3c5ea8b99182253bc0f9921b0d0e2e04214927a880705cc5cc86f51786307c3b58b6316562bac29f860d18121bfc38187052d4a10b47f684028c1b1bd45e18b6315d65a445ea96a3264a25e2171c0db044a219c40d8f5d10321f246088b99183e0b8c0b987f70ed62d8c5958aeb0a7e210c6048df90d9e5a942168aa1154a31245308a4d143208fc6aa860c908730445cc8c1f05c653bca9287152caa08a460f8bd52d4658ac8a48c4285c705cc3fb876b16c62cac57586f52a4a302438187051bf25a942168aa11892298411f8c28844b0894b0a8c11044a305c1718f16886f2864b5342e3844a305c4598b9918221f2437a82e31202110c4758c530dbe0d5ca2b942d0ab62ebc0738ec1077a09045a242e38dea30441128c17107e22cc3b58b9916c62cac57587c917aa24bc5d7822922920b8c60494570ab6039c0848b8101ba45f44b2896914a634345318d191ca22b042808843245213d41b58caa85c71b7c47f86230eca23ac3af81950d0e1ac40b481f6844b1f2445984e52d360894480864911d6492462986df000e2a7a112c7c9116610dc5ea96a90f9222cc21b84e52d36232c29f886707da0b8c7ba8c09044a51240e48483249244327bac7190e2e5aca171c8b30f921394b4d83ed086e232c29f88672d0e3024112950f289108965cc914904522f546088b6315d62ebcb0182e304820d94497919f09fa21244e089c71a1a29341c68fe90c8a089221bc6f52d0e515c7ba84e52d3610dc480864911d6001c6298a9fa8a22f0a21bc6f52d0e515c27296392906083eb448445058a4a4c5438f1320ba543c20b81690af1036ea9a8c1f182e20045cc8c110f92036c1078bc32ab635ea107c6f515d62cac5b18c111732305c107883f0ed60fb494e8c1718222d8c5958a5f0a02210c91485df2429083e400876b1d82297c5298ce92426217c7fc892d09ea1b6454f40db982e304441f8e9b1786304460b883f125e2ebc60f96a30dea1dac5b18aeb07da083c5f996b5253a156c604896514be039c08496a50a02210c9148b8114ba07741e680db0249083e6088c17107e307cb51876b16c62cac575870f0e2218b4a3684651852268c21b82b721ee083c5448a5e886f20043f08c7f14da10dc52a9692ad6b304460b883f0cf24a743378a5f0a121402a02cfbd280a2a1aa87c485090644342cc88512a1e1fc2b59d4a7221958960b5963319de106439082cb00311836614860d24721ce2621cc1f0ed62d8c5958aeb17e618b4b12876b18863554b574c43936e492c7a48987072213d41b58c42ad63495c789859327715146b559450ac4b1b5c7fc8c252c495abe55096ad9aae3a862328ea09c3f26dc6ab4a1b80de312450d8e1ead0b212428c87929c3f30a43068e1eace7295452685aea27708dc1d744038ed625c4614894f07fa100a216d0c1102659ca201c9a30f9a31240b9913b085a1bcc5508a9b0d62298465d81472d0a0ae420156ab88f611f48864f7590a218642938f74ad533f3c5e156a7985218340ea8738ad4b20447fc9673984a37e2992c6d71892108c22e86f50f9a2d8c5958aeb1a2a23c44259325185227043888ee117e659cc5d756a3a182309421a532594a6274c8608947189226a461481af08064c9420049799786108c37a87cd0ed62d8c5958aeb0d2a234474d8aa11536178c4258a5513863fe47708baf2ce62fcc388862d18522614505837506e6161448c913709ea25e2b1cc59b2c7159560b19654ad434ee49d6569f815202ac2524f6380323d8ab4ec5d30f255a6e40b85930c3e1b8c2e645af8e6e1ccc91c894b142e183427e85af0f0951269d693c128915a666aa8fed11e55a5e50b860c9adf3d746b75695a782314ab47c81909ca5a3ab49cff9189159ce31186791a620444a1596931036222cb3956938cde19c42938523021e5534a7e423f847e212c75356918c46242cb16881b084958b604181f32c595a3e40c85932d1b1b742e6568b808200fc3cb4eaf9d5e1e5ab44cc53244d5a1e40b86df11fe188c475952b0ebe065434386b10d5a06dc2c9864903ed4a6e2c985cca51f10ec94d4e578da6) (ReplayFast.packedGroup 6 0x50c79681e919de00648d99664a2ab039c0a1418d903a30ec37281ef028a050c0c69154a40b110c324844b0b261ad4a9c92ef0281455667786290d6a1ac422892049b0705ac04d48e187ba015436f890303ea1a1c6c1952b22aa1c5c38c926928664baa3a4c00b0f861d24470922b0d02515cb03522b91c21d2460b8c111e2e48a437a94572022580a470c00b18361d2460b8bd518222d643e187c500aa5a4436f86871d363c5c9148bc30dea115cb01923307ae48ac20893b70c3a556c47084e50b9a5ad42b6522b855a2a5454b8c89054229b411b922a8e935a4400587c31822306c5ea87492d7e314459a56bf906a5af259ac4e5276e1b8c2c9884325364a042ab84e9150d1d260058c1b182220d45ea96910e92244cb5d8c3b0dca2cd4b5e56bb8016306c608883517aa5a4447596b92d791d260058c1b182220d43e187c500aa5a4436f86870e9230ec40f96bb2d7b3a6c5e156bb82c6489c38b8719221a0b2c20b4749ad221b7c608876b0016306c3e184e511d65accb1f95892b164434a818bc306ce5adc52a8a61130e3534144862d0a121d24b478bf29ed35adc5e04b3582c63da49c042898ed620d41448b34aa8b3be4aa28bb29ce71dac41a8c8f14a2294c6498a7d0f2639cc43656b998a6207c371951328915ade22e841d06ce3ad2b5ac58b0b1e14f2b59c61d25355aa6337852307a25a9e58c85432b9d28fe72c8c1c8db701bc51f86daad372a5c1504df79bee2852b49c2fb2a055a4600594aaab7f30745eb95bf17895a3e33c866ead0f1d7cb2ac5570cdd58ae2bc8afcaab71b7430e875eaa432fc413a8bf4a933110c23d954b0825509e49f9405a052509c48a53f78f12330467d53458dea07cc9b784caa0a7072482952e386ca1dac11483bd1d824ac606d8a5ea42b4e040b192138646104a864c367130940f62bb903ca0bb0d4442993449faf27041d04fb5902e49247da88eb0d6a3f047eb957108964e0a81ec7df1fcb29a45284fb5902e164c9fb4d6f904611244754c77803a3f92590d3b908f6132a06dca531a1a40f450a400b8016305c60880db11171bd478b40db81b61efc445800b1642305c6088c77178620fc74d922918722f5422b82b9175e01fc1e886b125de0ec263bc0db0f7e222c0058b21182e304463b8f171642305c60894570d621ab47dc922908ae35bcb01890108860d64aa54d6fa74a484a63bc88b18d2002c06d88ff05c6000c35888eb081a102c22184452c6e2a1cafe95209643305c5f28c110d721b8c62986df2452115c6b782b917862c84353871f0e4231dc8864d6fa8ae24d45f94b218dc64edc62983550dbe115c59096031202552cabc4b21a74a43a420886930d5216dc3374895a5622f7a440c9391689002e44580db0f7e002c6088be5164222045e1905d11022f0c40b8fcf1d1223cc6b78bd5175e115c480835907a24d2447594bb099a1c94800844b1f69220640b84e5110243242c9929b2502225444194992809432640b93b7275a4924b204b2181b61efc5f28c110016222c8648bc320ba4aa45e188171f9e3a2447788f317aa2ebc417845712020d641e88543099a0ebc92487ef0d622a1c0db8b20a0bb1ae462986e5126a2fcc7e7905d17a94326b1596889103314c352952289473f3c5e4420fa76e23aa005c88b102e1bd4608876b0016515c5f986df11fe4b8c31692a911d6106c3248bd5041e2f0c1b3845d130e3ad2005cc1111161bd440b80db0f7e002c95486b10d5a164c7dc84a3110255047ba8a87019a19da251c6ad0b261ac4954881711d619240c78677041e4bba005c6f50dc6314cb158bc3001623c415cc45708ba11b45ea9215175d002e37a8c530f7e2f9436f8c090e0a1c0c16b86b90ed613ec5b18b2b15d609bc433882f11da212c4a2808f185225d44d489b10682556c5ea800b13aa295451087892192191a005d62b17860b5c3df8be509f62cac57587cd0d2a0d9c20e965507fe27a415c800b0945556e36f8c530dc6205caad44a3883a534c25181db02a559565298a1521921e22b15c355102e100c2229324ac2b051ca69555ba9da4924312553586ce2eeaa87cbd90dfe2f72a41c0ad01521cf290ac64907a23582445d215111654d2958cf1717c1417640d88ef11e63a244178457175e41741e88b19150e166c7d44d6f91de23cc7e78e89105e115c5ea8d6f175d153605680a71696144c2a6488b8f9a485406d87bf0d2a2bac5958b6318222f9460f876b09f63554a288a2b11de23cc417845711162f0c7e78e8908e22f545d78d6f18125a943678b391cfe204c55092b11442037c3284d6f87a20d643df92e31216133426381f303da07d40418d6f00b20bec30d82a104ae394a445c457183e2f944458c091672370c3fb8bf32c4a5012445c45717ca370c5f996250e2a222ca02545189f61dac5298ce919223fe427c928f044624fc4a18a092052161450a836b123a1434270536186fe1932971c6212d1d485606d87bf0d2a2f9490a92e2a677217461284f8a5c7304460b883f183e20045b18b2b09f62ce4999946d10be4c242ef81b514a21c4c64983131bb94ac649f8fed2561485660f8c110ed6036c3df8be509f6485497184f910264cea971caeb16562d8c5e183670ed64b8c5508a551442261c4ef8c910c6618c4111891d12861b6406f8eb2a5c72f0c1b3842909f6)) (q (ReplayFast.packedGroup 6 0x204c456863108020ffc0bb8203284d19667708bae8acf0db450a454d96ae15345a34565ac3630622adcbd90c5a4322280c36d08011226322878888ef36e4ace961b10024abc9ce8bcc88c307cc3b243138b363d6a182c10300890b8e5e68cfd17750836404820d127d0a662b38144841b2b041c690290f0619320c6c0d7187d05860d281e08017002c3e287c30a7e5a4460d818d17020584171820d0532305c1898c108533302460b87f9182220d4137882717aa314c17982f911be23a447884572d6a552c1e884151185083600581612c0e5a441068903031a2e0406e86df0016306c0b08c170ff2304441a876b16561f0c34a86f52cba54ac0e6829917e618b448b84fd08c229b453f9195191221bc43688f109aa0c14b43446198221dac52a896714c2261c647850106ee196409242998dbe19e4470420d831a2e04b4886df0e52002c0b082e30912306c60b87f9182220d45b18b2b15d6232c3e1869517aa0a645ea820d2d790b8e0058c1b02c2305c0c68b8118225a443e1853f0f8a13941718c0908c211dc189cf1718121fe441a8b6316562bac37a86ad0aee46545368a6b14aa28845308a7d191e21741f988f110da088c18990a1188d11de2488c1718221ae43718c530c920d4c06e8f170dfe305c3fc8c11106a1dac5b18aeb0e061c142ad85650f0e29446328c9314d223c428083f3275e0c4c23b45658c62305c608883516562bac10e822306023c3415689f91912146c2b28a6c8ab7305c3fc8c11106a1dac5b18b2b15d6245c32584f5143a324c4c288f10a020fcc1b4836b1ba1118600587c30f8a09bcb48818d1836058427282e31812305c3fc8c11106a1dac5c08b63165614fc4898bd50792209c475841b2bf61ab42bb919514da118452a89b720e62f0c3c287db1bbd11863588b6316562bac222844718d221ec2ad840d08162a1ca2b8bf32bfa11845d7455b888e11143588c690ab621ec206840b2ca23542413c1dd079220d45b18b2b0d7203748628965148e297c53e917d02561cdc1f9886f20ea06cc0298307104d43161e48a53198634340398c8f1b9642dc61f88ad20a90b8e60b87f9182220d43b58b2b15d61b7c171890311d61924221861d0b9a2f0c2bb8367232a29b45358a55130e418453e8c8f0c66457447788f110da088c48c8c4685c7304441a8bd52d7a2f5436f8c17182220d4862871505c60832862cb810dbe1ca460b87f918222d8c5958aeb11961a5414ccbf32b163c5c218862d0792305c608883516c62bac37a87110d5a15dc8ca8a6d14e628844db8a611e9224cc0be87db0a025b041f9420d8ff256dc38a86790aee1ac48ca816914d607dc53e93550ec10586608800b183606345c09691041a302414c8c3b103e1b943fb88350ed643145e1923b0c6218cc47786f52552058259ac76b166905865b18b2b15d61bd438187050d5a1ac42cc815d02c24434543830303fe30aa91dc36711de3b6c4c28a7d143a21b43958dcaa18b33b49134299841a30440058c1b106a0a64b444b35991e30fc3c242998016306c9928b3509ca08346088835031a5a443e187c52c720a6403f844b2ac658ea14cd69100160a64b2a86488533002c3e184e52c721f14738923b0b26558c04181f9218a44341a996412b2e0a642624ddf9bbe30fa59ac20d0016306c60896910f86244c5ea96bb166a5afa992c18d041a1394608800b183620d4b4887c30f8a1b8c62986e501ca51243248353264a0b0c5e18c39175e58b4b44d45711dd58b6b1c8a87021e156c35380cea893002c60d8c112d222f54b5c96be841b30440058c1b031a5a443e1820d1876207ca248bf3187605cc40f881d0fee1ca441a8b8116c62cac57588cb0d2a562c5ea890319da58b2ac5c0dd0ed618b448b84fd106a562c5158a5f14fa3b241f9886f060e0cec49f96851295562e1e480dd198634346e68d270db5512638a86792d12366cb5f8bd4841b5a4436f8c110016306c41a818d0f8a1f0c27296b3041a58fc91d958b221a525ca248bc311de1bd461c86b1298a2ebab43ca0b188d238638a9686841b139410688e0ad830c4c89b4f699ed22f4ab2ac5931ce158ee67690c5a4761ac42ad8f0f1aa24baca4b90c4841b240cb59867911d64edc10648e189ca58e4b5987150cf2562c35896772caa1d823a4d2dd0c5217ac3f64289858a4a4a0c6d69100161f0c3e280550e920f744708c11183620d40c68c172aba1bd4a2b86812c7640445d792291872115c5e184432d6a1ab42bb92dd232a29b452a8a6105115ad662988df06a6131ab1dd6b509ca002c60d818d182e304441a87c50f865a443a488e100aa1a0478b86f50d5a15dc96e91950ada58ec53656b58016306c0c68c1718221f143e196910e9223841ee86e318a619241a996b528ae5572b5ac4e50ff201543408e731e2e087437a830105424044915c321043209b20c6c749031a48aab32c1ad11e950ce0e38724a457002c3e287c32d22238491553258886314c1a9963f264948aea2b8c11240b396460d418d80161f143e196910e9223841ee80550d02063400587c30d0230443e296910e920f7402a84e52456481400587c50f865a443a48c1109ca48acb1c8c1b106a0f74738923b0b26558c8869503292e2f0c8009664a45758e43408c1b106a0f7402a86e318a619241a982c3264a2a1c5e181030282) (ReplayFast.packedGroup 6 0x287e9898a1eab93037464b54bf8ed618b46de4e73abd639ca984c01b297d356e6ad8792a5a716e43134f9184ea2f8c59c8c069d3b18b427d95dd2612297c40588091f21159e5e08bf128f251745bf8bad1bce159c5154b698b261b743564a1f98162fd4316876b183a2d9c5978aef17ce13ec289860925a63a7450f86fd0e0228044ff8a53192632443c295dd05d22da2989d52104ea57045f1946112690a061408c1300162ef43de87bb262659440035313977a10a41b3800b0f762f7c27d87bd17262fb400392a516f6168c70fcb57163e2b7c5c98bbd179e566cae283c71c3d0a06140800b0ed61eec5f38bc50f7a4c4cb288bf50c5a57ac1b3962ca6270a040058bc50f7a001a834c3672b91168eafe95b28503002c3dd85a3262659443de876b050241a45638b3f176e2e1ca3b8b07176a2ecc97d84fb2d460f1c2198e35218e492c36b96aea0d31dac3de87bb20d22e2c5e3855b2c7726cc57250698f7a10a43b5906928a32e345e483c706ce391a834c42915db18b428984fb0ed60d9c76d93cd200e261c52f87f72bba23b475a448993162622140c76b00161eecb2887cd0f7a2cb434a8281158e2cfc5db8b8728ee2c1c5da8513218e51445008a2b14be2bb4330938f16de039c83481f50d12050a140c76b00161eecb2887bd05022e2c2ad8a51153626cc1b38429045239fc244838e850324143de966b1db256ccb1d8b8d17460a045ba563b8ed61ef427d862d2caa58eaad9c9050f761ef459683e103ea1a240a1876724d20714ad9566b8ed61ef4afe966b171a2dd41b384292d0f0f2c723566b8ed61ef427d862d2c760d9cb2acdbd19fd58ee5b58367045258b64c28a51192157f61ea87bb0f7a2cb40fa8689028605146ff81010dc2038a140c4fb050156de10a8046a627002c3de87bb2626001ca025597978e543c7e75475a85a108c22e8d1d0f8b2b4c5a58b130f8950b65e486cf227550165db8bb51776567489d533d8c5a2e32989c00b0f7a1eec989932d0d06001c5638b3f160e2ed4ace8bb325f62dbcade870715414cb6b168670a627002c3de87bb092249de0038ac7167e2e1c5838bbb2b3a4bec5da8d39885a1dacb5284fb012650b46488e351aaa291c52f8a55115a1cdc11f88f31de61cc40d390928b47002c45a85a290bf54f441f95068b4734e400587bb0b46300c6068bdf1826200427d933c8b4734e400587bd290a002c3de8d390f76168c0038bb48b47002c3de8d390f7649dc6f788670b46001c5df4281809a11b41e282808b4713ec400883f10be4ccc5288a5918ca010428485110a1a324c5348c9f154619bc6ee8c830fc237e4341820917222b6c5dd85a316f149de77296072a1e23ba772c4fb1dca2fbc602856522771bfc49a4ee5900220fc99c93091542513c4664d399a72002c3dd8ee5177a30345ef8c13179e13ec2118e0a9dcb002c69c87bd0f761a54b2887291bde3b945fa8c1915de2d9c5f3862d0a26530c27d8ed10f26200c4028a5f1f23330cafe8e2c9dcb3b945e38f9117693b9627d913b15c62c8c5ad8b9517de2f4477296a3218e49dc4089475078e5aba93bd339222d44ee89d8bc9176e590474d513b89f6217c5288c9326253e46b038e9a8c1f13eca3945a3a09650142d18a170c1d34e600587bd0f7659449968d3917da2f645fa8bef2c8213ec42f8a511926589c6ee83d5227534e66f7963b1bde3e4469c8def24ee2e2c5f08bb50c5a0d9c400946f930a29446bd527787aa144c6f7862d1d533fac89d8ea89f2337bcacb946f24ee54b467a8a5f14a613ec7c8532d80161eec3de96512b6e2d0499655fdabfa1932adbcdef2b6e2fb45ec8bf517de590440084fb0f0a2944649962708fe12049ee56518cf634c4b16c66f1f72276aadbc4571bde194cb1695972b6d58b623f848127262a3400d8019003a29dcb168a82ab2f37bca3788f0a4ef2e2c5f08bb5174218b493b8ec0a8df581cb35883f0c5a144c5ca959717554cb600587bb0c3651bcb288bd917ea2fbc40084fb267229b45f68bef100259049998509265a17e2b28c67b1a6219bc2f689daac8320fc5f7546f801637bc3dd946f2c772ef46068bdf182658b6400862d09f60d9c803546f801637bc3dd946f1a732f1460c8be7298658b469c546f88ae51bc478562d8c5a3b6c52f546f8016186c6f787bd0f7618b4b0384fb28de1ae43b284af29221fdca399007122e3194551837d119d51be27d93a328dd581e41f8be0ab6f37bc5de8c0d2b6e304aafec1850db556de5f68bdf1752200427d836d2aa1565e1b690d9271d276e35689db0d6d562e1b392d8aa5711647dd418d81be0632877c0f501ae43baa24c9d508014c063679300a82b0db421192af08b2505282cd05917e551167288b70a84f17c42cf416d813e00842ca816d0d6d327664e8152a707372c5b653558bea17c4274809aa64b53bc9c486ac9d7b033475e86b70b7a1ac291dc5771f2f1dcc7cb517f8b322ac27adc59915f93b860dd81c50285377e00c801b22fd374660795731ab9159ea3c8567175936e62c99444950f0d4c2624913978a2fd45d8862d06da2612474c5cb0d5923866e68bf48cb3196460848df836e062c9c14501979e2ef45d484230a01230e2de86b690f71a9c87448279eba49223e2c76b0d9e23445508a551ff22a6c65d8a2109f6324459c86470ca2)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c5c8821d045630fc1ac82ab189203ac025897f03c6048a2a2c62d0ed625ec63284fb2bba15143c2882f26bd0fc61718c230162241c1f88c132ae65b4c5f6946306b238448964c238162241c464867f0d621ab4b5d8fb90cee0444977807f00fa3d9423f92eb0b3217c42f2882b11391f161df8e8c87e302c448388c905c61ac435683f12b3a513c1b387c50d163c3c3678b2f16ce2e0c3b586d10c5a037476d8985145628744d98e2b19fe03ac61f8e511b4e0f2c1ac8b9a8f8b513cb2385130d9e519c3b593cc87e3241c46483f10f8a2f145fa88e106ce52fa3e2cf0f028e241c3e28bb70dfe23cc78b88ef08ae2efc41784cd1eca0d5ca2047c5920e001c1b384291cfe0d6454d84cd1976115c20043f1920e1a2ca169405028e001c1b384291cfe0d6454d8d851976100477d845722763b9c62c42e387e2241c35c86951ada1f146058b1b16a62eec5e68c2305c61dac211845d1d36178c5508a9b109632eca9a8401130e06bc31687129adb1ae46098bcf2b365bb443c8aa1144222dc973867121ce039c7018ba88f8b0fc448386b901621f1445b88b9265a19bc33892d10a46276c2de859f0de605cc0cd81970c862f145d995bd08662a8451089b711f22dbc8738f6b173a4bec67d4643800e3dac3b595971f365bc47cd876b06ce1f3434a95bd29ea2a8454d82ad130e32ec3198f4d1df235b40a9882f109625d43f78c9b0fee084432155978ce2043c08894fd2a76122c6a08f7508ae0d3c15187f7043a5bc4321c3672b7a10a497f8aa114aa26dc3c58643071d1f161f889071bd21ae405888b711724b6cae487c52b2d57265638b3f176e2f14a3b8bb30dfe56f44778d1d1542212c2338a211aea3d2485b889ba26e196a3e2c907000e0d9c44d87c49d2b3a54b74489b80aa45142b88619113614f415580230465565e3b59246a8eb0d9c7fe524786ce491a7c9d4752b2d0fc6ae486b910ce02c47c988c907720fc4b6983e3141d0fc605888c907721ae434a96730ce2276c2de86f302e632746058b1b16a62eec5e68cab184610a422e8e9b15422a6c2f189b719760fc264ec3b90d2a32745e28bb32b7a10cc5508a21136e23e45b790e707c63b6497d8388993b0ee400383e307b21dac64e5673ade65a94965d485000e541c3b596cb2b7a2cfc5db8b071092212c29f8aa1154a1bfcb394f939f262ef46018bcf2b365bb47dd92ca9f271ae47c986530cfe1a0cb2a8c0b1b2a32acb618b78acab59545e28bb316de5beeade96f99a9e23e2b2ad65506ce56f45508a2113a25bdc7fe8afb16e62ccc0498fceadef2f1c5b896f581ba3aca7c9c6b91f265a94b79cc0b17d654d4655876b0c5a45dab52d6a5176e2ecca0286ff1e5e5bcab52c3670f8a3cbc3b59247a48e2fd4a338bd7231a2e0a923d5bd1542261c316924717911f163e2942d97ea519c49a8be68f8b565c3e2845d28593e4e35c96a5000e5b2c5db8bbb0d163e4ab79d18d16dd572635c80b12de60ee41ef83d507c222fcb6996df0cde142400392fb170e2dbc5ce876b2b915bce24888c92dca0d64b6996a58d725a9433f86832d9d5a966f486b910ce001c5638b3f176e2f145838bbb25f62e1c37f94050ed610b469c868b2d4a3c5c70790c716de2efc417884b1b9a51046618173148e286a507cbbd1826300c5e7959b16f621e49108a0e993b3e6c64e96f197063eec5eb4c9d9f363b64ade842915422a6c4db8987197618cc9148f4d11e20ffc2008c991096084482b8c9c9f272dbc37f918c9d2b3e4c5d88bf528ce2e0c74a8bd69f273e6c7c996f11f9e33f437f8aa716ea24cc1e18a0eade333945e44f9397463e4c5cf56ef8ed613ecb6847c5ab2e1dac27d942d2da2108c31687c4add35ba45db56ed977a518cb75cfcf179d5ba65ce8d7d176544ee5d0913b17455b9e5c88c0525c62e9ab72d6e32dca1bcab71c5cb2dc55b960ce8197099d5b8e2e188a6adc310a472356df9db2001ca3b92fb19962dbab6ecbf52a5a3b645778b2f16ce2ec45cd94670ed60ef474656db9e5a04eaa9fd4672a7d5b665e48b8d28362fba058c00b116202c2b6bc10f24595b56af2947aada7001c5de56d19b7a191ab67c76b000e2e1c5da92fb17762dbc27d8731115a38d2b66c4fb1c695b2e0038bb7176a44ec5dd4a1f97de256c6024281982655cc76540b18162287c6098bbd0502303c5ab8b1f15be002c4038b4d1542295451081290f822f7cb2884fb20de2fb43c2822b0c5a3b2c7d6864d0db2310606b8c408163287c5de8c130502303c00595731cfe2a8452a8a211806001c3e08bdf09f602c2b63c3bd07962db2554caa9233d5ae6975801928fd287e00596b90f820a0434a8a1f0e525944b638e9d29122bb6214827517e22bb45f156c989f62f8ab63ce9d2d8b526c5ac945daa4209d45f1945d2665287e00596b90f820a0450f88bb265942f65f195c1217a5584b61c4fb01ba2a845108650ad832f145778b2f16ce30745cd8bf52bd65a441b3876b0c5a3b6c457898514be2644528823f2d0a43ac8a78fed127e23dc388894aad7b13ec80356bb8d621ab47dc94e0ad730a04b5ad5a704ea53627c8d49b1f2255dab59c32704d95a4641a8c1c8acf09d42b356899212131ab35cbc5181659565c18bd72c5b54547dd4e9d95de2d9c60e8be717ea20d474e48e191c22e0aafec5cb1059) (ReplayFast.packedGroup 6 0x5b845c644698ed618b44c28a151d1e29444d989ff1456297c7f48ff919f24be42a69157134e151423490e11715309e5f68b9316f636545ef455b936a047448280b10ab619ec33896510c462b2684687670ebe065c0dc81f68ab704744da80b1184e0f641ed855b28ee2e1c5b780331c3d156e4da8c2727860f6c1ec811d0852156c5f68b9316f618b41b38033254a2f7c27586851591156e4da8c2707b604741dc89050162379c85e855a9bcf26d4613811d0d0a0f6c1dc89050162156a613c11d136a0ee40588c27177a51dc5d98b9d0ed6379c34483e3211a3b645c3960b1769379e5db8bbd01622dbc6f38e1f976a1a1485e4de789f6144c6f38cb91455309e4da83b9184e2f3c5d48bed08b20db431690a118c22dec1f18e1ea143108c4e089c319d228546f7965f119d3a564e18d56984f04744da80b10ed642846138bc908463a541f1908d28a22f6274acba306da2f2422c842316262d2c569885f16e9309e3b58905016218b474a83e31db228544e08a5f211a1514613508d920a188c6bf875f026e4c3a74ac3b9120a02c485e908d1d2942f648286230ece1d7c0cb94ef03ee027c04e90fd114e229440d8864a14304744da890501621a143448e9521422b4c5a58b1317922e8c211836d08b2217a850c9050d0a1a2474a83b9211b3e6c76c8fe98c5a1dac50a89c114be31842a28ba0936b047448280b111921a1433d868900b226d45de8b6f28ee2ed47f48bb30eb600cc5c34fe9920a23243428bb509f619ec5db876b0d122dbc5838b3f158e037467f83c9122e288440888131c23431cb574d958c5a00ce1e58032936b04740588905119219ec70886890d0a0164394836708521d6c6ca8b9316f62fb44da8bde9b2b10a41b3876b1d1e3be46ca8f93ad0e2e3277cc0dd08520d9c3168985143a2a6c4d98cff169a1e0c1c7475b86b20aa41558215274e08cc26782fd0eb53a565b6836d1d1d384608e80b1120a2324344867b0d0a10a41b38e1115be2c7c5ab8bcf16f6566c42f4e1186ce1dac2ad8e8f07922f247088bc69d1f1dac5b98b751c2318b443cd0d90a89156e1b3842909ae156c5e48b7123262f1a2adc76b06ce21e406e838b137226cc4db8a630ab615145a58b1308ba355a43cc36715f62ccc5b98b7508ba21e2671ca610e0e352464ec21d239d283e1dd83bf16e121e66ab8a610a89062e5de8c03179e51d45bd411d831604746e88a0f10f25bb2507cdd11c06283c5e28bd72a2a3274b5a4a0f9ba25ad41ec83e304ea5b5208ec18b1c06338c058818b1c06283c48888c9023a2f145eb95152d223eec6b6868317050476058818b1c06283c48888c9023a19fc34182752b82595208ec18b1c065ad4058811c9c07514c6054dd187be523a507ca0f19c7062c6099573181e201c6e88aa1144235d45528a4d177a0d9c6118429136e2d5c58f8adf2da63d348ae8ce316f6037483a838f185208ac11190a098472b7c5f694630c5a4c0432d90751fc102969a880a4941f062ca478c23178a5a443b58a0f1bf730e45d84a0f831635b460e8a0f2aee2f9c93f92db25be1fdc6fd92a90d5a4a6cb5385992ac611fc5464dfb9bd23fa46db96a69adb519c4774c238316523c058811d19c6062ca4486cf184609d476c8bad16fe558421483bf2255338e058868307e24cb2611c18b0ca6523c1c98a0f04ea42f2507c67f0ce219bcb5481110a4e148c23f9184886b0d9c980411da6260fc436794892a4209d437f8b7f2ac2423408e8aa087e31a2c02a92db25be15d20c5c3f1031610d443c8c2318162b6c58d8b5317762f3422e84232a6a001c42f83e316f121e61dc8c132ae6566c43c8a0f19d2439c3418ed919aa2ea2611c18b07e2308c5e28bd72a2a521464ecfbb07c62e0a611c43503160fc43678c9c886b062c1dc83f110ce5bb421a8c0b15b62c6c5a98bbb179a2fac3b5845d0c5a54d44a6c9871aad10d661186cf25960f641f18e9483170fc40c58c0b15b62c6c5a98bbb179a108c22e84352a6a217c5bc90e70d062e9c33883bb01ce22466ab89c31bf5217e1e491288baf25346ab44358316300c3b583f1179a302c5dd8b5316362b6c5f5862d2a6a261c5509507218e3f3ca2592b7086a212c38885d68c870db450a89c11d1d062e1f8885f03162ef46099573179e566c43c83671ffa33a45bd90e70d062ea4171c3bb19a9062e42f83f105c6062c5e28bd72a2a0d9c7dd8b8321ce1a0c5d883bb19aa1ac44e996148317217c1f882e301621b3cade8aa114aa288467188c90ce219bc35892db0d5a4cb479680cd25de06fc27385ed29fa01fc0b9818b0b3e3dd432187f711222ecc6bd857511f22e1c02a8b6e99c71b3c33f86832ca9217e1f896ed07e2217c611cbc528ce45ba42fc3f105c602c467188c90d9e56f46118a9b1976541c42f86b125b61ab4ae4882f2552051c2cc83672a9e14f4156856b11221fba671c6cf18461a2c3b592472b9132ae5e393a317a1308e7c9940487e30b8c1f883b907be0f541f096d31846302c5dd8b91174e4e7c57b846d19c63f0a611ced9184632ac3388d510d6132ae33f8f330d9e5b3a611d6dd0d9e5b7a1f8c2e3120e124405888c918460fc46058adb16362d4c5dd8c0317d654d4214876b0c5a3b6c4c3898512ca28ac52f8aa1143a26cc65586d90dae1514b23868b16f2561406e8ec9055e)) (q (ReplayFast.packedGroup 6 0x1b7c8648a51143a048c60d94190d5a15dc8bb8b690c9242944758b81187633fc6e6817318b545de60d8c11182e4c4c8ca8eb594de25ea091c6df120618b47da898708d2305c3568a6d17ca20fc2bb86230fbe1d943fb88eb0976229a077c3671822307c21494ab17e618b450a8a2b12f6298c4c2896313662874485846917ca5a043118b8101ba0abc67f8dcd07160e3c5cc84fd0d721b641dc821d01de0d643b280eb05560734025812294eb0474608876b134e29d408e8bc317aa2fcc60880b11d6a45da9dfc68703d61d8a8bbd6bf18353ad636f841d06ce18b447f8469130a2f944d986230faa1d7c3438b8094eb29d408e876b182129d608e8bd5023a29d460f445b88b6534a53ac11d178610745f9862d06ce261454d88cf0fee261c22e8eb528d9269e08e8c110ed604745e180b1134e4efa002c61f000903ce4658c1b16562d8c575917701e5205606f86d10c9503ce7f68c4900de23dc53a883f1096205461480f31669514e0f484cc934f30444d39451a8ae3962a16cfd92832312481f80df0c955066405822b191d269e6048bf30c5a0c5460f83671836240423489a6a77f047494dd29b17854936317924c90bf10cc42f51b5a36a08ca62bc36518ad4e2e00f96d6a6cf1c84a6652038152480a9b2c729000d4c460e49310a4030dac900531390ce4c4a7e5ce451f950836405820ca1f70f2487d524d805649320c3cd07030d286e7228a1a887b0efc21e472f81521cba0bfce4502fd031e78680c6a0c7457c831455b88c6156a3adc90b0eb518360b5860c9fef18b47fb4f8787923e1a554c3bb15514d7e1a69498a36b2a5c8da535bab661d5292cc0ab24b131be1e38c6e868f14c41a3535188f64efa99fc1bf295d4c7e04e94c4a30b00748c252038052480a988c09d28311fa63f4931ea363242c9b3505d920e4c42626c2cd18991dde36891b0848b1ddc1224ddf803a377a3a6c74d20b94c0e35d9302a65b242c9b24b6586ce2d92900c63324013ed64808fb4a6271e3c5ac530f904653b2986c3672a9d4c1e3119306a12b098c84a52fd8922283a6b7c9011add19562d28654a59717cca5052af81424e2a26ac5a509a9493e0db924ea4a30bfc92849a798122fcc3168315183e0d9c5b18b2b15d6306c76d8a2b148e297c4c4897b134e335c6328fd922ee515c68e88ef109616bc3688feca2ef240416b885d18a63ed460b431586ce1b3c8bb8e7e81df269c5b18b2b15d60874111822904562e64624893f06b22454955851717021e5c3c9866101de0c52955c3dd2555226e05480ab094d1cbe0ea872f1135091641c82450f294a96232884b11e94a6e5ea94571f9d491e8bb95bc823b22c408e51cfab622f745e38fbb16e543868708bc0a327300c6078c0d217a2f7a895c671267e19da894c67f0ce259bc33750fd979a2f4485e8bc6a1c32f4c22e947aa1b32dfc5f18731172d42f63fc927ea1435b9c601509b914e3de4312508d871643244d94fe9974e426c5b64fb1a4e60aa27b4d57316f639fc747cd4f1b99387eab38c5b8b621b6a62bc0dd077e316a576c68b26b52b6661c8ba695931a244dac3e3119125e622e8e8e92272e7495c8b6e912327144cd827a8a0355c485f87f285b7065c0e5411d8162047416d8c130ed6140499a867b0a122244484875511922e0c1ea83df01ba2ec45cd95eb192d224633d867118262f14058889110f25942448cbd72d223a6a43cc9050c462b24464450185b6304c5e2811d0e5202c434a8bf510f224244488be70a023a72448c9090ed62f14988868511920ee41ea83df12265b045cd89b31ffd21e616d8c13178a047405895bf17ea304c482842317ce14061b384698c5a1dac43c4423920a1a14464908d21790b6e08e80b108d20b6c33d85011212108a280c46929160b6c08e85012ca1159e27d8e0a8a030b6c08e865308d21ca434a8567181e2f3c40392af153632ecacd850121ce2dec5ab8b1f15be3a3a280d59b181e2d5c58f96530a02457468a89788acf0b6c08e93350a46149c33d867101ce11a4058856721ce26d4087811129fa4614a9d825d063a0c8cb5a82a92aca1564a7787612cee1ac22b3c27515ce2c9c5af8bd3175a3ec42adc36d0776224216dc469291602c408e82db0eaa11a42ad8c0f17da159c5bd880717be13ec2148cff1a9e233a3aac9090d120f844644567921202c4342842391920f54211455b823a0b6c48484690162156c1ea88c90d0a2b622adc76b023a0b6c48484690162156c3aa88c907c2159a3aac76b0d12159a2adc11d05b6242423480b10d0a2324211c3df25f90b6e234948b08d21d542ad8c0f179e2fb45ef8807084613ec76592af0db21b5c5508a9b14aa32ec83787851156344cacd915d1f9e0ffc38882db20292b6657696c48eab11a408e80b10d0a3da42ad8c0f179e201c21192af15422a6c4db8cbb15b2387cae283672b360154200875518ad2b6640392af154e24cc3428ba9282a2b640a38b9307c6015446486b10eab1d5498685749ed3156c56f8b1f16ae2f3c5bd959b1d1f108c1b3885e9c3f23241ec95c48ab711a43b5855b1bcf09d4a3c49b587b25ad22adc42906ce261c55094ad169a1fdc4038f688a9b14242fd856a88d304740588905136a0ee42ad83d526220f7c1f096511db2309c23494770a8b2e1c5b78033176911a63b5846917b2) (ReplayFast.packedGroup 6 0x45bc1818483240a55e462c84370ea3530c6b64437886e513c5e48bef171a37044008d44886f37bc316875128c6300c5e79573181a2e4c6e088ef100208a45508845260229545108f4906d6424421b47519bde3b947228bcd180a2e4421988010ea1391631686cf0dfe431c94d836906d610dc48dd5db17a110de37f86cf0c5a37045508aa5144235d45268fd92352341c8ab8e45123610da94dc9851e2e2a6cb10516f9ca64bac63b93dd1a420eda87ac0b1116241dc87a92051d1b37bc8b78bf518262f5c5d88aef165e2d9ca33846307760d94746516fabaa18b48b7836517522e9caed8baaa40b529c40d8f5d244e3e1490a516f9bde261454d913fa89620042b29620a1eb3f5463b93dd1afa490283cd079167141ee0fd8195242941e63fb94a6a0ef02740b486b10d6e16f47c28de90de6105c0cd860d1f973f2c2cf802305a13f2e2cd82cd012d3da6aab8bb09d431a249344d199d4223ca3a6c8751012182a079c2ab054e0c6c13640c78fee227a058c0b101d630445e180f30e9a1dac005836717e618b46088b2b16c62bac37a8edb20b226144578a2b14be29b45508a511b862f947b48fcb183620d41f98d4d28325a1447b82370a2e430c22b846d175e36741db8d191732039c27e90f7018d3f2e48187190e2e44341a886231e0e229c417800311ca4d127b4c7190e2e443437a8c1f240a10a43168edb1456370c5f28a5f16562d8c575890b06a2188c78388a7105e214c3fb88f7182e23543f086d70db20ac4b428fec8e9b03ac0588bc30dea41e2079c0eb18221dac0758c0917860d9c5f9862d182202c437a874d1db626244c293cd1456335c528895b1ed203cca288c1a81e718b440a851910ce3f640794f6998120c5460f474d81d64a6a077c3d7281903ae05880eb01de1d343b58bbc8e9b1c5c38c86f51ed222c43b58bed20a2304c214874d181e04a483d8aa11aea416cab580e723651d368288bed12121bd43ad835116f638a45d483d508fe37bc3a684cc9e130f7c7844f698dea1dacb7540ef816203ac38b87190dea03bc5de96eb1ed222c46094f6997da18b45de83671312335c7b4875b1bce2dec5ef8f9389f633fa7b4cbbd08520d9c4c28a9b16ae2b7c58f8c0f169a23bc468928f226a23cc2da883b1fd93aa63de89b481df02c407587170e321bd40778bb728ee4e4c7b488b1272651dc5db8f93176a144c9e68ed907aa11fc7544f93978a379ca444f698d2a22c45d98303167e2b1c5838bc51ed22ed42898dc3279a431c515836906d6330c7d688f31e2e119c4948c29142624642c284ed09c13da65e294890d0a2ecc5e28303167e2b1c58389051a8e1eec3fb88c9186a2a8454d898706d23b641b588f307b60f642338b6f170e44dc89f40ef916203ba251c68521e903be1b380b101d61c5c38c86f5094624240778bf50c5a26244c2898b14a2370c5f386851bce3074b4888f72a5a0f5446487c128325b026f3c75b0f763da2077c7190e2e1bd407783671bce261454d8e7f251e2d3427c86d7100e2c9c5738b5f2d3103be251875b01dd3da63428623002a3be602b92608eb724243aa81f507c21a2495187bd165a49a40a2814302024bac071835108fe41da077c42906ce03bc3de87bb0eb62dd45c6968717b11d6e1b3862d1d9e3be42898b7281df10a41b380ef27ba2dd43ad8bd900b215047c9475b8d0a351c00a82210fee3da45c640ef92120d9c3168469130a2a6c73f928f169a13e435c86d70fee03bc5a38acf161e5a62077c9090d0a188c90d80ef044115061ef875b0029128e2a084a29ed30ee476a4f3f99ee1f522a0c62d06ce45bc4c4898513162a6c6e18b4d2b1e1fdc2a0906d1a8f24143dd86231a8d15067e78bc682470d3c09140eb816203ac4588540940f281c2a745418ed62fb46018bbd11521bd4ab98c132da63da48598e7f28da2a845ef8a211aea46a42a0865a9dc7241c1ef83591ef61c940e48f3e8f8b22c4ace44c1914a3b8c44f40eb81621bd40758b1f18062b7c5f68bbd0c5a0d9c76d89871312291c5508cd7102a22c4ab98fcb182503ae05886f5098203ac3e28e5917e11f1607587c5280b22c49bbd48917891f1607586f511621f14a3d8e59180d1f16b488d6c81d722c437a80eb176e51dc5dd959d0f8a2dbc95194048f8b372c8ba8a1d173a35c41ea8d1d19e6416a075c7c501d54a8e1f0868b04411f161f08907000e0d643de8f7b0e4a0724a2940eb9162241c37a87c501d62fac5fa944f2166001c2fd83590f7a4a8a075c3670dea18b49bb8b1b16a62de460580dd1db610a445789851456264450e905b071e33fc6e680eb0db230fa9bbc62d06ce241c37a947b16ce2cbc5c193cd1db622bc4c285131456264450e8be71c56559c40a87bb01d630fc728934b07961c949bb8b9a8f8b1f147448ba28f8b1f145bc8c0b174e10a471447c586ce51ec5778b67165e2e0ca9687c5176151ee3168314a8eb0cdc1d8546d8d1601543e08fbf0e4a071c0de8f20a62719041c55177906242f28b8c019003a006c53b4a7587922db2260c0b1098229d462dc8b1178929d605884c10dea45c24d3c2f71145130646584c117765674ae444c18dea128c3168315112d048e3de889e81630474608876b016103be26088a6816329d44d38729023a2f0c1b38bf30c5a30445b18aeb01621a5407788cb1206))) (q (q (ReplayFast.packedGroup 6 0x2f9c421c0c7218a210c166963d24ae1fbc11a85992d26218a421c67f2b9e44a49b384832c49117e873810907b6400438f9645245906ce063826f108622c4701891117ae304c5778b67165e30745c1876b2d2203741e481dd041a2f9c21b8f1b13d6292453f83d92092594c73187050e060d94231845f185206cc7c392971f95083627d860924fe34fc404880b0da2278c51089b713f60832690cd410765308e02280470765210e137811b07c622c44888bd718262bbc5b38b2f183a3c6c3b5969117ce380c27d860924fe202440589e314aa28845018c910a9e088c02792c327c910b6081816b0ce633bc29b4281899a131c0ca81f8818f031c5f58281184622c45fa944f17da1dac5898b4b15a602c42168bef2c8220049ce88ef16722a8455187050e062f6451089b714de4a8c8c687e111e22dd45d1830f01ba0efc6e58c2915823c32216c0c717d60a0461188b117ea219c5f6876b16261244058884317460d947a88b8d045210b41de824101b6265c52f827b1d4e08fc7a7884924b1308e0638bed1162548252ecf5f11a116be6de8dca818f0a0445880b11a4237bc0638c03181a304cab98801119a4c04550836514422ea489d925508f23faa063cd210502308c45880b107da36bc6f7862d018e2b6c5a98c0518162e9c41f880106ca4c2c544897b115e26145ee89c1145629bc4c88a1d2546320cac28b790b4a0efc0788e3716c231847a58a310cc210e452e40c7818e1b3c43386ff126a16bc9518e0f107e45ba6d7c0b10502308c690918d116236bc6058ee517b9463623c83d507620ebc95183372af210648748f2b1cf536be058828108f20f541d880e7072636bc89dc62d12b647445158cc31fb136be14080b108f20f541d880e7075e08dc69088b1183238aca618a2f14c651f2690c0b10502308c43388b10f9a210c6d78f51092218b46908b1b18162e9c5c8939f0ed60d9411483bd142a25ec4cb89c114be319489d4d2181620a04611886711621f344218daf07da031c367890710ce1bfc49a85af0f76383c417912d06ae510403f84411a424eb27a8c8b1120e0d643de83df1dc65b9411292270d62020403e881b087e05a4a5388a7099e394c312937d03f136be58f8b571806304cab98ba90c5a0d9431f89c11456291c4ad90751c1e3d3c68e83971ea236ba89dc23f218209ec1d0968508ea49622d7c6cf22762c3c5a385ae818f18b44838aef28ce1dac8c692a317ce54fc27d8a2b28d24a2452983590f7a20bc063878490870a04058847907aa0ebc1d896a100fe020440c884328822894a1587bd1dc6471a8c6cb67176210f45c14c23984622c48c68e0298470a044588e0328be02c48f786cf0c5a48e46078ba906ca201c31f8df91456291c5508a21184548e636795571e622d7c59385aea3df22c4701839308f20f5455996a101ce16848e8c6cf0dfe256c5158d75198633a45248d0711a255d439b8e0f1a3a48e418b85fc946751b41f8443d86ca18b471b8a2b146634344b6843ca31b1bfcaae516f96fa45d45d5436f9442261c323837106de47ba8abcb5911e9390e3168e42a1af05ac246801929ca104c928924898f320b4afe8c78a18b166c738963f2ae2542496d508b86420a8a7e5c43118913a3687482d088bf117c19a84a48a2f145cb304e45a8760502706c16308310a0645882809a8b1b440ec873693c7292453f8875066a351438287031852278c75d4d4594fe292439d88f5093221d262aca53198650b20d9c3c910da21bc39583350365286e0ee908b143530be86b8d7a8367077406e90c50e6e25948be812b03664f6221bca2112ce26dc87d4281886e02c41f6828128bd2a4e2cd85508e5f166c3fa42819c062444367872f17da518c5e78c0f231a3704403828116f62a845ef8f2f23a11cbe13a872f2a4127466f495fc8e5f1b3c3978d1d217606c462a8a48929b124c8748c75019d1cbe367872f218e2c2c5a18d1d1c1e0c5c2d789e081830d9423183bb0ea23d3c1d188f11a2a03047ee491b91e623bc22b882f1f791d461b28463077625322d7cd1d0dfe24d431690c70ed60d944c3898508e6292452885ae8e5f1bfc367862d1b822a845528a211aea3d2452689d1216e4a94399872f0e6d10de05888b11a8a028421b86f50bee1d44a278bed17d62f245fa8dc11542288447c8d7711e63c5c5ba8ba308ae2fbc1ed83af1f7a492413387f728da2ce45ec4751916210dc6a285ef0dea219c0588751104e058c35a8f851a2e104a3a8d4591bde383448d87511e2e30123a8c6cf126a4a9472244379a8a22c405892db1d1a089421b944f17da2fac5e48bf517de3704b2088011542320459c8a55144215dc5ec8d7b11f248a435b8c2f171a2dd422b816b1f962a4a21bc8b11a8a02c41128e8d10ce1d444588def086e38366018bcf2ae630342198dc110022a849808e0d14aa0dfc3c34437886e246e48d8bcc886f18b46f790f51b8210dc5508a212a3a191c23284fb1c8a2f7287ac6b92c361ab441f8577190110de29f88b1016237bc96d8dc1154228846e6951b08ae1194b198e45086e549c5bc8fcb87c6150a112c599044a209a746cd450142027c45880b1091a55e40b188271d1935b61b292fe9a8b22c40588d450e4a3cac24981c3038e07247c2841921d21ad422a807f0332033c7e54d459162219c058907721ea) (ReplayFast.packedGroup 6 0x3f547bacd1728b504365c18bd7176204342318365059a3dd47c38f5d08364e02902d20525a219c483b92eaa53722c433f83e300aa4a6c90292d120ee5ae294dc0550e3e1c84b5c945b069e35049be50d78cfe0f64833929b22ae4b4408892ea9e233e8c0898f10943735dc47ac6cf12d22db2086c86718262bbc5c18bd717622d9c597836508c610dc7c38a49083610bc218810d0dea4a9447a884914350436338884329fa0434b1290d706464a4a806c8d1119e20042b2420da9c21ada049c20d031622c4063900d01261a0c982cdef260a2f3c5d48b3918254c166f78de10ae22ce4655ccab17992ce61b2843308c60eec66a8ce91a1a285498988d08ae32e9c5d08fb71671024e3148093179e2ea45bd85711825024e31480c70ca6024c35c856511165aea049c0931bc14b5e9ce9620a01b1ef445880c701821bd438f872123de40341f1862920f257fa8f7d0f5179d4036806907922732f346bb8ba6a0f343d45e390791fa943d66bb88f32482115ca2d500d97ae2ec45f38a8d0ed613eca2d82cb069e529c6a08f5d05464e0410e841b27ed030690291ee812703045658b0b16862e7c5e38f4f1b765bdc0498813144223cc6aa94f1227103063b580c112d35be46e040c195762ccc57d8b6d1b824034060420d8316031c1ec9157041a22c483391ef12d2300c5e78b7b18263034b7c939c92d3031c94d80e703160f648ab88b120ce47bc106826f12d243d294dd06707b2329433b912b0762094c35b84851a8205aca65506787b2455c83391c6a3df089483b88c69ad72f9c60c8c911ad6377287acbcd18162f7460290f52745419e1ec915723dd25a64b48bd719571b3c655496992d21b3c4fd906725362a844b393a32c1d4a6e46688012c41419e3678b0f168e2b3c21b910a93f72dcc9d18b7c92d3530c5c18c1911e245f422b896920ce0eba106c3d913f6083292ac21d05493ff633786711086149c92a442d8cde19c47dc842c8c532b6c58d8b53179a302c5d38b7908c617061b2885e8ae30d947fe41b38ae615c42e086288317062c0d9811d0dea4a6a961cbbb179a2de420e87d4a53755b494bcef72a9223d28e7cf2f116224422afd1cf17690a0e6038bdd1bae30120c5c1b3018e22c4488929b050652142af96b50315157e33f810907b64a5c339855f11910a0e06392c30d064a6c0d9811d0dea0a0a961d29b165a06cc08e86f5018e4a5c141529b9162244406381b3023a1c8438f83d9232646147c882570766042402c83af06460c7419594970fea0a8417e86ab18f14a5e08483db218b4e2ca3f4d3f9ca64f5a1b1c00717650a0e870800717762ecc5da8b8705062dba0d9c0c7036622c41b1867f1f210d8e0d983631a7e431292acd5124931adc98286b09a7f06cc4588f9106c624440638f2f1f3a1bd469f4f9d8ce24b4475e8f9c86c706cc45889110dde031c7c891932bf60d8a91ccc1917ae3074a0d8b9a86c719bc33891290a4e0444b22801b058e097420883630659464e1ec8f1a9f2337bc7c88b59232547be38f87210cd2394c65250fd979e43f460651d1981a30546178b9486c70bdc1b151c78e3e1c84a8c515789064b5a87ecc0f17261fe471850c596b23fac7a58bcf17124b8c5e84feb97562e7c5d6941b17093d2e231964e9dcb43f45e94de5877637926a1c0dd0425247e48f917c9a7f455caf191571e2e5342421c66f0ce2139c216cd510d6d0a5e2418485230906ce14b81b31196031c69f867f1dca10b4ae788431a863b9433892d11f3a041c9758e0f13a21ab43f486b09c1f58f4a818daf85f608d2421c0c70cfe210c4e891c70ce24b4435686b102221fa49754d3f852e06cc46580c71a7e3fac70795cf117e3d2c38f8721003643144e88daf2c8a54ea7a5c0c7209258f47a582351bd25aea824c9d10d621ab40b485990fd2231a7a5c2cd2a22495c3f783af0b320cac4314e0f818e06cc69f8feb119658940b58cef117e14dc8248d43018e05ac67796bb0cee508c7074d3f852e06cc46580c7085a3d2c69f89d11b5e44ec8e3c71f0e42575c8c6c2fd046944ee3378fb90d5910b60d98feb018d0a5e0d988cb1222031c216867f1e5e3c6c1ec8feb1dca3e8c1668f9d0e3e1c8400d82512aca086c862882d0b8a172414b50c5a92e58027cec67125a241dc0894ee5ac4a05ac6778f9d0e423b9400c4f9d82d633bc3388c6920ee383e7c289d12a064baa216c1b31196031c21680591fd643147ce88bf117644ec70782cd003e58f492b87ef2b6e1664431916f863e0aa289dd6a704a6120c9eb4f9d803e031c69f89d122765aec38f87210a6e3e7289dc2cd07b25a9c12996452aca1c7c91350c5ab9e3d2cb12816b19de22fc45d904901e62a5c9d39292a093043c24184851ca60eca7f5c8cb0b3643144e892a90d6a535c0b182cb0fea0cac7e5c4111ea30bfc22a4f4bab9e58940b58cef0a6e19bc339872125d63b9616594972526278e17f8c78885b06cc46580c70d060f8c4f1842d13f634fc707c9d11b5f5aec6a1c6f52ca534fe16692570fde16647dc88630656580433749fb8212350a4f1c59b218a274495486b51f82535c796907b027e19b455c85c90a0d10b621695ce841b1a0c873900109064d9a0d9c0c7036622c47018bd718262bbc5b38b2f183a57345cd876b2d220f1c61787f708be2e0c06e81dd041a)) (q (ReplayFast.packedGroup 6 0x1e6c6078b931d2e3032134cc13173630649718bb0802703244588a250182024c0638b2d00261bd438f87212aba241c2b882690ace0084a6b847b06a2359c19684c1117622f49a884cd2772110420681f90b1e038c0a086b50cda510a2b3c5370ace51322b8c3ed021a006c23d82c70822106c6f7900d15422954a3884fb1129159e483816b003231bc23d83510882106419284c1117622f433984cd020607e2009c8b1144a030404980c72d7637a411a8013003e159c23e847b04d6086c20786b722563ee408986830cdd159e009802301920fb451280c11162043404980c72d761ae4248957902c6538437985090a6e16842e790a10ace30345ef939d184a183a2b3d0a10ae21e5c421843b087211d423984ff273a39e465f44ff95c62c8c5ad8c4a802722c406380c12d7637a4064809309fe11f423d88c705a2004c1b190dd0a5a0832009c16b00264a4a27fc0c9144a03041f688b1021a024c27f8907018e5aec6f496330cd655e41b1816329c21bcc284852d003a0d44b7188bd26a2106c2b34843a4522b8c5918b5b172a286c5f045678f2e30342b38bde8f2f37bc8068571154229843cb8cbf04822e5227fc8b101923e421b1c049008a19da064c8b10182024c06383630cfe293c95180c90e3e1c8442684ff147a3e8a064c67125a2210c6a880c92af2007c23e8112949f031c1b1867f116228940498a4f0e3e1c8427f918508f60b2c90596a124e602042c982350fe652742e496392981293e33f866f0ce2149c29180c9059a50fc8c2847b1c1e482cb268615846a3eca064d4fd0192589423d860c86c722c451280c10126031c30a83630e3e1c8442684ff080628f600d847b28b5100ea608683080513fe390871f2c4a11ec00c4403947a29dc5478a8b1f3a293a1b1c0c72d7637a427f836300460b3411282350a6e086ca70826b002631ba1b1c0c706c6164c40c820d0806012230ac8b10126031c75788b10c290d8e06383632d752896063809311620f7c0608a250e3e1c846558fd30cfe1f0411086ef230a11ec1a68f3320920b1c1289642a0933c440b590e9083208cc8454f3380aa4aac1548a97042a3cca7e9c3df1f2200541ac87bd0d06016415482ab1a82394c19082511e674e9c2084cab818e2894390871f0dea024c45883df1e6619fc1108caa9e67031c51287210e3e024c45883df1d5e00541ac87bd109a1a0c02c82a905563504b1295b69d5f1c8438f86f51957461423d8d6724152896063809311620f7c0608eaf2d7628946554eaf818e024c45883df018219fc3e092d1044219c41f88d512af211f423d9184944b031c04988b107be0304b5d8a250c2b024c063861520920b3492b96b10fde166423d88629a4b033c22080e49a432ec41b28bb11706345e1df8e5099573e44512c90706b21ef4b72466b813e02740b480970aa20b442de957a8c2b031c96d80c101265aec4e8963f2b9e13feb12816b08fa11ec67788c686c71bcc0b186b72256166c02240c1812611e445880c707aa2acc0888b19075e4004060871f0cda56bc939953b06360c84905841108324ee43558f0f09d2133427f89071f210306060809308f222c41ea80c720022acc0888a251e660ebc1b18def2af23c3c11b8f91120e1334264835108364ee4729900d0b1618545508a5514c219ac3078bde8cd73abc33585f9105e1e52512c67f22524b447e9801a86c75a840408593244e172c92b8a248183031c04983d51566044423c8b19075e419c8ab85431ca656442ca852d0d6e1ab40b188b10de6170c2e385cb0bf22ae4377890706b21ef445340938126047437a8f8f1162031c049811d0e421c7c655948512d20d8c060959e92d304241ed89689957031c049811d0e421c7c37a83d91956095c68b83ae9957122cad749fb869e095c15449699a42400222fd0ab1825062e36795bc8183001c7c38b6e8127062c06388b108be024c37a960d0e421c7c37a884d21ea25a448d8a908127117c45880c7018219fc049818b240a19bc6f090a10a1232ac5508a6113f62f3c5cf8b8917a2090469249fb954229546f78b3917522e144fd8baa88bf22c40c580c1018e19fc049845f20f244e437a9459227e2a8451092e71e2e30145be88f917a144e6458867f22524b4483b96452bae2a5c9938234a0f34d148e3920499571b3c96b4c6fa426105a426c59b29ae214c42649699a2e5892060c09307da062c06388b112d2043406090a1260a1a0c63740c181821bd438f872107da043489c907923dd25a645880930316031c22f8f3326ce32ac4588f33086640345508a5514424b9c4b48b91180a27ee4008d7a92d31b3c4b489faa6cf22c406380c10e3e1c849a291c729ae006c00c88bf18454d16241945a995732ac5e75313914e227418f835aa54b2f7cb03892f174131be049929b11ea1b3c4b48b7b16d631bc5be529b973e2f1c5b88b891f3b0d943984f878d9e25a2799cb831e662e6c5f38d39915a00ca50dc2291a7104365f384fb28d1024e063818b0126043445890d71f0e1bd438f87211f3a18a450d93bb18253e7633f83e300aa5ae41a7907b26fa3c840a283210206511c0714f87916219fc7ce92d10cde19c41f190770a46040c9758fa3069e09449be4a1b94362f3c78b8bd0821b031c0c580930cfe14fc13788b121ae4a6c31492050dea1c7c390810d1436) (q (ReplayFast.packedGroup 6 0x1ae43cd4a918c2e1a14a7184510d524d3c2b54a8f91622d643cb949b1bde2a3c54886b90a121e6e74788cd07b62a8455183af14c23a7c11b879b21f92a4645896332af2031ca4d8def151e1ae43548e8f119a0f6c550953b14aa4c742744a8f96b2526c3568577108632048e84797a936530c617452187b2316498f85430a42573a14bc8b100260a5c4268a250f2e387c1958a3d905a0bfc57e87e98fd231ba512c84d2af258cc0b193ad144a3d44346963d2b9d213604086dd244d165602a83e328fd0a5e00988b10b2a115c14b95890b321b740328afc8b2b004c45880c70a7255e40b18f2d0b2a2134ac485990dba53bc9d68f512a4521368c282cb24161044939929c8b2b1a143e083d918b223241d895890eb22bb419b45399162004c29c86f50e2e1c648c296532aba1626241920b059649cc6ac83b7075e0f6c59845398d2a004c39488b1050214e4377949b15162d64b27862d2156115c2318c352af258cc3978aa102d235d42ca83d90b1233141d8459596b2526c8e3945d17bd162645883d918b2150cae785950b12141c2744539802622c4547884d0a7214ec54892a8909b4e8c42693050f2e387c28382cb105a0bf417f8ab9293e4a4c51e484dac664a944268a411e263ef4548927324ad4e8e9d193050f2e387c28382cb105a0bf417f8ab9252655a29d1d633254a213452082cd1f7a53bc54892732ac92a3e00988b1018e290437094ef058a2a4414b8a8f2c663d443468a2529f12a46a7782c50dc21b745488599151e3d443f9539fa8563d743f8538ba9364e0450dca1b2c9d4e06a618be72666304a739ce730fee544ca4d4ef992121a1478487551df10d2630e874b27720d2490a8082a6cf2a5c04196292c0a573c2909184a6b72a2c7149327949e2e0a739c0571ce63a3e5458a4f1d1e2332739cc13183a51a42758e7285371eec797829b1d5e229445383251f97451c7e54f698af23da424653258f763cbc14d8eaf10a62292982c6dd0b2657442bc848d06461fd2940d2810626542a8edc7730fc13e4660e915318311e5e246871902d2476c3cb93249c3f525ca89848d29de1c6491348e197ea2bbc5b38bd717622e0c7c88071086210bc4e08cc31c3e2382973cbef19fe2df2617cc13183a2f5c6178b9a9e973d2c5eb4f9197ae118c7c845218c2e148486e94e2a5af2f245cf8b71259b18b471b52a58e3209a294ed6330142289404c9257a93a38361178cf59c1a1a32109d1ad27ba45c482892411ec603c406e83bf009a0d941208212984f37bc92b8c270c1e29446498cf52c4d49de41f8c26a4af2f7c5d08be125c62e2a909d35b0e323a722a0c9050f7a15045648058a40b2fd46098be729864a228f7c8f12baa578c89c930aa3d72f3c5c48bd125c62e7a8e3ca550c1d44fe5ef8bd92c0e2f84b0f929d14bd44e640094d09e673ccc344875ea25718b466f50f5a54a2f1a68cc6f50e2e1c648388019151a3d8c7ea801b27ba45c482896a313ca00e451a89351b86355436b8a2b19d234626cacbf517ce2e6c6ca8b82a1572f3c5e4930b178d42868d68f6327ba36548b8508b86b60bb417b8410a0f3186c7bc875f29de4944b255067aa8e3f52824c2fd04653ff6a7796369fa718b450a89c11c120e940788b709f633d44a804f9d813a028419292730832104415281630d193e465fa8c5717053da618e88a49e671d94b3c86b09e2331a416382bd2c6e0262757cfd5151a4f7492092b923590d261a48b208f8f24243aa83e103ea1a24934829f8f8e0a7c2664ea187be554a74ec3e103ea3a8273cc3d9194a35041d84e0f936633ea6e8ccab0e5d349648481f50d121d8a655ca8b0c5a37bca4d96c517be0d94b5e4c4d87c207d4344813e96c318b45d14a938dba4ee4547847d08f64614548c45700ca3d6a547d4ef05123c4c4264a8baa422fb225fcc692552573c34a80130e520a04b5096b11e2617143fb841b097e1a245279117136e29de1b28b60949f2dec13a8b7e948331a43569589244e213400d8c4d2a060becb1e4a3d951e009452091eb152128962cd92a929de4944a914a1babc609d4af2484dab9e166c95486dd0a0e2bf455c93550a75210eaaa8bce8f2f544c1629251082d1cbe7b48ba88acf0d941dd8a5c85033a746094269836605a4b1995e1012d06ce04e809f1525031e0b4848521d253bcb344093813e41da009c0c70126004c08e86f50e3e1c8445885670cfe06cc48387bb04d20054b699505290a001c1a8959f2b3a2e1c5ce92e3177e214c89641b391621bd46e891852ade19fc4b4847f07620ebc33682570636015c0d988b50501159e45880c700260474390871f012612442b386152da649dca424615920e0f7c00a83590f7a1a0c26080591f6109a648383d512d209a42b8ce5327dd159e45880c700260474390871f0dea024c6e891851f2255bc23f8b19075e54ec19083290e5d0cb606e838e84d30d4423f8280819301fc03e882c81830ca43fa40138126031c0608a250192004c33f82690dea1c7c390955d120e4a8c3dd8057065a3c4400d82c708f60d4420893b9087e18547a0432d8e421c7c010816b00324b34637866d1a4909a606380130cfe22c40648a250182024c7fe866f0ce24a8c08385090a4e148c75e92eb1bde526cae7847b058e104420d843f046a527411b8269119e2d645508a5514c2) (ReplayFast.packedGroup 6 0x1ed48fa8261053d0d263d68ed3043257da14fcef5075e21841ed922e84a7094c14f82f397a22ca403d429fa23a20cc86c425384a64a6c5e64253965201ec1298c0717d6521c5c84253a1b25b646be825285375184ad6428197a21db47724253974e2e845d5876d24fd08966638be084271eac93987a4821b1edc29a8c870219048e2f885ed0f4904763d385f50f55043629a80470f5503ae97e8a74818f004c06380eb0e2a0472063c8b10026031c38a867b266a19c4109810d1212048c968905d2ab64bac23d822482471c54338821322763ee436e94ef277216dc208847908f610b446381f50bce1d9a086c013018e1c5433d8671021a048c3dd88788247031c009867b0e2a0434968867104264bac09188b104a6115c2bc82812c9d0a5e3e083e324f90a0642695252a262bf403e8f510fd1094e3978715144a37bc6f08b391085084e0b481c52af1048e458912921ae0444b2295d7045e3834208410d818e004c38a93350a1219ec33883ed116244ec7dc86b90dba1b84a7786b70b6e05a4091842d042614f49cf810d04a610cc8f542138d6e05a49c5962b1449048e00980c70e2a4cd47dc86b702d219ec89d94ef0b6e1b8435c85090ce222c487381f7024624149cf87671bde17ec30d88c704ba120c208841b0426094e6f788d115422954530860f17be286c3c9421397ce304ca618b9b170601346ad41238026031c38a93351f721adc0b4867b227653bc091845718fa2ac4b27412391621c5499a8fb90d6e05a433d913b29de16dc35c85090822289420d949b2702234c5508a550246210c30790e51715048e1ec825d0a5a5a9a063c8b100261a5406389090246084c37a87170e32094c3428de70e5e46141a48ef9117a4d4420d93b90dba1da40fa935a84a7094c23d93dd20a249048b8862d0a264692129c3ed1162094c2a0875b021a4284a2d829e84a7242439482810e5e46143e38a8b149e38a420d84111d420b2c14f4213818e048c009890907da22c410986851e124174aad822508fa11ec8c286170ebe1d9c35c94ef03ea39ca112d3b92af258cc14d841102d2058c377882526cd084e063812307da22c40098253165a043414b9213053e0894a92881b0536529c23e8212853f309c93b8b952d8e01ea14dc84d2d410a5e1f680c7024622c4129810d00261cbc6558a93052e11f425f4253818e22c4009854104a6115c23e964f052f2a4c52042538d2a004c39480c71162150414083df024655e40b182532772020c1a9968884a721346e841238026242423c83d515660ebc12981230e2e1c64ad7412387aa11e400989090f2e048c0fa86872ab64ee4264425386420c6c20c84cd03ea0cda091c3d508f2004c48495790f2e3cb43aa81f50d12168c14f8144818f22c40098297120a031c38b871905e6048c34287bb0c4623249308f6904a60f9409b84a310f653ba129c7bb1ed24c9414d412385e6004c06386f5052e22c40918d191eea5832091c2f30026031c38c87170dea0a5c48288b10f7a14f402c8eaf069e3dd41298f69287a15e431082a502460bf44154253869e1ef44588f9d04a6451c09142f38026031c38b8297120a0bcc34287bb0c4623249e1926085e7004c06387170e32097437a8297116234649a28483116237bc902889511de0bcc1dc83db24ee01ea179c3af046e28f212ec5390b11031e14b83ed1162004c290825d018e0bcc08690f523d6471c27d91ef08664bdcb068e0b11da2c12179c0c700260a5c12e88b10a4224143de853d00b214ec22b879b0dc253bc1aa88f1105e227c17e8f5105e60a9420b816928791e6e29e87bd120a1ac40b49679091a50f43b1834f268114ee29e87bd120a22c4abc816902c659e41298eaf0c363ccc3b394ef117e0d5415582fd1ef1094e1a78f9d113e3d047d8882a818f004c14b825d0a4237bc4828253018e186c3cd84570a762a4435c8a8e9523186c05089050d5a4d3c2f893e6951f23c450d91c715423704a6396209437581c5ef453b9162365429d868923311e6e009829704ba031c12980a12116286c1d888b10a4237bc30d89051e661ae429d879b2af1286e48288bd117e41e23cdc33707b60ebc11b8a8e8a772f9c5fa95eb084713ecae1425d8f76108a063c8b10a42004c06382530f36120cb199579052e241429d8a1b0f2e59e419b88bf0ece1d8c1db86210d52097428384e9008d286e12988b10a42004c063879b09060f6c1d782371162286c547d13f147b37bc8e38aa10c1e29446498a3d179e4b046064a3d9a921e542899640943737bc60995eb1ad51e6e00e8a8d25d63f5400d8e5300323d8c2198a8313ca00e451a83b704520f1c400845720e6355a129c013018e0a5c48287bd0a7214f421185890c361e6c0b59679066e1d9465286dd29de094c283835526aa22923cdc6b10d6e53bc1aa8d848f2f51d4abc4589a5d639e2290c2971162004c112884d0a425494162881b294e1fbc41790671b6e09a229ec9050f7a2b22290c013268a031c00e92eb1ca614f42828e7907664c1c1ed90a0852f004c14b86f50a42557229cc3d922ad148638c88b10e2e46142c482cb0a424c1470f857914791486208841902c61a9c3558f5125010a5e45882970a421cbc50d8f4a8a430a5cb1780131162031c14b949b1bde1bbc29c95792c6614843cb8b59151e2a4428485ed0d5a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fc0b4816302d6102c79694df1a8207ecaf4848329ee1eb445d88bd2c6e1424a0181450d7218a421187e8897f031c129809306c61f1c45886b70d6216f46f48f850b3e47dc273829708590d8e06387b51162094c25f816902d6103c1b192a913a2311225fc0c70f6a22c412986b70d6216f42cd89d10de6525c0cd860d012e0d8e1b184be812722c412980c7012621e61098d4118fa1e9a3e3c32b10c10fc6aa18fea85e70bcc5d54297864e1eb2129c0c704a61ebc1f88d35052d0fc612988b12c66031c3d783f1013e028442a811d024635e43d2852f0bce026c12a82191e4e10640b187c7120e4ee4474889c8f8f1ebc8458f511dd919ae6058bf517ae35f45d843f1818e1ebc14bc2970f8e241c4589633018e1ebc1f880470f3637a43358213003a14941a8885709810a5e06387af052e1f1e6d0963100350a5e4589633018e1ebc1f880470f360a5c27385510d6e215c0b187a70de60c6c2e585c31141011e02380490f551e6e35686b102d2084c273804887e358cc3ad884f1eba2c040b189bc852f22c46f480c70f5e1eac3d2885724e60b440b48f850829094e0638253116258cc14b83f1013e14cc33786770d06044c1ea83af1176098496d93550f490fc6063825311620a5c1f8949b0f3607fcabc814702d2537caf98303058e097c10e8411083610fc11a91b507be3bf44ce87b7190e0d3441782a90a120164abb8683201a19c45508aa701ce29545019201044a1db43c5802f09f613d45ee8b0f168e2e8448e8f4f11de1c0c4a74225980a089460a479b818e22c414b96330f360fc6b1980c7112a274435692a90fca3ef41b14297818e094c458963307e237a414b809f014221e414f87c7023a1edc3da835d14ea565481383e1118f22d426347c78046364c4588f2704aa4ee42e18a750c1f14a49cd429f818e57a496d829b8a5e30b214bc3f1018e22c4b19860f0f8e008c14b87b70f6a14d453a834908220c9443042978046031c4588de929361ae42db83e50a1214d43d18861063e3ecc192829f043a104420d8235052e0a6c3cb88cd154226dc46388ad0c5a0cb45ba47c78c1e031c12988b12c660fc46f4949b0d7257a4335801d0f8e1edc3da88d3aaee290446647c7a93616dc284852511a655dc4968a3d04661bbc27d95ec8ddf0f7c12c834d0545183e1f880c7116258cc13489d10eb62abc3da860e87e3094c0638c6907e21bbc3e395e9144a1ab253ad5772936106c8068a41abda13ec51ecbd917ba2f8c7098be0944b02842f881230b1617b470e87b7277249c43d648c791a61e5c7a18aa1144226dc71388c7144a513c6e58b74944b1bfc53b8b78918f58749c14797a8ce2fd45d88e2917050fc612988b118d2031c35686b10aee05a43cb94df1e22231caf4859f082257cc12f80810836087411a91b51b3a1edc0868c87105e0fc4284829b144a526c8ca88d2944b29b453789b7154652b469048d3980a2fbc54e8c18918f3c44b1b843f08211e5e358816904a622c463480c72552489c21f8f13008e012458080990f56539c25f4253818e094c3cb88b12c66274496d88d3013e14cc7bb866f0cee231c34181131176386a469c0c704a622c4b1992db0f2e274444a88c720ee3e1497094de918f37a4af4940309d216f4379961321992256b198269155e21ee00e801b06c51e5e63486ad0d621e5c29987c70be2538470e83628f2f31a435888b102c605a43cb94df1e22104434695f30f37500c33788bb0b6d1e5e358816302d21ab463492a90b260d8c9d685898d1a57ca129c5890142027c06382530f6a14a46bc85eb0f2e22c4b19879b0046321c6c9939a8f374b6ca9347978b12031c12987b502461ab2179cbd1182a53445ca833d1551094e2c480a1013e031c458957902c63cb40fd82530d7221e46f48f8529361044abb88cd05a20864550811d14aa1edc45d88bd165a05141d782f284a7162404f957902c607ec79688b12c66031c37787c70d5a1e6ca4d809b0bda048c4568c870f2e22ec1298b2d24dd21e67bb969513a11e6e06385890dde55dc412949b0f8e140c634809b0f364f442f685cd0d5e058c04182c10822106c346900d2be2095413095ed2bea13eca87479baaee526c0638c870f2e1e6c1b2944b154257b452a89870eda1e04415d06f17c11fa63cd892f05011f1e050809f21ba1ab23cdcba3174e1bfc7cc479784c2387477a83af0be23982377cc6910b24aa47de809a8b13031c458963320ee1bbc3da858913a23e143ad841129be16dc16391fe8b13031c37787b52af2058c45890772c661624a6f85b71e22149402484110d1a4c5a377c8b120ee55e40b181fb018e1e6c35c89d11f0a1bbc208949b29be0c841929577119a03543d38aa1165a22ec45e8a550f2d1e6e45890772af2058c0fd9633018e1624356949b29be55dc788944b08222a843468a552be657a427385b70b4622ec45e8b2d0f2f54a493482f384a657bc179475bac6609a4557801d0036012429046efac66031c1348aaf0c1f007425f45b78f561e9419488608b471edc12c87aa8b1358cc0638269255212fc3da8521009214ee7de885b003514869ff8ed2897f14d4769885b003645c463b93dd151a00943678eca885b21848f24423885a2fc45cb8c1517c608a43b68422885b20cc5f084fb262a331a1f2c7a704be0864afb93a8853f) (ReplayFast.packedGroup 6 0x4ee4160841108f23a74257460fa8f218365bf8b9700662f8a283c09304d2031c0d9859511621054216949b00460474091875504aa1ab435c8d930a0e12be6ca8d5314aa2884a7484fb17b237345b942698366024c306826906c31ab42f2934e84d306cc05080c70c1a1edc1b087b5012622c42ca842d082a1ae4a7782c104d2086c6d7841108ae12ba134c825046e098410a960904d118360638093036616542168023082a028404f88b1023a048c11b825504c21ab424686b91b263c9c283841b04d11656299933484d3526c1348289119a2a844e1836305e5141e30b860e885b031c04981b3082a0284458842d0a0e2094272829b2bd205acb1986b708f217c43144507818e048c35686b70dba05ac04d852f09d21e942f585070b131d5448486850ae63c2402b442d818e06cc0498415116210b441284e5053657a406387b50f6e22c4b198c6908ae1ae4257d49b1f2223345508a5529d212bc27d8229171510b604988b1018e06cc20a85cf013e0fb434a811d02461ab435b86b90dba53bc0b5809b095a134429784e90f4a13ac41785eb085a48e4a4d95ed119910b63d2882f05ae1ae412d811904b613ac11b87290a0e1a142b98595085a1a342198bc917a22e7c3b68365141e3f4a2a8ca550f160dfc4c3442da936096c02a868d11a22a845518a55144229bc9738c830eda31fc3c5822311e257d418781b5056e26a44d18a110b0201842168b0b185110b623184671606023a20ac59910b245fc0fdd4ef0d5906ce04980c703661ebc20a81fb0046368400d8169249107ee04980c703661ebc20a81fb008e3ff4216860d0aa2139c2c4460d8f5e027415e88790821162621680c703661ebc3d28213105e05a46db8412885b031c0d987af012610540fd879b008e3ff448282f724a2227c4178857003a05a46db9578882b213ca9283f1858a206c3f743498046007c04e847d10c20d22179c2f311e1085e10a82170f4e1f1c20842f385e620cc1f8919f17a506ce20a8023012622c40d980c7293649240b4801b2be60b1c10e842d0f6e1ed411a808105f6189c208934f08ae1ae47c888cd15422954257d291105510b6011924902d2006c12f82c72be622c42db887907ca0c7c208842d05f624243aa823507be0aa4464855d00b110b601184230b3e1ab435b86e102d2162220ac093116206cc06384af104a1edc0fd82312bd212b42168ffd0102581421f94df02d2595c20a44ada8064cd2216c4ad095d10560fd95e90f6e08c445888250d6e1ac427394ef085a0af4a7b8414895b12b406387b50f6e2cb40d98093116a22ec45e91510c1a1d6c7968e452cf11d6eabc8c6f0376537a306c60d0eb655e23f4c8f119065342256c0c70f6a024c45884230c4e106c0d9949b0f6e22d445d88bd269e454435c94ef05e212b430684190eb70ebca9481691ca518363e3848303763dca257c1b3012622c406385b703f6500c024879b09ce149435c86dd29de154404e8879095e209430689092c0a4ee49e482308c1b024c45894ef057a1b8435c860d08211a365d88bd708c62382306c0c70f4e20bc346860d04d20edc1d783db270d183618f8f9d05460f8c02c44af857a0c6c13182592936209411883012c0a106c256c269051223445508a5529d213ec207cbe310662f821b1c8ed2be90a267318bd708c63e42134d23904a723c4af296d90c5a3fac765836517c241f45c541b38126031c0d982530f6a22c41349525116a22ec8a881bb003657cc17e8aae84d309a429d425383660b3404988b1018e549403e828908ae21e40b48253082d0a26134875b05fa57ca0d9c0c706c61ed43db809311622134a92862700fa06cc14480e3081e12b442d879d27d64cd462690a0851331a4144801924a22aba256c40f105e216c5468fd5003a3d8c6ef92250049103e580859b15f906cea92807d116202740d992a5012e18340dd80e5116a1a243b34363812622c4063884d06c621e4b1980470b36007442d8afc86c7024c458952500fa0b140d992a5012e115c144825380ca313a0fdc16b06c631a2049c0c701261ebc129840f003e008c6d081fb013e215469a811d1af21e9412a826104324f44596848d0232241c45284af095a12a446484172db61a3a211c07f1f05103e06380930f5e07ec42a81230f4a1adc2978d8283f7024c4588253018e1ebc0fd429f8b322252049c2530fd211e4458829f0126115c06392df0846234c3db87b51176103c2f6866f0bf3230cae091530ac9103e06387b7081e1e843cf85f891a74b6c96f80c7023a048c12a86ad0d6e1ae430788c30a665382461d49b11a51fa6458829f0126028404f8253018e123413087e9023a1edc207489590b2322a207c6ad0d6e37a42078ea48fd317c42f68e1c897f0b0420b429f8126028412980c7097e11e414f85f1024618a62f691e4853f024c45884230d6e05ac14f44238846031a25fc0c704a6024c45880a1013e1234211829f02d631a46f48f8523ed108e7bb859913a21ab21b1c8c31d09024e129809306c611f423d801a86c722c406383630f6e024c2118023018e41dcaf98235010237a470c4423818e0d8c3db80931162031c83b801b2be64634557436384a622c406381fb90f211f483b409384a6031c049847d08f621e41b194de812722c406380930f6a0d8c412949b04a61f1c3db8b2d0462)) (q (ReplayFast.packedGroup 6 0x201ca0b48d3a5521ab4358859302ba3d74aa048c786aa0aac17e88a091871324ac684cc9183059c92448b586a61314143830085370a6c00e48959762467c5eb484d83d23ac2415cc171002307a3f4c9db0b3e492403f92ee8f3b09643d4479b83b61282355c4e70f4918a61e38b6a8c2b10cc2b3460f8866235c1b283bb1ebd17e669f927322dd154e76c8aa10a0f26dc283453b8746348ca00450788660e22272c28902461ada26dc85b248512be29a8212885b096c1ec840d9b8e3bfa201c91317650f964198bef1d962f821b1cbb317822e1c5df941d17890d8609184e704250d263db825b07b203543d58c7d1dfd0b1e42d87f482db1adc356819102d9097e3b690bc844b098c3d441b393863792049c09304be1c6406382250f5e06cc3908ee3039205a404e934b058e213caf091e6858f031c112825f012605a40e487af05121bd414f8d6707c90a7e04e841484bf031c04982250f5e0a2412f82979b42006a12fc1b3018e08943d7890701260a24109825f0e4a199c46483d50a561854298887909b6141c201425f8512097c00d836084bf215c1a88d911e821d2c5904225812608940d981c902d2097c45886f52d4243a42c98c791cb5097e0498225039205a4390809d0366031c20a809d013e21840118349230e0f92118c2ed05a1089611288b10126031c4158231053e006a118c0c7012606cc11288b10462097c41587b5052e31dc7b98a8d003a00648b8882f0d9e377c012860916b90a5e458882b0f6e52f42f785f71eee45fc13287f5162a31e423c83d5081a231a12fc28910f2084c39285310cce58947d1882b003508c606388b10e2a1c5c11887b70f6a20ac5968e5325d64284a088e9c84631c5c43c82130a761c5c1b18360844b22c4063825f0f6a1edc0d98093044a22d445e8231014252f438b871f04c229d493884570bf108c6a6f95f31b5e4d42112c0c704be2094272949b0f6a1edc0d980930dea08c4abb82c72bd205ac216871f29be0a5c63785090836403455095ed1406089471396c8852f0a5c257442d8e4a3cac53a94bd27f20992163c0210536007416394030e4908c6063825f0f6e08c441287b50366024c38a871729be11ecb02842d2bd214d4257d5371ab110b6a7781b3018e024c38b94df04be20942728021058e1e8427381b3018e024c38b94df08f6242438a825f0f6a1edc59686f5264222f474e860f26a2106c713946a858f11eca9b84e90d56163cabd425f818e024c144887929be094c6ac8269042606cc16380232be6097c20c84110d4e1aac9dc88251b5e0f7c1548553021a140c38a862b0b990b1e0638093051221e4a6f82531ab2084c02484af2806138c29284e70822031c1298d59012606cc3aa8b3112121bd420d93b9087e54c411988252b5a1bbcb46874711920ee4713807a8367024c06381b30f5e22c414482c70046368400d871902d2072424995e11f0a108c70a42c7818e024c0d987af051222c4163884f205e0fc4a208163085a1c64314475b97ae118c5d8468d97462d8432d442d90f20d8c9d442c7818e024c0d982c7013a10b2163c7af051222c443c82c7008e0064283c2531ab10b1e3d7828910f2008400e84af10ae094c13489051f96227a144c5f30bee1e920d9c8b10365085e5f894790cb506ce0d980930dea031c1448217117a0b1c0b481c926925784afa42c7818e024c0d98289042e1edc37a801b2be60b1c4158daf08225914afa4217842e02740b481c92bc221841f2421790f2006caf982c7105633d410b4289818e06cc04982890f6e1d6c346882b0f3605a428380970b363f044e887ed09ca1e7455c479b803200743cd468d8eb60a24049882509ca4c4406387b50f6e2cb40d980930e4a537c3468667280619b40b580cf117a41ec637819902860392346c68d018d1d6e06382890f6e06cc049875b0fd220ae557885b05961fd435589e318dd1fa638c907100321e6e7ea8f73151a3d8c012882f1bbe48923adc0930e32031c14481b30dea537c3ad87a12bea22f424183ae8eb70a24063882509ca1a360d980932a6e0a5c6ac964908310a5e3e38296895f1c94a01821285130a240d98093018e12bc3468725042621e4b1294028d1b12bc14480c7012605a4314c1c90a0e011c2cd8fc11f0a104a283c1c70392253226dc72527c6084a257c2890366024c06385b7095e0274795825310f23564a0144af818e06cc04994df085b05a40e484159d1a1062144c0c70366024c38c821310f20d84144836390b60b2c3fa8d590b3601221b0c71920e20bce00c80468513031c0d980930e3221e438a94df04a635641449529118254c2144c0930dea57d2134c31f06361e9a129c321064a1e9a0d9c8b1018e024c2fb85f30f4a1ed43db871f297a173c050809f03660a7c130848d04a506ce06380930be617dc3d285ef0e2e028404f88bb03663ddc57e89d10b92539414d94c083671c7c38b80a1013e2094272829b1dbe53946f48f8505a24a4a049c093018e06cc13487af120a215430d8123114a227417c81fa84a71a5411b82191e4e10640b1841b29360a244678aa11386115416b82f32bca094c1b188cf154629bc74f8aa114aa1fa48af86d90dae485c26d94e884a70d8c12942698366024c2838361018e141c3db87b5165a09a404981b30b2a1054458842d2936027c35c86dd29de) (ReplayFast.packedGroup 6 0x28ee00d801d0032012472987ab018d1486729801d00360064021852112471ef449145218a42024c5a88a3b18464f7438493dd22e2006c00e80190c5e15c492083650092010c27d90a11d3a31dc35d96d1126a1db48288a8319331ebc8174c23947645c400d801d003214840498b510c5e3d8c02192eb006646b41f0868328fd28ee290809316a2006c00e80190ae249040248043210a4a8c63b8723235a1aec71993dd0cfe53f2290c5712482007400c801b147611b47b183bd009222c45468229193226cc61e8fc3048214848284571803a006c00c857107aa308a2b8c01b003a00642b883d9217a46b406e8fd50792012402190cd27ba435c06390d9210a19fc391866ea1b32d443178f63156e45c286bc01b003a00640248e530f5e1eaa866c01b003a006485e91ad1faa012486685218f5e1482866c01b003a006482880c716a21c2486686c523a5433631680dd0036007400c80490086390c2899171210a462c63b50858d0a421285ec3db0ae142ae23183bb06ca175a842c7bb21fd3e8e00c801b1f450bce00d801d05e5420603e82c525913dd67ba8c0a9a5319e4694507b833a1bc254aca97152a0a8213bcf1104ee3002580c4c116024f9a081c10702060a5c02250798cda071c10950778cfe41ce29587b520cf19bc1448213038e19ca82fcbc70e522dcc2af809317b618bc35d86fb231540ae92688ee9ffb2fdc6008e7901493fae9cc87aa9fa73424856810727d13f2e930809f1f7e3ece3af8767032e07da7d8c5f50ae521062be88410fbd0df648486851e1102f66748cc30c5e2b14466864705d6060c2d9893f017a0df48d18a14817b02f431f4f9d906a3c527ccc7091cb13e464668c2520893e1683991169f072cec5618b0316da2e7c4bc80dd080608f40498ba496031894040835a884310845804f818df63002463cbef1002231a745c4e31d153dd65eb8bb1232230027b9c62d17d53d7e22b84111e953b4e29a93d101423b4a588cbc90c5a2c427a5cf9b2a913d067db8bb09e6730044008bfa9e572c745f44f1189f62f9a776c62126253b9627d89169dbf2e942318bca9da721549f34eb18d8a2f5a757c8c717e936461348d909d4b1c748424dd99bb204aa6edc3651bb53a865b29581161131d68748c7508253a665d386fb1749376e20e905f1bb53a3e073813e812320240484e67a056399a746c25b13393a16114880720e539f62868511185539e69728c010d76302a739d01107660ec438e871b1a81398e6868a1509a60e441b58e61922a10c449f45d78866175a722c6bb0dee303c49a8be30f821a2c02a8e45175a24d45f1876b0c6a0d948d296d11cb714249634e458d761bdc1f18e5b11620ec460e80e71c89396e35d83db0dee1ca44588c1d1b4a303c49a8e4517c6039c797868b1e4206ec25981fc9c8b18d43b5905b1456330c6748a15047a38a61be88d09b4b1edc21648c797462edca0a8bc8916b048c2cf40c19fb60302006c92913fa18b482d865b1d32003428e44b180aa0f7470588b50d021a1c25848b58ae63b8429293e0896312c402a83dd1c16221c72981e9116a0d4c95582fb099d22d602a83dd1c16221c72984b11e5e115c45988f31f8a314c9bd488785520a9c1a9823289630bbc02a83dd1c1612c42598da505524aac7298ee1038a11f40e481c10d161a1c340813b217e2434119808100fa038c01093970ade1e8c964859f0d6e3f14abe42ef80aa0f747058359285e4aac72981e91c5201f417e82ef05f622d42678ee1038a04ec0719397110e1e8c2aa88c6910f15bc4438fa49c5301541ac83dd285e4aac12a82329c3f3f144774c8187ba015464082a89c3309d45fe4e1583de3daa10fcc1b1822087c60b4de19c1a37843254e0d8c5e18b45f44e0b84b20d341544de98a5218442b74de7a5ca23426f0d2e50d7630026efceff04b6371a6e8c5eb0bee1d9a6d0ce7d0cbd360e1ad8319063a10426b5ca2319862814523854f24061cf26acc10328061eb243dc671020e21ea170c201060e0b841269211067d32ae61f864c8ccf10cc2318dc11aae47f455341a78e3e199c2db41a5834e06941d14b11973e2dc41b68caa9037206c588889e9aa700749844d3f94ee2dba541c01d0032006c5414d23901a4732690c6870ebd3466796813e985b2f345e88bb30eda30b267ac76d25fd3316273853499572f245e88c610eda43c2330c98b0cc132969768c0e98d3041c8dd487b803221ea41cc83918d1322e10c826499034aac10a826c98ff2eac1b68bbe989b097c5f347ff928624fc48e8c4d01ea28c237ec5190df90cee19d87ff10dd31e68af8d0710de21b48de8eba98d309247534c59808200f491e8b1286731ffc19c886e989b252c48a80f521b51bf637e8e1696532ca45df4c4584aa0472617c4fb17c930b65eb8b9f06da4c045e44b3196622eea590c0211641309e2848cc69663302c5d38c05179a2004a0a4b299bae2ed2590c523221d1c0638091c8960b4b74a10441fad3e3aec624841f093d2c0620f8c4895271db47674a91807a3a62547c7b709b529d626384cd27720bfc0ca8452948343245d94a3d84b203523cec7b90f39289681384ca8bdb17b435b49e380aa0a924e8ce3b166d0f9e1f382a28bdb17b42739248929b0f747c0492d983a10a45e0491383a64202474c76d183123861de8bae91af))) (q (q (ReplayFast.packedGroup 6 0xcc5c853699b962d44323536786ae0bc4829535597064d545f3535b813e07b438e91509087210c5eb4629a6ae18a45b8535787960f245c4535580662e6a9a5cdcb170531366e58b708ff74d2c602455397ae2e0c5d88c0b2a562f12140c2810aa6307460c8c4d1815154e2a987faa69f0d940244c9596ee2fe45ed8ba5192a2e3a9a6d1310c5e36f29a5cb7d22622fea897cb7b17f244bc601515b84aa267275bd15b10c2027c75b5345977244c45b7418b97ae062c5e653418afa4ed299ac323202e3314163532586ce2622990c46d21e125564aa8b6aa63f3f4434d5315a62a2f7a98ec6e70c910ed609783b4a62f11648785315972600cc5bd531199823942984c62f17f14c163178b8e9adf020403e86ed1add4bf625d81e9248252d297bcb8516da00cc5d052eda5ce2e92975c35721354b9e5ed8b8f21ea2dda970cc6519214b7e864963aa58f027c04e8864a5832f2c22e8bb8819f033c04b4fe99db22e7c7f48b9c9a7f34fc5ce410b96e22e240198bc6808b042c02252bb88da533a95bcbed0e122fe2954c3290636227a508c67f0f6a14ac87186558bee41e22edc5db056e26a4508808f0e1a1952953d15100fe065c9a652a583ea242c267529d90022e5294dc4c52ba64f2c1d752939dd211249b6528386a250c2940c3850c9949f66488bb4a4ef07d4937c6870ed139865608d271cc20e427f5cfeb0f49244e39b89130e6529c64f98a70a4c32a645d75257920623aa1e2c0f1078a4d5c71b52538bee1c921aec4c9099e0c741ae524d8be6071c00c46618cc22622206c25b0f661032921c3d7280d3fc60118ff0a48321444298018a47b4e247e04e63878e08a43b58a531a1a35ec3c48d27071a16cc27a88ad1cc548e60dd81b9076d408681088cc906f20dcb4e886ca45f1dac3b8824c9847027c6114b1d963a2f2c75f8ba4937f0ef44df44f3923213cc62443e78f7e0f9a4dfc3651af626fc62f50f186da43c47e152278df623da912c7ef0be21fca7bfc8591efd485e3f787f50b7e1672909c1c900310e7e219839ea40f120c9035211813e028424551a58df64692902cbe317ce09d45ef4ffd9ffa2ff21bfca551442261c648837f0c9d480e7178be2a403105c20881c1091947fe5e48b9f22ea2dc28fec62f231545b65f5916d16f147de1b285aea3eb4ee420951ef8886104268bc3651a2d47ae482955d018e23cc477891b08ae20bc1d8920b0202041400c80970b2e2bf403f8423257528fe51f8c1298eb3cb463a51e7a5064a2a8f2c2cd082d3c7e35f90211e3d474e5d38e89177511864858460a01f1dd480751d189564f7a2fcd3d7013a17e24f2c22d13ca55928e6c531239319bc38d90798ce641e433751c790662df28dec289042546ee0508859254d1f962df938d0fc946d637d8e88a35b18bc8d2cbfd1ffa2f6a8ccc1c724d1463623e8410a30f216442d8018a30b4e44191917f88fa00628b8cc010e122fd28b7d16f22e2131c1a682850f4e04744305171837653cc43c516f899e132414292530f4d457e33b86710a561a4a76bc1c91dad44fe48181ed26d2132204dc833183502663d983590545025e04b809b0132006289dc7091d111f963f287a4a253213c40c88a1223b16e43f651179032188444e510fa77211f426550ff83ea1a1c4a650fd84b61ecc51650f581ba08a41de83651ca2330490f50e787c2436634188c8a0271a0c0848673202619c286bc6c517fd433642b8855003142f63b287630c461a424e5c9cb0ced42864818649099133be67785990e3e1ab40c888591eee2ac44138c3b2bf939be2948fa493c72ff45f88b7f180e307437b81dd0d7e39ba1f3c9e307cd4146176835c9fab008c04085c927293e8e37d8f4f12630c5c0bf41fd80aa40440848931037a07f27b1c03d007e02bc581431791de0c5c4794f078f5e1edc0944d1187ba3442756c9a31232053cac14e718c121afc5ae4e538c5e1c247564d3392122322665caa1158932e65ca83d91755328e3ea8a77173d31de5e58ae5171d308e050848c96a313ec5b94b0d95ba3932059c05501652be64f889dc95bb34cc7174a8d9bae2eaa3ccc8071e3d177e6aa88490bbe1e62541c8ab06d20dac48e900b161a253a51dc479076d28d617c835e83af26ac0eb80b493cb0bb415245718b2620743718fb51ce1148683a82f3a1261cda024c6bb0c5e332a00cc0192219011e1ac87bf1e0d010e6db83b680730d9c9de402595f21e6200eca2b09f632e200cc01b0032007401c80251162011cae74025804a22f40248039003a006c00c804311624614b5c87b50f6e4282012c8bb003a006c00c804700924f7400d801d003200e40129051018e3e645a84049809222ec024867b18ee19fc8b8801b003a006401c802505e6031c5a8862f0d7622c47618a8c86e328848984049803a3e8a01cc3710ae249049ee801b003a00640248043007245c484285211faa35f463b4371807245c400d801d00320124021908525d6394c651867f018e1c8c33a40398036007400c8a3b0f5e031c5a890510ae249043de8f630a42474c3178fd507821dac27d801d0036006451a89e500721b144978db50c8e5bbc4248811143a288c5108371192631944cd8aa11aee4e3c95b870d0a1a2b7251dca3b16a2007400d801905e641443b58571248218bc2908fd5146a279401c875123a5) (ReplayFast.packedGroup 6 0x1edc1f1868915921c5c09184e50d5a276c0658759027d0a5607583e3018e1edc04f82950d1214f40f587190b6e17b40df8d18852b031c0758283050a04343db809311620a5437a8f8e852b027c3d387a5046e14d42738287028e1abc35c8ed91e9654f47c7876d28ce11dc923880115422d8461689c3233d0a1e7a58b311f1e34744639466850b20bc14042838d06041c51b4281818e3694086825981265512106c715239a34c42ca87e88227024c458891121b2044a086c0eb018e1edc0498755021a1a0c00a8da5034e55f437a866f0ce2083429887e8834f28441ce410d818e1edc07587551162043451988b101d6043406387b70eaa031c45880931b4a044eabb949b02261db460a856507ca5762089cc7f1622348c980827918722eea086c0c70f6e1d541f18093120e0d64b728ee30d5a1ac48e58d8511be00640e08d1081d7031c3db88b1021a03ac1ef890706b2472c089816706fa3b8cb7286b10d5a3c3c6c284cd038200620b3c0150a821a3a089c0c7239636941ac890707be00543db867b0cfe34d4b7280590032130449187210f46538435840eb821a031c07581a70226438c9e987212199044e06380eb1b4a04343db8259069e059c12c805902260a54086834f01260d5416981a70435096602c81a7018e03ac6d2810d0f6e0aa415282590046311414b8721012622fc3f4867084b3031c11990490102096433d87151a620a0425642598772024c7a58ed9116259ac23b909b1fd233a44628cd4834f031c0758da5021a1edc12a825902cd044e06380eb1b4a04343db834f02260a9c12a8167818e024c45881a71a6a500c04b801919b641e43d294d701ce276c33d882f0aee59ac23b8aa11546259c5378c832c1d044e04980c71b4a3d2c142806501a903ae06387b7012622c4089805901d60f6412d87fd1b463fc417a823281d73d2c1418ed902ce03ac14d80dd050e3edc750429b95f62ccc55d8b7d16e62dd46ab85d70eda200427d862d0aa10a1e21980dd0faa4ae475089b717de0fe45db4167973e283c35541139162043406387b70126044c34289050c4623246d28167105e5512141c2871705059e3d3828b1149044eb35847715422a6ca9e876d1002044c0b38beb1f0e2f220b3ca210c5a261c52088f92a69044e5b78b79086a2dd2086c0c7012622c4089810d1b4a526c0b38283050f23a45e294ff17ea2f5c3218bb085073b64aa280dd20d60f24750416796fe471c5b78e9b16e10436089810d018e059c33d87151a620a062ca8ebc82cf22c4a4d80c701264384b35907708ee2a845518a551d3e0a0c82f860910da471c7c3906a8227043400f80c70f6e024c1ef81670502044c143829b05561bbc02c80190e42438a14dc3df003e031c3db93a7046601f4072933710f207e4262428187be1edc484837d00b2369414082aa850f043406387b70e3e14cc871859527e208320b3c34d02ce242408680c70f6e024c6d281a7198108364588b112aee031c049853302461e94a70882f0d5e1ae4a6a88f1154211b452a8b291781069e00f81a700324f8c144820c834f1c840fd4167869a0f7c08680c70f6e024c4648da502ce330400f81a703f600649f1820d824608320fdc021013e23020b3c3df0f6e2324010837d0cf6059c14492cb0b6d059e1a994ef06fa00843db81fb0d62048c0b384ae85034e9c8b7410d81260c7c458810d18323074a969152821b024c0868023018e0d2406a825905aa0a040899071063e1edc3d284e305360d84458882529360a1c2019545121207b40fd91810999100e458949b104a031c3db810d06c20a040898023063e0d2406a80930f4a149412c907105aa0a1c02c840305560cbc0fd8f4b20d630d4075922123f107ee1a981fa88073b643db821d274e100c835890922dd100e61a843301d639d2143c09311620f7c143828b089e3d2c18094ef0d5e051c757941708050d26063810d0502044c18f80930f6e20bc1a485a304b209a4292805905520f7caa24349818e1edc1b0809320e2218404f92f4863f031c3db834900c6027c04e88608503008c3db940315e6168c3d5825b1d6d044e06380931b4a3302086c0c70f6e024c04b8c4504aa321c3d38861063e1f1c04e810d022614ac08a8ef51981044e45880c70f6e311412a87a710c20c7c417809300b255dc15482a5085a0ee41ef821d1db20a04870855f2c350436063809704aa1edc086867b133a34c402c811307b20aa2086c0c70f6e025c12a87a7105e3114049810d022a0df477a954486c3163c1b04cc1aafa518466086ff04f22b645dd4cc197462fbc8118bb68abf20cc2af825f1bae33049614fa3899e131c0dd90269a472f645f58bef2c2e2fc2588cb11175531fe63f8b1106da2eec5e0961717692c465d68ba72c2e2e82355cb1117650d861b086ab11692bce29887a486c317c44309427013a0d82135c32704d509de39491a51cf209dc60e8ae7164e2eb45cb920306ca0ef45138cc3144208a44c88a4715420e2427c8fa284ef39345248a47144233a44fa8ca70c8e205485b8277250a348c89a869b11de13b441d8af29f2313ec7c8538188c60cf41de83650ca610cc8fc8aa91a2a23c44f5803f133226dc4e18e3b0716478406b8fdc8ccf0d941e38666995f0d942318caea6f70f1c61b84331d0a2a827c8c8071f214ace97292b2a6db)) (q (ReplayFast.packedGroup 6 0x4040638bfd183a1b1431780b517c6303c3b584fb2dde0dfc71a8aa106f62b122b3c10907b62cb4862443582120f847394285821239ca13bc0e7015d02d60808277016a0404607811b050a10d45d6455b8482265c4e08a5f04f6478411f85df24b110d61b2853f16be2b9c4588c1d0ed618bc3628a15130e4bfc4cb8a39154220444098ac5251e558420d8943127601441438b9706fa2774603428784820ef48b0428582020a1434580b507c222c460e8695050e156ca468ab301ce301c5f8895b086a28aa2adc1010d1602d4142828717e22e5c1f088b1183a303c5af8b2715ce24240fa855b291211e494d83af099a10fc9e5455b8d8a1c2431a82290ed60d9c76d9325115e261452f89f31322294411f96850d3a43ac8608ff908ef0534625428787c222c40848ab31ce6523a142c0b502020df460381d3050902d63458101181e2f4c80288cb0ab60f8c79780b5175a031c219876b17fa0a1c3178ac5180e2a844c38367291247ac37a870920222fc205ac4770202303c3b590050bae2ff42ad826f17a62c9c573843306ca0eec6e08567095e2a8455380d10456088c4c3893315da40740e689af0169175e08080c688ef040413b86c520090f061e084768b6f3a548cf456b87820d942db455b972e40145e98101181e2d7c5938ae708660f1c11496a3018e2ff43178ac50d8a2a8425789b71e92492c1b58403a2f60e4213bc0c717f9040613b810128c2301c2018cc3148e28745108bf102362c9ca3c90051ae2256c5508ef30d9e347418b8cb51b821cdc0d890928203100c5108101121223ec60e8bd3154230d421987f7158a2ff40498bc12d6e3e22201c101080623f460e82771212518460383e117e257048d48e2109d6034427d8be30d161ed42ad8a2b19d210d404995608ab7256c70b80e70a1204fc3d2856b03d217ac109440397a6040413b8bf10f1e046c5af8b2715ce100c27584fb17c61a2c4588c1d1222156c5fe80932b4e0f8c6d280b300aa2eb43ae94252155156e219862d0e1247ec562846308ce11945508a9b1aea32d4006440384ee2fc431686470c9a034480286b917a604045af8b2715ce232c362891117fa1a240498bc12b4e3c1c1f180cb1b4a136cac48bad1aa6156c0f58e8e820309dc20183db21aa51e45f184fb116230746d281010c8e1b145fe80932b4d04062018ae716be09dc5f883db21aa2f8c27d88b1183a36945cb9479164e28745118a211ae23194550850f208a2044409810117a60f1cb56410188060f6c5738b5f04ee2fc41c990d517c613ec4588c1d0abe301c6d28b9704521a245118c65192222acb388c15144e264450e8d71165a3b9c0fa8cdd02860344073810127d60e3c6d391c501c6106c4968b15242a2ff22afc6ff0d9e46a46618a21148e2a8447983172012234485d85fc88072d7c5938ae7175a157c5e993a10bae0ee41f18b9706ca100a2ebd00504ee2eb42af8bd317e2175c3448d7d180d175e5d6855f27422f4c5af8b2715ce23243db836507762e5c2dbc22906c1157e13b8bf1023612441f09479116243545f184fb0abe1d543db8b97165a0ef42d1ccdd01a22ada2afcc1d164e301cae091a905e71bfc50e8cc3144232d45238ef31de20c5c179450786ca08a44c28e0e895b0d94114909888ef10cc1b28e76886b2ff460e8c070d7e2d7c5938ae7198602f46f04277a0ee0c545d68435095a2e5c1de88b12b4e11dc22b8276895f34b41c44277983a2eb45cb83bd165a0f841b28be301262ff43628277180e24240fa8cdd0992034420d8a5c84ef18bc27d82770ee25b42256c7b703a61d5460344778d0622c460e8315175a0d945f18cd508ee10ec4968ce909f2330c5af8b2715ce024c27d8bfd0d8a18bc945864f142a2044620447799d213e46868b5f164e2b9c1c488cf11a20e2c11185b523e606146fb444fa052285221ac315175a0d943418b5f164e2b9c5e993a1077622c460e8d57086633544db8ce9119e47cc59c4403845240141b0c5071aad0d263da806507390c561ed8683202230841a48b1906290d263418c210a6640440e48968863f4fb424087ab237a0eb49ed4315a80619b477a42d5839221e214ac6bb09f636ca0e9c2d516fe0a543db87c1018e2f8c5fe86bb1162074c60e42d58e520f8c1698bfd0df61aec31782d50f82473c78d80551cce069c5d68c0f06ca1dac78b8e89131230545e089f3123627749d380f285ab0b4c5fe862f0d761a0c3949203143a288466b8aa105aa303c3b58985264a0d945e08bad274a3084808848522410b5631786bb0df62d7c593878f1b4a22c45d68c1d1e9e4e7498d42d3818e0a0c0658cef151e006214ac72916fe03744588c1d2b820a545f1805903a62ff40638093178224b4ab08367154229744db83bf065a2eb414dc21d0ff9074e5938ae70df644c46618a21148e2a8439b8ac503a610e449842958e5222c4ae08c1d16fe069c60780c70ed62ff4898862f143a288418a89f11542522459289dc850f1ca46d281fd050b39145f84281a20e1e32119cff1110d07ee82482330102426a089ca0f16da0f245cf410d85520a9c7f883550465032e06380eb01960a044178a3d0f6e069c6bc87a70f4a0954292809703f61c64a3640cb818e1edc1428a3d00c6024c06387b701d60f8c08682950032032c08988b11a6a13940a382868197) (ReplayFast.packedGroup 6 0x373451389910a8a15045d995bb02e20a6c69f45fd96de2ed41b18bb30bfa2a845de87af01ba241c5dd88b1178a49ec3fb87c5144631949ce8bbf109e497c5c383cb243d1f160328eb28bfb03740328a211d650d8e5dd88b1178a019424896fa83672a845638b3f160e1c1c5da406580ca1ca43e2406597761ae45de80650f5e1edc3da8bc1170e2cb41b194770a8a06cc2f4c689121234940fa83e102861da464181c70bd21c9a1b1cbbd00ca1ed43d78bc10f6e2eec35c867b06c624244588bc50d8a2ee438a85950ebe4a9c31385b929b90d8e5c381b397664dec62d406597761ae45de8ac7167e2c1c0328bb70cf622c48e68bc50d8a2ee438a8d310b2a039c2db8bb306c62e747a583bb0366355a1b1cbbd021e04441308297085a1e9c41793eb06c516de38a867b121256a43b140658b6e019434485fd176636cc5b780dd00b22ed43168653177a2e7476c83bf01e222fc2a2823309f608dc74845fd80ca1a243ff8c5a80cb16dc3168bbd11622f143628bb90bfa2c246cc8f4b00ca3462584c8b117662f143ffcb6f2572059a2fec755121223241ef85448b6f1ae45de8ac7167e2c1c34288b1178a1b1436c86d71772369c5db94770b6e2ecc3aa890906fa2dbc4648b8701ba17f40b383b925e24bec1b284ad1a2e2c243b78771136610e461e8d711de21ffa2dbcbbd0d0a22c45e286c51772369c5db85b71b670e4c0b34da78a5655626ccc393246636160b38bb68b6f12445de8ac7167e2c1c5ce8f4b0b6e019611b80650f4d354e34185669a5b37346a78dc09a47039c3324d19973a2b1c59f8b0717663d2c2db4ad58dee3a0c56a4bbd977a34640b64bbd9a322e7469180c717722ef46a98d2d0c5e22c45e285450a8252226a9cd23018e2ee45b788b1178a1b14ade8aa101ba4822696c3d51162009c9bb4d19818e2ee46918b6f07262ef4317876b1a3234b269eca1d0c9534b676c85ae9a47031c5dc862f177a348c69e8bb3177a1dac5638b3f160e22c46964d3d9a7a1a0c5ce83db173a0a140b64d3d977a031c6918bb3177218bc3b58bb7158e2cfc58388b102ce34b63a88bc49a472ee4317876b1a5a2ed427d8d23176e1a0c4588bc529121b1400a92fb1c6934b695194049a471c2449a8d198d8a316a683cbb515422f0c4e18d191a0e2ee268cc7b7019643f45168b9d1db208dc1dd8e089a0f2a8451086bf1c5d33061118c2d09a532d60fa83d30999178e52c8cd71c590c2e2f1830b129532be405822720dd011e1ac86230f7e011c45388171046000c6cc846103e617dc82984cb06560062022c261008931fe2338eee989720f423288f082cf194ca3b88b1178a05b45ce81670d721b145dc80c71b4a31fc6258bb307aa242464185450d0a434a641c909018e1a2469290d503ea1c5c59681450ed24b4ca9c4c7f973a22c45e286c51772031c6d286b902da24143d785fd07b61a2446445fd8f5e241402b8545210a1a1431184a30a521d7c6c881bd2725059e329947711622f140b68b9d0bfa2dbc6e68a211542370418f8bb307aa009c0b385448bfb22c45e2865328ee05b45ce83db0d1217f45d995bb1b822a8452a89b71896241429e88c9170e4bec3dd83c7209e49f2625c8b1178a2f04a44937b177a36945c345fd921217f45e094891d962ef486a8bb48bfb1d543d792a30a7a2ef45da92fb0ed65b3218fd2f1119905b659888cb178656745dd8b9d158e2cfc6258bb70e462dbc06e8f8717660f5418f83b1075e05b45dc93450df6479c6618a2111e60c5c4088a471542234462285fc82db0444063826304c24e4c087871f21ba05b218fc45711e61bd437d8bb9018e0c7c9f688bb0cdd1c8e1ed83150d06042480080c70ce640442f981c90e45312e5638b3f160e18b437f8d1d08ae312c5b783db0762039c4ad8a2b1aea330c67484d3216e46a427c8ef322f1312e37f8f871b9a2ecc50e83d51ae24222622c705253102f666180bd047907f61eb868103f931061b580d7071930b645488ad01b52cc65e288b1178513ce85187870f0a088c2794b29969a2c9687c965a963326dc3ea4b118cf24722576cdd90c95159e18a85668b6f0eec2db453b86ca14ea564cd071fc129061dd8cae906f1dac41b4a3f8776376a51bc3931fe921060118e8a873f1db48bb42b986ca43ba14fc8b1057105c61e4839e82d71dcc420415f82ca0a7a04bc15f012d05660ac809682cb059404b410f821e025a070c0e1012d038e0b58096816f02dc04b40218042038a0b7c02102dd007e00f81709467007c0b74115803e045208cc01f023128465bb8ac51705283e7588bca93c7149c3408674935f30744cecf99182524ee7c18ba292632fa45ba80dd23cd23f66008c0b0dee2fd23aec0b50eb923e67c08a3e918f04a45dc48c5816a2dfa377cb7316f21bbc81248c19c1a30045d8951717062fd44e380f10e1238f2430c6c51c651ff60f991648b832b9c5938b5f183a02d45bf8bad274217045e947e98c5e2f2a3e3c0d101ce05023aec9e317a51d663848ba308c62f22377cb790df62dda355c6cf1b9517b626d85de8bd72c642a18096859353bc91e42c78ce219dc33c85368037006c16482c68bbf006442c8d78862719e469e40cd88f247bc54c844326a2131c2648f6520a20bb40418ab30a86033404b82d1249e2074b4a83128baf0bac7f340b59162)))) (q (q (q (ReplayFast.packedGroup 6 0x3e244658e218f5e20aa707cdb302cd34961d687ac94971c6c38e80188f533e2402188cb149620aa32ec7b304b61ea2021cf89219a3494588811100862ee438e86771f1243346928b1102221972021c8cb1f1243346928b11022220bc78a8f330086336a692cd25105e3882692cf890dee4334022862d1b4a2c2629f8b2d052e041434483db03d6050a18ecf890f5e232c2a0875510022c2403d4297a53a00cc56340459f122ecc022822590aa39ba022cbb31a4a2c4418e8f890f62011429287a5105e1bdc71090851c7a015a022cf8917661ec414b8045219a089400c4045863a011402b88cb1c1e20ac7c4908502ce36cc5dc4e0f9f121ec470d848502bd011602288cb1c1e0ec41ed882a9c1f349458884571c8a34745dc42979766232c7c482971c82383a722c8cb1f1239064158e3d920a0f6c86a4e0f808a3e243d88bb90dee0f6c1d88db310f2121403246f7919620aa14bc5091766232c56382971056349458886f71771346631a86bf1e7a196a37bcdb300ca232c049862d0d563ccc50e8d711e8d0a5e18e80571f121fdc4658623052e20ac6a38685120a00648a281bd286a141214bcf89063a015c46582971055197641780438f46010a14bc6230d0a241437b40459a4a232c18e8f890f621fdc70785090a52149402295df052e015c19b882b0cba351c3428623120a493437bd1451b261d7a32ec0e71622232c5dc943324923ccc37b86350d7e3cf432e4297820a0a5cb3140459c1e149429488cb1f121ec43fb882b16de241c1ea8d19008a0eba707cd25063a3e243d88e0f020a015c3d2882f11962c447c48e21210a20aa710cbbb11dd383e7c490cd1f4934967c487b10a56386c70781111a49383e465852b0ce619fc415431d9f12232c3fb831d07b220aa2acc0311f110c7612d93ab0f623bfc67381c50032433418e89fb0f3a15644504df783361bca6edc7210e3e00626e3c89f1ef22192606c801181936ce9b288cb1bb62c446e395df1b66032c7994dc79196376c5888f890f7a1fdc1ac890721ce229c2fd80eb0d9e3ccc37d90b29b67371c6d983c9158d376e3948bbb1f121ef43fb88ef1f9e20bcaef890724bd36ce6d98dc79f12232c6cc91b51e8136ce7818ac69b3314f43914d858126032c6abc00700c934fe1ea8ab29a67232c752882a9a4b4334579810e9a33433400c8351113d341e298853302220a5c0874bbf87ae2efa650c6730cde041c8de4c838b86189262dd1cb0031040e2988533020530ce86688a0977f04246734bbd9002204c27f4bbb8dfe2ee64008c04976f1a1c90d4b878e224afa588c80117dd2c265c3929d16222c24a4d87f7077a3d044158907176e1ebc77390cd113a4cc43d285e700312ede5c38b091622526c94e882b120e0ef47a092a317662cb45ce8def176b031c7998e0d0d8a46225d9c80117c12e1e5888b09293623a45cd95eb077a3d0441592a3120e2cb45f38f11192229646328cd7170e2e76720909f20252e1ea7f864d06f225ea5b7c47f09020062588cb1117360f1c5eb4b319cf224d2588d29d10020f1c5e84b0996122b1c1e5929c96132e6c583c3cb17052b1e4008b7c94631ec430c889c92fb25f40df8a3292fb568c0df816e92db14cc33748bf86aa4dca440c93f012208ac3c643319aaa212419847ff9b8e0eba2d6c06d0b6a16b4279904511010e7633e839c8f8b088c3c446559092328230ac84f0c1f28b440d8fda8bfb1ecc1ac925f1142242c85845458e1a4912023c8e5008d0f060fa890b1a210e761e9828486c710cc562431f873a14ac32a8c32853714ac588427380ca2f0a0d9c47f2a5106a6311890b1b2243346bc416d84b63bf41e88dc6815f03749594065815e2e740b38bc1177a05b45dd8da5170e01943da868511622f149bd8bb3031b0f546994065977a02bc5ce8da5170e059c5e08065031a2ed20b6c0af0e5205b2057c0af177a1ed45da87b7170e059c5e08065031b3e4459840af831a2dbc0d98bb729f60e4ca3b8065177a1e3c59f8b071db203741df8dcd143a289c61e8d7112da26440578a3121b6049c0d48d170402253c1398a7883672ef483b818d16de059c0328bb501ba3acc5108aa111620c7c5e2418d98b60d941c98167178201945de878f158e2cfc58392f103662eccadd83bb186e4dec30784af15422a8c67480d7031a088c4e18e9f053651dc2a890a3236e26341268d1885372ecc1dd836507261a0c7a58cd48367059c9788bc100ca2ef43aa8bbb036641dc0528bb48367232c5dd927b154a29345508d75144212441b2811b00ca2b1c5838bb728ee4c043808815216e468c4be81df2381059e2a28bbd0f5e059c5b781b3176622c45e28065167e2c1c219836507760f046e08615095e2e1c550818d0a7a28845dd91a91a0e069c5db41b3977a2e7418a8d8482cf15145d9829b11622f145de87af00ca0d8c48288c90bfa2e740b383d9176e4bec83b81b31b8117f62a28bb301ba22c45e280650c29151614d8bbd0f5e0194483801511922e1c97d83e107aa2dbc5ce8d1721ea26ec5da8cd720ee37345db429b958e2cfc14d86850d1619fc5dd8b6f176e059c37f843c85372ed414d86890d062edca3b8bbb023622c45e28065160e13ec8d48a211542151424882f302cd15164588bc500ca56f214dc8b1178a01945de8b6f00b217f433d8bb728ee) (ReplayFast.packedGroup 6 0x20f45ac856501ba31140218da517560d941df8a5d0f5210ec21c880d09fd010e5ac8833116230648e380dd172a0f2c02187a9a3ce2d943d48bfa9c832ff44198bfa97c322c45f04e3d816a1832712c6bb240531867128c6097c32d645f087b701262c925f0cb590f6e38f47208c1917f630545ca8be11c8b1b147c84e41abce2d64a4d87b710662e5c5fe967118ca2a8c9454e3d8f6a2d625abcbcf163e2d5c56f8ba92bc615aa4f1c109200248b4166964513c64fcc2f787f49c4310a453b4e11974e09e461c4ddb91962a8451091ad0c95235e33d92e50d063464075d2e500261ae407588d691a71edc547884f1a6a376c469801881d71edc8e58d3501d6376c00c884f11a5235e46586b925ca024c03280131b4a587423695c11c222a3c6ed86b1028e235a708c0cb25c9383e42787ee9b6713d43c44d99906646526b4c7b91b45018e3dc80629a671afc9794d19800e1ea2683cbfd2262231267ec27526f62e4a671c36508c6449461a4cd9883610a42088064999b0caca864b3d84822cf47274cb38ed613ec66c932499531b1467e4c0d883a315a5dec4fb100250a46668f8c976703745bb4b2582520192563cb251cfd287e35f86351e3e1f6497f410d87b2096c086455997162ad45e34297852e577c4658043105620045ad8b231bde32cc0638f330c5e1d44465882b0086031c799862f0d8a0a5caef8889177a2b1c4008b5b0ab22ecc3458f890f7637bc7a083db2c42232455089051aea261c5dc8723143e0dac94f8b550df60c5c5484bbd823615645d98f89119620ac3dd80430fee2ef433f8c0d120a188c6a388c9114e22749ae8fb110c93036465882b052e577c02180c7015e3cca5dec2972bbe232c4158043018e3ccc7c48bbd120a02ba5dec2972bbe232c4158043018e3ccc08d855917663e243fb80af176b1eec3118685114e23249ae8fca817b1b1405e45678e3a496a2acc8cb1056232c5da8f330ab2159c31788cb1e820a5caef8433158e010c6f7820c97774a1c468456789f60a5caef84330086232c2ac8f41176a3ccc6f78f8927ee08a494e853d23222ee22acc5590acd2c4603f86210b8e40d22acc8cb176a3ccc2ac8b11052e577c341867b015e2b1a2b3c559162214fc7c48bbb1b32159a5ddc8cb176a3ccc14b95df256a2b1a2acc8cb0ab23ccc5dac043018d15662ac8297227247ea584c0dd0d8a1c2472145598ab2222428982972bbe232c5848bb91776032c68c8f32961320045ad8b23102615641ec8f890f7a2224289853f052e577c65988110a7a2b1c02c83c919c638422acc65300864a746f788cb17690a5e465882b0086031c799862f0d8a0a5c6f78f890fee15645dc8b09253a2ef43dd918917652ef644488cb1056010c0638f33052e3e244838cb30fee23bc417883f113a2c8c5ad85fb0d8a32a405e8a469613241c3de8d6724bd1566465882b1f121564584837d0a811566465882b0086031c79986c51f124a8c2ac8bb296134a74465882b0086031c799862f1f12241c3fb8ac700ae00cc5d987bb0c46351c342905d113a3efc43242979f12232c41580430dea031c79986fb0d8a18bc5dc905d176615042ac82969603242c1ac8a578c464dca487c6cb1ea522260218c0c8ab313ec95183e10c5e14f45968cdd01a2193c5118c6528e508361b28cf714ed010e2ac88cb00863d04106882f105630e43d4c09300c9156646580431e823e2410690cd034220bc4088f330ab22b1c3d48aa111de23c43858473251e2ef23d4c9b71442232c0218f41077e0d9406e86c50c5e394437bc7830c9d1566465882b1f121ebc79985592bbe241c106882f21ce423c58845599196010c7a08a57041b232c4158f89041a24145dc89072bbe010c7a08d8523223cca106c8cb00863d047c4882b0f5e1fdc44f889d065e17ec10680650ab22ee437b8d851e661e9c11b87a911920f84aef913908662aa23d4c8cb10561a0c3458b111fee2eca37bcac71772232c41587a919521a3e1b88a488ab3232c415820d00ca3e243d787f7113e0cbc0218f4101263ccc1b2862f0ab22b1c1df80dd047a2874513898513221dfc7284559919620ac7c480431e821ebc3aa95df22721e9c219868e841b3e24465882b0f5e1fdc44f832f00863d042368559177210a41068ac70eaa577c3d3868f846e2aa2106c8cb10563e2421483ed0f5e010c7a08c57077e2c44781867b041a3cca2acc8cb1b6620aa18ec1ed12162224310910e836711f47b34167a19a1e942998c5a808b186400c4043919620ac0b383d50366059c37b8043008a14fc7c487f70f5e0f54483889d11921e942f38019063a3b9c3474167919620ac2ac86f71622010c0228f890f5e243c99880191602059c003862d16112c064878f890f5e010c022853f0dee156458093310032008c3fb84850f5e4cc48458415113e06fc6b44b018f5e14d43d2490f9f121ebc02187a51f121ebc2ac95df0dee2c4446580450a7e14242978ed3120a2ee45dd80071a3201943d4c0931e65156602185588def243c3d48f8911961bdc84a83b71c42341a37bc7a9121e04441db87a104b60ec404e85330086011429f8f890dee0f5475288b91601243e7c488cb1c421ea49f688cb0a6638f400c84850086011429f8f891c82096c6998bb91602383c4874d33822234ca720c0430f4d38f602182630f4e)) (q (ReplayFast.packedGroup 6 0x28fc4e9965b29020acc0a584768d2f1a5c80e820326192bdeb638b85077e2daa216c08d02a5062e216818b19d242d463b890719d210b485a8af718ef232cae08e7e95ef0d9c2148d0d18ee031c67490b5195210b421488cb07da2d3480687f70c1f213c30787ee885b062c4848c77018e28fc6868ce91986294c214836715ee42d4654875511921a1433d842d15762bec5a88b7f16e62dd42a0862d1c5a2dac7d6864d142a1b6482280d7232d10b66868af712120d9c2148ca9119219ec3428cc301ba38841578cb9085a15045d64cb9a67a40b45c54ca98f5e1edc46282af172d2bde1dc83df07c235ca0c5cc77018e28446868ce9198610a4465836707da062c85a8bd30f5e241465488c907720e2c57b80dd171232e45b84ca98d0a19ec3448bc717923e4c5b84c77942233a44658c77141e39fa63bcce918ee32a26b9c42906ce0e2c57b901e98ef31dc8ac8d0d19d235cc3aa87af216a2ff26b9c42906ce2ddc71082af174a36945c74ca9919639e473f4c7799d210a44658c7715be2c7c5fc9439261223544008811102628fc4e98d0d08520d9c76d84d30ede1dfc7e6958321d6477263bca1119d210a41b382750ed6285470687e90c5e2ff463b9305002a235c73f4c779a1a294c114903b071d28464e98ce9186a11743fb965b055a32a414b84911a1a33a42148367224e1f545628a111c1e031a508cd0d19d210a44658c7717ee14f45084ca999d237044e9845d290205ec61a85b52cb60d9c8898a3f1a1a10a46b9802b0176251c49f89a912de32a43208153011a43b450a4d7387160f2461b88c49a5f1ecc92f4a3f99d239fc68686cf0d8a2d4c5a78b63018e28fc06880dd16661a246868ce919722cdc57b8ae507720ef45a18b3b19ba58440c64cb98a7a42d40804a3f818e02a4214836707160e3c65c8b3304522cdc3db8da50eaa2cec51f8b429973031c1e58e21166e30566d28b3a8de3020403e86f089bf1a6c26f8e168b6724dc49c896f189216a42d986a10c9d0cde1eb833697df0c146984be181ca0084b3183b08df31ecc00546018c021be43994bab82120edc1318bab00312f06a9495b907612eae33e8566972b2dbc90e440f8046103a5adc2fb0332020a591c8530fde0afca204b118d161532571c04311dd08d65e4823525ad1d66477875911e128f695b87091c3230022d2c69d100e23345508a2111de23cc18b883b035a30a45058a3d0b4a13d42c14a3da51a193c05d90a290c3380c43086fb1f0224b613a8bf890c32ff437d8c06908323145fe8bad10c22fc23e7cbf5170635cc67f47598eb23b7a2a6ce2d09d61ccc2a68e16880708a41e384331b822ad42578aa110260dac1b489b70806492a398c7af1459172e032842914b915d669c87308ad334bc4c74565820e3a92282c1ed221d06a63da86850182188c951858900ae06a429285751b26547a0cec75507c207d426684c9286e0bdc041819d03321da466e85691659138e4848006881f1fbc3f985f10b3908d63848bca826f1044099c48509060062098c6851cd215d2060c7bb120a188c06081310102172498941318182103c34287bb120a232409884a3026e4994842413181821a143dd89051192103c1ed86231162364c42084e3018e421483d8131026e19cc3b38565014237449f340c1881e1a143dd89051192188c4589307228a04dc3b487670be614140608d9127ce006442787190de201f48a3931281831eec48286230d0a23242079145026e1da428293070ece17cc098813307b622c4063938d20f61bc403e8191262608d48a385650a461c7406780191ed2578406095928acb1bd4393809d09264f9c41792968a0b02042e59312881f188c48287bb0d0a015c842857509c62c4428243f99c2e4f3c51543e597b23b0c5fa427981ba3b92021c043200a01ee02188c501ba305403d8bad06ca09e40498e410c5e479c11e87cf1b7909e646283bf06ca03744658065125a5324710846d136e0fe203dc04316b201ec6d295a680f701ec1ea8b5915a22acc23c83af2a52098413c4387870e287213cc0931c8218bc0218b5917c220bc71e8415037e35e203dc043118a232c5af8ae7164e2d6483585c112f210cc5e080931c822b1455089b702e208a46d28b968087010c41988b118322d645f0882f04f22e5403d8bef29361e949bd850920d62a743aa8c0480f720cc13c8b950086046c4588c1916b22f844178315208e2eac207938120d61d5403d4279808620cc4588c1916b22f84417827915e61a0c8238ca105a628f420785331c821e9c00c86c504aa4d8c0528ea5180909e641988b118322d645f0882f17de3694a4d80cb0f4a390428486c50e122a741f28c0506fa529203dc2790aca0292021c833238e22c460c80dd00861b145fd809300ca526c0658b6507962e52021c83311623064571804326f641aa021cae31066010c60291c7116230645f0890900f623241ea949b175623341148aa1136e345a03dc833008630148e38ae3079609bc342867b00f52b8e8e380dd1066010c60288b118322d645f08b9519722b8c835890906fa232433d83e495c703745ad8ae3164642ac6d28baa997320cc5ca88b118322d6c5718b2307be32e4855906a8f53119c0e89400808720cc4588729008629245238a2119d230642b287fb01265352021c833116230648e387291076) (ReplayFast.packedGroup 6 0x27ec5b3827d0cf6005429dc27516bd09f64fd8b6701562cdc5b1827d16be1ef400a890721ce19fc02c817a84fb0214043805f0112017403080a704ea4052053c0ab166e2d8c60a827d1686029c5a589fb16ce02ac59b8b630f6e14ec5a78093167e10a42368c5719ca2ccc3aa8b528a77029c5a5827d168627ec5b380ab166e2d8c3db80ad0d8a1c247198b330eaa2d4c98188ef149220bc6ba8f231e8d09f60538b4b13f62d9c5b180a908c60eeca0089e914222cfc8fd827c814f2d8c0558b37139a2d4c33d8da5167627ec5b380a9014e1ae43628b4f1a62024c07385b71e962d0c1dd853a814f2d8c0558b370f6e27345a98da5167627ec5b389ed05362ccc0538b4693db2d8c0558b370a7a1d545af8b43100e10cc1dd89ec814f029c05480dd077e3764b7a49cd93f62d9c5b187290d9e28fc4e686830cfe29245998b4714425bd251fc9fb16ce2d8c0558b370f6e28fc5a186cf002a2d7c18f80a5168d28fe4fd8b6701562cdc5b180a91b4a2cec23183bb08661b3c5dd49d19216132c45281ed0c360062461c1eb0ed1226e1ac889a808f011c580489b87ba4df2439c09701050cde1d78337076d20061e880cd088635822a4c0a9015a1bec35f90df11a102ae5b180ab09fd0476219889a815715245af8085010e017c044805d00c2047480a80ab015a08a44038d1f210e21da2a4c11d014e02a42a48b43018e2d3c31786c510022d1c9518b33079603745764801810a021c02f808900ba018408e90150ed646222a4c26f078e10cc44d89eb1332274208ecb63023a13fe4588b66823b15245a9811d00be0224030808700ba021427f8801147d152602f808900c2021c02e8085023a13fc400854914ea2d0c05580ad11862d7c021887314fe295474b454994ea2d0c1e58b33147e2d4c2a48754947f1b3c735948291871ebc05380a90eaa2ccc06e812b12ca330c51f823d118529d621983c713db488c44d49cd96a655d4a4186ff11ae2d2a461cb3f04fb024c5a7411d93f62d9c05580ad139a2d7c403887713f62d9c4e68b5f0452201c46180ab014e29fc4cc90e51c7609f45a183b9077a08dc59d811d16de0eba4e6ca75139a27ec5b388c304de28b41298237043209945c28c67168610cc4f64c6793f62d9c4618a2d046e2e144cb8a3f167e11e49fc8b6301260f544838ab318573d944be49ed933627b41e3889a94eb273417888c3145a3f6c46189fb16ce106c5168237170a265c6748b6301262b145a749cd909e27ec5b388c314ea30ac4e68b849857106c05580a9132e266c51f89ed167e3c04627845708822d0c1e3849c94eb230c42789fb16ce29d411b8b85132e28fc59f8417190a1fbc7ae81630fc92e1611480ab014e09f253ac8c3145927ee4588b62939b08dc516481b909e205c3f787ed113e227440d83190bca16e41ad80190c92020c475819118ce1852461cb630a9302ac05380ad0f5e1ed4458822916be2d1c5b3880709f6411452c8a5b14a6327c4cf8a7d0a9209f443885091a091be608893ea8d2f1eb49f583b28b6b2ac48dd433fa3060cfa23bcc011e8e2fd2227c1ed0eae4904a48442d8e321c5c00c43ad858a105a10ac3530105080e06e8cb283f73f142a6417b87be241c1ac87bd12460aac10a81fa80b719e46d3402d99d2062c02d8b4d085223442da842d05d200b451f89d306ce2cac5ea845d2cb65204101817b127e1dfc22740c58cfa586202dc3ad085a274c674842911a211dc02d965b040633a45a6842911a216d421682e9005a28fc4a1818b16560d9c3bf8697018a285202dc42d005a33a45a6842911a216d41748a3f075a11dc49389cd0316046c2488d0d06ce11b402d877f079e0e2c3208a1488ef062c5c28c1b13a6343421488cb06ce0fb40b986d502f6362c60484010772242c0fa8457118503162168ce9169a0ba421488d10b6a28fc01689471352249c4ba89d306ce37ccac180c502a602340d68c2a875b2e140c58c1b19d2062c1d6912718110eb60c58b810df2062c5c08477075a232c1f68b9913f62ebc1df8a7493f7242c1e889fa94eb062c5c08d0d085236fa23bc42d005a062c51f89d319d2294c214836716562e0423b8bff0df22e643df87b317ca30441158223201e1dac50a89df203a3f344d289432b061b2c6fe46f99a1a41a223bc6f920fd0eb6485861b075a062c59585cf013e10b40168a3f19d210a45a688d10fee16d41748a7517fe1b2c7f68477182e490411488a306b22e6253ac7f700163ddc14b43ad8c36242c216821d03163434674842911960d9c1f68b8101ba0abc710838b17322ebc1dc835905560a8c453805904b61fdc53a88d5075a435c18980b09c8304ec09f8687165938f60fa8e3d254927ee1ac8b6f099a29d40f68b01003201644fd4e3d8c363de44528f7b24a200da70cc90b196932a608780ce885b34341b38429071e33a44688641085931de92087ee885b0d9c6748b4d052e1f346868429071e33a421488d1030a2d342da802b147e274c1b384f909a6249c4a389751352560c362842c970b33a485a442d99d24a3c21488d1169a274c1b3864101ae28540a981ad2cb6520421690ec8d2f33a421488d1169a274c1b38697170930ae108965a970b1dfc50a4a75898e50dc53a426996562bac6154095913a227c3d387a50c36188c134809504c911de0c58aeb1656))) (q (q (ReplayFast.packedGroup 6 0x2164588da500be1edc056882f0f4a14244798cc3010a01940c5952c810b024c7068e7900c2074c080808507c902b670f80a78126019461c959911dd017e04483df1162369454787b7034e017c87387550d06241c0c98ca105a614c42998019020e07a43388143027e1bd416a88ef01a2068473c882f107a20ec3d38255051a02dc426841b235a029c6ed88d0814f01745778b2f17623c44614836521465b4202fc7b7034e02246d288b1151e016405385310a66006416d805f01261c8413e80ad01aa20bc3d382552abe1adc35880cf0b2637da06ac8b100ca37ec0c9806501d62b6461c80a5174102b604487b7034e016416d80a70a662a3c00c8da500be1c8445880931db2019429883df1aa24d8c35882550d720354153882f043a02b41738c3916d90b9e73f8429154226dc196427d83da09f216dc54102f5017e02f81ed0e3a09f633d890922a1017e458819305b620f473c91ad03a628745138cc3187a264452386ef01ba09f419a8365077e29dc68b805f09ae3d8c1738d4512250cd68268bb085b722c473c81d31986291c37788ef04fb037474c91a506ca017a0e9ce79235a4da20acc887059e1e8c3fa87e50fdd02ce25e82a9055609549d340a78f6e069c04488b11b4a2a3c643902f0f561e9411b882f10b2006483c8ed70cf618ac05381930166074c0ac8d6483a7124ca708412816701940598429015902ce05980e71ac9064e0e98c0682b3106c73c86eb287e4ee48d687e70fd617342758647144e330c5108991148e2a8437788d114ee2ec2059ce7900ca02cc5508aa5138629349a98ba1174e3a6472640b39bce02b6a9688f0814f336c3908d51137a4d8a044c8b11b4a2a3c3db8089205e1e942e088590032029c0d390790cf61a0c0ac80ad0e424b6c55c40a78f6e02243d2882f1b4a02a2044c8b11b4a1edc28480890226029c0598a2d046e064c049827d05071d6c460427d9c1a096413e8b7117922f2c5078e3284fb0d940898433169227046748d0d142a47cc467425997462db45848ba48167044c2e080a9105e1e9c11b8193012602cc5508a21138635d411a8b4912762ec20c9c0651e963b640c98bd717622e0c6068bf4832701740c589c11a563d8c5cf8ac310be2db2053c089151e1edc2988533034e006402c80a7015a1c7433d8ea526c606e412a915111724f5a056cda5116217043db81a700b2044c5478159012602b476c85532b7609544f280eb095e0d7c92a41599cf23dd46ae8aa51bb6293406e86ee815b4d8c08980932abe3b642a995bb019e03ac0688a5c814f2a3c00c8da511621edc4278a2d04aa4d8c75280a701261c84469955f090e36e416d86f2814f22c49b18ea5109e069c0898e791eea029c33888b7015a05647d48f5d26b102b6260832f019e039403f81930c4a072c44e84570fee512c5508aa7144224cc8fc87e91899029e458932b0386033c0688c751db2172a044c5091b4a2a3c3db83e3011202b43d3823704aa029c29e825915e64f8c3418283020e19c40e181bd019e050c070828d1f5244a49c64259916219ac12c8bc9178e2f3427d86ff0d9e0fe212cc11d138228ac5a495990d190476674818b1b82019404992e4814f142445885c1014e04745508a551442270c6ba80a9107a20ec12c875b1129096602e827d16922c2c5658bc9178e18b4778825884fb01745818ac317462d845d0932304b33eb427d8ecb12961b64440411d916202cc04980651e9642d402e8aef165e2f5c5d88bf529fe10741dd931715520ae46bb8d1321460cd476640b3815630045eb8bb1231e2fd2053c0a727c502b6417884f10b2006405380a88157357461b8a0e815309643ac40a791621a0c08388c91d4a2442044c3e30f6e015429285290112213c3d185f8811301541f1868b0f6e2a3c2ef8ee11e5e22c43d3825501fe3c840a081e503d631d44888fa91eba11443f780b3217e46aa043ca9720921fba042c65b07f228ac6ba8c3119d22924726879917b5018673c8bf511fa3c441fc405f97ee18bc605823d23ce2874513898513221dfc68b402980ba00a4521805280bb2d8c053805d018e2d3a02ec4ff13f62d9c08e8b4b015202b402e8b530dfe1afc347873880bb27ec5b38085010e017c044805d00c2029c80a811d16962d8c38480ab0d0a2d1c3628934815727ec5b386c50a762d8c0558b370f7a09f229dcb6313f62d9c042808700be022402e8061014e40540558b370a922cec1ec88c9120a14ea2a4c4ff023a38cc5a544ff93f62d9c042808700be022402e8061014e40545b180ab166e2ccc27f8b530a7a14ea27fc11d16962d8c0538b33018e2d3c38489fb16ce1b14042808700be022402e8061202a02ac59b80a9015a4c0c56a8a49168e28846ba87c10d1601548d48e5b1c2d09f65af811d16960214043805f0112017403080a71f32405208ecb6309fe02ac59b8b630a920f6459d836507c62ccc1dc827d168610cc08e8b1913d515265b180a7018e2d3c2db8b5304fa2d0c4588b67086615222dbc5b716c60214043805f0112017403080a7202a23ec48289cc8b6f09f45a18b63010a021c02f808900ba0184053901501562cdc78d8b47018e2d3c2db8b530cf623243de88b1139b2d7c13a8b668b6f13ec02f8061015602b435d8d6b1c5d09f65b18085010e017c044805d00c2029c80a80ab166e) (ReplayFast.packedGroup 6 0x2c2c58d88b71f0e2ce457d8723160503fe07f8b170c6a00fc01e80410e1219945178a631a9103fe595878f018d035613a80d481d7194c62c40b181622c9c57f8d7b100e03564588b2e81631dac3dd87bd161e373c57f40ad80ba196c7218a2b0d86294c6618d0d030d0226908848b06564cd2042c2cd058a05940ad85910105007e04e809f026e4802005c817116224040428c1100161dac04488eb0d7202b403f80810ae216f437385c720621fb43f99571181218bc417885124821bec00f82cd2d56104c0a381650ef213a42918a390a122fcc6ba8acc803f2f0c167801f11ee0354a9740ad9202205c042800b011223ac05687ed0fe649040758c5301fe06cc9b380b113b63622075c901102e22c4042800b011202b43f69241105e1fcc60888eb0ed640c407583571ade4d9c22784cf09962c046bf848107d103ae31786b91dd2020c60481910df603545d788f708ae11b42098bc281ab2a647738bc317020d9c2d740ad810a22c460888171202002c04488eb0d721dac2bb80ad20624e3431780d51dd2020c60481910df61a6c51c89f3130e4c941b2926117850356480881711620214005808911d60d5c6b7844f0c465244265924108ae072476b84811afe4b3a056c901102e0214005808911d6314c3728827164603fc35283570032361c0d98d89016102164808817010a213c3f680ad11d616f406a8f7718a61b7c312842481ab205c42787ed120202b447585bd116202142fe8b990fde2f94818938d0c5e1eb4019821906422e041328ee7221a165c2f29663084a4f1c7ed40ad810a213c40b87ed0bfa2cb44588b990fde2f9448084430c9211242258fdb01d616442c685b92062228c31787ad06a212d425d80330a6a0b3c00c8b810612041c09d400b91622f944808817015a23ac06a800b0dc6314c36f92ea81ab22c440b890117ca02b447590310c5e03541b28367175e2f0c9fc94a708f20644789880112fa486207fc9011162002c8818c5281ab1ae45f296ef182102b645884fb18221dac2218649178603ac1b390310c5e03540568359130a2e645288e5e81ab22c42218bc30c9203ac818862f06ce13ec608876b0c4232dcb6840ad80ba22c42218bc30c9203ac818862f102e0d9c2d0841b182213ec3b587cd15d62caca5a882f1db626144578a5f14a2276432a87930f2a1e24286820104563f3475690c30801022632488171162187c0428c1101122e643df9230810b213c0424089916219242218bc301d640c43178367011208a405689851a0102b611480890a7e22c432480eb206218bc2218bc306ce168420d87cd015a2fcc4c289b30712035447040eb8dc63ed206ac6490c3e22c42218bc306ce106c40b82af071e2e04068868125fa161a056c05d11622f0c114878f06ce2bac43388cb0ca618b482c80b1130a3b6c4ea903114a226cc5158a5f0e1202b43c390eb055e0e3c11f96852032035c16f905b07fe06c454840ad80ba0904384862f06ca0ef411484ad131228544c28cd7131627cc4cb89c113664b34143827b1a560e241c6805105ca060c32285b2814f1efc92f408592020212044c901116236a43b5876d1822305c042c7b1102e497c40d405fa16e03d41c3401d951e1edc4588da50112017c00e837d0bbe027c04280ad116e029c41787a50f4e1424292825501fe040407281171c1a3f1473c8159010203543fb87e50fea46140758fda82b34e3457e41178126557c067811713b61ac42c986f28203022400e87b7151e177c05688b71162369402f8085014e20bc3d285250f4e095407f807f00fa20b406a40ff83d203fc4a640a786fa029c1be8e1e815b022400e837d1b4a017c3db8101015a1e92080c7b701120f7c464801d1e5e0df46d2805f0aba0404056c82f0159040600e85250a12017c044837d116202143db8a8f0bbe027c6d283df0f4e095404382ab06a603543fb95fd105a16fc3fa8fc1230a3f6c7068fc51cf203ae0b2841308361e5c12c8931153a45b206ac7b70f4e095400e85250a12017c044837d11622a3c2ef809f1b4a1fb43f78577230a3f6c04981651c1a3f1473c841308361e5c468825915422a6c8b68a2113e2378434d8bb2810b007404483df0f6e213c1108907205e0d642aa88a4803b02243db801d109e241c81783590a8213042f388a4803b1edc04483df010a24243aa80591b4a017c4588a8f01d6040400e842d01a9007600e952d11810406075808907be017c3db80850eaa016411982371b4a22c40498e0d003a2ec45fa8f11170633fc3e783bf1986195a00ece0d108200745f486c507c9007600e86c5066a38cc7618b72803b3cac5bb8bdb003a416a075c08907be017c3db80850eaa016411982371b4a22c4075809322e2210440389310e123cac5d28b7717b60d941df84fb22360e92075c6f501120f7c02f87b7010a1d5402c823304aa24244588a8f01aa03ac42c81230b6903ae02c823304aa00640f680eb105e1e940ac853509ce2ac2075c101286e03aa080c6270eca41ec075cdb709910356119825516d2035442c801903da0b241a984cf274e0aaa06ac7a51eb6331457e408580be369445887b7015a20bc3d280850dea519c4768fc528c2201c0498065282e051c4de84e50a6902163db8da500be02b441787a50a1222c40428a2b042e1a3474480650126383473c8e1707c9)) (q (ReplayFast.packedGroup 6 0x7ee0fd8be892972f2c0fe894796722e924a2d031180224b48188c0112862fdc4948b77128a2fa401e80a517b525168188c01100e18b46d2801d174a2fec1b28cf4928722c44948b770a7a2ff43448c0104ea2fe407f8da5121224fe00e8edf008623c2494c8b1180224ec494841b0852019449f8aa107be300446688890fee201c5fe87bd06b2241c92f84c708fa490249fc8b1180224a421d893b07be037452a8a211b9a42dc3288eb317d215c45ed87c1034e3c6c1be8bf9120e347c0c949299162300449d80dd12520efc5d28da517f223445508a211b9a3acc5f48bdb23260df44838275032524a64588c0101ba24a48f8493b81ba2f2c1e48433221624a651089b70c9622b41c5492589ce2492493cad717661aaa492c52d28c924861d283f504952476324925692331924a2a4915a5060062489c82111d523f615982b10f2d23ee1fe83a491c3027c04e8537004609b22c1c58314160f321d5c2551fe1033e1d580ce91a734d48669331003122e641a965d11dd22de337853322a1026e021809a912b02841e88b6f19d5222614b88cc8137026c60b4881a6de0ec242fc8e1173103ae52480ea904f113c4ba479b88621e6a40dc76b17d92006266811708311fae1f282e48fd30e6c17247e5aa064802069c22914a633a468691df071a0be4069842484d309d45c940ad947a2a2a01dc03b0159017602e82688b5b00ec02e85ac817b00ec02e80bc8f9f017444047a3807601748f6440380ba00ec201479780ba00ec9a044f380ba00ec279430b80ba00ec185455b8076156a3acc03b00ba27822b5c05d007615aa1b0c05d00760d82333c03b00ba199a179c03b05e5157e02e855e8bb700ec02e85da88430174210409180ba02423a8c05d00763982389c03b00ba398a383c03b00ba39f2379c03b00ba40aa377c05d00762a0a006c03b00ba0032375c03b00ba45e236dc05d007632aa355c03b00ba42aa352c05d18a9107e01d841e8d1f00ec63c443d80ba10f2346c05d152119ae02e8f368caf017480c44378076017421b436f80760dba322c05d00761d42312c03b00ba3aea2fcc03b00ba25e22f6c05d0db5175e02e803b1669172e01d805d21f5170601d805d2d5d16fe02e803b0e2516de02e803b2cb116d602e803b27c916ce01d91a28b5700ec02e91e28b4b01749d745978076017498d4587807640720bfc03b02fd061e01d805d030d15c601d805d187d157601d8c468aab00ec02e87068aa7017489b454b80763c322a4c03b205114ee02e903e8a6b00ec85145238076418a290c05d0076406a27fc03b00ba430a272c05d00763fb226ec03b00ba441226bc03b2125130601d805d1fb912f601d8924802300ec008444f80762482216c03b1231109601d891c87cb00ec48a43cd8076017461443a5807601744a7439b80ba00ec4a5438780760174494435f807601744a2408f80760174047433580ba249a18cc05d128d01be02e806e85f301744a142e780ba3122172c05d127d0b7e02e900a85ab00ec02e8dac85930174636428787c2050213ec53d2546030212cc05d00762b4c5c68bc917ea199c5d1423380ba00ec5f38acf17162f1c3338ba0842f2e4c5ab8c12840307ac48286890286232444181c70ecd074e94888e91e221e220d9c8a327ea0d6a0d8c7b90bd9060e37a871d0e36557447980190596372209dc1e9020e04fa08bc31920a1044e45686ff1a3a0e6c32f40eb80760c5c779852081ab11ec79a40b180ba00ec362862f100e40844668a9b13e2389c2d2408b899e0be41ae4075a38a0e5c8fd404183ea2eda01dc03b165500fe77390cd27a900f63dc852b0d02328201dc075007635c462c403b81622c7c06a8b0f0f6a00ec01e8963007e2c2c020837d0d0a1d5457f818d15f65b1c26e4041963622c402e8a1d00ea2c4c31688150dfe00fc5228a9b01162aac0208b2f0d9e46a454e86ab1c46234439b85ab0bad00fe0758b0300ea00fc5a489c713163162075c99501622c7c01f803b022d035603a8b130076010427d80eb145e28142a5407581aa2c2c03a8afb02262bfc1e680b1163e41dc587803f007604ec9ba411381aa01d457d80b1163e00fc01d803d1b4a2c0c08983651a8503560588b1f01aa41dc03a8059161e060c3db83df05b622c400e88c9164e2cbc44480cb008619ec58b8e711635060e57f80b1163e41dc587807515f60f2c8b1813b932e294c08ec0dd243d01d60588b1f01aa00fc01d803d062a1a0c581836501fe2bfc1de807481ff1edc4da4075845201d206ac8b101aa2c6c07f86830cfe2bec5878b2f0d9e029459389071f0e2c2a07fcb2f01622c7c01e80ff164e241c585813b162e047457f8da501962c0c76388d2823b241c58580d5007e00ec9ba811d132d04ee06a8b1b01622c7c01f803b0d7e1bec6e08d7715422c0c4cc81179b4a4dd457f40ff81622c7c8398b0f01aa2c6c02080ff1542280c66340ff965e201c06a8df91635035648288fb12122c9c5978b0b100e03549bd8afe81ab02c458f803d1b4a3afc58140b18ed62cac06a80ff162600fc01d968b14be299c529899f022e2bfc058916326ea0f2c58590e715f5045eb458a671392299464f8b2b01aa03fc589803b0082045c78d90af161d045e1dc83d91ec5040638d914c81ab2cac08080d5164d04063b580ff162622c44838905165e) (q (ReplayFast.packedGroup 6 0x6fc0a140d591f6146a038c2a705ea0aa2026cbff004f0134032810d171e2b5c8188c01004e2f2c960822906ce0f1c1b0402780e22ff40fd8bf7021a2e3c0138bf90f5e17040d4875513722f6c5bb8c6507960472013c04d00ca01c48188c0108520d9c0868b8f045212445fe81fb17ee1dac1c48ba507aa009c5ed90d119220f2c5288b77130a1a2421a8e0c80e3219c026810d118d01360fd8bf7021a2e3c8188c01066601c406a8bcb0ad64dec5fe8905156a1fdc02684850906490400c861b134e06ca026c0d5179607ec5fb9031180204345c7937b17fa2ad43fb89050ad601c42118333040217840268083058a43a4627840f12fa214c90c404da062300406a8bcb066604345c781fb17ee4dec5fe8905156a1fdc038856b040217845fc92791022204c0608bdb078e08a456b8173031e0b9caf0920704ce0ebc1ed8b77009a15544f587a9079a144427d856884030bdc8458455031e481a06ac071083604345c78229206230040fd8bf7121210fc06a8bfd100e3e141dc83cb077a2ddc5d293b308f24f2c65a40d580e211049dc81fb17ee2424248841b066640c4600810d171e219c06a84a9096a080488b8fab0f5e2fe41c4835104ce4ecc5d2438984520d941de83891daa3434409855a840304340138b2d17b624245c79241110a08044648b770cf6383401944a990321884484810d171e08a4a4885e1114e49043dd81ed1d0213341f08c9481ab4ee440c847d08f612a4920850480e340c460081fb17ee04345c780710cce2e942b580d50fee157c22b89bf17f21ebc0d4875525cd157e8188c010cce15ac03881fb17ee241419980d51eba07cc7cf810d24e2132c197888f0d5628b45fc40d5a0623004333856b0666235c06a855e91af40c460086670ad607ec5fb8071120a0ccc920884f08fa07b45fc84cb065e1aaa2afc10d00e240c460086670ad607ec5fb89050a0a0cbc3558bf90f5e157c04a46ab821a2e3c3338ba5077a0d94114876b048209ec06d89968a0b524430d86210a0a0062333c1fb17ee01c4482810d171e0ccc8188c010ba22f2c55a87f70cce121424192410032186c1f881b28ccf2414789841108260b141658d830bc2099c1db81bf2482340c00c45e18f5e213c44f4071a06230040fd8bf7021a2e3c5fe937b1796242403885d187aa2acc23c8c2b27f101c60fd8bf7021a2e3c8188c0117fa4dec5e5833304ea2fe44038229174a0ef47c2807108ae3c4c06985d10f6a3fac66c84130a52149412981650031174608692ec81a724240fa92d480e340c4600810d171e08a45fe8807174a0ef41b2827517f207ec5fb80710cf60d245ed8cd514a641ba038d031180204345c7822917fa201c5d283bd1f0a10e421d81fb17ee4dec5e5890904ea2fe456b8be900e22ddc3aa81f507c21ed42648b2d08fa3a72038c22900e2270452987870ede034a199d0311e662fec600810d171e59c46328aa3066630d45e54333a06230040868b8f03f62fdc1998bfd2ce2296c4c88a51192617045fc8ec11bba2e9411b83d5276517060868b8f045206a43d78bdb0eaa2ddc1e58d391ca10cce8188c0107da04345c78ad710663a5c99d8a5118ca294c5348aa314fa32246cc8e871e8656ac7ef85a708760ccc2e882e51342282415b800f0b01034e1e588ab0ee2034a2b5cbcb021a2e3c56b8ba51dbe15aa257c83b079907ee81881fa8443309c8a541fb83f62e94394810d171e300473c822117d238347e284af17fa201c54e8ab5095a23bc8ba85e105e62b22257c22117d21ca47e28e0d180239e40fd8ba5021a2e3c56b866722ea2f2c5bb82f325463b748d442218e5207ec6008e79174a04345c78ad706ca08a41de8667095e2f2c21c822110ce157c5fc876b01b6156a2afc907021a41dc3d790e725d908866008e79021a2e3c5fe8f9119c22f6c83b8bf883f71ca40868b8f03f622c46008e790e462ddc2ba893b17b60f5433f822117fa41cc49641fb97d21ca4706810d1162300473c800700ca07ec1ea8ab301ce256c5158cc319d218fc7148de083f704345c78ad708062f2a086d03103f6300473c855f17f21edc0868bfd100e17041ef837d12121d544648bdb16ee007446b8bfb1c1a1db413c45c1821a157c5fc8da5127d04362af8bf90f6e07ec73c8c010a7a2ddc2e088d70d0a2fa402c810d0a822e9495c8bca8b83157c5fc81fb1cf214f46008da5002a2e944938bca8abf07ec73c8c0115ae09d45fe87bd120a14f45bb80dd0b822fa446b801511922f2c1ec855e8b8307ec73c8c0104ea2ff448287bd0a7a1e3c32985c117b61a141be8bb511921fdc1ec8b1c8b8318b40fd8e79180209d45fe853d16ee03743b586d715ae14fc27d8ee50a8233fc8638813179628841e485c08abf1aac5d241fb92522ddc0fd8f2f17b613ec4a18bf72062300456b8ffd1d521a0c5f48e0d2852157c6be82f283f740c4600894317ee24a45bb894517fa1ef44838bcb12962fe46e08aa1154a28846ba8a4d128e2f6c345803d03f5251e8188c01128a2ff44838bcb12962fe46e08aa1144224a45bb84fb2852191c34183151152251a4a5c94517fa241c5e5903118022b5c3b5894b17b636ec409881109f637045508a551442324411185b4929725145fe876b2062241c5e587bd1802250c5fb892916ee1a2c6e08aa1154a28846ba8a4d1296) (ReplayFast.packedGroup 6 0x174201dc03b01265364143c7a9018d056604980ff164900ee5fa94ff183a0184013917102b200ec3e0837d1cf23e64609818708ee142493341879456330c716864b09ea1bca01dc15922e2009c5fa8c1d17360a1c5c180dd079600ec82182db17620f5444080e7238a28ac5298cc31a1a453c0c342db879603c41b285c0807701841438b8301ba2e6c0138bf529fe45c41e5803b0a121ed46f6917111dd0a1e030815922e2009c5fa83e1050e26bc3da87551aae423c479882f008637b422b8fbd241614a45e08264850f30748b8802717ea267403087b51ace1e9a0acd17117ea2f5c01380611aee3f3c84788f317622f1441790430086115c48d87b51bda4cc429281591af2108c0e9c165082507462a28317079902fe3178e2d143a35c44f88545062e471434e80bf0d19018603081d107b60b6c59695eb06ee074c34181092002308480883b31dc24ca20e9c1d3050e3c445f38bf522e20f0c73c893507f2304c2848c9887872f9c03081d107b60a1c0138f110d1224141e188c90f5e117a1bbcbe717362cb403081d107b60a1c013862f1e222bbc60e84e30d120ddc18a8bf50786453c3c484ef195e1dc41c48ab70c9a0f1c50e8bd71ae207d48aa91c4878718bc528842f14b10dde0e88be7050e009c271868900c20f6c60990430ed6394c1bb42db80c207441ed8287004e2f9c6d28c130ed60b6c82184e31ca61a241bbc28517e90b6e0e8828700c22f9c29e8c0b1cf23e0449a872317e9074614380270c5e01847888be715de2e0c02c9355006603743268a1d1446289c6498c6512663694609883708be1dac659836906d60874115837b06ee2f141e1823707e635243ca8c1d0a1a212c16d842d0e0e2f5c4d681d108ce0d0424e43c387b20ebc15093b308ae0cbc24f8bd683a70a1c013862f07864d544748287004e2f9c1e181d31826530c7298bf51aa601820e9c3c3050e009c317806126aa074c18a8bf483a72f9c03083db07862e6c59688e918320a1c013862f1e2257ac8c481d31cf2294452c8689085f35c466b91c50f8e19321e1c0611b4a01841ec88e9050e009c5f38c132986394c5fa83c30d06042480886f511010f0e5f38c13298601841ec88e9050e009c3178f111706016406e82790c9a526c50e8a230f7a324c6328ea7193a117a143c061018e024c032836701fe2e6caf582871832074c52d899107860c548a08b82878753fc2f0428780c203fc5cd95eb012601941b380c71e220a1c5eb9515078e1074572924b137227544f58c6507fe3fcc82282ad183a1fdc7074287850e0f0c03083d5018e22ec21787150ace33bc3378b6f212a0eba217c0c7050e0f0c3d7890900c20f5407f8b2d012636540fa85e91dce06740a186dd27d63d6c5b743c380c203fc0c687550cf63652143c0611a3203fe6d280c680c30184049806501fe0f0c3448287000d018607f83c30d121a0ca3394ff17ea2f9c1438bb1004e39e403089350a12304c27187af2bd640bc1b285e087872f9c5d88287173643d45c1428797ce0a1c02c842f0786009c7ba817b09c715ac60e43c38f520f0a217c3c3050e03fc788867b085e1ea4600442f97062ec45fa80f1238a28ac661956687870a1c5c18bb11e222062143c0ff17ce1a243418bf528ce0a1c60980c716610a1e07f86890d063c44a7f8bb106ca007406588e91cf25b4207fcbb117ce0f0c4478287173603fc00e83651832032c47480270c5e26145288dd7183a00544828bd72322302a143c88f07862ec47888aef04de2cb41b283bd04520a1c2718093004e15cc5eb875b2322302c2f085a3183a0cf46bb913d148245c4386870b085e10c466a83cd14a6453c17345a3920a1ebc51682370b45178660c88e922ce074a2d1c229077a0d9470489c1138a294c50a899b208a23a413d87f7065e17822b9c88f07860f842b989070f5e23222b9c4e301263c445d883c304de2cb414383bd183a009c5f3856b07c209bc59685a317cd138e137888f07862ec4032857317ae0f8403284e31e0e23222b9c229077a0d945f38f11083a2b94723924b136623a44f58c3d1fe634ac60e82370e610a1e11483bd06ca22a43178c2d0f1230044e08a5b01262644032838d15ca3ae40688bd701ce0a1a0f0c57303c115ae73c8add0ad5223e1e18bb1111e2e6c06380270c5e304c3b58f1117ce2bbc1b28837142a5bbc4c28a5f1cf21b0c528853d08be307411582231a9a14341c4488f818e009c3178c130ed62ec4788826f048251a41de932087873c445d88b830786206606e8365106d0f0e5d88b8317ce43d45cd83c30f53007406543c397622e0c1b280dd0f522f5c1e1875b1e22009c460862f234219323d4cbe71e2220643d480dd06ca20dc00e80cb11d2526c6468026906f304c063876b004e18bc85c47a98f522f9a40cc0150f5343d45cd46ab8b560b92333ccf107365a5a2e0cc1320861dac59e457386be260a2b4c56917ad15ae6058e791f02393202dc05b018d15a6049962d00c9157e52f8a7d1a963c7441b842d223d15561908c8a8027004c6c28fc4896b007400340139f8a024c009801d1aad12a627d8ccf20dd103e4d183cc8713035c06f87ea86670e646a442f5ab42153a154c5370bea1fb20f2c0551ed605040f2811884db0f7470a420184da48ac42987ee836f257c1d2411d8a5218642b9410d836e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0436780131d122d849c18b11174505668c888f4817b02bc367801323fe3e1c47a8d7d16e902be05788cb1c0602f401380af180e2b6c0ac80130161056683b817a817b05ec83b80af0126004c0ac91d2815f05ec057867f0f760c7c0638c030ed6009c31780bd16f2089c5d38365041a261421989b3179a345c4838f0918c5089e0bd80af0f7619fc18f80c7004e18bc05e8c7316f24b944338adb044e241c5e684330792370452e8aa1154e0da41b58a21136e24cc32781711a4e13d4114857103af0f940eb422782f602bc3dd867f063e031c9728adb232623245c883d508062f3205ec7bb0cfe0c7c60192a3179a0eec3b58adb0c8902be0578c03018e4b94009876b044e359c05e42279ee6004c5f58b7922da37345d38a1d144235c44c28aa120b654d46e080e71a7e2f3205ec0af18061dac5f580c725ca009c7b9801302f62b6c9518bcd1f9e47ec6e08d7711de019422b846708ca2a845d38d3b10923d244c383db1f7a0e941b583b12cc6134421240af844e2f3416980271ee6004c5f580af0179089e16980271ee6004c5f5817b254631cc11e8a1d1ae23d1c11391c485a73dcc0098beb02f6024c032818b1456225c82d8e17044f039c28492a316f238dc5d383d51f4a0ec424090cc82f70d840bd8315044e241c16980c701261ebc032902f21ce062c2848beb002628ac70b42d386c2089c483817b17ba009c972862f05a6404c8738ba70f5e0d94b778c0285a7089c618831517ba2fac00983730f5e49b41fc4227980e0fdc603817b05a6089c5f542d3812601941698006844f024c032880717ba30c456d86531d96004c68986d90dae23cc8e984e501fe10ac5c8822705010dce0638c0325ca11da18ac315180a1db45dc8c311ee62f741b980932a6a401a1b9d2e517790c56602817b06c21a0c18a8907002a439c5c88b2d173a1ebc5d392e318050c56603817b11960dcc7018027062a024c708806482f701645bc836117ba117c2718027018e024c03295350852062c4b289c10ad22e9c6d2817b172222a4b434569804e024ca9a806501ba12441df8a7723ae3ae42368fc3136608dc65d89231df62e446c681752222078c08f897e89c70d8422f862f02f5117e6038b7906e6117c013809300ca54d40c589c109c62e9c6d2812889c70efcada846d23ae45743d1417b80b22de45ee817b26d90d8656d8bcd06c22de463985690126138a2b4d2b3004d0d8608d85690d060d841ddc723174d0d865e68adb08c60d941dd8b3906c21dfc6714569979a2fac0098f73017a024c7e78064817b2b6c01392b323f602f447780d708ce118c2328a2b21961a348e244e38bf2019223bcbeb002624d222fc0c707ef2fdc1b9cbdd0c5e1b14761403b916200ea1a4c95517150b6e1d18df5024d0a0e1ba83f7085a23dc38683cc835329a44c287df0fc20dcc2bf857b05621faa065c62f04f1018621289a48077018401d834901960b6c13e81a920ee3694143828285b7032c5eb834908be11dc16d8da52bf111de1a480610dea438ca33445f8692018483b94fe85b7018416d80cb17ae0d243c7847717ea001c5e28093004e39e422f447785b62e0c0658bd706920c54afc445f8a7e061c8478317170e35dc865800c85b7032c6058bd70ad2009c73c8f8123f9032e01d834900c21eec57792a3120e2e0c83b80dd17ea53fc1e18c0b28ce032c5cd95eb07960f145d883d508be22ac1b38bc501262acc16d80e7145638aa22fc38d136635c44c2865b24da23a21e2c3c50879032e0308349007641dc1e1946717ea4a8c5c1801d1b4a032c5d88e7922e90f0e1be81a88693018401d87bb18261dac1a4827d0c461a145c180dd078600540c68589173657ac5d88509192d0f0e1a4803b00c2241434287bb119209f45c18623018e009c3178c130ed62f5c06083d917621d6c1b2820d1182285420e89c1178a379407383130ce23a9437a80191ed223dca2d94c286930d245fa80c718163e0473c80270c5e304c3b5806100760f0c5cd95eb1c6a13d422f92a317ae35dc0c38bb11c5634741ed8cf288bf2bbc5c1934b01ba16bc50e8e43192635c428c8ec90ddd0f0e137834917ea031c6058f811cf2009c31780610076219c29f81871c56347407383c3176235dc96693b08787115c6874349818e302c7c08e79004e18bc01d80610cfe0f0c00a8bd7231635dc1a48b8287872e6c0638c0b1f0239e4013862f18261dac01d8061290a0f0c2d78f171706306447992a30eb60f6c4f143c38452304c0638c0b1f0239e4013862f15de0f0c50e8a23192627c46328b5511e61a744c781ad09ea1bba1e1d34b06ca0d263918bb08077018401d8349181641dc06388f88693018401d867f183a016c013862f078609bc1be8bd706920e4c6d283d918260a142b38b8301ba0f242178367178a4dfc12e442f8ed628544c28a5f13660cc41f98c4b0a8a2b04490434980c200ec1e1837d0eb6572c1a48c12878700ec030805b004e18bc5cd83c317620d942178c13208610d63b58e48885f41dc03043c38076018483b839300c257ac60e8b9b0076016c013862f0e5219fc29f8aef1826410c094876b06ee294c269898f2832453c27a83890e262f5c4848435160e0b6a1bbc76b14be29f4198823f11de23c43868759073638c419e8a170e990b6e013862f1a1a3b6c1c88bc50836) (ReplayFast.packedGroup 6 0x2dc41b2876b01ba08344c28a15087210ec50e89b312c62704327944523ae13f42b882e7005203a44bf81e3024105ee362862f1b8210cc5508aa719d228844db893301fe030c5b68f4901ba05c43ed864f1a4e15c427a81d682b31a143dd89051192464c1ea80c081e7232c0008093004e1b1434280f306fa41dc4218dc119d24dfc07f872f0ace097207fc36508c60b8a079c0010d0a41cc04980270d8a232c079884319fa2b9c2018b9681e70004342937f0126009c362862f1196242407f811d0e5e0d940798269077a05ec0ac83e102fe35448f28413082e0b148c2417f8002060c338415992121a14464935102b23a9400c417b883639da0acd35129ce006458a8d86823b0f5423c85d107620ebc220897d2bc2481c13340ff8002242404980270d8a18bc07f811387aa11e42e883b1075e10fc220897d08320c8473d40ff9bde0a5c4658d6d0e5d03ce1b28c0f016a2dfc5cb82290ed633dc68b40c3805e00ac32740af93e21de2000c0c300020e4c05786cf01e6019404980270c5e1bec089817b023a1ebc07f8a1d148a31347178723178e2f24345815881ff27c447980ff11dd05ee37d862f0d9e370454d88ef13e20c5c2a2869b0d3a17741e6811f00264aca08ec0650126009c37d862f07262f3c08e8a1d148a31347178723178e2f2434587bb02b3061c2a6411d8df627c4479831716aa1a740d687588227019404980270c5e0e4c24889070ba2106c56288ef153627c447980ff862e1a6c34e81ad0bba1d62079c0c310ce000405786cf224e2a6c0898367000e3d344c28da501fe37bc01387cd0df61dac2cb40c3800202bc07980650186044e317800701fe07ea061c0af0d9e00040618aa11442372c46280f300ca10a454d89f1119645740038f4d1b4a03fc430802711de3f3c360883b09ae39b2079c0af0002030c54d89f11542288446583930d9e0fb404980271a0e18bc37d869b0d3a15dc0798ae311e623bc18b81ad105e20ec57e87590922108a079c09313ba009a061c6cf11a2449c20d80650126009c31780c31a0e3f444ee40c38d9e357200ac0dd16e5004e05d817702a1000600080af0d9e0054013862f0df6004c0618ac317422ea40898dbb143a28847798d551022204c4f882e711e60c5c34e81ad0799030e05786fb0c5e1b3c477882f0186287451089f115421a6c4668c5d1111030e05786fb11de20bc31786cf018603cc51c8aa11c7d03ce05786cf0c5e38bc5ef876b0239030e7178a1a802702bc00a80270df618bc00980010d9e1e3c061886701e62a8454d8a2113e21a6c0898f4f1e2a165c3ec811d86ca261a089ce2f174103ce48387af119a22243fb801d109e28b444e92a92162099410c87f081871e3c37d862f0d9e2b8c3e680c30f3238945d68a1d1e9e165a061c6fb0d9e2a845528a21149a38947268acf016101ae0a9811f0799004e0578001002607ec00ac09300ca031c25a8d8480271b3c31786fb002638bc50e8cc3144227c45238aa10d3a1cdc46688d103460bac4798317092a2b2c0bf4013974246445e34001815e000406380270df603cc77b80f3015e0054000801310ce031c01386fb0c5e14fc367811315422a6c55289f1149a23bc47983170d361a74af185dd035a1dac1e68987023e030c0a8806b02ea199c39c411381e602bc00a80010026031c01386fb0c5e2b1443388f3017a578a079c001018e02bc00a80130f76009c37d86cf120e4a8c003806511de23cc4178457225a0d5c1a88113158a106c07941138df60c5c3178aa1154a2884526912f2706329c83a876b1e9e0dbc1d240f3919a1fdc44e861f0c32020c6358018817b1dac2198439173e2e241b283bd045228542ad4013818e009c37d8013016a3964024cadf0161004e465872f06ca18bc367932715ee03742d780490efe479a000c7b5034e1ed400a801300022b8c6ab809324ce14a429288ef123620bc3d3921705960992000c01300021ed400a80af0d9e4a8c00380650126009c70680bd205e0a5c4448931154228846ba93830ff623bc0898a1e817b14242948525017a1fdc14b8aaf145a213c1328219242d02f654e8930800341dc3da878f002a14fc05788cb0d9e004c0008f8f012609643ae80271c1a1e644038aa11e3e2a748f38f490056035c7f140018f1e232c36782591f1e18b40498027030e3d1c3598509000240bc14b88891e3e479c55080d71e923f8a00ac0af11961b3c3e0817b0126009c317801501e6056405e868b07c60154797801d1222472c444811d153600644f8810d1dc22774874841518ea079422a415981e602bc0bd8093004e1bec0ac801d15c503ce00a80af02f6024c01386fb0c5e1f0446586cf01e612440ac872f15160d9471982f3149e1a2c0c3863f148e15320acc0af02f6024c01386fb0f821b3c1ac89071ace44b2079c015015e05ec04980270df61f0405e83e300aa583448d80f3274e412454b87e4802b089c33f80af02f6024c01386fb0c5e1f04477882f047a246c00a965307be064c043883501e601543cc8d4f225d005637d867f047a23bc41788f30f820054af1876b02b20f8c02a808701e5056631786cf02b22dc48fb8b9e847b557400a960c844f19fc3e0831e82f702bc032817b044e1bec0fd9077018d089e33f8227002a3e3a113d0772add05ee0579127154228840c58a471456)) (q (ReplayFast.packedGroup 6 0x6404983e1117a473443c825319b2201c055805b1b3e2fbc90b40938002005404385650086030c00c807b009200745968689119602c404980c1055a0c8419280c91ab205046988c75004e01947a586c5158d03260008015010e159402180c300320304190801d045e232c02480b12be6564cadd829700b5030e38d85948183024c66c88cb0002012400a801d0086021c058807b016a1a2405580c10fee1fbc14b40c18002232c02480150d12007405a804300f6021c05880ab0126016c9058b2480b700044678aa114aa33a4024801d0ab2021c03d8015016a1a2402d40ab90b60a5ca568559154233a40604093919600040248015003a010c04380b100f602d459686891dc2308c2bc943d090e12349fe80930646009c05592170d8a2a8467482330183295402d40b1965a1a2448481f526b6337445b81431e5a1c6c33680192a6e02c46668d410f5902c6484868908320672043c07b002a02d4024801d165a00043448b2501923a7448481f507c23b84086880080f7010c00a80b50092007459680010d120f6c1428b2501924ecc23c80d319ba09842208be08087005405a801d0092232c0638269240a3914013401d800200543448049119609bc143853d07c6009c05a862f0d8a09d4403928b15422a8c6748a5514423a7c061801d240a13ec765864f06fe41bc40d80df01ae3d243b7822b050a13cc1c48ba9135a181407f833f10ed00760008287004e005429e80b5100e4a2c5508a5519d21a24024801d1b4a1edc03d87550086016c5d0892f178d016e6eb8a8d01fe2f4200ac05b050e009c00a808723ce0a1c01386c50c5e0124000880701622a8451089b71d66193c5f187830a8205c45e340b1852e00744038287004e1b143178049000223441b180b109f62f1c2a08be2816303042a08bc701622f3a060cbe3181e02c63b58e3506f65bba043c01500b60a1c01386c50c5e01240008b510c9e2884550836325162dc4403854116fd005602d8287004e18bc024801501ba13ec043928b154215443b6876b16fa00745bd40878092005427d80d701ba037c015805b050e009c362862f0002201c409881116fe0b942a085b316e20dfc043405b8092000406080270c5e1b1406c8a3915424a3c27c8e7f251622243fb88071022183448280b115ee4bdc1b2810b15762dac172822912de03cc06b86a10b6615dc556805a81e703cc1c6410b81ba03cc728877f0f065b42079c9b31376261466b877d0c9d036652a8a21136e030c1a4822901e603741e5864f15820e4462080d908721baa079c22901862dcc5a890450c9e3244277810a81830124049806506ce10a40798aa114aa26dc0608abb16e62dac5a88229208a3244277838f0217204c40887710711030607980c1154103ce0498065018e000485a8b4d2b4e1fdc14b89050f5e183a060c0dd012601942148367018e01240008a21136e35cc1578af726ae32e433d8f07031902c601386c50c5e012473f8dc1158a019420d85d1021502b627d8f8c810f2a841b1405ba51e4bdc1b2898512f622bc5288a1d14c627248f08349262a33e42908e4e80930004342804900ca021c13e89050f7623240c58429145602b406083d91f36016c1438027046a47ec0588b7480b7000404380ad00b6048401340ad8f76188c13e837d20ba056402b871b0e3a04c4832408780920194000808706fa04a2043c04900ca04a4024806506ce0004043805b004e232c34295bb158a2a844db8ce9015a210c3ea8a4f01fe0f8c142872e815b01941b39143007a369437a8ca31f41021e4658049010e01945928043018e02b483640b186ce17e41e4802f222a2b4a043c00100920df459240498002232c04980f302f6021c1be804901620df44848685031a044c3da811c8163009c36288411abe1b143178a21136e030c058870916ea2e345d1817f8452345a024c001010e232c079817b0126009c3aa80b50f6a02b45458f990091021e465800101e605ec04980270d8a18bc0bf87c1030635745508a9b144226dc6ba89f103260f8c02a8043015a594c571891b0d3614e42bb8d67010e1fb451a82aa8087369400e80430151064e01388cb032608d46d288428327232c219819315162dd46d28a771745064e36287091b9a35dc5278da516d9060e5f880b516fe34b45e9417f8002232c079817b0126009c3628183108633f405a817e8307000446580f302f6024c01386c5030603240bfc62902fe2f4a064c093004e1b1431788cb1aba2a6c4f881970e1247ec8478ae30d361a7422b882f0aee051c3f6841301923d420c1c001119603cc0bd8093004e02d40c18193032f2e349bd8bc883270f6c3da88cb000203cc0bd8093004e1c248fd908f15c6115c417920b1782027c2ef41838d8a18bc6ae8aa11442030c46582590e1202c20bfcdc108662a8451089b702fe37340b88229171905fe4628e8516d505ee049868504fa188c482815902f61d7c3b38fb30de259e40cb81bb23d105ee342827d120a1eec464817b01261c9c24981bd084641ec251417b8c46027c7d98f7b26ba3efa0acc7bb0c460f0c82e85890be63be2079c093004e000434280f304fa188c48287bb26fe0484784905d00ae1c748a28131826200642e48d4682430004482907702b21a143dd88c9077209f443386c50c5e14fc39480c104de05ec5e78b9f1596) (ReplayFast.packedGroup 6 0xc7c3fc82ea870f0e6c04842458a3627e44fe842d048a0e1a25cc3dd099e066409f448b86ce4232205c2610ffd0f1623d801883e314e400c861b0eca07c400188eb0b020ec4205848a830f1a1c02a856d0c3a185c54a93b7026d019e03384b8816b1c240c3402f805e02d21a2c62d07890cfe19f83448b2714c4492415995ea05622c7c6950e4d163634a86ec8b171a54519416f8d2a05ba2c4c6950b39013635a804c8b031ac4026457baabe0132071c0e3009915ce372804c8ad71aa4026415d82ba01322b4c6a70099058e0b1804c82d305a402645658b1e01322adc6e300991566390804c8aa31c64026454d8e2e01322a0c715009914f6370804c8a731b7c02645298dba0132292c5990099148638f804c89e7162c02644ef8b360132271c5930099008e01185311fd502fe38480be897316c42d641878c6a061a1e2c6ff078902ce25c80b2896b20cca0d44b18f7212c2253c90b1c7900fe3d8803e894b01fc3fe40658c5e01921c4c081123100ae0158388803f463400f44a392064a4a177c7b905dd125601786ea891b11fc9a1416d8f7205b2244c8551461011e4818046890f16ec7ea44818d7638ba23dc67926fd0216166808488ef06ec8e8407180aa1ee4038446b8d5a013222fc6af0099115635b804c80e3096c6b48071246e3bfa21fd14d1496095c219c10907ae0eca215c2eb064e483c169442991b2525a052c6cf0149000600091008157000405540938002024a211c00110bd103e0009456880700048af405d80020172062c00101890fde0008fae87d7000489143e9800242f21f3c00107cd087e000821e87c7000461743e1800220aa1efc00120b10f6e000960287b3000465843d5800252e21e1c0011bd50ef600094aa87770004a6d437f8002503a1bec001283d0dee000949286e7000472e436f80024a821b6c00122910d8e0008da886c300041f5434980022e62193c00118110c8e0008aea864300045ea431f8002305a18ac00107d10c160008bae85d7000460d42e380022432170c001183d0b4e0008be4850f00045f9428580021a4a13ec001170109c60008c1084d700043e1426980021f2a12ec0010f91096615283dd00b1094e8d9800684974a7c18b839a803b00743d2423d800222ca0acc1590fdd08d61b69132846709c4170422f8a2618d476742278fc223f43ef41e193d646fc2528d150a8a078210dc5091ab5086620782b6842f0c343cb42158c6a122432f41fb86ce05344c3944883d715fc2bd87ea83cb540c3f987ef240217c409b418b86aa0c020b2c41b276e129c2d081db05c904d62a9836b0315003e1258209001e378a067c109202219dc2988eeb20020edc77a8135019e059484a41e38a4e00620ebc0210b0106f61b58424835b096c7bf8b6f1df9069e5908304834711cc4b8419d8b5630e20cbc6230cf23eca0c9c04f085a24e20c6c39b1d8a16da0c5c6391429060e43e887f1216208400186490dd207cc2658765065607242fb801882f7242c7b0891c82e33ae48eb80e90591056604287ec8283242c0a086490dce188441087650976228a0a0c90b0262050400188931e710506310890b265a247444c96228263242c8d888eb08c2000a042c2cb058a021400c858d255e21ca091c5c52239048648186492142131c0f98214823b240c475876503e630ea089c47b22fd042e40687e882073dfc70e8d251395036630e927681a71e1c1c088ce8193292c8a640c786b24a92061ca79074901ae20e836713d627a44db89d307160ffca698311035e02ec0bb806a818326ac1a040bd909e228201dc2cb00310006000803a816b13f427a8a530e2650641c440aba0661962054c62f1511025633c852b0f62386c8e6810f0ce5024e58083c10d2101ee04789b080cb15ec361869a80b70f747be404991624402021c359153d009e236927480431094506401d8246331200ac0811dd9000602488cb00020054344801d165a010c482802100b6009c3d788c907720f6c04980950f4e1e9403d87f7046e0c9c1908ed319b2139c46787f51542451c4db89c31ea210447af80651db20e8497c40938002008400a8043120a1a2401387af11920f6c024801d165a016c41780a880f71e9c3d2826500463b4a013c0010092005400e8b2d0086008402d890510ce1a2446580c7004e1b1403d83db1192021c05580932482028430d80b11eba07c40a2819b0ed102c63f793471145024e04387270032024c0f888531eba525cae387ee81570a5c4448559154213ec99c4093828a37fc3b386f1033659b2043c1eb020a050a02dc9050d121d540fa83e10286016c0438ee1038e133444c846a810f0f840fa8905122a3a7202dc68903ea0f840a18cdd120a027c30d8e9d08d61da42f785f32b4a066c27483092cc500860008043120a219c024801d165a00542b2805b018e009c043810900f60f8466e80210032186c38d94ea804307d40848351254a13346d7819904d60c8c10d80210609021e02d80c7004e000400a85650086219c024801d165a1a24338871b12d2360403dc6c50c5e232c10b82330ed613ec05e837f1995016e00080150aca010c4828049003a2cb434488cb0f5e34d486687551192472443c80190f4e0ee40818d91255219c43a587f7027a034463a8b6500c9010e00e8001002a1a2402480b5008601ec04385650186))) (q (q (ReplayFast.packedGroup 6 0xf32092c31f064222b4193832306d6119c232812503aa0e6c1af83cd05ca25d429d881501be10c46618a2112a2291c0ab86fb2335049642291b8807f0f840088273063e10b440288030eda0c9c19187f7007e09c400080bb02a218cc316828704ca115c19a832107b6118c2328467092a09f40ee85ab079203744b2812516aa06dc07e449582124e9480083b706920ee411b822925623a9a19ac90108860a7c8f784130ae6156c54b81690ad2020c98c962906ae006407184c7099614b40fc812d0ced099601f827124520c7a0d5c90106b24d7c6e341778e0a23da0a8c03f04e20f84008831f085a20143fb9229064e0c7c139827100023c5c3818705081e1bd43b68a1514be261c53680bb08ae05441908465079a268c0bb82b7041237720bbc3cd14161db463d8de309b232fa0a8c31f04e202ec4808443053e47bc20986b90ae6156c54b85af02d2020c98c827d06ae0b0491a8dc72a96038c590825c82934b8c18240bb9e320c9a01fc011063e00fc193862f0eda36f435d862f0df62014401876d0646192c4c38a390ef205dc19a89750c5e261c51c869b0ef21f4405d966502a100fe0088273063e10b41f0880510061db419383230fee0524143840f0c5a3b3c4c389850a12292450e803f064231fc8cd86ab11dd00fe3168901053e1ae440a8e2d1b9a42dc1f1849504fa1ec47d2848903fe00fc3d5885705de09920a4c3e1002209cc216831f100a200c3fb814908ae06ac7e983ef07b6110c14f91ef02a6104c2b9855b152e15540b48083263258a4866940a87df033c084953103b106ae3fb832304fa06ac19085ad07b506ae193890108860fbc16981530aea0d220a4c42d07c20044139831f100a200c3b683270fee05244f581ab0a2916b62d181d900de25942d5ccc31a1a08ea2d1d1cb0906098c2ccc361075d1456190832311e23454237882f108e075417285952cf911be94f85ab11e106ae19383231202110c14f86b903560fbc16983e302a60d24648857514a2296413e8c3d19ae48d42da8305084608e41d043efa15a12248668113065b05a420941ab853e15cc2ad808306ae110c480821d04524c641a481d902a616747b88d8721990526402880306461fdc51089b7035609f406e823b06422404221829f0ae6156c0418357029108ee06e83c920aa394456082e50f06152432641ab94aa1db419383231fa60b4c0d586b90da20b9414f823b177e373c1a4429f920259fa13dc1d910ae4cc211dc9b707aa261c3208ac10a9106ae1f182d31442295419185b5044642420a9c901088616749e288eb10aa320a0a4c6b9136e288432891af07c60ee47e98fa280df0c9c13e840301ce45f2008c31f085a0f8440288030eda0c9c191836703561bd420786fb0e0a1c0c11d829f029226dc13d832d079a0acc4c3876d0c6618c4008806f066a284c4ba8de302a6166453940118c6218cc3b6842721d60ffc11189d7002229bc5098de2865b26dc29d82e70b6243ac111854a84f726dc3b68847130e4184319827a82930c7c19189d514da05241ff83ef084e1aaa0a4c3ed064e0c7c19182b3056a0f342a5853b05ce05cc06f84270776051c0a4858108aa01742ad84d10106167ca1385e5261e1654664429f88da0cb4182423b881e0c7c1388001047648a42368305053e001a1f7c4070fc6051c2bb845486870a14337427b86460f3402e82e7044643aa11dce9b064106ae18f83e1085a0d9c0d5823a83b3156429080188357168c40288030eda0c9c19181d904f621144238343050e18b44c3932513aa335c4c5881520b60b9c27283cd0356101a1a1c34311e509ee0ec85a3100a200c13d88f7068720143b68327064611bc238832d0c5e1aec2db827d068644c43cb931e86871aec31785b114721b02196c45d0642115c193829f0692400c13e857505a61ec446985590222100a13dc76d064e0c8c143862d1526261c99288f714da335c63d88150bb213920ecc5a3100a200c3b6832706460acc15a85ad08ae11741f783fb0642076477e8287069218b45498229264a22bc66b8991102a0e3c27285150055076622e832108ae0a7c1a48229200620144018327064609f413d80dd065a15244db82e50da207644a8427b88ba0c841c9878f100a1fe4193832304fa0cb44dc85c9133614ec14f898d135a0d241278343079609ea2e8c32706423eec572827d177e0d222e4c9bb19ae1db46e585c184fa16de5df8fa70692462416945b181be28844db864f0f0643aa2d6c7d311ed168e74483048b3b2404697459b905e23da28dc6bb0d3508ee18f827104764aec182423b87c20c7c3b68805100610b41b3800104e2166c28d9325115e43244bd88f719ae262c4c88a5114c6115c2ce823b053e0d24114898f1d4e43ac11b8495282631041e5827c8b3b0c9c19182870dfa2054272451b86460c9c3b68805100618b4143823b0a9615244fc82e50a3616741a4451b8da218b41438631045243ac4dc89bb18ca298c5268c911d4e352c47b82370a36115c2e994130e6a076413e423b8eda0ad4111859d069208ec87b895714cd167647b829f87a20d644808457053e133403f93a5076204440fc459b87da47622ccc9d9080d101620283ff029613920edc4050fae1a8a0eac1db03aa1fa22cac3d506da00c41a4442187fe101c210814d0799149e2938676885b) (ReplayFast.packedGroup 6 0x76c057815f863e20144018093064205841918133088a43a4208814705820af41b583690ef2006451c815f037e28844db84d1076200ac1dc86f70ea1076e4c38a390d3a1a6c0a387d111ee115c22e90e904e504c6049816100221fdc1f080f300023ba447f83eb0262159c963874f0cf22274451835504b904c68a682710a7218bc47f86b9064200640cb82d32dde5b3410e820502620f8c72a413184e20b4c774834b06061b9c29c88ff07261e4c75386550a1219bc3a788a3114e0c9412e830104de106c9db892104e6119c0fd40f38a7218bc77488ff0d72025416983e3229a03cc13e8019219a191c1a58a231146227c50285fb0f66412c1a440f38222025416986b9229a159c33b827d0e9e14243238a23140a42a41a483551ac5024e04987f70022242c07988eb07c103ce04981db0022242c0b086b907c214e477486e90c5e0d5c15781ed03ea1d4c3ab827d026243341ec84c707720f441a480dd045203cc1b38273153247bc2c5816f057a099cad18a3a87b307b4417845718fa23dc384866f050d0abe00883e11dd20d5c29c862f02c21ae4049890b063e132c267847916de0f4c13982af04fa09c406e8773219234f21a0c5290a7a020a049c01107ce024a00bc0170031024e0b0809303b6004448587f707c2110c324817b04e618840f681f508ee12dc25d875f04fa0504453867901ba4334169825d00b209c42a18cb3274e18bc150834124e5024e0ed801112161fdc049861b07f60f643b283e12d0611dc25d8649000a05042b085f10b990fee00883e7a63a0f82157c0110c3621548d883e081270fac143862d012609cc22183e0812705845b781db00221fdc1b390c913660f8420d890b0c92188437387650ebe07d4049827d055e0d220edc01102c20c7c19187f707c20fac401880508fe0a1c316849d0836110c1398367264a22bc4c389f313b20f9c0ed80191dce4d2413e83b901ba122a0edc6f50b9e1534202827b07f6076a24ec90b11d63ba43a2874123620d5c2fb8b6f099511fe4858541149618bc23f835107ce4dc447543e788fe0d4470c827d01ba242c20d84430c9209cc31083e72c6a122a24ad289050d116612d8abc87cf0d4419488a2868317c423543078486006214bc1690aa21602121c61b0a9a1d920f5c32d0031067631680c5050e15043b1416182c207ac0ce80110fee0f842168539053d058618f81eb033a0c1400887f706420f6c1ea836507c20fac21685390ff2200c40288ff11d6106c9db862102c241544d98c3d130a0e8c31680e7050e150433885810eca0314b3c416186ca1ca419182e505ce25fc4d682430a92261c50a898513d627044d983a102c20e8a121c365044633ec4d98d0d187a26144f483a124ba18b4121828706821504570849c83d710b422c8321033a0a5c170862f063e0c1400887290646219c1f583db07aa200c4028365142a26144e089e913662d246f2905505ce25fc4d681eb0836058653b8161060d07ae18283210c5e0d9450a89c1131227cc4c289b314a20f5447f83ed06461fdc47586b91dd211bc0f5834907ce295c10e8c9105a50f9e191830506420f543178365142a27044c289b3131227cc0f58349169208dc50e83e707c6191a0f5c803100a0d9482a82e512de18bc114925d01e631040f5446f85da0d2c90043078a0e1274183834088b3067414b82e10c5e0c1400887f70886240c47583eb085a1ae477486e706ca0d5c4c28a1d136611640fa827d01ba1bdc68b445986ca28544e08f9f0996443c00c850508ae31f4a5d882f11ee10543848286863b240c22188eb1dd20d5c99688a71ef20c743ab8f9f003110c6847828683d707ac350419d833a0f821dfc3bf04f9105633786770cfa039c13e83bf0745101e273909c880315042358581031e4bbc69b867709ce3ee4299859e833b1004008842d12163b641398305063e1fdc1f5846d033a14e4475891d0836112c203862d050e15040bd846b0b0212ac2b284f325de237c0a08857058d101e45789d907fe3bec3e9814711ee1bd42c0419d88da18bc45789d9100a200c1918415080e0ffc0bc814d033a0b9220ac7d3187109ee4ea827a88030f841398321083a0f5418284591db2004418f84010a720fac401880504ca105411182b5197a33ea132c2730716122c4d9862d19760a1c1dd854104c91056139841d08b20c8c06f802b05ca4184318896f13aa08d488883ba880318bc1398321083a0c1422c8ed9063e0c8c1f590c9130e26cc4ea8cfb05d2200c13d430f869218bc1398321083a0c141f5850684f710041ff814d02961f4c15982e511ee1c2c1cd4265828e160212cd0830b0108be20782d3045e0a1a118c4550b0216f445a4023804609ec6cb421982be105429881bf038619da04cc35904b202620dbc3db11e1069e2078f1683230c3c10c41898ae606da092d0110ce231a40d340af86ce09ca01fc0af1439004619387f707c210b40088273007e22b4092890108860a7c35c8365060a2a6423c8147032210440ab83d304fa3c3c6e584cb143a0bb44f880830ab61bec3bc415788f210449d99351098e3c9c1184125807e004418f842d100a200c193812506d60c84191922911e24a7c68a88f308de0544138884703aa1bec172811f0a76145406f843102ae06244f4415191e2211c0a841b78ab6020a0a8d29f1a2a)) (q (ReplayFast.packedGroup 6 0x1541ea83b9028a1a1c0cf805b080a0ef202dc1f5120630ec01a805b11c6366c1a68a4b0285067e0fa819f1049051617587f7060a108c0a2831f01360fac194862f0fee008629f83230c5a18cc3188287007a09c445c855f14a629ac97487871b32088c01084d486530d9450a898512f6401c53e8a5114de21bc7138c390f0e21743f08d992306088c2ed414587aa108c182832905d60ee461d8035072e15cc0a24397864e14fc1b283230c5e1bec35d8e5904e200f4143839700be02d44fa84df142905160f7805501c211fc34083e1028a4cfc336858088ff09cc1938ce5050d10b60f7857301c10e5e5158d1d072e256a194c327077a00f4143840f05d60b8413a853f0fee10b419488a91456344c7a78d1d24d60e941cb83fd22321992216c2e106ca1fdc98040d394a633a40694405807a01540fa868721fe49a477081c7080a494454395fc880b1ee43b1876101661874543882c833f240c17f88290b8a0992070c16323ca067c07084ef00990fee774890304ca12942e2808287cf041c1f0c68112990f662e2862685ff0d4c17f8a9e876b149423543a98896016a1adccad04e10ca66748df88627115c23684c5277209ca17dc1630b010bde292854d08d50af633e91cc855f1c1438188ed10ea561c8c1807b067d0a96271846a853b242c324844b0886000c98e862129e64fd4909817a8527027405088788287050c8cc8762821b041c0f48ee1021a15640e541458d020514796804d08a24b742b642918a4a1fb2146c89b0f7e0d641948c8110aa0bba13dc7bf06b2028430c8c331901099e0f490cc84cb240c7748768848b09146a6426392020d6491888210006192402d425782c60132101c2eb081e389a098c131085907c6384820482971b1c0a5803f0c8d079e29c846a833318bc235418b8d72470c29c4017aa52005a0b0c267063d04f60718580827345342b393df0ec504c618f813d04e21dcc098809302c200443fb83e111fe23ac000818b014204e42a685f70e36076c0cc41398c36028404f88ff0eca1d7c9ef812f0272040434381f103330a1c72982d2831704f43fb801101260f8447f813111d6062c432819903b7188c451889d05ee1efc1ad4199827a058400883e10316219400c80010fee04c447f831f100a200c475827101260c8416983e303b6080c0cc8621089a2274242829d051e0eba0ccc2f708361dcc9db808304c609940f3819904fa0a2c146916884071fdc0088093027a0f8409888ff11d60f8c0ed827105a605840c588650032000418f841b100a200c3b983211b8e228c31093b704e6098c132836704fa0a4414980c9010e0a1c0628cde831704f40b0801107c200043fb813111fe23ac1388093063e04b41f181db069e095c3fb812d05a623fc04e88eb0836201440187730642080c13293b7088e04cc310929503160ebc37a83d7251240d4334828684cb1dcc139836704c609f4219912b050d098e139836708ba0c8c3ea80dd079226dc13d82648407095c16988ff0836229c44f862106564edc139836708d20a1c9d2827d00b21f5415289b9043a4b820edc8ff04e20c841a4825d002a4edc3c88272825b23fc31193f503b6295c45183290259076e47f862327ea0d3c18d812d8c4623fc1db83af06c204b4937413d827a0f820ddce9b04e5065600c90cd202d04f609887f7002223fc475809302c204f4317862d050e15042c0914d2cf21d9431093b7080104f609887f7002223fc47581610f1e024c09e844505f60bdc13983eb031e0d241b98a570f660a8c15283d700b1063e96f8320827b1fdc098801111fe024c475815f063e058420d83210376188c31082d301064edc0c78195033209cc1b3813d03b60d241b6917283b7076c77f8ccd0061076e1b3826305a504f61b383210c460b4c09e81db0766080c131c3d704fa03744a087d484070ee416991730691076e3c7837304b60ea4720803304f904f61db83b104c6096c1b08019165a04f43a381ca83771fdc098801111fe05840dd88a3114e43343cf92390eca07247a241bb8fee004404988ff026223ac0af816103b60d3c00c81bb0392071c6e941bb8eca06e40dd8dd283b71fdc008809311fe04c4475815f02c20c7c1a4931306b61ec4442809d27ea098c1f582d3100620140c581db2812405a0edc8cb0e520c8c2c7859523122adc0dfc1850bd9062e3b2875f27be04e41da415f8142186c42a88a3113a0bdc3d9835a826300443fb86b90262186c1f088ff0a723ba4317815f10aa122445183eb05a60d548c4834882bf1fdc008816102620f84138831f0ee606fc29c809306421ae477486e70002076c384828711fe057c0c582730c5e0b4c080820304f9062e16985390c5e1b9c77488ff0c361ae49db95a5020209f401996cd069208741aa818b11460b042f885f50cee13a408741db8ee618bc16b85cf03b6081413993b706d60da447b845708ca119c209805d0322051c2bf8c7b14e21de20dfc00100220f8477488ff0262024c19087f70dea52ec17682f711ee115c22e8197882209ca0afc09f062604240cb4131802204c43a087430dea1ae40498321063e1fdc0df854114961c7431783e11dd20d2c451882f219a09c43b9815e84cf3c5c138415f83b6057c139820588ba23da098c131037f0a1c31686b901260c84008831f07c20fac29c8ee90e12) (q (ReplayFast.packedGroup 6 0x1bec0e6846b098a1494089428f8c1220d4191824d02360c14211826f07aa124435c81430326292472681df855e23c20c9c8350c12050cac3920f1442280c53082e3216e3c7406f828f093613c40c9854e8287182441a8a7f150a288453082e3149a42dc06f8e4d0e7a1c140a1898103bd0b8e5308a21106a42dc32588a91cb21c1408542cd84e240e418242bd8d9a126c328428f907219aa135c27100f60c141ea826b088609cc81c82ea84d70bac138830504d60a0681c827284d70bac16983d508460934052807b080a0c9c30488eb0d7209c441a83b904d60f8c1cf831f0502044c912922b059a2a5c1518887065e012c17a842a85030bac16983270c12132426381cd065e1cf4540842a835f0b4c18283651f15050e78e810b0eea1092085cf1d0f2a1e4c124870680f70b84175830506ca0c8c052824d08460f54085872903ea01ec417809b106a20f441d8271100e0a0414786530cfa050c15e827308da42d4a0b88f3035e2a8215ec67d155e0ea2147c2e105d6201c3f683b9050e45ac1cb87ad03a6138c14787ef04e60c4c1568b2885031fb426d801d0f4e095415e407b87aa0b8416982eb060a108c1378491100e01ec79d886d070229fc52a906e80f70b8440382d3064617fc302828100f610ec1738f6d11de1574478407b9e0a3db4478833f08ea01ea140c2e1100e10e411583e305010af633e8a4b057a28620bac55108d5042e1758305014a09341ea842307720c9c0ba810b0e0a1c0c1718f6d07990b8e17083270d9e0f5405282e1064e108c182824d09220ee40ba810b05c60bac1698609064609bc5ae880d101e0b9c7aa88f115463a7c157446982d2072a0e9caaf15ea1fb429284ef09c6044c00c93b903a50b8e38286fb0dea0bac417809b11da073c3f687ef0a4a138c15682e3158e09cc0ac811323e90b8e19186b90daa1b4c2c082e7028e0564407941704e5042e17582d3064e182417083230d9e042a0e7c83d095d06067b68f4f095e23ba085c1810e7223bc523883d107633a489a88cd1e9e042a0c0cf550daa437a0bac2e3064e0b841378491039a11a4034843b1eaa073c0c0817515462a6c74f8cbb13e23bec139848b11de23cc417809b08ae13243f693b90aee1a7c271448b85d63db41698703011e26c419f88071c0911a619382eb0236124424587050e0611a2245c32705d6046c248847f9eda3d3c477883b09ad11a67b684d68523216414844538f663de20b3c7b302cd11061df87ec85df015401e86871dc249a213dc2ef013e09ea202c903153e23ac1a98ee8872b51f41ca88f087f71fb41f883bf89c6020a0d7c1af079a1e8c0a786990a6a261a1d4ca4b10f50e9e0b4924102b10e1614680a685ff389c18f429382460992062c9030a7223aa052c0c5064e0e9c1ea8423049a029417e82e10fee0a4a155c47308ea1372149c6cf1bf22a8452a8a210c8e19444548119870a1e2a062c3a707aa108c12680a505fa0b84182836507720d6448581f507824a9417f9251023203141498f5d08a60fac08996d10d8a090a149c24d07720f5421180a5060a0d941d3835905560bf41e092a512160bfc08c867d050e49440fa82e105a611045a08273005a280451582930eca17ec44692c508d2012c1388f230a8d0a4e37a87471b8622943d9827082330d64952925112160bfc1e081f50fee1dec9c2876901064ee40e4861b111a12e42478d4105464e9c08c82930a8209c4317876b200d0e9e1dc8423049a02941ea835905560f8a17ec359000624041d442ab80aa1efc96282fd055509361df830482871c6c4b640a5849a194c0a182d305d6046c3fb842304de0f541d388a9014a0f84193860907c618c493f8785106a20ec52c8c9f198e153c28f804f13ee24da1f0c1f50cfa0fec0cf40a5874e050c16982e1014a093433e83d503ea22a40a182eb07c618bc94685410d721d8423585e507b1029617082eb014a0c9a1d3c14305a60bac1ea8423060a09341f083270c12046c3fb826f1eda0e9c5008a7d1c0e3d3c41d839b126e0f8c5a243a782860b4c3fb83e3074d0f860fa867d033e0f841fdc81f07f50f8616982eb05c20ef476186b90d8a150433787610a660f621d3ca5319864a0483742758a1e03dc82d91c50dea429423540f781ee03d402e424d860a0a1c1758f6d1a263bc41ea8491084609bc1828143050e09341b282eb0fee0ee41cd83cd135609d41d3862d12f6319474f878710ee08ac19f43a7823609bc1cd8937009e0e941fa83cd050e0b4c191849111520fac29a922f1876207407a817309ae0f8409083e308ae281c1d343e1850e0c9c2078da10e7509d61ea814305a60c141b282eb06461fdc21186090c0a0c9c0fa890305fe0fec06283e3200e0fac29a8c3b01ae05cc254822b05cd0936169836505d60c8c3fb82e104ea0f8461e8d711de2344c7b6839b074a0f344d583f5080a0e04111822b119e093419f8aa11e0a11fc4c386370c72017223fc8a90a6a03d41d388ed0cbd10161758d13073626ac1e682e105a60c8c3fb83e305021e3421c843b14a60cfc1738a7d0c0a21da1f0ca511536233c1c0906e872f0b841b282eb0646051436486cb072e2a6c27c82e7211e20f441d83cd08ea47ea1cbcd7100e9051638486350f9a0b8417588ef25fe4084417883d10761dbc2bb8afd1de216842c141438846) (ReplayFast.packedGroup 6 0x1fbc0008c39032d01de0f483e680430934211807b00fe0ef401e82870f7202041f5809b02620c7c17082eb00aa0c141b283d50772008403b930105fe261c97f83270dea2a8435c81f50d0e0bbc3b1837f24d202cc196408181a21ae404086f500fe0934211807b07aa0ef401e8287081e1c2487f943b0b010346040807f05c20bac03d8323049a0c14211826f07aa0ee41de8807007a0a1c20787090e1e1c440fa868721fe3dac0738f6d01a20f341d283f5023e233455089c3136e288454d83650c5a4bfc3278535245e1e044a49353071e05e40aa408185d601ec1268423024a01fc170824d084601ec02a830507aa0ee404081f50d0e43fc93481c5038e043435c93bf0ec218741de87b901662a1c04186c51d120384139410d80fe0b841758807050e01fc175830506ca02941ea88ef105e20d41388e8904e605140e94081864e0a1c03f82e105d6093408d830507aa124431686cf05e6192c40a838308fe39b203fc24d084601ec02a8305014a0f541dc8123064e01fc324808111d604fc086819b050e050c0e681eb07ee03840418a87058a489408941cd82460c9c0c9819c833704341758125807a3964138410d864e015437a86fb081e11ac2c08681021a14947968125003209b4a81873e827f108c126807b060a0c7c09883eb013604fc010c2eb0c5e0082040c3d500fe108c12680a500f6048c02a82eb077202042b9808306a6066c01e8681039a0e2411681ef0dea04920f7c42300fe15cc04183d50772093403d805506a6066c01e81cd05d61a0408680a507aa0bfc1fb81ef244a00620cdc3d5084601fc2b9808306a6192412680a500f6048c02a82eb0772103c17f82c303360fdc0e68299a44a0a3a0f7c57301060284147419b80aa1ee470582910e920064258884c81031ae419386fb0b1a39640f7819b04e23ca401e80e7050e02d4359407f849a01ec211807f007a0a1c1ea80a50246103c3dc832700aa0bac18283b905fe02040a1c6bb016a01d2040c0810326138c0a1413f85d60c1418f813107d6026c194407f80fe0f54211824d014a01ec091832700aa0bac182836504e220d409f86f50df6103c340846b25ba16ec271856d063e04c41f5850900424b620f5c3d508460ee425984c3039a47bc1fb41cda4565a6a09fc2711cb20baa03fc8db07aa108c12680a500f6048c1938055060a0ee403f86b90b86171c09f87b9007a382c2b78de9050e103c28480191c8607a40688f29038a1324221819d99ca09ca09fc07f0ab609c41ea8423049a029403d8123064e04667ce82ea80ff0f5405288eb0886020403f8423049a01ec02a83b9027e13ac2dd811904e2067428087f3272a48ac18482a70542158c25d8f6a833b1dac03d853f05d60c141b28323063e04c4418900725d218cc318862d14a6157a08cc273084609340528055060a0d941dc87b9007a0a1c316814302620fac992898519ae294408c864c827f04fc1ea80a50846093403d8123064e01542e68577033a1ee401e856f050e103c284862d1c2e28ac4fa81cd0a36138a0e6c30506ca2a4c18f419d814a04fc2e6857707aa23ac22182730846093403d812300aa0bac182836504e2067418f81310ee63e5c5368a6107be1a04732856c833b15dc19384e30c5e1aec3b5932513e61bec34d413f81020f54211824d014a01ec09192dd0c2204fc0ce81e9003255c41ea80a5039a0c120cec07b07aa108c12680a502464b740408305077204fc0ce81cd863e09c4175883111d6110c0d7cc3904e506764758443010201fc02a85010fe64e54915830905320a9a09fc3d508460934052807b02464b74475844300aa0ee43dc813f028714043f98fdb054d04fe126842300f60f540528123063e0934211807b007a080a091c903080a4c7493b861d0c9101ee052824d08460f5403d8143039a0c9c20286490886067409181af090e140a091c3d5084609340528405088609cc0ce813f0cfa0a1c38481f512064c74324830508da0ee40d781eb0eca166c09141eb8cfa07d44818405263a1924221844908961d1c2e685ef0b1e02740e481c7099a07ac167859b259107ae184957f075504fe12680a507aa07d44818423080a4c7432484430892112c1dc876304ca16e430981af2ae24e5400c8309038e04fa0d7c131035e0c7a0cec3d508460934052840508861124324931d120607d4182836507c6006c09883eb033a401a00dc29109c64e54026846b0386006a0e6c2eb028601ec169830504d607340f583d508460c14169826b0ae6156c04183530c92029412683b905220a3c13982af057e00640f488db099d0abe18291a725910a3e1629523022615acabd426b8df618bc35d8e4d1492291c51089f50c8e1a6c71388ef030213dc27685dd1f910736394814300f60294126830508460f541dc826b03260a440e6862b11d61924271804d08d617340e194a884d70bac16981eb863e026c12f41cd832609cc23688dd052207341a6885b0852310cab884c509c607bc04141cd803207a40e68cd10b0107360e1815d038211ac54383be8327110c0e98aaf10b2044c0f5414380f60b4c1758323014a093408d8305084609bc1ea83b904e209ac4818327059a09cc221828f073e3cc418f82872a06050c35d81d908d61604292886302b1050e30488350922050c0c9920f14920cbc726873d0dea))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc1f1900680af09c4063827d0f9a04c431180570146000c44584608147011c1a488ff11d60a7c1e5841b014609ca02bc271018e011c02b83490c4623fc41f87cd02621dcc19185391dd24c748d886e906ae208c963862f01a21d4c06a886506060cac1928301043a323c5288c9314d2261465f90f70fbe476c0b584d9050647bc13940d58c5e20fc3e681310ee60c8c2e785f50ada13ac6c98f8d200e13440b78a51192629a411f8ec121ee476c1828283153209ca068c6230996115c9fa80191ba219e49b58286818f23fc41f877301a219240218349018e0b4c06a8040818f23fc3b980d10c92010c1a481f5107e035447580c71126186c5ca814881ab07d429c84a30c5e0f4c7258304818f1d94063876881a307d447f88210c421b9c3bd817b24ee0a7c33e86f505a609cca5b8286818f1bd433e8494817b11e413083af076e0f4c08a40bb82620c7c16983e30bc602b2052c27d060a09349a7407b82620c7c13880011e2e1dcca3e8cbf06621f7c8ed8705061a136406a402d905e0bac04d883503a609c2010c069005a103c21183d500420d64052824d00f609ec3df889b190209444778201000102ce0f48359114e426c68885c30392070422f407b816601ea04ec40f11dd01ee04e8069005a103c01080a5060a108c1ea807b02c2024c193828706ca167498082e080f70084052842307aa01ec01683d50042002c17082d3013a01a42078327050e0c8c126811b060a124428980bd017629245508ef309f20aac68e40bb9aea29841998662813b01a4016840f00420294126842307aa027413d828d113609c49158f170fde0c7a059c02d00d2103c6b3409d8042029421183d507d61dac1b1807b84e217f43f6402d80ea01a41438021060a0d94052824d08460f541dc81f51602031c1e0841b053a0b8401686b9068214f4178862d07c638b4b688a21154223540988363189d00b61ea80210772108c12680c703ea01d41e0829d05c201ec9dc8273005a297c5158a01014a2c04169890b0e5201a4143886702360c14137809d1a5e09c42898d490ed643cc1cc8655031a1c44331409d87aa00841dc8423049a031c0fa807507820a7403d93b929e6115c417832b11ee006437a81c10b0101ee4858529286e090c089407588460f5401080a5049a0ee403a82e112020e1403d81f50102031a03dc06907aa008403a807b060a0d9404e822f04e10276034840f07aa108c052802100ea0b84182859d02a620bc03fd32f04e501ee170800b07d501d603483d5060a093408d849100f609cc03f80b3050e02746ba807481670084052824d08460f541dc80c707821024089922507d501fe03d827307aa108c126830506ca008403482870c6a0d6408d84910772261c03f82710f6602741e084a7022502761438709064e1afc7a780ea80ff1e3c182836500d20a1c31a898715420f54211824d014a00841ac8323077201fc02a87bf16023204962832706060b5c7aa8e5716aa02ea03fc2870c6a0d9450a8a2b00f20b4a03dc069050e44ec182406980f6108c1ea802106b20c141b280a5049a0ee403f800b05c202741388069018e0f0420d845701665244310861b277209cc01689c101a2034c2a0853708290346169876b04e600b452f86551382115c32983650646046c06880e113aa261c086808d1096042a086c63b0ca6046c08681a1292a0062086c2c9074a4d4c4af80fa81c309cc0168a5f0caa270419183bb2cb60534156810b0fe2212c2c483a509a2257c16480fb26a5034631e814f296102ce33e83c1018e0d649208851199a1c7423e813b0cea53aca1b8b5b11c2220c151406987720f54211824d014a008403d807f013a09c400582e10f9a0b4c1918305064e02cc3b58b55017a01a406881a31e9e0f3417384f9102608ac6c740d389de1fb2068c1a31eaa3d3c3b58aa114aa1b540b98b55079a32444d187cd04220fec139846d158d01a63b58b5505c20d9419186fb236a0344034890f11de2a8454d884b130e18f431d8f4f00ba0f34164822312a6268c15d40d18df61dac05e8b5501a22a846998f4f062e1fa2068c76b017a2954068881304561e1a068c3650ed6261c8da831905f23c544d4858710960aec111824712b102f672b8c2513bd02ee1738f4f079902ce193882f2482214461c81e9020e09cc0898ced03963c540b4409d86b21ecc059902f22523fbc05e407f80420294126842307aa0ee403f80b3064e02ec068809d105e433442b8f15020e11f40ec8468813b0f54211802100fe02ec3d980d30226316c04e8ea30431034e29987a481a307a40b340bb87720f54211824d014a008403f80b3012601ec182827301a234bc13380ba81a311b419387b306b224041708c39282e46d4479882f028e1bd445085fd0f4a117c2e18fee81770c14139846d07720f54211824d014a008403f80b3064e1ecc03d83591a5e229c84d8d11105e433485885c303920704913845e81671ecc1ac83c126f2129c8668ccd0e3a37c203fc305000201fc0d74081853a0f0203fc31f04e2000401083d5012601ec169842306b2029412683b900fe0b844808443080a133c2639333022602ec28485210cde04bc33b407f800209c401083d501260c7c182877301a6297c1ca407b88460f540108359014a0934182827b0f7e0a3444d8c81255648ac12896b3274e) (ReplayFast.packedGroup 6 0xc8c1378b590ca61ca44788e2718960f6c23384630dea16fc1d2914d0c5e09f406180dd14be10bc10f83691241040603a80ff85d603ce190831f096a0d22072c02b071901d629586792286456c3dc871d14964734339879d2b46043c19285790831003e00b813100ea37bc190831f05d60a1c25a831f0c5a0bac04d832904e222e4191908f1eae312c1e6808f074a282c4c980c314be087c490800f1e9229b2061ca53142a3e3427a812e80eb0c8418f82eb01360fac25a8349050e18b4175832106460ca4182807104fa31fc06e891709ea1e3c29f91531896344c22b83a51ba60ff409780e70a3a1982033ca1702a9005e17582d306420c8c07983e300ce01d422b83db08ce117423282732782051400b8271106a030c41a862f01ca3964b77870b0d8e0e1a072c76b06d20dac3838d4b14be294c661816e81871dac7688c8d0a2214341b4836b00b901d6175807506b5022629c8143028a15042c083b509de111416281690032038c208832b2a9901d603383e305d60b4c190878f011209cc1b3841d018601d41bd40c3883a0d9c29c85410b02051ca6989d513a626dc57287d5069209f433e843f01fe0c1203ac7290c5e01d421f809784fa03741e49108811303cc3c7806707c60bac16983210e52063403a80178112025c00b8aaf15ea05645258413019e4edc22380e5020232a2044c48302662164299810280eb18bc191830500ea0d9404490071aee22bc4c489872da2202c404870d0e16264466b86c70476189462581e081130d9431787710ede030c61e80891a2a312c2a28de5156e02e402e40c38ede1dc43178a1d13ce26cc3268161241a00aa044cc3d1a2a312c2a280c31691019e1f182eb05a60c8407982870c5a019c22b83db08ba09cc0448271106a1dacaee8a5f14a6330c50a816fa6c23242044c13b012e423c41787ed22d6022400e40979876314478984130822056c04b87e70596006429787a501130dbc77f826880cf0b4c143862d07c60bac19187291196019c138883523f657749858a5f101620246618e2d037e1932033c28723f603cc17583e3050e05bc139837b001202240cd880910160a1c0b78273064210741b3862d06461ca4465910900ce037c2f696d083370a1c0b7827306ce18b4803808900cf0a1c0b7806681130c841dc83c907aa339c77f808904f9019e1398321083a0d9c16982870c5a4454884827d01be019c12d83d719ce02241d740678ede1dc4139841d1a260c8c182802118ae065c15c8a51143a27fc1f28e2d00ce1f3a0cbc76f0ee209cc61e8c7f18960e9407b83f5245e4d4a0b7d1fb027714e409d816f0aa2153484081490032111c0b18c6e831b150409d401790b6216400b801917560d840888dd282df216c42c817902dd0616048868e82f3154400c413b8a7205bc840813a82df216c42c8167803205a42c04155812205520b0c62f1f8d0556305862510ed052661d8440828b150409dc53903ce138c27793b7010604f40b191e481e703cc18f40a994d602a47cb8577028503ce07982eb06424ab413940f381360bac18f8131064204ec1f683e307d63e345288a5314d229f46cc833b0aee050c3178f8d14a629f45288a69200e0da407941438a82079a09fcec904f903ce7139153106617540da80f282770c84098831f05a60fac14382eb07c6375c04d8d130c5a389c1e18a5914a63b94388818519ae29f43474137905e142432e412f86d206f2092c14d08b50456143830506ca3b3a086c8091c01042e0b18412820b2efc13e41018b221fb2026c4e3074e0132038c3d700e102260828088803f020c9db82c1003e10442a08c230b3e11aa079c1911911007e16084bf003e162a075c1b5257902de3e6813100ba03ac15a80b714bd03ae87b805c81c318bc3e68131064625ec4c388f714de28e423887e1044e1b1c16a407f80fe0c12063c06111fe028c95d80bb8dea59d205bca6b23b501863e681310d7214e4317806104e202dc3d882d307c636c405640b78f9a031c03082710176031c05b827300c209c477488230a7223fc453889d06ae20bc42a832101c20d2c52580f281c307c414340bb9dd2208c35c87410c46186c05d80f3050d031e05b806104e214e4774862f1db21f341f589851366261c536830504e604c419180d50042415c063882f219a068411340c7904623fc44f932d06aa0c3a05bc06104e214e43178ee910461ba437386b911fe1f3409893b707d6031c010830506ca261c50a8a3914da270405b882f01aa227c18e846e81ab1ecc2568348816f1f3409887df0fc215f42bf82ad003e105c208814702de162c22b869d016e0e843868209061a0172063cee9104623fc37393b704e214e431786b9018e03541a4837306aa1ecc22988a702661d0407983370825035616983eb2311034608081331755031e3d886230912229c176813680c33ba441182d711fe031c31188bf06920344057883f0ee61f34098832307da0da41b58d7b14a2324c534823f197e1f7c8ed82b709b20182068c0c71dd2208c47f8623117e0d243b985390c5e1f34098946e818f0b4c29c862f0d721f340988db480af09c43e6813100ae0b4c06386b90a7218bc6da40c785a6031c13e87cd02621dcc06888ad04f10346169883f0f9a04c43b980a307c632349858f8d050e29442a08a692cce0662051c7cd0262)) (q (ReplayFast.packedGroup 6 0x19600783eb0262007c051806501a3025416980d1018f032c13e408d94a6330c50a93610f15019605183eb063e04c41908393050e031c384834906da04e44cb8a2b1e8e471428482290c5e1e3c191878714a229a44f8898500ca0dac1b4808d05a63f8c8678fa4811b142c0198ab7089e12f4015896113262bc407c808d049d04e61148a530f0d04d629c8541027223aa097cee911ce04b616281e4824b152417241038cf2159c47f862308f6006424181030ed204b400188e51e15040e77488e72a0103ee3fb80030f0e1e140b9857081c714e447f808f041d005612e801480a314e447f808f11d64edc310802f00a215340968018819314e43d9825b00621eac866840702e9031e01880c7090a4332063c8ff0f6600c412d91cb219a1eac1db9243066e48e492690e91dd20fa2051c8ff0a7200bc8668031011e23ac22293b702be36bc31080152bae06540d987a129460df42b285cc811f00bc29c800311ca058c63781030b01007e00783db003e0c141b28021102e1f3419088ff00c609c43b580a304e610740558349011e18bc9928987115e4c5c11a820d03f6262c4ea899104920eec1ff80891c72053c07d821119362582047c273060a0d9440b808f07be27541ff8075055a02ee2a88c7681471dac1b28817064623fc03494a70c5e22bc50a8985132227245158a51143a317c1d1834901ce02241438a4b1a6e19c416983e30cfa32343c4816104fa0ba411d40898e1201e447b82d3105e188c3df889c80c7205c19088ff109e019c3f78273055a185420e83ff0f621ecc4ea83e31f2a0d2200fc31f060a0c8400783eb003e09c4000806304e63b640448287011e18bc06340899db209cc030830511fe18b4321807f014609f437a86231a41018e138800f00c20c141ed88ff06ca018c143808f0c5e028c05d88f680c70c14971834906ca0f6c31680a311ee1c24031401f87d60c7c098830507b60c84191800f0f1e007c1398ed901920a1c044862f142a26144578987138226cc4ec8a6d0042107482b94d3024a328c113814f108a1302064ced904e60c143168a15130a22bc4c489c1136627644f980c9004210746f28b4920ae2b94a6983ff041644441598a7912e503263168ed904e60c8c384807f00ca2114423842105621f7416a86a30d8e0534355401f87d60c7c098830507b60c84191800f00420d940648287003e18bc06a8a15130a261c14d89c114a226cc53683e31c1241543c5823704561e9c41790cd0fbe1f840d0821681930d941f581310c5a035450a89c11c1208dc3d3882f219a23dc384802e811323fc29c8541028616040588407011219ba058c44d1225023e47f85390a82050c2c096751f72030c044c6770cfa354200fc00f11fe14e42a0802f0b020d1c0b180e3003e18843af87650cfa07da03ac81711fe14e4475825904e501a640b88ff0a7201341074067909e205c47f8aaf07e23ba447593b70c42445c3d980b080c7003c3df862311fe14e40178f6900a2153400c834f000a22949db8f6e80a31d7c3b2967b0b0100be29c8296802f4e9424180c8801f0144007801706420f241b6827d087e0d2200bc00f00d20142007c2eb0642005c007805100ea0224138883503760224138876b05d60c8c29f872907da019c317802f130e39644c28a7f0e161c3452889b318964154031402f8ed620d41c9872906d2023c1bb802f0452334a047c36b06d218bc1c983230e520d2421f827d01ba04bc1f98a5f14c2294c6618a7f0a8a2afc625806300ba1b1c047412f86d2151455f8c4b124101d6175801700a20f6c182807504e604bc81c8270825f23c4417810106f501d618283db05d6005c02888f1064220bc41a827100ea429c1a48237067a08a44488b488187150433740898112030c42d8a4a8187022437c8d28811f13d432740898a56405c0614067828a207c044406387360554036806680a30144190827300c63a6a043c7b91bbd018e143805105d620d4138882f002e023c1758835105e021c138801700c60dea043c2eb107a20ec1908c7f0736073c043826f06f5021e139845d0c5a0c8c0438a51143a279c316817d0122107c27e87850c9a035c29a4087860a3b640cb898480a30a1c028808681df0a1c316813e80e30c841e483d506da01c413e40878c5a0bac1908323001e005c847813b04e21dac09783b907920f541b6827d06921a1c02a8087026a173c38796850a3204cc00c8a6501de262c6914135802e003c84783b907aa04ec29c813514be352c1f98509046e061c22881e704ae153461d9464826b3d5c84787cd189604d2097d08f027609c419187cd025d05561e6839b05ce024427e92e8825f1dac7ab908f0c5a312c689839b074a04d452f8a7d0a2e04bc4c28a1d136641540c24135879a282c1d2876b0c5a294c2698a15026a04bc27a84e10f0a16a42c24051850e0bac0078017105e20d441d883d04e2014409d408f87aa0db4031834880e301c41a440518e1209c431682eb064214fc2a291fb1aee0744047839b08ae0f6c4c9893700c60d2419e8229078e05544cb8ffb233a014411b811b0b3105561918a531a1a134c62085351b660172081c54d00310406295879d0187292c8a1400f801e0c8404d81ba801f04c400b800f020237bc07f82eb0642030c1dc83c907aa09f48ab80c881870c7c13888b90642) (ReplayFast.packedGroup 6 0xc84003801500623f3c1394015801e0c9c1908009001a001c018827308ba3eec13e83670dea103c38187050212404433b868105a60f8c00a836d069243f41388fb90ed611ac22a86b9028e5bbc74d94d30c6218cc42589d500ba29543e2401585a600c4139841d06ce117400a82711f7211ac22a86b9028e5bbc74d94d30c6218cc42589d500ba088c9254015806200dc139400787b623cc182836500420f6c007832706420c8c006800910ce1bd420787030e0a013400382710ed6005413980ab083a00e44ea89eb07fe127c74d831105b20c2c0604015902e0e9c9db83ad005d001e004800d102e003c427801520821fbc3f682732162001c3d991cb1d4622841aa82ce809b1bd400f40399386261c2d28a36806f43f40034031902e0e9c018855b009900c690393b70826105c24282c50032020c292857304ad00be00f85810ae6020a00ac00d0012205c42787ed09c6034c1d38aaf15ea0fec9db84131a3615cc09e40118c5e330c01c400d801e0c9c006831f07d6004418f8f1904e10046007832700220e4c35d862f0df60c843c7918b04fa16dc19386fb253e23bc18b8845005d004637d83db11e50036006800104e20c7c0078011064e0c8400a86310c5a18cc0d381b7072600dc0188f170e061c1406e83c906be01744b08ac101fa247a00ac00d000209c41f5831f001e00441938321034e194c0db8393002a00de13e888b0212404433b86810a124ccc1694015864600dc00a8f16806f037450a898512ca294450e89b31af6193427d85ca802b1c14381801500631194914401586d20dac1d2805d12be13d407e808d12ca45f2006c3eb063e002400780110642003431682870062014413980150a420764099803680a30c9c22e80071f760412018c3db004223cc18283db0c5a0a1c31988ad064e0c8437a87030e0a00c408d8fd307c60144111878b14a230f426081b680a30c8c2a58150806301bc201896301ce30f46f2400d80c60fac18f8009001e00441938321001a01447e788f304e6115c018403787de168a006c78f001e0c9c1908009050e01446bb806514562e1c4ad8e1711de23cc18b8509105e211422b835f0b2a197401b89610692046c07c800d01722ada032c28706420c9c3bb8a53142a02341b585710f0d018e007840f0dea0fac18f832706420024028801504e6117486489b30ba1014619083db060a00841b28a15130a27a450e89b3241a3f6428a403993ea192c0098778806f256c70b80e70a120ec432e8360806300541f785a303b1005606784030b4604448668019215a14cc1a14009801223bc004800f064e0c8400a86f50df63a6c139801f006215cc17d4031a76e005461d812d0105007e2ad82a480130bac007882f106a002413882eb064e0c84010807106da0f2416983e306920dcc13e86090f5a2efc2848287081e181c70b4009801e00541908009002a0bac007883504e220f441d882f064e0c846bb830511e6115c22e846704e6007c35d802f0c5e462c13e8fa7161a0b4a017c3270d760a1c316918b016a003427d80be803f42040a4844702150026175883504e220f441d882f064e0c8c20786fb0e0a23b400b81cf073609cc1bd8937083a3eec004806b009e127c250827d0f36107c43588690e5a00f427e82d300e628042a74017a10205242b9844702c6160463781d8802b003c1908015002e194c175831f064e026c12f82d304e204c445c8323036e312c94f839b126e12d4079805303fa09f40ee843707920374536812b206e01ea00bc31f034e09c200ac00f064e0bac18f8e13050e026c0db825f05a63a3407f400f801e23fc00f8321002e205c01782710ed600541398367083a00c401b862f007222bc1a48991087e1f5413e40378a7204d40a1854111d619e47dc8581296619da018c273083a0d9c22e82710ed6205c47f828707be18b44ea8edb00720ffc5158349055a022405d8074802b003c00b802f102e007ca538037006223fc47593b70c42040c525914d002a1d949ef8477247206e494a83b10516229a01bc00f002e205c0974031850e205ca538069005e09c43e6832111fe219c46588eb08364edc2d086210062076c4179241034200dc34388c2806f18bc3b5827d1e7e09f406e83c9050e1c24317832306d60da447b84650aa63d1c7218a2b0d8e330c68686db072100c6384862f0ed60c8c16983e300f224d451586c714a602343c4822b0cad00be190884f00ce1654139845d06ce018a00bc31f001e018409883210646007c47f801704e600bc13880010062081437a8709050e59d4169862f0ee63e2c27d8db50f0a0dd436381a914a100c618f82710ee60004030813106ce107401881430a8215dc8a687df04fa2c64536403186ce09c43b9845d07be275453688f729a61f7c37a81470aee117a017c01704e6003c18f801f006218bc01b809505a60c8420e8367005e13ec1a48bbf012d00de317800f003e0a1c3848367064211740178a9311ee04dc1a4403184e6003c18f806102620c8400f88ff01620fac02885410b0245346d584012cf20d2447580370061014600783eb003e0a1c064862d031e0d22017c76d031d005e007831f00c204c400f83eb00ca09c400080170862040c16980cb266609f4284923e802f09c447f8051011e038c01782d311d6188400a930b050e150400b93df0ec9))) (q (q (ReplayFast.packedGroup 6 0xb4c0d6830506ca018c64683e3004218bc3c782eb0646124413e80dd221219342548a1d144630f46328e9f23ae01c401d82731d72013c074805b039d01c60508f7f0a6608dc12a82771395013e11584271a563ae411980e910e216cc30282e48097001c0178031120609c402583d1087e1234066827d04e6037402782d3196618bc29c801500a20062027c67900e5012e138876b05d600bc41a8031060a01a41b2862f142a26244bd8a5f19ae31946a68f1d2832142402582d307c60434286802b0c99012eb47847b0dea00ec03f403180620fac18f8131005e0bac0258e8d177e0b4c13e8dd70196013a025c031005e0c7c1f5809b02620bac182836500960b4c6eb8c8d009f29440a18a690aee3662025c679007a14ac8a181010ce61bd4525871b1aa233348ea807e806300bc18f8131000e240c175827100960f44066827306ce00c4169867900e1012e138802f063e0fac04d813105d60c8c010830506ca02a44e08a5f107235341f98f1d0a1200c4169867900aa09f48eb804b0c5e00344c39007041a29b427a82dd02d63e5c0b885db032223da025c5412d1d00c66eb8f8b14a2050c534923a805f0bac00b809b063e0c9c12f82d304de04c43298323000e12440178e8d00ee09c413e808d04e60d9c05186330c6202ac5288a45136602c42eb402f85d6005c04d831f064e097c16983eb0262194c1918021060a00bc13881a311720ca431986310abe389c660870500b900be1828365064e0bac01e87b90a5609f406e934d012e14ac20180e71aa211542bb8b051b32012c5368967024d005e0178327002e001c1bd8443246a020c03c827d143a44c200bc02f069208a41758021060a0d9400b827104821dac95883f2802f00bc1bd830500420d24114832705d6005c37d826b0c5e1aec05282d30d0214ac0189187020e19ca018c52b214e08dc2aa87f50aee4b74228869b0ada28e4025899904fd00be1758007006206b41388835072609bc19384910ed604640418273011200bc08d807702120f3c1698253139e18240ec893d0cee013c10d402f80620c9c00381ad04e20464041827306ce1dac17583d104de194c191849104fa01d4051853f0c6618c40558a51148a26cc05885d701221fdc2a481ff044612343c481d909d600bc2f5810f0a4e2dba058c6d121d6351462282230e06457402e408980620c9c00381ad04e2046404182730ed60bac41a8323016201dc08482d304a649fc5aa81d91012202c04489b920ae139447840b180620c9c00381ad04e20464041827306ce0bac41a826f0ca60c8c248827d01ba01d429f80a30c6618c40558a51143a29ec4d99419057a415c56081248157324c5aa8f4d0489028e3b588351cb2261c2d7872b14fe077a03ac3270062001c0d6827102321dac175883505a60a1493f87f7091a07643378fb90b260aa2018c30500620bac13883271f3a0024140403180420c141b2832705d60c8c018803d05a60f8c135800904e601d45298d0d1982019482b88a90a9202443c2407593822804110406594a6330c50a8fd9102a0192018c30506ca0c9c175832304fa0374018807500120b4c1f1828504e611b466a8a531986343466092631d66193482b822b0d9a0492018c6fb04d600c4169407580ea1ee429580978ab246f2042c00708f247ba03bc109010a01dc8d981e2811304245318a05202219dc34085090111025612d88f311de115c41784590f5a039c284905b198e2f62042c6811841020e003847915324f048f782cb010a020a046c00707a2110c23c8a991e1e47bc44a8a870a860b42041c16902c6006461d80830fda17dc00f40899a9a329203ecc3b0326001a03dc007088610b2004c00708860022008c6bb1e9e060408f801080f318bc35d8af880eb456c7b881b11aa24d8c2778454806323bc4178dd4801301d4018950300f207642499253001242040a44079876a059a017c4ef0b2613a2004c007088601f40b18257005e1494004403180ea001c46c8c3b26be00c412b8525003101d600385730ab630ec04182c50531005e00380170ae6156c471808305220a3a00bc007032623640189187002d016e29a878480ab001c1ee80550246016c0cf40738ace0f12038c071000e0f44481806f0ebe1b9c09092d116dd01c6003848d149501be00383d10c2e18745b7812080db001c01d88590c2e4204132403b800e240c08993c123de3ba401d406b800e240c29c81430a82030c3af85b9080d0196032864c806f001c481844308f203348f788eb07a2045c01b403b806200ea034c007120614e40a1854100a2160427184ef214a354416340678f720a6a032c7cf01ae16ca031c0070a72050c2a0805109c6450c31386490239014629c82f6809b1d9435c83f880730e4c2488709170e47ec18b84570eb23bf409440379e7230ea00ac015000d00c6003844308fa23ac209815b187500562a8801f0b0224740ae8c3a801f318471b400d9d6a1f82004c4930e49001e0078009001a001c190832706461f344338031002a27bc139401587da1aec31786fb0a8a0c5c479801513d2291c83a87370e66092c24c866700da058450e8af9092e059200accc3216e0052018c6bb0c5e1bec2408a1d1446330c6328a470a8a0c5c83a87370d7a165c0ea876b0456324200accc30c5e191c27a84d3104e0042003c00d0012) (ReplayFast.packedGroup 6 0xe2007cf99010500360038443011e0312004c55100b500160038009120200a4143800b07d618b40028305001a011c1f183651312335c67f827d03ea0204021400d801a09c41828029050e18b4004800706462404193840f001e20bc69782fd04fa28a421e400f8052103c00682710012001c005831f012601fc00f82fd04f6054a006c029050e0024003800b063e024c3c7883f26160114169840f0f7e01fc0d582fd003d0016004800707a200142068270800b001c1e88029050e0024005831f01260d64480878f107e4c2c02282d3081e1efc002864926de3582004c00f04e200a4013831f034e00a414382eb001e09c441a802702624c2c169831f0c5a001c00483d107261dac137890300de0334139802f0a7249dc1b38edb2b1600345158a5f0a320ad415980ef1242087a017c029050e1c241b380e0804f00a4175800f04e220d404e8029050e18b4175800f04e220d4003800907a21dac48180cd04e63b6c52f8ea7046e367422b8b6f11ee1c240284009801e09c4004831f0052069c0148287001204c4175800f04e20c7c418930b05a61dac025831f026200a400fc305004200f2004c00f04e200a414382eb003e103c7cc800907ed007e014800f00220c14138876b0042012c1b282870c5a09f4078803100a200ec0138272802309c414382eb05a618b4289876b000e20d4798930b1d56394c19387f70dea14e400f891c801f003c0148011000e0f440438ad104e6103c193828706460bac1f1862d005e0d9c032402f940228ac04a4011801e004418f80290405004600783050052103c19382870c5a00444ad80f506ca00bc024c32305d6001c35d8049130e3a2451c827308862772024c53503010046014840f064e0a1c1758a2b19ca09cc0088008805f00240ce400f800e003c0b680071206003c1e880cd04e60d9c0148287005e012400381f504b60f444818029050e0f8c6ce8ee716de1a5c02894bd0a12179c384804c805f001c481800f07a20334139836700520a1c024802904fa096c003828707c633fc6ce93fb143a2dbc0738d71238a0142007c00f005e012e3438054805f0c141b28029050e00bc024c13107d60f8caa8402f800e003c1ee81f512060f8c017853900a2005400c834d099e133401a9496805f0b4c01482870c5a0c141b282eb0e1200bc4bd8985200e4f346328a1d1012202c2858c910c9a088c015402f80520a1c003870905a618b41ee81f5060a0d94010890305d61dc43b7802f088600ec26484050b9e115c40e88e311ee20f413a80f71d2500be01482870e1218b400383dd03ea0c14481832305d609cc236814b005e2a7c2648405069a53cc1ec88e3227e123a017c76f0ee218b41b280070836192415c91090b4216cc01587cf0456296c4c8904e801f0c140108029005e003c098831f07d6026c01ec28704fa03c41b280dd0c5a28544579275001a28ac4c880eb08da436c560838b05ba0642007c27d060a0d940108029050e037431681b1013e00ec13995b508da27040078cc30e12062c00a402f850e09f4169802f02620fac6e240318e120852017c0f107c633fc50e8c3d1ae256d48e2813b04e500a6018803d0052001c024802f12020bf40298def0096024c18f8327009e09c2029c0770709013e19182d307c64ccc7c6851114a2324c6ee823708660c141b289850b4a1c1423a88f6805300bc018804b00b2019c0298823000e0d643df8901000a192429f804f031201c46f7802904f901c61e8848d099e0764787858080530084014830480a7001c1ac87bf1202001432480a71b8e23ac963832b144900a61378327063e00a4319800104e2001c049832300a609cc0d58823000603ec0c4903d04ad014e318863306ca03742368c71048e152449b805305b603b416487032575013e018802f00b2019c6f7804b064e09f4027934d011a02ba033c00706b21efc48080050c92205c05392312482361c8298d8880b300c40178007007a01646f7832305a60f8c049831f04fa09c40008f8d04f203749998a5114b218cc3188511192629a466b8ddd0fc21f7c75982090b4e075a02cc03d006200bc0038def05a6024c0634057800e110c0ab404b806200bc01e8045800e015c18f403d805e002c0034031809600bc3d9800706b22404018803d0a5600143248059219a22943ce804480b3361c8298402809f0fac182832704fa0d949a6402981ba0d944c488af0b5e335c4b589910d9a1b443268d17045615c401480e9024d00c6003802f06b21ecc02c8021009600c448083e301260fac182836500ce0bf413181530b3a42c413990cd08da013c31780b280cf001c017803106b21ecc02c830506ca0c9c142827d269a1ecc8e5906703b214c42018d510461016e00381ed0a7216040bd815d0005012e003802f06b21ecc023805900620fac025405987a22efc02c8da2809700840258304809f1ecc4bd90f118ca08dc3c5821d0131012e003802f00620c7c03087b306b224048e58d35149600640f6876502f618840c188e5221e2bcc3d389d104e622d411b8457033243c2018c0071202213c40b8d2e805f00bc00380310096018c0d6862f00420c141b2806707c6016c13e804f01ba193450e8a23144e261463289910efe498a02dc00700ce240c0fa83e10cfa10149ad86490892461c149404f800e00bc018804b00ce)) (q (ReplayFast.packedGroup 5 0x240c002834907d6000c29c8009008a003401083cb002609f432488e503ea1884a998306801b00040048045219a003413983670a7200141a48229063e04c400380170c5a0a1c856806b05a619f4056931104f9000e18f8131000a0d2400080070c5e018400183cb04fa01041698f8b06f23b92001c31f0c5e04c40028349000e00040228061002e09cc14f8003095a0c12001c0070886240c00181f31f3e060c0988479153202140688141038602f47ac401784520d9c8648a511366324472882d3008209f2009c539000e240c0628183000607cc1218b6f099605041a88178801f20d421a4001864e00141a48001060a0c8c003800f0016005c1758287081e0dec316834504fa004c03d8c3b00fa00b4138824112560fcc012847308ea297c28c86a50799004e31683650d76017c024400f80020c141b28327000a0d240108131063e0fac97182710026003c139846d003e0a1c207862d1d9e23dc06a8f24803f12b4318865304520d94191878701b6296c4e08a47132234ac75c817f1ffe0e3411c80e704fa19042a5802b1a12257416982070c061c140d2873480270c7c1f58131069208a41b2832706460bac04d8f6d20fa3a5c06d8f4f11de18cc3188a5b14fa1c0c02e899106722b0406f8522801f0004182800506920c7c971827107d604c41938013001e0a1c31684ac801f00141a4822900020c141b28021000e003c22b847d0226433429987ad046e036c7eb401387da0c14002834925c609c411483650d7618bc05286fb052a5b444c482d309ea335c4c589f30c961a6c34e857d1fa60a1c08a87010a3a004c4bb89fc801f001c22183350826058c0014001800e003c00583eb001e001c19380230df6007c0008273153248d40a3827d22621aec01f40018df6001c0058093000a0d241b380010d7618bc9a685c080030d9c18f8271000235ec5288c9314d2261447b823f02d618f431d8471016d007e011800f000e002c1938901050e007c1398a99028e015c35d83d31a1609f41b88a388047003c003800b01260c9c0028349004e09cc00f802900460b4c2ba827d02123b9c1e9900307662dbc29093da804708943d8852b0426008c70d85590af608c2014c367063e0c8c13880011af629446498a69130a352c87b87950fbe18cc318854b0bb20b7c27f8176804f001c480844308f22a6402b816302d20f4c00181f9053e132c1ab8188803f001c00782870c5a00141a482290016024c8649096801f00141a482eb06f60214156800f050e005c04d831f1d2e3f94644400f864e0bac0078e13063d003e002837b010618d40038443064e0bac00782710d7601e405a8a450c02) (q (ReplayFast.packedGroup 4 0x33400288eb123a112406c82690022102c8c3801d2729003600480030002004c00b8305001a18b4143806300d100360008051007609cc1b38539002a0064181800506920bac007827100c60a1c00d87f7095a1dc43b7801f187a003475c870f01ed007e3b7877106ce08a452889b3229e3ffc072401b8a7200548c38051003200ec003891d1886006a00bc00100a200ec13983670a72005400c8007000a0d24114890316de007c13e80171ca222a431689b9050e31940a1878709c61fdc48e401f87a632d418d83ae802f001c000805116de00ec13983670a72005400c8005069208a4481827d01ba394401989b313760b4c6b8898512d61dac1388063230e54c41439331202e039c2ab8ae88027000400480030c5e004c139803b002e3ba447182c52449005e0038443000a0d241758903006e23ac1828c3b103e0d9400781f306ba09c418a80170d0e01b200bc03b10b2001c481844311d630ec0f98005103e0d74134836f0512179c08e401380060014094400d88da30f447b8eb9107a20ec07b400b800e238c98e8903000a07d41e984cf0992045c9128b6e8013000c1f582eb000a0d2418f8e9714a229a40988001013636646448577055a0024316862f02860a1a004c00506923a5c52884ad21920c1404282728007001c00580070002) (ReplayFast.packedGroup 1 0x11e80070002240c00280030692002400683b900420f2c13e81f5001600d4045400b800e3b9c1ce800b1206))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2178986 : (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) p2178986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h26 h42 h44 h50 h52 h58 h59 h61 h63 h64 h90 h122 h127 h188 h191
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u50 Z2758 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3653,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1451 u61 61),Z4138,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2019⟩,⟨⟨(R u70 Z279 70),Z2890,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u52 52),Z3829,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1566,Z2258⟩,⟨⟨Z503,Z3305,Z503,Z503⟩,⟨Z1105,Z3946,Z1105,Z1105⟩,(R Z1742 u114 114),Z2389⟩,⟨⟨(R u6 Z648 6),Z3471,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u26 Z1280 26),(R Z4029 u60 60),(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R Z1874 u5 5),(R u50 Z2551 50)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z849 50),Z3710,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1484,Z2051⟩,⟨⟨(R u71 Z313 71),Z2908,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3876,Z998,Z998⟩,(R Z1610 u64 64),(R Z2301 u61 61)⟩,⟨⟨Z548,Z3323,Z548,Z548⟩,⟨(R u71 Z1148 71),Z3968,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1773,Z2421⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨(R Z1344 u59 59),Z4065,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1905,Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2818,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3756,Z907,Z907⟩,Z1510,(R u42 Z2124 42)⟩,⟨⟨(R u1 Z383 1),Z3095,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z3906,Z1035,Z1035⟩,Z1630,Z2333⟩,⟨⟨Z577,Z3373,Z577,Z577⟩,⟨Z1186,Z3988,Z1186,Z1186⟩,Z1800,Z2463⟩,⟨⟨(R u71 Z726 71),Z3574,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1380,Z4086,Z1380,Z1380⟩,(R u70 Z1944 70),Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2856 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3787,Z939,Z939⟩,Z1540,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z448,Z3199,Z448,Z448⟩,⟨(R u6 Z1069 6),Z3928,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1661,Z2359⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨Z1214,Z4008,Z1214,Z1214⟩,Z1837,Z2483⟩,⟨⟨Z761,Z3610,Z761,Z761⟩,⟨Z1420,Z4108,Z1420,Z1420⟩,(R u7 Z1977 7),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u50 Z2765 50),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3661,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1456,(R Z4144 u60 60),Z1456,Z1456⟩,Z2028⟩,⟨⟨(R u7 Z287 7),Z2895,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3835,Z981,Z981⟩,(R Z1583 u127 127),Z2268⟩,⟨⟨Z510,Z3309,Z510,Z510⟩,⟨(R u7 Z1118 7),Z3952,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R u63 Z2394 63)⟩,⟨⟨Z656,Z3483,Z656,Z656⟩,⟨(R (R u26 Z1291 26) u58 58),Z4035,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1879,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2802 u114 114),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 (R u26 Z860 26) 50),Z3716,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,(R u26 Z1488 26),Z2061⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3881,Z1002,Z1002⟩,Z1615,Z2311⟩,⟨⟨(R Z552 u44 44),Z3328,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1155 71),Z3972,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1778,Z2435⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1353,Z4071,Z1353,Z1353⟩,(R u6 Z1915 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 Z2823 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3760,Z916,Z916⟩,Z1522,(R (R u42 Z2139 42) u44 44)⟩,⟨⟨(R u65 Z396 65),(R Z3103 u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1043,Z3912,Z1043,Z1043⟩,Z1636,Z2337⟩,⟨⟨Z586,Z3380,Z586,Z586⟩,⟨Z1191,Z3992,Z1191,Z1191⟩,(R Z1822 u52 52),Z2469⟩,⟨⟨(R u71 Z732 71),Z3579,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u26 Z1387 26),Z4092,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u70 Z1950 70),(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2863,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,Z3801,Z948,Z948⟩,Z1545,Z2203⟩,⟨⟨Z477,Z3204,Z477,Z477⟩,⟨(R u6 Z1076 6),Z3932,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1687 u105 105) u113 113),Z2371⟩,⟨⟨Z622,Z3436,Z622,Z622⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4012,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1844,Z2487⟩,⟨⟨Z771,Z3615,Z771,Z771⟩,⟨(R Z1425 u90 90),Z4123,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R u71 Z1993 71),Z2736⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u50 Z2770 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3668,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4155 u60 60),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2038⟩,⟨⟨(R u71 Z301 71),Z2899,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z3841,Z986,Z986⟩,Z1587,(R Z2273 u106 106)⟩,⟨⟨Z519,(R Z3314 u127 127),Z519,Z519⟩,⟨(R u7 Z1126 7),Z3956,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,(R u63 Z2401 63)⟩,⟨⟨(R u70 Z668 70),Z3503,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u26 Z1295 26) u58 58),Z4040,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z1884,Z2606⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2807,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z895 u90 90) u114 114),Z3722,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R u26 Z1493 26),(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 (R u121 Z2973 121) 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3898,Z1013,Z1013⟩,Z1622,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z561,Z3337,Z561,Z561⟩,⟨Z1168,Z3976,Z1168,Z1168⟩,Z1786,Z2450⟩,⟨⟨(R u7 Z703 7),Z3550,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4075,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1923 6),Z2679⟩⟩,⟨⟨⟨Z163,Z2835,Z163,Z163⟩,⟨Z925,Z3775,Z925,Z925⟩,(R Z1530 u90 90),(R (R (R u42 Z2143 42) u44 44) u58 58)⟩,⟨⟨Z421,(R (R (R Z3181 u58 58) u61 61) u64 64),Z421,Z421⟩,⟨(R Z1053 u69 69),Z3916,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,(R u42 Z2342 42)⟩,⟨⟨(R Z601 u5 5),Z3386,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1198,Z3998,Z1198,Z1198⟩,Z1828,Z2473⟩,⟨⟨Z745,Z3589,Z745,Z745⟩,⟨Z1406,Z4097,Z1406,Z1406⟩,(R u7 Z1962 7),Z2703⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2882 u52 52),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3808,Z952,Z952⟩,(R u63 Z1550 63),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z484,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z484,Z484⟩,⟨(R u70 Z1091 70),Z3936,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u42 Z1698 42),(R Z2380 u106 106)⟩,⟨⟨(R Z631 u69 69),Z3443,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u57 Z1232 57),Z4019,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1849,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z778,Z3620,Z778,Z778⟩,⟨Z1431,Z4128,Z1431,Z1431⟩,(R u71 Z2000 71),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4160,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2043⟩,⟨⟨(R u71 Z309 71),Z2904,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3868,Z992,Z992⟩,Z1595,Z2289⟩,⟨⟨Z526,Z3319,Z526,Z526⟩,⟨(R u71 Z1139 71),Z3962,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,Z2412⟩,⟨⟨(R u70 Z676 70),Z3510,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1330,(R Z4045 u60 60),Z1330,Z1330⟩,Z1892,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨Z88,Z2813,Z88,Z88⟩,⟨Z900,Z3737,Z900,Z900⟩,(R u26 Z1499 26),(R u57 Z2080 57)⟩,⟨⟨(R u1 Z370 1),(R u122 Z3091 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3902,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1626,Z2329⟩,⟨⟨Z572,Z3352,Z572,Z572⟩,⟨Z1176,Z3982,Z1176,Z1176⟩,Z1796,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3568,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1375,Z4081,Z1375,Z1375⟩,(R u70 Z1935 70),Z2683⟩⟩,⟨⟨⟨Z189,Z2844,Z189,Z189⟩,⟨Z931,Z3782,Z931,Z931⟩,Z1535,Z2188⟩,⟨⟨(R u26 Z433 26),(R u122 Z3195 122),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u6 Z1060 6),Z3922,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),(R u42 Z2348 42)⟩,⟨⟨Z607,Z3410,Z607,Z607⟩,⟨Z1207,Z4004,Z1207,Z1207⟩,Z1832,Z2477⟩,⟨⟨Z752,Z3596,Z752,Z752⟩,⟨Z1410,Z4103,Z1410,Z1410⟩,(R u7 Z1971 7),Z2712⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2886,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3824,Z972,Z972⟩,Z1561,Z2254⟩,⟨⟨Z495,Z3301,Z495,Z495⟩,⟨(R u70 Z1099 70),Z3942,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u50 Z1705 50),Z2384⟩,⟨⟨(R u6 Z641 6),Z3452,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u26 Z1272 26),Z4024,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1857,(R u57 Z2505 57)⟩,⟨⟨Z787,Z3644,Z787,Z787⟩,⟨Z1440,Z4134,Z1440,Z1440⟩,Z2005,(R u50 Z2754 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u50 Z2759 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3654,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1452 u61 61),Z4141,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2022⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2891,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u52 52),Z3830,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1571,Z2259⟩,⟨⟨Z504,Z3306,Z504,Z504⟩,⟨Z1110,Z3949,Z1110,Z1110⟩,(R (R Z1743 u106 106) u114 114),(R u63 Z2390 63)⟩,⟨⟨(R u6 Z650 6),Z3472,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u26 Z1281 26),Z4030,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R Z1875 u5 5),(R u50 Z2560 50)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 (R u26 Z854 26) 50),Z3712,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1485,Z2054⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2909,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z3877,Z999,Z999⟩,(R Z1611 u64 64),(R Z2302 u61 61)⟩,⟨⟨(R Z549 u44 44),Z3324,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1150 71),Z3969,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1774,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1345 u59 59),Z4067,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1909 6),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2819,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z3757,Z909,Z909⟩,Z1511,(R u42 Z2126 42)⟩,⟨⟨(R u1 Z385 1),Z3096,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1037,Z3909,Z1037,Z1037⟩,Z1633,(R u42 Z2334 42)⟩,⟨⟨Z578,Z3375,Z578,Z578⟩,⟨Z1187,Z3989,Z1187,Z1187⟩,Z1803,Z2464⟩,⟨⟨(R u71 Z727 71),Z3575,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1381,(R Z4087 u60 60),Z1381,Z1381⟩,(R u70 Z1946 70),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2857 u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z942,Z3789,Z942,Z942⟩,(R u63 Z1541 63),(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R (R Z472 u90 90) u106 106),(R u122 Z3201 122),(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u6 Z1071 6),Z3929,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨Z616,Z3432,Z616,Z616⟩,⟨Z1215,(R Z4009 u60 60),Z1215,Z1215⟩,Z1839,Z2484⟩,⟨⟨Z763,Z3611,Z763,Z763⟩,⟨Z1421,Z4109,Z1421,Z1421⟩,(R u7 Z1978 7),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u50 Z2766 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3663,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1457,Z4145,Z1457,Z1457⟩,Z2033⟩,⟨⟨(R u7 Z292 7),Z2896,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z982,Z3837,Z982,Z982⟩,(R Z1584 u127 127),Z2269⟩,⟨⟨Z512,Z3310,Z512,Z512⟩,⟨(R u7 Z1120 7),Z3953,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1748,(R u63 Z2396 63)⟩,⟨⟨(R u70 Z661 70),Z3486,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u26 Z1292 26) u58 58),Z4036,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z1880,(R (R u50 Z2566 50) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2804 u114 114),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 (R u26 Z863 26) 50),Z3718,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1490,Z2062⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3895,Z1003,Z1003⟩,Z1616,Z2317⟩,⟨⟨(R Z553 u44 44),Z3331,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1156 71),(R Z3973 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1780,Z2437⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1356,Z4072,Z1356,Z1356⟩,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z141,(R u63 Z2824 63),Z141,Z141⟩,⟨Z919,Z3761,Z919,Z919⟩,Z1523,(R (R (R u42 Z2140 42) u44 44) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3158,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1045,Z3913,Z1045,Z1045⟩,Z1637,Z2339⟩,⟨⟨Z590,Z3382,Z590,Z590⟩,⟨Z1193,Z3995,Z1193,Z1193⟩,(R (R Z1823 u44 44) u52 52),Z2470⟩,⟨⟨Z735,Z3581,Z735,Z735⟩,⟨(R u26 Z1389 26),Z4093,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u70 Z1951 70),(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2869,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z3803,Z949,Z949⟩,Z1546,Z2205⟩,⟨⟨Z478,(R Z3208 u125 125),Z478,Z478⟩,⟨(R u6 Z1077 6),(R Z3933 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R Z2376 u106 106)⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4015,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1846,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z772,Z3616,Z772,Z772⟩,⟨(R Z1427 u90 90),Z4124,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u71 Z1994 71),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u50 Z2771 50),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z3670,Z814,Z814⟩,⟨(R (R Z1477 u89 89) u125 125),Z4156,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2039⟩,⟨⟨(R u71 Z302 71),Z2901,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z987,Z3854,Z987,Z987⟩,Z1589,(R Z2275 u106 106)⟩,⟨⟨Z521,(R Z3315 u127 127),Z521,Z521⟩,⟨(R u7 Z1127 7),Z3959,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,Z2404⟩,⟨⟨(R u70 Z670 70),Z3505,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1322,Z4042,Z1322,Z1322⟩,Z1886,(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2808 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z896 u90 90) u114 114),Z3724,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u26 Z1494 26),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z3899,Z1019,Z1019⟩,Z1623,(R Z2326 u125 125)⟩,⟨⟨Z567,Z3339,Z567,Z567⟩,⟨Z1170,Z3979,Z1170,Z1170⟩,Z1789,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3563,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4077,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1924 6),Z2680⟩⟩,⟨⟨⟨Z164,Z2836,Z164,Z164⟩,⟨Z926,Z3776,Z926,Z926⟩,(R Z1532 u90 90),Z2170⟩,⟨⟨(R u26 Z424 26),(R (R Z3182 u61 61) u64 64),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R Z1054 u69 69),Z3919,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1200,Z3999,Z1200,Z1200⟩,Z1829,Z2474⟩,⟨⟨Z746,Z3591,Z746,Z746⟩,⟨Z1407,Z4098,Z1407,Z1407⟩,(R u7 Z1965 7),Z2704⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2883 u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3809,Z954,Z954⟩,(R u63 Z1552 63),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z487,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z487,Z487⟩,⟨(R u70 Z1093 70),Z3939,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u50 Z1699 50),(R Z2381 u106 106)⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,⟨(R u57 Z1234 57),Z4020,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,(R u57 Z2499 57)⟩,⟨⟨Z781,Z3623,Z781,Z781⟩,⟨Z1434,(R Z4129 u60 60),Z1434,Z1434⟩,(R u71 Z2002 71),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3696,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,(R Z4162 u60 60),Z1481,Z1481⟩,Z2045⟩,⟨⟨(R u71 Z310 71),Z2905,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z994,Z3873,Z994,Z994⟩,Z1601,(R Z2297 u61 61)⟩,⟨⟨Z527,Z3320,Z527,Z527⟩,⟨(R u71 Z1142 71),Z3963,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,Z2413⟩,⟨⟨(R u70 Z677 70),Z3512,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1334,Z4046,Z1334,Z1334⟩,Z1895,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z2814 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3739,Z902,Z902⟩,(R u26 Z1500 26),(R u57 Z2081 57)⟩,⟨⟨(R u1 Z373 1),(R u122 Z3092 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3903,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1627,(R u42 Z2330 42)⟩,⟨⟨Z574,Z3353,Z574,Z574⟩,⟨Z1178,Z3985,Z1178,Z1178⟩,Z1797,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3569,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u26 Z1376 26),Z4082,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u70 Z1938 70),Z2690⟩⟩,⟨⟨⟨Z190,Z2845,Z190,Z190⟩,⟨Z933,Z3783,Z933,Z933⟩,Z1537,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u42 Z434 42),(R u122 Z3196 122),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u6 Z1063 6),Z3923,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2353⟩,⟨⟨Z609,Z3422,Z609,Z609⟩,⟨Z1210,Z4005,Z1210,Z1210⟩,Z1833,Z2479⟩,⟨⟨Z755,Z3598,Z755,Z755⟩,⟨Z1411,Z4104,Z1411,Z1411⟩,(R u7 Z1973 7),Z2713⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2887,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z973 u52 52),Z3826,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1562,Z2255⟩,⟨⟨Z496,Z3302,Z496,Z496⟩,⟨(R u70 Z1100 70),Z3943,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u50 (R u42 Z1707 42) 50),(R u63 Z2385 63)⟩,⟨⟨(R u6 Z642 6),Z3454,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u26 Z1274 26),Z4026,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1860,(R u57 Z2506 57)⟩,⟨⟨Z789,Z3645,Z789,Z789⟩,⟨Z1442,Z4135,Z1442,Z1442⟩,Z2011,Z2755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u50 Z2760 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3656,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1453 u61 61),Z4142,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2023⟩,⟨⟨(R u7 Z285 7),Z2892,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3831,Z978,Z978⟩,Z1572,Z2266⟩,⟨⟨Z506,Z3307,Z506,Z506⟩,⟨(R u7 Z1113 7),Z3950,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1744 u106 106) u114 114),(R u63 Z2392 63)⟩,⟨⟨(R u6 Z651 6),Z3477,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u26 Z1283 26),Z4033,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R Z1876 u5 5),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2800 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z856 26),Z3713,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1486 26),Z2059⟩,⟨⟨Z315,Z2910,Z315,Z315⟩,⟨Z1000,Z3878,Z1000,Z1000⟩,(R Z1612 u64 64),Z2304⟩,⟨⟨(R Z550 u44 44),Z3325,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1152 71),Z3970,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1775,(R Z2433 u127 127)⟩,⟨⟨(R u7 Z691 7),Z3521,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),Z4068,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z2820 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3758,Z911,Z911⟩,Z1516,(R u42 Z2135 42)⟩,⟨⟨(R u1 Z386 1),Z3097,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1039,Z3910,Z1039,Z1039⟩,Z1634,(R u42 Z2335 42)⟩,⟨⟨Z579,Z3376,Z579,Z579⟩,⟨Z1189,Z3990,Z1189,Z1189⟩,(R (R Z1820 u44 44) u52 52),Z2465⟩,⟨⟨(R u71 Z729 71),Z3577,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1383,Z4088,Z1383,Z1383⟩,(R u70 Z1947 70),(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2858 u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z3791,Z945,Z945⟩,(R u63 Z1543 63),(R Z2196 u59 59)⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R u122 Z3202 122),(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u6 Z1073 6),Z3930,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨Z618,Z3433,Z618,Z618⟩,⟨(R u57 (R u26 Z1220 26) 57),(R Z4010 u60 60),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1841,Z2485⟩,⟨⟨Z766,Z3613,Z766,Z766⟩,⟨(R Z1422 u90 90),(R Z4110 u60 60),(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u71 Z1988 71),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),Z3665,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1462,Z4153,Z1462,Z1462⟩,Z2034⟩,⟨⟨(R u7 Z295 7),Z2897,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,Z3839,Z983,Z983⟩,(R Z1585 u127 127),(R Z2270 u106 106)⟩,⟨⟨Z513,(R Z3311 u127 127),Z513,Z513⟩,⟨(R u7 Z1122 7),Z3954,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z664 70),Z3500,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u26 Z1293 26) u58 58),Z4038,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z1881,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2805 u114 114),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3719,Z872,Z872⟩,Z1491,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3896,Z1004,Z1004⟩,Z1618,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z559,Z3333,Z559,Z559⟩,⟨Z1158,(R Z3974 u60 60),Z1158,Z1158⟩,Z1783,Z2439⟩,⟨⟨(R u7 Z700 7),Z3546,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z161,Z2829,Z161,Z161⟩,⟨Z921,Z3762,Z921,Z921⟩,(R Z1528 u90 90),(R (R (R u42 Z2141 42) u44 44) u58 58)⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z3914,Z1048,Z1048⟩,Z1638,(R u42 Z2340 42)⟩,⟨⟨Z596,Z3384,Z596,Z596⟩,⟨Z1194,Z3996,Z1194,Z1194⟩,(R (R Z1824 u44 44) u52 52),Z2471⟩,⟨⟨Z739,Z3585,Z739,Z739⟩,⟨Z1392,Z4094,Z1392,Z1392⟩,Z1952,Z2700⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2880 u52 52) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3805,Z950,Z950⟩,(R u63 Z1547 63),Z2214⟩,⟨⟨Z480,(R u63 Z3231 63),Z480,Z480⟩,⟨(R u70 Z1086 70),(R Z3934 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u42 Z1695 42),(R Z2377 u106 106)⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1229 57),Z4017,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z775,Z3617,Z775,Z775⟩,⟨Z1428,Z4126,Z1428,Z1428⟩,(R u71 Z1997 71),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3677,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),Z4158,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2040⟩,⟨⟨(R u71 Z303 71),Z2902,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z3861,Z988,Z988⟩,Z1590,Z2276⟩,⟨⟨Z522,Z3317,Z522,Z522⟩,⟨(R u7 Z1129 7),Z3960,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1757,Z2409⟩,⟨⟨(R u70 Z673 70),Z3508,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1327,Z4043,Z1327,Z1327⟩,Z1889,(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2811 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z897 u90 90) u114 114),Z3733,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1496,(R u57 Z2076 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3089 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z3900,Z1022,Z1022⟩,Z1624,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z569,Z3341,Z569,Z569⟩,⟨Z1172,Z3980,Z1172,Z1172⟩,Z1794,(R Z2457 u44 44)⟩,⟨⟨(R u7 Z706 7),Z3564,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1373 u123 123),Z4078,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1925 6),Z2681⟩⟩,⟨⟨⟨Z187,Z2838,Z187,Z187⟩,⟨Z928,Z3778,Z928,Z928⟩,(R Z1533 u90 90),Z2181⟩,⟨⟨(R u42 Z428 42),(R (R Z3183 u58 58) u61 61),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R Z1056 u69 69),Z3920,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨(R Z604 u5 5),Z3390,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1202,Z4000,Z1202,Z1202⟩,Z1830,Z2475⟩,⟨⟨Z749,Z3593,Z749,Z749⟩,⟨Z1408,(R Z4099 u60 60),Z1408,Z1408⟩,(R u7 Z1967 7),Z2707⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2884 u52 52) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z962,Z3817,Z962,Z962⟩,(R u63 Z1553 63),(R Z2221 u123 123)⟩,⟨⟨Z490,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z490,Z490⟩,⟨(R u70 Z1095 70),Z3940,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u50 (R u42 Z1701 42) 50),Z2382⟩,⟨⟨(R u6 Z635 6),Z3446,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u57 Z1235 57),Z4022,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,(R u57 Z2502 57)⟩,⟨⟨Z784,Z3625,Z784,Z784⟩,⟨Z1436,Z4130,Z1436,Z1436⟩,(R u71 Z2003 71),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3707,Z845,Z845⟩,⟨(R u26 Z1482 26),Z4163,(R u26 Z1482 26),(R u26 Z1482 26)⟩,Z2048⟩,⟨⟨(R u71 Z311 71),Z2906,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z3874,Z995,Z995⟩,Z1608,(R Z2299 u61 61)⟩,⟨⟨Z528,Z3321,Z528,Z528⟩,⟨(R u71 Z1144 71),Z3964,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1769,Z2415⟩,⟨⟨(R u70 Z679 70),Z3514,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1336,Z4063,Z1336,Z1336⟩,(R Z1900 u69 69),Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2815 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3743,Z903,Z903⟩,Z1505,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z376 1),(R u122 Z3093 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z3904,Z1032,Z1032⟩,Z1628,Z2331⟩,⟨⟨Z575,Z3357,Z575,Z575⟩,⟨Z1181,Z3986,Z1181,Z1181⟩,Z1798,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3570,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u26 Z1377 26),Z4084,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u70 Z1940 70),Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2853 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3784,Z935,Z935⟩,(R u63 Z1538 63),(R Z2192 u44 44)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u122 Z3197 122),(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u6 Z1065 6),Z3924,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1656 1),Z2357⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨Z1212,Z4006,Z1212,Z1212⟩,Z1834,Z2481⟩,⟨⟨Z758,Z3602,Z758,Z758⟩,⟨Z1418,Z4105,Z1418,Z1418⟩,(R u7 Z1974 7),Z2716⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2888,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z974 u52 52),Z3827,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1563,Z2256⟩,⟨⟨Z500,Z3303,Z500,Z500⟩,⟨(R u70 Z1102 70),Z3944,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u50 (R u42 Z1710 42) 50),Z2387⟩,⟨⟨(R u6 Z644 6),Z3469,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u26 Z1275 26),Z4027,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1866,(R u50 Z2547 50)⟩,⟨⟨Z790,Z3651,Z790,Z790⟩,⟨Z1445,Z4136,Z1445,Z1445⟩,Z2016,Z2756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u50 Z2764 50),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3658,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1454 u61 61),Z4143,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2025⟩,⟨⟨(R u7 Z286 7),Z2893,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3833,Z979,Z979⟩,(R Z1582 u127 127),Z2267⟩,⟨⟨Z507,Z3308,Z507,Z507⟩,⟨(R u7 Z1116 7),Z3951,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1745 u106 106) u114 114),Z2393⟩,⟨⟨(R u6 Z653 6),Z3481,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u26 Z1290 26),Z4034,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R Z1878 u5 5),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩⟩,⟨⟨⟨Z35,(R Z2801 u114 114),Z35,Z35⟩,⟨(R u50 Z858 50),Z3715,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u26 Z1487 26),Z2060⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2911,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3879,Z1001,Z1001⟩,(R Z1613 u64 64),Z2306⟩,⟨⟨(R Z551 u44 44),Z3327,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1153 71),Z3971,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1777,(R Z2434 u127 127)⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1348 u59 59),Z4069,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1914 6),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z2821 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3759,Z913,Z913⟩,Z1517,(R (R (R u42 Z2138 42) u44 44) u58 58)⟩,⟨⟨Z391,Z3098,Z391,Z391⟩,⟨Z1041,Z3911,Z1041,Z1041⟩,Z1635,(R u42 Z2336 42)⟩,⟨⟨Z580,Z3378,Z580,Z580⟩,⟨Z1190,Z3991,Z1190,Z1190⟩,(R Z1821 u44 44),Z2466⟩,⟨⟨(R u71 Z730 71),Z3578,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u26 Z1386 26),Z4090,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u70 Z1949 70),(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2859,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3792,Z947,Z947⟩,(R u63 Z1544 63),Z2201⟩,⟨⟨Z474,(R u122 Z3203 122),Z474,Z474⟩,⟨(R u6 Z1074 6),Z3931,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨Z619,Z3434,Z619,Z619⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4011,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1842,Z2486⟩,⟨⟨Z769,Z3614,Z769,Z769⟩,⟨(R Z1424 u90 90),Z4111,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R u71 Z1991 71),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z809 1),Z3666,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,Z2035⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2898,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3840,Z984,Z984⟩,(R Z1586 u127 127),(R Z2271 u106 106)⟩,⟨⟨Z516,(R Z3313 u127 127),Z516,Z516⟩,⟨(R u7 Z1124 7),Z3955,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1751,(R u63 Z2399 63)⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u26 Z1294 26) u58 58),Z4039,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1883,Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2806,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z892 u90 90),Z3721,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u26 Z1492 26),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1009,Z3897,Z1009,Z1009⟩,Z1621,(R Z2324 u105 105)⟩,⟨⟨Z560,Z3335,Z560,Z560⟩,⟨Z1163,Z3975,Z1163,Z1163⟩,Z1784,Z2444⟩,⟨⟨(R u7 Z701 7),Z3547,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4074 u60 60),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1921 6),Z2678⟩⟩,⟨⟨⟨Z162,Z2833,Z162,Z162⟩,⟨Z924,Z3763,Z924,Z924⟩,(R Z1529 u90 90),(R (R u42 Z2142 42) u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1051 u69 69),Z3915,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,(R u42 Z2341 42)⟩,⟨⟨Z599,Z3385,Z599,Z599⟩,⟨Z1196,Z3997,Z1196,Z1196⟩,(R (R Z1825 u44 44) u52 52),Z2472⟩,⟨⟨Z743,Z3586,Z743,Z743⟩,⟨(R Z1400 u60 60),Z4096,(R Z1400 u60 60),(R Z1400 u60 60)⟩,Z1958,Z2701⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2881 u52 52) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3806,Z951,Z951⟩,(R u63 Z1549 63),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z481,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z481,Z481⟩,⟨(R u70 Z1089 70),Z3935,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u50 Z1696 50),(R Z2378 u106 106)⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1231 57),Z4018,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1848,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z777,Z3619,Z777,Z777⟩,⟨Z1430,Z4127,Z1430,Z1430⟩,(R u71 Z1999 71),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2781,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3689,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4159 u60 60),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2042⟩,⟨⟨(R u71 Z308 71),Z2903,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z3866,Z991,Z991⟩,Z1593,Z2283⟩,⟨⟨Z525,Z3318,Z525,Z525⟩,⟨(R u7 Z1130 7),Z3961,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2410⟩,⟨⟨(R u70 Z674 70),Z3509,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1328,Z4044,Z1328,Z1328⟩,Z1890,(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2812,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3735,Z898,Z898⟩,Z1497,(R u57 Z2078 57)⟩,⟨⟨Z368,(R u122 Z3090 122),Z368,Z368⟩,⟨(R Z1025 u5 5),Z3901,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z570,Z3351,Z570,Z570⟩,⟨Z1174,Z3981,Z1174,Z1174⟩,Z1795,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3566,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4080,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1926,Z2682⟩⟩,⟨⟨⟨Z188,Z2839,Z188,Z188⟩,⟨Z929,Z3780,Z929,Z929⟩,Z1534,Z2185⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R (R Z3184 u58 58) u64 64),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨Z1057,Z3921,Z1057,Z1057⟩,(R u1 Z1650 1),(R u42 Z2346 42)⟩,⟨⟨(R Z606 u5 5),Z3401,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1204,Z4003,Z1204,Z1204⟩,Z1831,Z2476⟩,⟨⟨Z751,Z3594,Z751,Z751⟩,⟨Z1409,Z4100,Z1409,Z1409⟩,(R u7 Z1968 7),Z2710⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z2885 u52 52) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z965,Z3823,Z965,Z965⟩,Z1555,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z493,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z493,Z493⟩,⟨(R u70 Z1097 70),Z3941,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u42 Z1704 42),Z2383⟩,⟨⟨(R u6 Z638 6),Z3449,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u26 Z1271 26),Z4023,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨Z786,Z3642,Z786,Z786⟩,⟨Z1439,Z4132,Z1439,Z1439⟩,(R u71 Z2004 71),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2788,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z847 26),Z3708,(R u26 Z847 26),(R u26 Z847 26)⟩,⟨Z1483,(R Z4165 u60 60),Z1483,Z1483⟩,Z2049⟩,⟨⟨(R u71 Z312 71),Z2907,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z3875,Z996,Z996⟩,(R Z1609 u64 64),(R Z2300 u61 61)⟩,⟨⟨Z533,Z3322,Z533,Z533⟩,⟨(R u71 Z1146 71),Z3967,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1772,Z2419⟩,⟨⟨Z682,Z3515,Z682,Z682⟩,⟨Z1339,Z4064,Z1339,Z1339⟩,(R Z1901 u69 69),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2817 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3749,Z905,Z905⟩,Z1509,(R u42 Z2122 42)⟩,⟨⟨(R u1 Z379 1),(R u122 Z3094 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3905,Z1034,Z1034⟩,Z1629,Z2332⟩,⟨⟨Z576,Z3372,Z576,Z576⟩,⟨Z1184,Z3987,Z1184,Z1184⟩,Z1799,Z2462⟩,⟨⟨(R u71 Z723 71),Z3572,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u26 Z1378 26),Z4085,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u70 Z1941 70),Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2854 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3786,Z937,Z937⟩,Z1539,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3198,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u6 Z1067 6),Z3927,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2358⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨Z1213,Z4007,Z1213,Z1213⟩,Z1835,Z2482⟩,⟨⟨Z760,Z3606,Z760,Z760⟩,⟨Z1419,Z4107,Z1419,Z1419⟩,(R u7 Z1976 7),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2889,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u52 52),Z3828,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1565,Z2257⟩,⟨⟨Z501,Z3304,Z501,Z501⟩,⟨(R u70 Z1103 70),Z3945,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,(R u63 Z2388 63)⟩,⟨⟨(R u6 Z647 6),Z3470,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u26 Z1277 26),Z4028,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1869,(R u50 Z2548 50)⟩,⟨⟨Z792,Z3652,Z792,Z792⟩,⟨(R Z1450 u61 61),(R Z4137 u60 60),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2017,Z2757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2178986 ok2178986)
