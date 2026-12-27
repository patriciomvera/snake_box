import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25636487262) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 12080021509) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 123709890928797)) (node (node (lf 647175) (lf 3490073) (lf 647175) (lf 647175)) (node (lf 12684992677) (lf 196625) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 123709622460577)) (node (node (lf 47832446984211) (lf 3178821) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (lf 5302214727) (lf 1080992019110461640)) (node (node (lf 2080595991) (lf 3539301) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 131956025983066) (lf 12685107373) (lf 12685107373)) (lf 121510330671253) (lf 1657386792662171728))) (node (node (node (lf 873787397950718084) (lf 1157563659344281824) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 15301640197) (lf 26940786663461) (lf 26940786663461)) (lf 97926090784102505085681668) (lf 6510338135)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 31338296188951) (lf 3162443) (lf 31338296188951) (lf 31338296188951)) (node (lf 104465954168982) (lf 125356540198966) (lf 104465954168982) (lf 104465954168982)) (lf 16040845519) (lf 13429734148748914294828)) (node (node (lf 8191210140627843104918) (lf 3342703) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 136354877866086) (lf 4228341815) (lf 4228341815)) (lf 12617996332616565440534) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 196615) (lf 96218878664867) (lf 96218878664867)) (lf 8412670170696942895236) (lf 123710025162911)) (node (node (lf 3422773267) (lf 3211569) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 327704) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120410416439491) (lf 1892455)) (node (node (lf 87421711769747) (lf 3490133) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 138550948364346) (lf 12416639157) (lf 12416639157)) (lf 132505178595533) (lf 9298240007368016167116)) (node (node (lf 3422871587) (lf 3424633) (lf 3422871587) (lf 3422871587)) (lf 12819341473) (lf 123709622493385) (lf 25233924152))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234859) (lf 14630469639) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 123710025212121)) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 12214255656) (lf 31339638464533) (lf 31339638464533)) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3342687) (lf 4093878293) (lf 4093878293)) (node (lf 11584825526706189451290) (lf 15705210964) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107619411) (lf 132507192090831)) (node (node (lf 88253503491431971867082756) (lf 3408255) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17248493729) (lf 122610379350219) (lf 1925339)))) (node (node (node (node (lf 548883) (lf 210014103650366) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 12482723845) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 9961593105864873607174) (lf 3244315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 1477220814650114056) (lf 9445746397716005126304)) (node (node (lf 84023517546408279781031942) (lf 3342661) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 125356405981236) (lf 30239992635415) (lf 30239992635415)) (lf 7449731143) (lf 16040960235)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (node (lf 103916399665309) (lf 126458870415456) (lf 103916399665309) (lf 103916399665309)) (lf 118761551593620) (lf 1657386792661942320))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 31338833158153) (lf 1916933) (lf 31338833158153) (lf 31338833158153)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 1187977) (lf 3375401) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 15301640209) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 10330320810210796666888) (lf 3342667) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515577) (lf 136351656640566) (lf 1515577) (lf 1515577)) (lf 62127843434569) (lf 132507057873101)) (node (node (lf 10625473221738958618640) (lf 3457393) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4228309023) (lf 16913350780) (lf 4228309023) (lf 4228309023)) (lf 122609976533143) (lf 9445818464107210014896))) (node (node (node (lf 79791760533807327459983364) (lf 3227913) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 12080021511) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 1008928926708973726)) (node (node (lf 10403111059) (lf 3391797) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 13422362648) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 61029808136231)) (node (node (lf 120407060603027) (lf 3424599) (lf 120407060603027) (lf 120407060603027)) (node (lf 136351858475188) (lf 123158724870216) (lf 136351858475188) (lf 136351858475188)) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 11208532131) (lf 3539321) (lf 11208532131) (lf 11208532131)) (lf 17248542905) (lf 1008925627905638600) (lf 141303956185273))) (node (node (node (lf 1286277) (lf 3178773) (lf 1286277) (lf 1286277)) (node (lf 4094009381) (lf 15301640199) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 123710025179345)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363464596172608782356) (lf 14362001448) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 14832345243) (lf 3473761) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844155546) (lf 119861129461846) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107586579) (lf 131407411994831)) (node (node (lf 125905692565667) (lf 57349) (lf 125905692565667) (lf 125905692565667)) (lf 1153025970829394080) (lf 14967070923) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 14227767301) (lf 100617059360931) (lf 100617059360931)) (lf 46734143692867) (lf 9298167940976811278492)) (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 12482723857) (lf 3154468903) (lf 3154468903)) (lf 119310502125765) (lf 6778806339)) (node (node (lf 118209782210711) (lf 3260743) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437233557518980268054) (lf 136351522422836) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 12819112095) (lf 3195245) (lf 12819112095) (lf 12819112095)) (node (lf 16980091053) (lf 138553498501216) (lf 16980091053) (lf 16980091053)) (lf 52232641470535) (lf 132507192107185))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 16643981317) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125907840311491) (lf 6376087583)) (node (node (lf 1204243) (lf 3506473) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1916945) (lf 1450033) (lf 1450033)) (lf 1486237360156401730) (lf 130307766132901)) (node (node (lf 10330428900450345582600) (lf 3178833) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 117660227125306) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 15100813469) (lf 3391859) (lf 15100813469) (lf 15100813469)) (lf 12819325087) (lf 999917878962077846) (lf 9445818463007429755056))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 837765199746654370) (lf 12482723847) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 1843297)) (node (node (lf 46730922074131) (lf 3522869) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959840803) (lf 15033171992) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 1612349146650951718)) (node (node (lf 981871590655615122) (lf 3359067) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638710399003) (lf 131954818023496) (lf 34638710399003) (lf 34638710399003)) (lf 8265082710607389065360) (lf 62129856897103)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 12685090993) (lf 1117015867454554312) (lf 140754200363192))) (node (node (node (lf 1679517) (lf 3162391) (lf 1679517) (lf 1679517)) (node (lf 97318390292645) (lf 1916935) (lf 97318390292645) (lf 97318390292645)) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 954848892909928580) (lf 3162431) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 15435874344) (lf 101716973625493) (lf 101716973625493)) (lf 15906480325) (lf 132506789404873)) (node (node (lf 12684861589) (lf 3228003) (lf 12684861589) (lf 12684861589)) (node (lf 68723570860085) (lf 15705227350) (lf 68723570860085) (lf 68723570860085)) (lf 1531270608053633044) (lf 1080995317913600174)) (node (node (lf 1026915284114751620) (lf 139269) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4765294659) (lf 123709890977997) (lf 208915598770236)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 14630469637) (lf 819750800901554310) (lf 819750800901554310)) (lf 46734412161093) (lf 53332690034775)) (node (node (lf 1695903) (lf 3195173) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 14227767313) (lf 7449600047) (lf 7449600047)) (lf 128107132035269) (lf 13060754226330580041762)) (node (node (lf 963870386419851398) (lf 3424585) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (lf 14966972619) (lf 68727060930605)) (node (node (lf 14966579355) (lf 3162479) (lf 14966579355) (lf 14966579355)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1540282755446358086) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 32438613270563) (lf 139271) (lf 32438613270563) (lf 32438613270563)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 16643981329) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129206509478091) (lf 129757943210148)) (node (node (lf 50031738740763) (lf 3375445) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279119913) (lf 126456320278586) (lf 66524279119913) (lf 66524279119913)) (lf 101553901350691461298487312) (lf 139104396091597)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 105015911309471) (lf 136903762043093) (lf 203416228479026))) (node (node (node (lf 630789) (lf 3211535) (lf 630789) (lf 630789)) (node (lf 1053944579064422562) (lf 14227767303) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 193520556818464)) (node (node (lf 29139004497941) (lf 3473719) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 16107044888) (lf 31339638579221) (lf 31339638579221)) (lf 5436448837) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3162463) (lf 1946378261) (lf 1946378261)) (node (lf 34638576050203) (lf 119860995244116) (lf 34638576050203) (lf 34638576050203)) (lf 5839167571) (lf 7449927759)) (node (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (lf 17248526513) (lf 1558297154224275482) (lf 1153058409375531192))) (node (node (node (lf 385041) (lf 3375385) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 16643981319) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 123709890961569)) (node (node (lf 47830433718291) (lf 3309887) (lf 47830433718291) (lf 47830433718291)) (node (lf 103366442524820) (lf 16912449576) (lf 103366442524820) (lf 103366442524820)) (lf 5436465227) (lf 136904835899593)) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 123159932829786) (lf 68723570810909) (lf 68723570810909)) (lf 186922681532436) (lf 62129856946257)) (node (node (lf 25841275035683) (lf 196613) (lf 25841275035683) (lf 25841275035683)) (lf 5033746499) (lf 139103053766869) (lf 16980484285))))) (node (node (node (node (node (lf 286725) (lf 25636487230) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 12080685108) (lf 56628540153895) (lf 56628540153895)) (lf 97322144410151951708749891) (lf 139103322218701)) (node (node (lf 385055) (lf 3522841) (lf 385055) (lf 385055)) (node (lf 15906218149) (lf 1187864) (lf 15906218149) (lf 15906218149)) (lf 1477224663142154308) (lf 9445746397716005191888)) (node (node (lf 47832447049751) (lf 3195205) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 117659824472116) (lf 34638441930775) (lf 34638441930775)) (lf 6375989323) (lf 1117020816129425608)) (node (node (lf 4228112411) (lf 3359079) (lf 4228112411) (lf 4228112411)) (node (lf 12685107357) (lf 136354072559706) (lf 12685107357) (lf 12685107357)) (lf 120960776315076) (lf 1657386792662171696))) (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 15301910628) (lf 22542605918217) (lf 22542605918217)) (lf 97926681079912863791333380) (lf 53332690001951)) (node (node (lf 270353) (lf 3260711) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 18143619751945) (lf 3195211) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167352037526) (lf 126456051843126) (lf 101167352037526) (lf 101167352037526)) (lf 8781650092566125297862) (lf 13429788193594314162220)) (node (node (lf 1318945) (lf 3375473) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 138553901154406) (lf 4228341807) (lf 4228341807)) (lf 122610110881991) (lf 141303419314353))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1105944) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172895966150788) (lf 122610245099727)) (node (node (lf 82814444134824463330082835) (lf 3244337) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 12080021528) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 102815008792731) (lf 3539285) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614297269) (lf 116561655005256) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573321) (lf 9298240007368016167084)) (node (node (lf 6644097059) (lf 3449251) (lf 6644097059) (lf 6644097059)) (lf 17248542909) (lf 136904298930389) (lf 25233924152))) (node (node (node (lf 1286289) (lf 3391763) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 14630838362) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 123710025212113)) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 12482723880) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 127558852591782)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (node (lf 11584834533905444192282) (lf 131955623329876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5839151171) (lf 132507192090799)) (node (node (lf 88255274378863047984037892) (lf 3441023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295642878112) (lf 14967087323) (lf 1925307)))) (node (node (node (node (lf 548899) (lf 210014103650366) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 12483338298) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 111063963566275) (lf 9298167940976811344076)) (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 1477224663142154248) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 3162439) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 126455917625396) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 15906726091)) (node (node (lf 6375858207) (lf 3506535) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 15705309280) (lf 12685058221) (lf 12685058221)) (lf 120960574849172) (lf 1657386792527724592))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 89462576903014139050622984) (lf 1917061) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 6376087639)) (node (node (lf 1319057) (lf 3408169) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 15302008932) (lf 16040452263) (lf 16040452263)) (lf 50032947060803) (lf 13134568224772871192612)) (node (node (lf 10330428900450345598996) (lf 3457357) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 10625756950164884652048) (lf 3482023) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732412989545260630046) (lf 136355548954736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 122060287959238) (lf 8892402629997261095088))) (node (node (node (lf 79791760605864921497911300) (lf 3178765) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 12080701492) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 1008928926708908190)) (node (node (lf 84672462880915) (lf 3424565) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959873587) (lf 14227767320) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 1612349146651181126)) (node (node (lf 102815008776339) (lf 3473751) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (lf 132505178579145) (lf 9298240007367613317292)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 12819243169) (lf 1117015867454570708) (lf 141303956054201))) (node (node (node (lf 1417349) (lf 3195157) (lf 1417349) (lf 1417349)) (node (lf 7315234853) (lf 15301927012) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 141302345490649)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 14630469672) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 10805813397) (lf 3490145) (lf 10805813397) (lf 10805813397)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (lf 1744981) (lf 131407411994799)) (node (node (lf 125906229436579) (lf 1105925) (lf 125906229436579) (lf 125906229436579)) (lf 1153025970560958624) (lf 14967070875) (lf 25502392428)))) (node (node (node (node (lf 1597573) (lf 141304224686305) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 14228168788) (lf 127005338427555) (lf 127005338427555)) (lf 55530236715075) (lf 9298154428528259072156)) (node (node (lf 1433735) (lf 3359011) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 12483436602) (lf 7449468971) (lf 7449468971)) (lf 128106595147973) (lf 6778806307)) (node (node (lf 819742003734659206) (lf 3342663) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437260579666835849238) (lf 138550545711156) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966989007) (lf 62129722662989)) (node (node (lf 14966595743) (lf 3244397) (lf 14966595743) (lf 14966595743)) (node (lf 16980091037) (lf 126459138850916) (lf 16980091037) (lf 16980091037)) (lf 52232641470487) (lf 141303419363561))) (node (node (node (lf 1613957) (lf 3293443) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145800) (lf 16644087928) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125908377182403) (lf 6376054863)) (node (node (lf 1543675923) (lf 3522857) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 1917073) (lf 62125695688745) (lf 62125695688745)) (lf 1486237360290619458) (lf 128108474179749)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 119859250413626) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192777) (lf 139104396091621)) (node (node (lf 1008894837821505680) (lf 3424627) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12819292335) (lf 122060220711062) (lf 811091))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 1053937981860438178) (lf 12483354682) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 29139004465171) (lf 3359031) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959840787) (lf 15301640216) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 981886983952629915) (lf 3391835) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064487963) (lf 136352864600136) (lf 33539064487963) (lf 33539064487963)) (lf 8855378520966094717072) (lf 62129856897071)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 12685090977) (lf 1794139) (lf 140754200232120))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 1917063) (lf 11879686315) (lf 11879686315)) (lf 8486430125394151096454) (lf 141302345490593)) (node (node (lf 954862087519248516) (lf 3211583) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103915996881045) (lf 1916968) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 136904835915977)) (node (node (lf 14832345237) (lf 3309923) (lf 14832345237) (lf 14832345237)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (lf 186922681647124) (lf 1080995317645164718)) (node (node (lf 1026919682161262724) (lf 1187845) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5033730115) (lf 139103322218715) (lf 208915598770236)))) (node (node (node (node (lf 1335443) (lf 17249018097) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 14630821978) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 14228267092) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 1876069)) (node (node (lf 18143619768341) (lf 3457353) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (lf 16040714443) (lf 68726792429645)) (node (node (lf 12819095703) (lf 3211631) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (lf 1540282755446358038) (lf 132507057856721))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 1187847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 16644186232) (lf 11879702701) (lf 11879702701)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 50031738707987) (lf 3391829) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119897) (lf 15704997946) (lf 66524279119897) (lf 66524279119897)) (lf 101553901350691461298454544) (lf 139104396091565)) (node (node (lf 3422855203) (lf 3252619) (lf 3422855203) (lf 3422855203)) (lf 860289795624386718) (lf 123709622509769) (lf 2039929))) (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 14228185172) (lf 1417261) (lf 1417261)) (lf 98531217821735768159698950) (lf 1585320401457250336)) (node (node (lf 46731190542357) (lf 3506487) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834773) (lf 16643981336) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3211615) (lf 4093878299) (lf 4093878299)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (lf 6107603027) (lf 7449927727)) (node (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 17248526497) (lf 1558297154224209946) (lf 2072811))) (node (node (node (lf 647185) (lf 3408153) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 141302345474257)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 101167217803412) (lf 100067638165556) (lf 101167217803412) (lf 101167217803412)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 2214846487) (lf 3424613) (lf 2214846487) (lf 2214846487)) (node (lf 11658617006051033448476) (lf 125358956118106) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510599237829) (lf 62129856946225)) (node (node (lf 30239321546787) (lf 1089560) (lf 30239321546787) (lf 30239321546787)) (lf 5570617411) (lf 121510733455517) (lf 16980353213))))) (node (node (node (node (node (lf 548869) (lf 25636356158) (lf 548869) (lf 548869)) (node (lf 56628003266595) (lf 12214255621) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 647199) (lf 3162395) (lf 647199) (lf 647199)) (node (lf 15906349229) (lf 327697) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 8302034753247350751392)) (node (node (lf 84022336846697872777953286) (lf 3227973) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 119858847760436) (lf 31339772698647) (lf 31339772698647)) (lf 7449731147) (lf 1117024664621465800)) (node (node (lf 6375596059) (lf 3408231) (lf 6375596059) (lf 6375596059)) (node (lf 16980091067) (lf 138553095848026) (lf 16980091067) (lf 16980091067)) (lf 990910679573102740) (lf 13577312605488510795824))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 31339370061861) (lf 15435874309) (lf 31339370061861) (lf 31339370061861)) (lf 97926681115941660810297348) (lf 6510338127)) (node (node (lf 401425) (lf 3309863) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 15033171985) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 1603340847750594628)) (node (node (lf 31338296188949) (lf 3244363) (lf 31338296188949) (lf 31338296188949)) (node (lf 855785096552431766) (lf 15704965174) (lf 855785096552431766) (lf 855785096552431766)) (lf 1712209) (lf 132507057873125)) (node (node (lf 53328528793625) (lf 3408241) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 16108044400) (lf 4228341791) (lf 4228341791)) (lf 122610110881943) (lf 132506789224625))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 327687) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172896167501956) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 12214255640) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 61029808365607)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (lf 132505178595529) (lf 8855504637150434525356)) (node (node (lf 6644129827) (lf 3473785) (lf 6644129827) (lf 6644129827)) (lf 12819308721) (lf 136903762026697) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3490067) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 15033171975) (lf 4094042157) (lf 4094042157)) (lf 127007486189767) (lf 141302345490653)) (node (node (lf 83418980840616371454885892) (lf 3440955) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 13422362664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (node (lf 12819325099) (lf 136353669906516) (lf 12819325099) (lf 12819325099)) (lf 5839151123) (lf 132507192058063)) (node (node (lf 88255274414894044026257412) (lf 3473791) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153025970829459632) (lf 14832853195) (lf 1794235)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 13422362629) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 12214255633) (lf 4228259887) (lf 4228259887)) (lf 1477224663142137864) (lf 9445746396616225063072)) (node (node (lf 118208171532435) (lf 3211591) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437260579666835947558) (lf 15704948788) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 3539303) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 131956428636256) (lf 12685058205) (lf 12685058205)) (lf 990910679573102740) (lf 141303419363565))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145828) (lf 16107044869) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 1450129) (lf 3424553) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 1486230763086635074) (lf 1603340847750348836)) (node (node (lf 10330428896601853558792) (lf 3490125) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 109963645616186) (lf 31339772813337) (lf 31339772813337)) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 10805829789) (lf 3506545) (lf 10805829789) (lf 10805829789)) (node (lf 12819325111) (lf 138554572243056) (lf 12819325111) (lf 12819325111)) (lf 122060287959190) (lf 9445818464107209818288))) (node (node (node (lf 79174032212100) (lf 3195149) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361715875) (lf 12214255623) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 1008928926440472734)) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 14362001432) (lf 3691405347) (lf 3691405347)) (lf 1053962173398221003) (lf 1612349146651181094)) (node (node (lf 120407194820755) (lf 3490135) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399027) (lf 126457259802696) (lf 34638710399027) (lf 34638710399027)) (lf 132506252353741) (lf 1957999)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 17248542897) (lf 1117012018962530504) (lf 136904835801273))) (node (node (node (lf 1679493) (lf 3227925) (lf 1679493) (lf 1679493)) (node (lf 7315365933) (lf 15435874311) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 117110136348821) (lf 3277117) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464594523139899412) (lf 15033172008) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906513101) (lf 128108608659657)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (lf 46734814781461) (lf 1080995317913796814)) (node (node (lf 125906229502117) (lf 1089543) (lf 125906229502117) (lf 125906229502117)) (lf 1153024871049330848) (lf 999920078253801626) (lf 208915598770236)))) (node (node (node (node (lf 1204359) (lf 17249050865) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 14362001413) (lf 127005875298467) (lf 127005875298467)) (lf 46734412128323) (lf 9298167940976408625308)) (node (node (lf 1695879) (lf 3391779) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 13422362641) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 6913024067)) (node (node (lf 963857191810515078) (lf 3375433) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437260579116744491030) (lf 102266795671606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040730831) (lf 62129722662957)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (node (lf 139100905971885) (lf 15705342052) (lf 139100905971885) (lf 139100905971885)) (lf 47834326425623) (lf 132507192074449))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 10920724719606218129416) (lf 16912449541) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111747322053) (lf 6376054815)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 16107044881) (lf 62125695672361) (lf 62125695672361)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 32437539397651) (lf 3244369) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136281) (lf 123157785346106) (lf 66524279136281) (lf 66524279136281)) (lf 101553310987325458780586000) (lf 132507057823949)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 12819292319) (lf 123709622509781) (lf 811059))) (node (node (node (lf 237573) (lf 3326221) (lf 237573) (lf 237573)) (node (lf 1053944579064430763) (lf 13422362631) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687948871) (lf 193520556818512)) (node (node (lf 46731190509587) (lf 3408183) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 15435874328) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 138551887888456) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609906966672) (lf 7584211023)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 17248526521) (lf 52232909905947) (lf 136904768684216))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 16107044871) (lf 11611234469) (lf 11611234469)) (lf 8486466154191170060422) (lf 123709890961617)) (node (node (lf 1237015) (lf 3244351) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 16107044904) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 14832607389) (lf 3342691) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (lf 1531270608053633044) (lf 1076488969238724782)) (node (node (lf 1026919682631049348) (lf 1089553) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 5570601027) (lf 123709890977949) (lf 17249050861)))) (node (node (node (node (lf 1597587) (lf 17249018081) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 15033171973) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55531042054213) (lf 6510338139)) (node (node (lf 927837191354318982) (lf 3309861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 14362001425) (lf 11879702695) (lf 11879702695)) (lf 128107668971721) (lf 59930162520133)) (node (node (lf 13745439023113) (lf 3490121) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 68726792429613)) (node (node (lf 14966579351) (lf 3285391) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148527) (lf 15705358438) (lf 34638576148527) (lf 34638576148527)) (lf 1540278906820018198) (lf 132507057856689))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 1342097980676988962) (lf 1105937) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 3422740499) (lf 3457325) (lf 3422740499) (lf 3422740499)) (node (lf 16174686383) (lf 16912449553) (lf 16174686383) (lf 16174686383)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 10404224882845128286226) (lf 3424597) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279021593) (lf 131953878499386) (lf 66524279021593) (lf 66524279021593)) (lf 114912858317001) (lf 139104127590605)) (node (node (lf 6644080675) (lf 3375481) (lf 6644080675) (lf 6644080675)) (lf 12819341497) (lf 136904298930391) (lf 3080313))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 3020251173) (lf 14362001415) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 46732801155093) (lf 3522871) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 16912449560) (lf 29140480991253) (lf 29140480991253)) (lf 7315497029) (lf 130857454854342)) (node (node (lf 2214830101) (lf 3277151) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455804051498) (lf 125358553464916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5704933443) (lf 13503521126143398363182)) (node (node (lf 55528894308389) (lf 3359103) (lf 55528894308389) (lf 55528894308389)) (lf 12416589985) (lf 1558295504352788506) (lf 2072795))) (node (node (node (lf 253959) (lf 3424537) (lf 253959) (lf 253959)) (node (lf 12685025453) (lf 16912449543) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 123709890896033)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366241058964) (lf 102266661453876) (lf 103366241058964) (lf 103366241058964)) (lf 6376005711) (lf 9150666052579048063176)) (node (node (lf 4228128799) (lf 3457381) (lf 4228128799) (lf 4228128799)) (node (lf 11658900734477227884572) (lf 126458467762266) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 121510599237781) (lf 62129856716849)) (node (node (lf 56627600613411) (lf 327685) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 123709890928845) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286739) (lf 210014103650366) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 12214902838) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 1187880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 9445746397716005191840)) (node (node (lf 84023517438318590189256710) (lf 3293509) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307680279) (lf 123157382692916) (lf 34638307680279) (lf 34638307680279)) (lf 6375989319) (lf 1117024664621449416)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (node (lf 103916399665325) (lf 125359358771296) (lf 103916399665325) (lf 103916399665325)) (lf 120960776315028) (lf 13577312605488510795824))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 15436128358) (lf 26940786647049) (lf 26940786647049)) (lf 97926681115943859833552900) (lf 6510338079)) (node (node (lf 663569) (lf 3326247) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 15033573472) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 1603340847750594596)) (node (node (lf 84626873552489231146975240) (lf 3260747) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 104465886920854) (lf 131953610063926) (lf 104465886920854) (lf 104465886920854)) (lf 53331750412361) (lf 139104396091627)) (node (node (lf 53328528777241) (lf 3441009) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228309039) (lf 16644915320) (lf 4228309039) (lf 4228309039)) (lf 119311441649815) (lf 9445818464107210014928))) (node (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 1105960) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 1008928926708973774)) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 12482723864) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 56631493189671)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 119860189937736) (lf 16711622837) (lf 16711622837)) (lf 132506252353743) (lf 9298240007368015970476)) (node (node (lf 87650737709102135901454371) (lf 3506553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819308705) (lf 136904298930377) (lf 141303956185305))) (node (node (node (lf 1679505) (lf 3522835) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 15033491552) (lf 7315267629) (lf 7315267629)) (lf 127008023060679) (lf 123710025212065)) (node (node (lf 99516339626131) (lf 3506491) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608782372) (lf 14227767336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480331) (lf 130857387475110)) (node (node (lf 12684861595) (lf 3440993) (lf 12684861595) (lf 12684861595)) (node (lf 12819325083) (lf 138552693194836) (lf 12819325083) (lf 12819325083)) (lf 6107586627) (lf 132507192058031)) (node (node (lf 99517413499043) (lf 3506559) (lf 99517413499043) (lf 99517413499043)) (lf 1153025970829459616) (lf 14832853147) (lf 138554170359994)))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 13422862408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 42336097181763) (lf 9298167940976811344028)) (node (node (lf 1695889) (lf 3211553) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 12215001142) (lf 7449485359) (lf 7449485359)) (lf 114912455614661) (lf 6913040483)) (node (node (lf 118209782145171) (lf 3227975) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835947542) (lf 131953475846196) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448523) (lf 1941613)) (node (node (lf 10805829783) (lf 3178861) (lf 10805829783) (lf 10805829783)) (node (lf 16980091061) (lf 136354475212896) (lf 16980091061) (lf 16980091061)) (lf 1761367) (lf 132507192107217))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 10920688686960707141640) (lf 16107217008) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747289283) (lf 6376087631)) (node (node (lf 1712273) (lf 3457321) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 15436226662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486237360290627659) (lf 130307766132933)) (node (node (lf 10330428900450345598984) (lf 3359055) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279136309) (lf 116560715481146) (lf 66524279136309) (lf 66524279136309)) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 15100813471) (lf 3359091) (lf 15100813471) (lf 15100813471)) (node (lf 12819325103) (lf 138555109113976) (lf 12819325103) (lf 12819325103)) (lf 118761685827734) (lf 9445818464106941382832))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 12214919222) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 1004422578034032798)) (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405331) (lf 14630469656) (lf 3691405331) (lf 3691405331)) (lf 1053962173263995074) (lf 1612345298024710182)) (node (node (lf 837756402579759250) (lf 3539287) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638710399019) (lf 15705112648) (lf 34638710399019) (lf 34638710399019)) (lf 132506252353737) (lf 7584211047)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (lf 17248542881) (lf 1117015867454570696) (lf 140754200363224))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (node (lf 90673421238059478307651620) (lf 15436144742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 810733704834072708) (lf 3309885) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464596172608667668) (lf 15301640232) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 14832378013) (lf 3195235) (lf 14832378013) (lf 14832378013)) (node (lf 33539064504349) (lf 126458199326806) (lf 33539064504349) (lf 33539064504349)) (lf 186922681647172) (lf 1080995317913796782)) (node (node (lf 810742502000967812) (lf 1106053) (lf 810742502000967812) (lf 810742502000967812)) (lf 1597507) (lf 123709890978005) (lf 25502392380)))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 14362386518) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021443) (lf 1826911)) (node (node (lf 1433759) (lf 3522851) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 13422960712) (lf 7449468967) (lf 7449468967)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 963870385950048390) (lf 3408201) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091751) (lf 109963377180726) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 68727060930637)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 52232641372183) (lf 132507191877809))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 16912523388) (lf 1400875) (lf 1400875)) (lf 125907840344261) (lf 105784551419033653416149022)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 16107315312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638497305) (lf 125356808634426) (lf 31339638497305) (lf 31339638497305)) (lf 101553901283135817486237712) (lf 132507057823917)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 119311441764553) (lf 679987))) (node (node (node (lf 368645) (lf 3162383) (lf 368645) (lf 368645)) (node (lf 1053944578930204834) (lf 13422878792) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 98530627489893313900199942) (lf 1585320401457250336)) (node (node (lf 46732801122323) (lf 3424567) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638579237) (lf 1916952) (lf 31339638579237) (lf 31339638579237)) (lf 7315497035) (lf 131407277777063)) (node (node (lf 2214830107) (lf 3490139) (lf 2214830107) (lf 2214830107)) (node (lf 34638576115739) (lf 117661971955796) (lf 34638576115739) (lf 34638576115739)) (lf 8855446076609772716176) (lf 7584210991)) (node (node (lf 55528894275619) (lf 3473789) (lf 55528894275619) (lf 55528894275619)) (lf 12685025441) (lf 1558297154224275530) (lf 1153058409375531192))) (node (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 16107233392) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 141302345474265)) (node (node (lf 30238247673875) (lf 3277119) (lf 30238247673875) (lf 30238247673875)) (node (lf 103366442524836) (lf 16643981352) (lf 103366442524836) (lf 103366442524836)) (lf 1695823) (lf 132506789388489)) (node (node (lf 8117414157133615939732) (lf 3375461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 1531270608053633044) (lf 1974385)) (node (node (lf 1368103) (lf 1187973) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 121510733455565) (lf 17249050845)))) (node (node (node (node (lf 1597603) (lf 17248952545) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 15033475168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 14362484822) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 18143619768329) (lf 3539273) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954168998) (lf 123157516910646) (lf 104465954168998) (lf 104465954168998)) (lf 16040714439) (lf 13429788193594314358828)) (node (node (lf 14966841503) (lf 3309935) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148511) (lf 131956831289446) (lf 34638576148511) (lf 34638576148511)) (lf 1540282755446259734) (lf 132507057660081))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 1342104577880981547) (lf 1187975) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8412634141899923931268) (lf 123710025162959)) (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 16912621692) (lf 16174686381) (lf 16174686381)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3473749) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11511308765289750265880) (lf 136351925076026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 123709085573325) (lf 139104127590573)) (node (node (lf 2886000675) (lf 3408249) (lf 2886000675) (lf 2886000675)) (lf 12819341489) (lf 136903762043081) (lf 25233924152))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (node (lf 4094009387) (lf 14362402902) (lf 4094009387) (lf 4094009387)) (lf 118210990497987) (lf 193520556703776)) (node (node (lf 46732801187861) (lf 3178809) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 12080021544) (lf 33538930286629) (lf 33538930286629)) (lf 12249124497688531386436) (lf 130857454854310)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (node (lf 11584834534455804051482) (lf 126458065109076) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704933395) (lf 132507192090855)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (lf 17248493745) (lf 12765570287405265141786) (lf 2072763))) (node (node (node (lf 385031) (lf 3473689) (lf 385031) (lf 385031)) (node (lf 15906250925) (lf 16912539772) (lf 15906250925) (lf 15906250925)) (lf 44535120453641) (lf 141302345441489)) (node (node (lf 47832447000599) (lf 3457347) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 1117024664621465828)) (node (node (lf 6375612447) (lf 3506533) (lf 6375612447) (lf 6375612447)) (node (lf 12685107381) (lf 15705260122) (lf 12685107381) (lf 12685107381)) (lf 119311307415701) (lf 62129722499121)) (node (node (lf 30239724216359) (lf 1089576) (lf 30239724216359) (lf 30239724216359)) (lf 5570650179) (lf 139103322218709) (lf 7449862207))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32064b688ce98ff245c63ec9d3127531ee638891498f32fac4664c77888e16ca63ac80318e726f4638c9df13b931be60b89bc98db2ff43e14c6b938231a64e189a698cf22e409f4c5f889e1b2a62dc68f0d51315648d88a393562712450c9bb114112c640883b7868a1f42148cc590fa108ee11d81f70242060407a805513e200a4012800113d20a4407f8a05096228c44518235115222ac421883913ba232462a8a09027a0edc443832709ee20a41cd885901120a5c4014c55984e31066328a00925f0b1417548a383ee281462f828b184e280402a89f1000227a4451808910b220a4443813d058a3174620835d1223210c47043b7876e0c9a451c4f70c5327cc4f58345064a0ed41d9809c8963048401480250962316a1dbc9f313d60ee41db809c89630a2c14880ff0242060402a89f1000600044f484b10112215c42c885b104a20a4416888d110e22843e2813f041e26f4421894513ba158402a89f1035618642cc86c9100112c60c08629096220c6421850d937a1f0a258c28b0302016402b805513e20014000892f128a310c09f888511162094418888d117e249c0d582b90ea212c4286462985160154001800113d2083c44f8829110e1f1409f89bd0ac218a4421894513ba0b962cc850910010a4611d81f70242060407a80550052009400089e905ca2814084887110e621d443b8825105220b4418888710b6228c488813d027e0a445188c271402319446488391156315411a4c65858a318e014802705d531861a287d298ab07dc6138a01058a27c44f4828b01123174620884318aa317e1cd83450649317615881a306d60dc451a834510220fb262ac2b1034623844ee835d06d60d1462a83ec98a3119c61b429193e200a401289e9052208040448c5118b708d461acc35115d314645f888d0f8a270441d896700ae01544f881ab0572186e30d852b0ca9243e37b85d58872129a148ca1503ee00ac0148025000a000c4f48a25041e0a44043828b141a116c11a835b89120c2662988b085cb285411d81f70242060407a83090616080c0ff8a2506b631445188c1f141a285402a89f100560094002800113d20b94044885910b620a44168887121e175409f42e58562068c01480271842245448b8843107223844ee88c918b60d741728a09140231541bf834707d9316e15881a30052009c1b58c5507da31661a382eb1401315e37587ce98ab206c51687551005314607a8181024207dc0ff8203144a28541488a0d18a227c40158025000a27a4044885b105a243c3e2845b138e1224629c83f123931460908c21123630d641e89c50f850a460158029004e0a4423389bf186e20e4508893b12f215d43d986a91869313e4638c4d908627744014c4b8b8a1f3a624c4550b32142c3654c479292270c4f14c3b868e30ce40d87d09853119c371435b942a28944f8802b0052009400289e9046a22bc458883d107e271448e8291141a3084244808908b60d6642d83559376243a148cc1f187d08ee0c0829104760d541ad81f7024203d402b805513e2000c00089e9185204fc1ac8a051866285461d8c41108625146218c2f811230bc42c4c45941a11442444c438ac218a422a8598988300a401388c7137a0b945008c27187f1f0c5184c3d868230aa61dc29100ae000c4f4820f185e227a619c29100ae000c00089e90b1e04244398c2f905222dc11e435980aa06040008291047630a409f835903ee048407a89f10056009c012800513d203fc1018a15144a30bc5188c330112216c416890f0f8a116c4df89c5107220f449d891b091228342338c37142230e62ad8574986f16dc2d74c3381fe28541018a25024203d43e289bd138a210c41e89dd1236308450684671866201261aca210dda1b8a619c6170c3616c42dd8a1c98631f0c5fdcbfb119130be50a8a2504760d644f8802b004a00144f48c1f141a30bc044885b105a243c2eac45b0912245448b88431072277449d88050056009c30b85d50ae330242b88a10985f015c02a89f10006308448a884313ba08f445a8825111a06ac30d8804984300ac0128c20985b156c5084c2b871e0fb2614c29100ae000c45cc88b106222e411e4c2786860c8a612c6ef184720643e74c21891213ec2464c1f88ce1bcc371423b80ae01540018001027a08ec4458c1d933a22e260dc2c506e20b9a60cc8c7182f277c4c14c15883a1aa2609c68f0d4d304638b871900c1303e0758586981b10ec2bf82fd071a302e1c58074981316e42d64c078d761ae4278873700e9301635d86b909e210f2600c51f1801300e156876501393006156809c97ff277c4544bfd92f22fee4e989be97f3040c0808bb897ef2b4406e8b0697eb23644c4c9ab13112fce066857297e3074435e4bef819a0baa5f6c4170d492fae41e897c97d303fc1874be7883a15ba5f2c20306192f8e5688be181fe03742cd857317bf2f5c4a24bdd907223241744bdb904e00325ecc0d70ae52f5e421893897ab07bc35e4bd3908625142cc4bc7801a077c5e34bd190b22f3e0308bcd905221325e5c82501ae208e411800c979300345e3c0611046272c4254bc5861a2f0e4de8bc193be234a5dfc3a110052ef623385aa977710745a44bb9840e08245dbc00d0112209c4e68858976b21640444bb38fd62ec641d89d48c3f26bc4ef89bc8a1b115430f852b0a19) (ReplayFast.packedGroup 6 0x27f2690c485141924be23386dc910f009c0128d20860724bc500400580aa060400089e906060c0408488731052221c09e805701ea28c4002839b06a233c450086571a7f0cdc4fe4d39900220b663889628caf00a4013802502620bbc02ccd2b10f500165188055030200044f48303060204244398829110e04fc09e8875105a216c4918a1500ae00ac0138d39065234fc3e985bd0b722874508855b0af224e449d8843107225444b28059000a18742eb865709f212b26a2c2a90139350e2bc8533127a197c6a0c83b12cd34fe4f889e9103a206c50e8a2d0c3a19644b1884313ba201c69ec7550eae022269dc9410fde20fc4ec4bd797ae277269cc02b004e0094098887b10fa20e441d88c91276259c6328a011a7215c42dc8579142134e640e8a1d0c3a1962697c6ef0f9d15c61a187d28607285402b8a050ae20c0c1858d2e9a6f220469ac83f138e1f02699c6250cba34c627f88009a5f00a40138025026221fc41e88af19cd34b61a387d29a57274c4644d238c2e30fe64b88008ae3015c0c080f5004e00942b88305026221e443f8881108620f441f89dd1236271c61f42918052009c1484d0b80560094685848d0a6628b261fcd23187d34a631c85ac9a47343c6918a0c98b300a40138c590fa5348e01580251a46201450e86170b7a16c422384889a4f245c4bcc9d312f1349639d80749a4701544f8800113d2201440186250c3a0a5c1a64d09986e119c684457180ae03d42b84d218f8204c468fc9c71a3b25b444045718ae20cc44fe45718056009c012813110f221ec4408843107220fc46989dd1276271c2b84d1b8f7e1d3c63a4d198df61f3a68bc9dd108622a46734d1588ce16c2689c30d0f6a1b4a688c4350b05343e0fb8c1f1a11343641d89c0910b272c4424d0b8dde3426512820313f9300e402850b100515c6402830d0f82185c3db857114610d36044813f10b208ee4e6888680af060407a81210476015c07f81a3180628741a6839b0c4220144ee884311523416014802519cd33fe3888c1286130c242464cf5886633ae25a840a869b28141a68ced14610d365028a1d069a1f044de884313ba01540008ceb027a221c41488f30c4220144008299075533ae6828a34869b0d3467e8a0119ea33a6014802719250d3602a89f10052009c00089e9102a1f0451689bd137e1884421883913ba2324402880105321d540448859196620a4500888705d60bbc1a6813c980728140d1805513e2000432881ab111a2094442813d027e33fc3158d09146220746018a35005233ac6748c1b1401300e0148027180628041628ceb05d534261cd8d078f8231cc4024c03902e27cc4f583b3076a0274011838f06820fb417b832304f607240f882c104361ccc2a386e918061e9a67fca050052009c67f8a31068a207467883e714020dac67582ee99ff33fc51a8a051a0b00a46598a011862306a681c7551001340642189dd100933fe5028029004e205c67e8a01058a324a67ec38f06820f9a675c029004a33aa67dc02b004e33ca67ac2c519e933a60158029004e00941a187d30b8628442ac857519d224ea67cc9c513121b3267bc43b00e933d63ef8a0899e715642ba4cf186860c82677c83d115d32c6217858284e31cfc03a405780ae0e6c07a8cb104e22814676c345064109c61cd823b0242068c0998029004e009418383a1141209c450082eb19d72324674c8391156339e11889fc84e30d1c1bf83e306d20bdc3f18271053633960e5825299c7185c4004cb1996228c2670c7c319bf1fbc66ec9bf19b7274c4e84cd9907227443f74cd7845627f266ac5bd199f20743e74cbf98e2231a02bca15196228c411d8121030203d402a800113d232fc502810910e221cc43a8825105220b444688bf110e216c09e8057027d2ffe2dc87d480af01544f88029004e00944fe8057144a06ac30e8ccf13e627ac4f88029004a27a46138cb3042e0ed404e84f708de02242d785b9142230e449c893b108620e44ee88ab10160a3c115405793fa015c4f88029004e00943608bff143a18746698a01058a0bac46388c9108620e44ee88ab101608ac3a7875b0571334e1a289eb0046309c65982a90436006c0e482f705f60e341e180f119a316e43e94bff8052009c01285bd17fe333e50082c505d633264648839115608c25ffc029004a0d0c3e98cc904622ffc4ee4c398056009c61c4cc99032200c3a78a2c998716e43e74cbf997e28044fe8cc3144a332418687b50f6e0d1c0158029004e009411888ab107224ec4bc85750d5228445108ccd8b72332e37587d4999300a40128cc791a6210c6544cc5868e1f42661c02b0052009c0128231115222ac421883911a6260c49d830d0f6a1edc3678575088e28442dc85ae998316fc3e74cbf8052009c16182eb061a32f65e088c699771d3c4bc86cd197320e44c24cb1847604846584cb78c3a201265ac6170b5932ce1a08320996332b44fe4caf8e9a200a656c029004a32ae61a82309147228c4574ca9915208c2653c6450b65329630b8804994720c446948d19082234211dc23b13f932862de8c22993f24ec64ec839193726fc3e04c99872201d264bcc730f81325663a87c099271f0c4df89d311920baa648c83f1281323e40887d2991b111c2d74c8b8d5232262ba897d92fa26ac49f4c878aea32161758c839282)) (q (ReplayFast.packedGroup 6 0x210c41c883d13ba24ec457891b190e200c402850b0efe28740d5888d104a256431b8c39142216d46b64c87805200941cd830b074228241bf83e90562335a41bc837142931761b582f690c30dfc17b4837804a009c0028a31066a1f044e3883f110204c44e2883d123626f442189dd01f603d402a89f1005627a441b8a1d0356207c4468a2d104a215c430880310020e9c0448cb50a0e13f42dd8d2090c327c44f48d3c906f0094013800514620cd43e089c7107e220409889c5107a246c45789bf107224ec4de884313ba03d4014877f100a0c2c673477f8056009c01286170ca615e450885ad0b6616dc2238d2086072584148c089106e2182002c0051a7e03d414880ff140a0014194812106061dfc42187d313ba311450e85c7141a170c5088cf1073600ac0128cfb127620e448b8d42988b343c678462986e20d7a181c3290052009c181862914022074408881b1a9e287451a8a2d1412188416283711a760bb450888c90b8a20e4506896511c314cc32e462999e20e6c6ab43039a7e0ca43ea89eb005600946788c2707360aa440e881b0786287451682f71a9607244ee821b10861bcc48a8d72800b009401380f5052203fc5028005068a353c5048303026218a44708a00923b156464348e1868a353c50482c50052009c01282eb118e2324421883911c222ac68281f713fa0c9411a839b18ba0d7a314c29101fe281407a80050c52345c1a287d1004a00a46598c2707360ecc0fb89fd046222c441f891d188a28943798d7714190c0e014802710f621fc41c883d119222bc6a683029af3158430c85d89aef00ac01288a91162210c41f89dd123a350e40285970911345e6308a048c5318a440e8a1c9a1f0e6c6a54629940a20441a28a351a9e18845048d0f0c522802687c029058a0dc460d88c7108623841af8cd387360c82314c029004a32cc613839b03ee345c4024291942a03d414881210c5234fc19487d118ee16fc50685b9142216f450e802b004e00942bc893b1072245c2468533145a1bbc4fe8cd30662281263bc3290fa518a631485bd0b7216fc50e8a11141a00ac013881b1a8628b262cc93b13a62592314c02b004e207440d8a1d145a18a45088579127620e44b28cb50cb118a6194802b004a30242d786170faa111c3148a0d0a66122432e8c419a822462314c6f313fa0cc419b8a0519a62802148ca1501ea18a462c85bd0b7216fc50e8a11141a31dc1cd8d0b1276250441c883f119e0a4450283451a9e33c46208a089a1700ac01385788523342c3e88291068e343a685c917115600a40128d0b19cd343e1618a0098ef16f450e85b9142216fc506802b004e00946878579127224ec421883913ba245c40286170ca631dc2424d0f8056009c0128d7698b318a450a80f51a5a28046308a050586343c41e88cd18b135de098887b1aeb20e449d85789a1f16bc223802b004a22bc48d8489141a31846828d0f1409342620284728c53285407a802b004e009431485bd0b7216fc50e8a11141a206c6ba8a2c8c5318a41cd8a1501ea00ac0148027004a204451a8d09142215e449d893d128220e441d883f10f622ac4ea88cf02621fbc0d1836b1aee0f8c158823513f935de0148027068a0d1c5028a01060e0baa684c81b145a207450e802b004a30242d78617088e34245068533090a246441d89670ca9342660485af0a3a111c30b84671a122892314ca1501ea00ac0138025103a204440d8a1d146a28b431485b90b7e28445068d758a6615e449d8839122e25942428d750ca918a60158027004a18a450685331aee28442bc893b1072245c4b284850caa111c30b85b09aef14cc0158025181216bc30b8447090a340448a4629805600a40138629142215e449e8941107620fc4ea88cf0fd61c4451086f90faa0d141a38a051402344e16182ea8c53302461b86170a3a119c512874f100a27744f18843107622a446b89870c52344c5024d758c2e31da6b9ca0d0a6612326b8c3430fa935be39a80749adb16b4459c6171a0d210642088b29ad71c943d54d098e9e20044ee89e3108620ec45489870c52281468486d08c5318a40fb8d049a2730dc2238d091a2535a63ac8800915b270c4564d679aba1fba443cc891829015e3128808800b015c002888714613596015802918b5358e21c86b69ac31ce439d816b00e9357e39a87b09a4b06c41adc7391a49001600280ff140a03d41ad839b19d935765d888ca9a7734ec67d4657976224f21adc0f500ae001407f8a050cae0ca46ab877f108627741ad8d3e9ab71d3c6a4c68f0d950d6e0c080f5184e33c42b881f707661f444fe8d5b144a1bcc5068181005600a401288051a92165c1ad822e9ab727f40fb8029004a311448e883f116235241174d598d1e1b3a3bfc3290efe34fe69f8a008eff25dc48a88a9005600a40128c2719e215c40fb83b30fa227f41178c45144a1bcc37586ef141a2884516848d0efe1ab2622c9eb0056009401186c10436006c0e482f705f60e3407885c51889355e40e8a1d0c4220146aac9dd1aa7210c4b186589aa31a3c3a786cc8caf0094013813110fe20f44578d4d1402195c43d8839119200a41a28d4f14120d4c1754d4f875a0c826a6c029004a309c0fb8ce69a9718844024d4980aa27c400089e9100a200c319862b051e0d32002c057000a221e4438d47867a) (q (ReplayFast.packedGroup 6 0x1fac3a6870f0f59235e3df87111bad1436286884313ba20141d08e8890772a3c2dc87cf11ae16bc223883b15561bd43758ab7155e2a1c3a782031002392c368483b90763a941a38a8a907727744f188431076273c4c387eb0e222adc3778a87155e1a3c6f348d78b721f3c1948a8f01ea235c5558e790df6397c55b8aaf0e221d3c3f58e571d53305c4e748d78dea1bac55b8aaf150e1d3c101880113c620ec46b898706221ed43664ea7811628fc06281129d4b0b0c19480ad015620141cd83e906d62a1c3f781dd13b623441734e8d811e022c7464ea38f023a864ee8e9f93be268a74ec33515053a6e68b87ee9d331fac74bcd1710013a3e6eb87be9d0f39ec55f8e8f1576185c74386651b6e0ca41a08a8b0f7e26fc41c89d11d0b1fbc7428371152536de05680ab1d2e277442189cf1b6e1fba74bc0ad01563a56402839b07d53a1e047808b1d0d3a4e3a78e919b162002747ce35011e022c2dc83450fa63a363328e869d170eb45494e899d0a2a4a743c5e30c953a163f18ab29d071964740c7ef1cff336c4b24e7d868a1f5273dce35011e022c2fc85ff0c9539e60458a3f00ce27dc089801d018a10fc2c44c8d81ea323273bc1330bb123264b28967107220ec464891905d6123473ac0cd1cdd20f64d4883d12d21952739c12d01ea16ba738c0eb05f939be20685889cdb07746094e6b908626f43de4e69815e02b440686ef0f5d399e11087829ccb1c3c352435986b20222731ce531cc335043de4e5f815e02a472ec4670de616fc2524e5b8b7e1f5272cc0dd05d5395e37c8aab150e1a3c72ac2030d99394e29986549973080c3dc86cd197226c2728c30d1c9f278c726c9c311ad392e4f18e499386261a723c1dd05ce31e460a4e3595661f6c71a4e458fb62aca721c3a11015390606e8e3f993e15ca71ec33b150538ee3ef8a92987b02b4055808d011630f41dd83e89c731c9c5594e3780c627dc08780f0987b02b40558c3c9c6b389c03380630c2a18e43094e3388a238c62998599128a210c4b186549c5f25344b688da9c5b251c4e989b09c57080c5434e298ab2114420e859917be15ba713c08f0116178c3274d419a822702712c36b0fdd388e17588cf107f20fc4a08e0a995b32b47054e2183ba0bba70fc1dd18b5354e6a989449c3b0cf43e14e1b990e26f270cc0cd01ba0be45454e1781fe166a69acd351299385649c80ff108625142cd4e0f9c1e0ba2709c36b05cd38462ac856e9c1f321c4634e0d868a2a3a705c5590ae538260d2865c9b27364c3534e0797fa1a9a30fc7b90c3e1f0a702c2150dcd380e10a86e29c03309c5474dff8c4220026fec0ff150537ee165830e97632ec44bd4df986d637de1a182f69beb14cc3c04df38a661e2a6f8c39b07420fa41c28a929bdf0d041f64ded88361a926f5c413089212226f4c5631045379e10186ce9bcb15742af8bc89bc704bc469c8d313be21e26f0c0cd05f5377e51d89f3013e034406d8bc898d331a443e4ddd8e9a1b725edc59d08fa04b2413c9cd104d20a6414841717b52f465e880889bb703fc2ce4dd981b20ba2679c0dd19e5212e42580609baf2ecc4e04dd58ab2374e06e85729ba30cf45434825883a1a92411c8251045373e22885989b9b1ef406e8dcb938e32442b94dc981ba0ba26e3c41d0d4a37164be856e9b8702243ae885f12be267a6e0c0dd03ba0cdc1754dbf939624826dec40709c6110a6ddc7ef139e210c4ee8bbe9b730bac17683291b6f0dac1f64d5f8a9a357a64cc393193136d627684e90d6d36ce3b382130dbd36c60d886050d0d36062378d809b5f05142f64dad89de10f26d5c46d1b561b742d987670eca044404e4dab803e11b436e86e30ece08626d4cb870b7a2db26d3cda7169216f45a24da78b7e171c5b54da589de110a6d1c7670f5d368619b8d9f808a04c26cec18f03360fa26cdc38f05f1366623286dc9b2f18fc3414d9583ee08c26c9cbfd0f7936463d882a10f4d363e4df87bc9b1b0f6c17b4d8b93c6362668687bc9b0f26ac48d4d858e9a360e63a87bc9b031d9436e4d7f864e35f61cd88049af71c3c35b4d77880a160a6b9c1f70dcd35b664f8cfa9aaf08541914d4d8c3219626a1c3a11a9534fe63e89be8dcb07dc3724d3d83ee1b7a69dc4390b1134de0fb83229a630ca43e84d218fd6345e63889ce9a1f210c4c186ce9a0b18846a58ce7988e166266bc9c3129132b65ef8598990f277c4a249f197ae200247bc00113f122be60b897691031bbc37a800591022892000c0051462351c00048819aca288202ac089075621744ce88f68003000407f8a05000a28c407e80f5004e00943e089bf138e20e441f88c9110204c402a8c87140101563e089c5107a22bc4de884313ba01544f88029004a27a4659834107360c8c40288031a9607dc31981ab111a209442b8089051e335a41bc4510d95000607a80051462000441b8a05067632744648c8798ca28241d6832713fa07dc6564837800a28c419d877f8052009c1618c92800300145188d47000a28c441b8a0501ea280450a8cb3073601544f88027004a00044f487c1137a26fc4e289c7108620e441e883f13ba24ec48d8881100a04c40c4877f021206ac438c871139622324acc4fd1a6120de5008837004a009c0028a31066a285407a80fb1a6e04c40d1805513e21f044de89bf138a) (ReplayFast.packedGroup 6 0x15343444f9d8e521cac03a485790ae02227aac4511ea93e6e245848d07e2109a7ccc3790fdd3e5e14c829706193e561d48f938c4e20127c8c0d906f20ba2429c06112be214a7c7c62b0ac216627c6c7b30d493e2e38786bc9f131ea427687ae9f0f14cc7518dfe93531e2c32e89a9135625a27c2c2c301fe0cb41888e2f0b3d3e0e66d89469233270c48c848a9f03111c2d54f7f83620fa27bec68f16b9209e413800c920f257c4834f7b81ea111c2d84f79856e2f360308bcd118124164dd89049eef1d3c6ff4903939a240a4a4c9c31292166a7bac74d1ee7111c36e4f719d421e0a7b7c0ff15953db66238e169ed7345c3f649d193a627443f64f69840e1a5c3664f6789ce1d1a748c61d1d213d9621686b69ec70dfc1f34f618c2e16aa7aec4471eb93d7e0c6816303653d567aa86ca9ebb149424f4e9f86d61fb24c1ce9f13053d6e23485aa9eb3130c2054f578ac22d627aac7b30b393d4e3f18b609ea3207c2a787ae9e9f1e0c3f68f4d99b626927a5c4370d6d3d260fb80f5064935be387878a8e871cdc6b747418e8201cc3a1490b9396242a7a3c2cb07420d7a7a2c215064d3d0e038806f0e893d0623286e29e7f066c0cf8c089e77114479d87bc9e7b1f0479dce1b0b3d3bc64ea89671de21fba777c3a90c6a20124c3ceef130d3ce65fd82e69e6f182430380749e6b180c302807487ab0f541e1831e9e671efc63786ce9e630bec17b817101e130166028f2f80661aea796c4ed0aa1371e3478dc6936326c43dc4f2b88f61952794cc7f0911349e69384889a8b01046a24f27805e00cc2c44f25965e2cb45998f238ab62f9a790c5bf1a313c7e16282c316293c762dc85869e2f077478b8e6c9e37066c2d94f198d1e2e7242bc9cb10ad3c5e63c82e69e2b101c2654e2d8f7238b42cc4f138de23a924ccc9cb133139ae044810510ba267443b49459cd62512788c2c505cd3c3e2b78f0d92fa1aa2785cedb0b313c2637d8e389e0f07dc3674bb38d4a25ee5d9897a9d1b02bc054844708a23a3241fc0dd107e2762782c725156535ae05780ad0ebe35aa769c5c51da53c0e388841d0fd6195c2b7493d938624f22cbc59709153c063f58bb10d4d3bfe4e1897a90fb270c43e4eed9dda279277ec81b1a5d3bee40d8d2c9df31bd43ea4ea98e22356c75487ea9def275477ac9c312313bce2db8bbc9de3057c32c4eef9386278c40148dd91fa2372776c9890d953bae00e846d022616ca774c41d0af13b9e4218ee58fc22aca771c1dd05d53b862288edf8b321b2c76dc989129538e605780a9147e023c25284a7085611da418c83113053836639880090873914421491b815a02ac1cd891b1c1a0faa6f8c0af015a38e248dc0ad015637c2421c8430a1a02bc055806300ce18443458edb12362aac421806300ce184428680af01561a2c40f8ab7157e3b5e388893a9d6b1fac76a89d49d4b02bc056870f1d6a1eaa74ecd0d0f89270640f8ab69237210c722806300ce18443098abf1dae143476f8abb12362704545491b8a1a246c55d80af01561a2c55f85ab0b5a0234032808f103e1dcc74e801f08121ef44df8ab313a61f8c4e882510fd61c3c3864e9d93ee28fc0478473087216240758ea5150e0084541834103d60cf4742c2f71c7b1efc1b58cde92372aec05780ab0d162afc2d585ad088e119c2368a971382246c54549c19d0a27544e189c11c7a1f0248dcabb150e27dc51f8ee11236043c010821503d60c7c1e182f692372a3c7528e9d0b121efc2068a83138a01144d5891a9dc30ca41a087bf1d4a2a0c4e28589008a26ac206891b9236122276fc0af015620743454edd8dd61b7a76bc50d015e210c055806300ce3914308868b1dae3b6e40e8aba9db31f8c5494ed7953e39145518abf0ac218ac3de8ab3137e27044e989c313a2254c4f187ef0bb220143f1835115253b564e189490b313b4e37c85d49da315846e74ecf881a3b2a2eac0af01521752757c0af015a3aba766c9ab13513b2e3de8d3f0add3b263768d629d8f1bdc6b14eb78e6602bc056880d19031bd43d8484380c6019c75b8843153e16d476349419282320417448439d6e018c03388431576170c763ce450c253b163968ab29d871d3c2288ec199ce200275fce2f061d30ae05680ab068e30aa75ec6f70f613a5618586d098230c3c5fc830c90b7216c0444843954618ac421493b9bae1ef242cc4510b39213666e87bc90873adc55185610cee28ec04f89f31d2a1f044df89c1137a274c4e189df127627444a989e3128a175c2ec8801100a16642cd82990a12061c1fc808910b2273442689231d7a2a6c2ff8abf10861fac3f78ab702b6304275ec56f1d7713542564eb98dd21ada74aceb70cee0ca405680ab1d72270c4f18e949d7327043de4921939624842564eb780c6019c72286109c731d3471c87ac9cd339a475ac75f15653ace3a687ac9d630cec3e04eaf8e661eb2756ce4f061d3aae4b3865e92d725b44b54ea5811628fc07581129d1b127c54b4e8781ea167a73dc5611c2d359e6b382e69cf3273c3f74e35865237f41874e278e1e1ae26dbc3710fdd32766438962907732744e84839907227443f5450d9c4e14347468e7b157e185c6db450d9d1a3a1c5478e7b157e38d430b83291076143455d49dd8e9e2002421c0af015a1efc4de89bf108620e44ee89d11002)))) (q (q (ReplayFast.packedGroup 6 0x10042698bb52017248c25650078f8226fc69582c5137a271c4b58c87138a33bc0ee82e706d60f9c1f281a3056208b40fb832501ea401c5ac8b57201315842cd50078cb22de45b5855b0b353ffe7ff900593c63434801c7c120034004199833915f5400656f832f15c13ffe7e6880516322c6c5708afb16422c742ac8339058a07743e089bf1a5625441738ffd86a217627fccff916f23fee3158b6a9ff318743108b689fef0b2c1864ff58b1210142d74ff38a2614742524ff194622e3c53c8ab917562b6c32c8655034e06947f7c5310a562f427f6c0ed071a0be27f5c0ff0b3d3fa67f48ae1067a2b127f4c33506662b027f3c33d008a08d27f2c19303653f8e3a180751fc310ec35e4fdf854e0aac0e74fdd84261b9a7edc6f10db93f6628e851908153f5e021803f0b5d3f565638fcd15893f4e7e78b3a9fa3147423b4fcf9f9a2c9253bca7717493cbe0188f2e9f9b0e844024fcb8a6601142454fc98c8e14843258097033a1dcc36a85ae9f8f025c3264649806200bc17d46478c9202643234fc5812a02443264fc3833a04527e0ce2f062129fe21a849e94f710ac24f4a778e222e52539caf7167e2c4452b8b9894df2c845218afa94d72b3c07f8b1c94cf298c308858294c716240b9858294bf043c1904a3d803628f252dcdb70fd61c445844a5786e21c445218d5d0fd9294e038814e949f010c02086e694971a3c10189530d9e291e2ca8310939b072c4e64a4383ba306a51fce4919ae11442cc859f0f6603d436781f704060c945934a3d81d627de17d82f9050207c24f7c43f0b0527ae2e286f30fa9131e263840a93bf17144e9c6f90fa9273613a81ee9397076c6094021945e00824e1ca17138526ee50989ba9373281c4dc49b7946e26da4daca1f136926ce51989b2936328ac4d849af941e26ba4d5ca03135526764fd899c9323289c4c84975944625d24b9c9ff12e525c6505897092df286c4b7409d93ee02724b6c9f712d9257e4fa895e807b00b401e48fb804623ea026c02d009901260508048808f0284023404b8142012a024c0350091011e01a8046809700d4025409d93de027200cc0190139005e00b809c802b005404e402194ee00824e1ca5f004126ee52d80209373293c01049b794fe00824daca67004126ce53d8020936329cc01049af94ae00824d5ca4b004126765218020932329bc010497594d600824b9ca47004125c6529802092df298c010496d947e00824afca3d0041024e049802081230244010404380860082020c041004100f601e802091f727ac0104095812a008201fc03f0041018647d8060801b23ec00648a791f6229a044c95f011120ce4af883290a326744284835933a20d2417c99d105d249e4ce8926912726ec449482b937620aa44dc9bb113521d64dd887490db26ec43648499376212234cc9cd0d31255e4e689909247273449148b7939a22da44cc9cd113121ae4e6886a91e3272c47848b5939622d247fc9c311fd254e4e989b0838f274c0e340c393a6030a4a8c9d312a5238e4e988e2917b277c45e485f93be217a47ec9df12a1218e47e886290bb23f442e48e991fa23a2441c8fd110521964b6886490ab25b442a494d92da255a496c96d1299137e4d584de880726ac201426f935609ba3dcc9b90f7124ae4db87b891ff26cc3dc48bd935e1ee244bc9b50f711a664b78698912b25d434c489392e21a62433c9730d31137e49584de90cb24b426f440391fe100a137c8bd04dd071e44a81c690c7225c0e3485f9126071a061c8630185217643380c290ab2194061408990be0222428c85d0111018642a8060909f213c030483590a20182006c835001920ce419800c905f20bc006482b90560032606c03318193c063888f009b5700646d54bf9806e2fe25dcc03917713bae00c8eea9e671a3c7994c3d871e30f2784c5c51e113d063768f409b63205c6d8477f865e1dfa083c037020d0ae605282b88353028c0d441ab814606aa071c02701c5039601380e4856f029415b41e5805207920f0c02903c1078e01481e2821300dc0844105806e0412106c0390419082e01c820a841f00e410744578076115a22dc03b08b5116601d8458884700ac211442180561082213c02b084d109601584248a6b029c29a4049804a0122023c025008d14e605385388a6f029c29b453b814e14ea025c0250095038601380e09f7f1be472d4fbd868e2182615c81118553cb60578f2c9ad71ba46b54d09808634226d6c0331b5936960198da488ef010c23b4471808611c223ac04308e911ce0218472888300cc2204557815e155a2a8c0af0aa1155605785548aa702bc2a940ef805e03ba078c02f01e10b0605682c0809b00f402641b3815606ca600c0431801044e01f8112822b00fc08a4119807e046208bc03f022d0876020821c8433010410c443d806610f2079c02f01e507d601881f4843f010410f421b8082086a221c033088510fe019843e888b00cc22241f1806207c20f9c03103e507be01881ee9ebf02ac7af4f1589c63c526dec0331b793eee23786e69f7317343414fb79d42200a393c72716c13ed63d485150f613ece1cd88029f630cb45f449d193a21f027d7c3a710053eb664b8dfe9197270c4654fab82c60f9a7d4c6211f093e9e4cf875c9f4b10b42054fa3886e1afa4e8c9d1137d3e862b08b569f3f) (ReplayFast.packedGroup 6 0x254a80acaeb1706404680887c09e4b3fe45978a0914a22cdc57e8b331662201481f855b13c631f44a88cd71e4a384470585d90bae11e420b80df01ae409a7ffd03d1ff23ffc5b68ae916d22c0c40281dd0ab6408c4f04fffa03e15647ff8a2114d22e1c58482c5100a278c4f089e7127a335c47f895112d615bc705859907fa175c32a84d508f6035c81d4fff8ab23ffc5008a49100a278c4f0893d19ae25442b78e0b0b32166c2eb841d083e105c05990409fff2014162855913c6278449e8cd711fe254461c85990bae140481248719ffe3fe44388b35165e28245288a91166e2bf45998b310ab640fc63e89511e4a15bc70585d90bae11e420b80df01ae409c4968c8713ce258c40288010cb205f42828299202a04f2813c5990b36409c0c08953027a0b1c4158888a07f2cbc59a8b330ab62a44528894712ca27842cc859b0caa1964402880109f605ec14c829110a2244c49b888b208617644aa893d1e4a15bc81f8479083e1d3c29b504382f602ec0ab813ca07f2cbc599855b1e4a15bc23c841708b121c67fc887116022c245008a4915122c14581855b207e31f44a8856f0bb2175c20e841f082e04e409d90410b3224b44f3880510020e8c1ab8505176a254c3498826a0831404813895305a24032813c68f0d26409a81fcb011606156c4a389e10b363f3407a8ced15f521c6438903d96ce40de3ed8b60a02f140481384ad0836135c3564871858a3fe44388a2115de29a45548b8716da2dec2b0901718fa25444a9856f1c1617642eb83f701ba035c09c84d5206e1664819903b8a0240e621189011216208c34b8458a06f24b464389e712c6201481ac3a3203140ce2cc859b0a0211ec32a896318e220147e69031874639aa817c87510b5405e2b08aa914d222ac4a3896513c2166c32c88051f9a03d40d1817b07462c8480c834507d60cdc08f8325056234c60fb823290e30b147fc901f0ab621c454289fd148a40bc63e89530ade1a3c20e86a115e22b9480b86f31a6140be574855b128e27842cd8fcd01ea33b4570502d9f9a3ff64a989e090e33fe47fe887120532e44810c7db171521c62ad82c52052251c4b285990b36195432c84fb11ee05ec810832b066e21c42ec8955127a409447f487182f604dc09d81a910e20412810c0a709f600ec0ee855b205a1a4434990251272250c47e88d10bb2175c78881370276134c81050258d261a44347803b0ade382c20e80d7204940b605381dd0ab60b1447f892b0f72255464888d10bb2175c7058f11026e134c06e836d205706a441a8890a053156c1628c7d12a2254c61c856f1c1617642eb868f0d221a4c20e841f01be037406b8139204e166464389630caa196427c8927835212b44938890a04f00ec280902588b200344894ffd83ba156c50b8b77153e2a7452e8b6b204625944f08fcd100a2c6c1d283a3068a406419b8ffca047297454e8a15058a31f44a990170ade1a3c194841d16de2d1437987d0a03f2e1480dc7db16fd405e1628c7d1a56254c1758f110d221a4c06f80d706da208c4259013883e15ba806c4ad200f20ac4924fff9ff23ffc5b28a31171e2bdc53c8b9917062cfc5d78b751622156c162900713c627844f3893d11fe25444b5901f1c15401e59f82c503ba2ae453c8abb146628c480d832915b6388e06e8e229fff3fe47ff8b35165e29445488afd16662cc42ad87bd1d2226fc4de89c718fa25446438c7112d6382c2ec85d70b36201432a80df01ae405a7ffcff91ffe401c19487c1137e26f44e38c7d1a5625446438c7112d6201440083a5074640341628c6520462bb45778ae7150a29145748aeb0ac2404a811c8011a5631f48118b5d153229645ac8b57159607742b0859905d6254c28480cf201f1a448075023a046037417581dd1c162db2811ca4115022b4480c8acea0430db45e45007a00e2d945188a3315762e3c57b8a7915722e645c18b3f175e2dd4588855b058a406c4f189e113ce24f447f895112d615cc80fc6910d26176432c80b502b203744118139203b22340d4501b858a156c0ee880510020e941d18ffd066e40644b38965127a335c47f89510ae6166434886930bb202d42848bb6a033156c32a865912b2214444881a902ae05742ec8573127a25527fec8052032259c4b288cb12a23ff47885019900a0e8c1d282c50caa19644ac81a3176a0f9c491836b19323c4426888c711fa22f42eb86910959401e8038b35165e29445488b331662156c3de8e91137e26f44e38c7d12a2321c638896b0ae617642eb859b100a195432c815d016a405e0c0813d09f20a6480ac23b1769401e803901115da2bbc5738adf15d22bac16285611b1629144fe8a85100a0e941d187bd202726fc4e38c7d12a2254c4b585730bb2175c34886930caa02d427c8bb6a0230ce45808b07160a156c3de8e91137e26f44e38c7d12a2321c638896b0bb2201409c83a32019401e3e089bf137a271c63e8d2b12a2321c638896b100a20041d283a3201a0b14632900715de2b9c5428a4515d22bac2b085990bae166c4a985090ade15cc1f980b3201f1a4c5db500d96022c1c5248a89160a2c0c2ad85990ae619642ec859b0a12057405a811b176a21ac07050078f8226f4638880507460e9440089c712d6321c4df8951058a401c5348aa9170e2db45bd85610b32254c2eb85090caa)) (q (ReplayFast.packedGroup 6 0x1b7c223846f216a42dc83b907f208214cc10a87bd138a361c241840d21771aec35b90b9850607ba85bc7330f4d42d66da8550a16720043a68a27155e38c439987a70f520afc841cf371b6a420a83cd0750dd21bb483c50b193c634343de905ca15f160c3fe843b193142b61b681d905cd42ae11a8233036e083a83cd0770fb62e9c7318b4ea04321a42dc87cf0fa61bac8108b8517222c4c57c8ba30c3a42541a28b2aa04341e480d861d204141e683c904ca15315a42b38139176d429e3758b9ca0f316e43e786eb0dea1f4c71889e712d61f6c83c8aed171242541a28b1ea0f31be437a90339d6e195280ac345162d3ade5d28533169d38c683c880090d33fe4434869b1d6e38c45b38b8517222c4c53e8abd146a2ddc57c8559058a40544028fcd074a0e8c5959033175e0ce43e089bf138e31f44b5857301ba4062819d033076d40562ac89e313ce24f466b901511fd40d67e68fff876e2caa718ce311ff23ffc5ab8b7515d22a7452e8b6916062dac2ad83390f8226fc4de89c718fa2544638896b0ae6176440280dd027240d27ffc7db161a3fe47188ffea14b31642b750a397a626f2850c96b0ca93ffe80d9021058a1a6c2b08fff100a0e941d187db16c229c455890a1174d3ffe2b089e313ce24f466b8d0d11fe25ac2cc859b0f7a00ec47b8fff16c942863de89c71b9a25ac80c4e319c624162830c74f1a7334e47294e319ff238c43ed90611619427e7e683b715f541863ed8b7f20c22e2a846cfcd076e2c7a83ec40d03a21aea830c7db1ff241845799095076e2c92830c5611ff20d2c84f847920c2251c4968c7d13ce3f341db8fd51ba62c62830c69b20c2158416285990b36111c47b90730dc61d34155880113c623fc1fe907d076e086283ec2ab00763cbc00f81b5039241f435c88270e5a1ccc486877109ee1162830c561144a41848468ce6a13f17243e7509b8432007c0e48c04a11b00ec1628b5f213641867e683b7164538c637a86f920c22c04583908d161e2bfc2ac8e30a0c31be437586f520c22d645a38b8116fa1564761509d988e2002830c6f90dd61bd42b09033171a2e247618b48a067158416286f90dea1a6c81990610b32166c47b909ca0c3251c4968c7d13ce20043a790611ba62d8a84ec561007611445a18b510e9e200484dc9e313ce24f447f896b1ffd41864968c8713ce258c4028801204e0e941d1874f16c629d480c50338ac21bac37a8b5f21122e7c5568a6d1ca6259c4b2893d19ae25442b9856f0bb2175c06e80d7027240ca75bc8691ff2418475b8b8516ee158484983b7165642667e689e319ae425e70b8adca12b3f341d0832b0406423a849c6f50dd61be45d68ba321233b0c5aa508f9c9e3fda846c6eb0df22c2c2288afe9d6f3adc810508b87422f92844c6eb0df22d3275bcff920b23adc80d508787420c3a842c51f08e1420670b8b26a0fb02c408080f9008208545624eb78ac241f483b87331d6e1bd435b8f2f08764204697857b210732643fe50818dea1ccc35b84390866103483a8475210211442cc894b125a361c4f38483100214943a687a6a0fb158483e89e313ce335c4b58599088e394c840d07f0b8a3b4c21c86f9009a128a83fc7db169d41f6402880120821d3c83a907b8dd60eda83cd0750e9e41de3ed8ba4a0eb1f6c5ce50738dd61b72836c6f50d714186434869b1ff241845c28b9116262ebc5bb8af90ac20b1419c87c1137e26f4695895112a631c481d5061a0c24132831c1d91095418682c90071ff2418c83689e31a1a4182838c433081541b683689511a561a6c82e901b204240ee19c880507460e9440087b30f8226f44e38c8712d616642cd902700760ff436185092076216c0e98892a0df254c6c7506d937e4182434c86920d721c45cd506985661e22438c7db172921a61a5886910e1418e831901aa0cf0e94832c3a317a1418e1628561117a26f483187bd15ed418e1628561117a26f4830d05d20bf0ce43e0505d8fb62e9a434cff910d2416e5bb90598fb62dc282bc11b0cb121a6434901ea0ab2f3415c50538dde1f42434d02910d241468268b12a09f03d4190504d8fb62c32825c13b179121a6434904995f2401e3ed8af290d30b142b081dd10d2352c4f188ff0d261a44347856113c6278477f8cd712a216642cd85d90bae00ec47b813b200e405a823c7db15ad21a60ee82c50ac221a445e892b12a638b44b188c7125a25344f0903b0b354116436884ea077061c813803b0746200428488511122176432c813720753e9e15881a307d521a6349869103ba0b142b0856b1f4e34ac4a885d9026e04ec1a882ed1e22009c19b80e310d2290441150438a66122a820c3a1207f1f6c592503b86a206a419b8f109f4f1a443478561128e25944f085990b36061c813865509f600ec1d1880106b202247298fa6a0731bcc3e7435980760e8c400850906b21162813c0a701461972792c3450fa61f442e28b4908a21bbc5c4487190e20e6c7924aa39546006400a801712dd40564b585991fff3ffc32a50118846248649089009fff0ff427d85730ade035c23d84d920713c967fc8f251ffe20144f189e1127a335c6869015207640fc2b085990b36409c573901116c9409e4a88c390ae6175c2b780b307f2135420e9026a07f2dd48088ae8a0772e648088aeea04f00ec8205023858a) (q (ReplayFast.packedGroup 6 0x45ce8b9917d95ee36dc4ea8d0d1d622b028b9d173171e45ee19c91798f8245de4df917599b636da8b9d16b22e30ce48b7c33715b545b632c88010caa068c27f83e707d6215c13e888d073205540d4516b9b6e27644b589cf18e2275468688cb127a0e8c1d282c506e23c4488990ad18c60ba40e980d70f8229e455c9169a28e44863129120a2cf3fbc32a5165961e1d3c585516390ae2ed48a88e3f0ade107c20b884b01aa209a8b0c6f1125d457e3478c14a2bb215c5da915d22a238fa8aec0db01a2212c20a8826a2b7248c5da515988ce1b9a414d157117a1aa41688828a2af1a4c3488826a2ab188488b51539ba645462ae855f104d453e4678c91119a2fac89a514da0e611b4602514b8dea1bac5d68ba3211f1d3c101908f100545260fd914790ae216c4158415109545160e68250a0630e94818514391aa27841878805196b03d465a512d8f8226fc69590ad2226271c4b589bd18e2074c897912d074a0e8c3ff822aa28322f44bb86a6a27f0cec560513da25608542d98643221544ae10a846f2215448e20e85748457448c0d48658837f0b143e089bf1a560bac06e80d7215a444c63189c712d626f463889c519de238c40188050c4e1894899912b10ae2ed4422888d117e212c11d81a9027e197c1b1852d0a6206fc02482b9045544ee4248048a27300d401c8230a26f02840528234a26b10742b787b3182944ce1478297045944ae3e089bf18fa44aa897c7c1137a31c440286250c4e200c4df8d2b2226238c63e81d300520b14817912f0aba15bc898c3f712a544be417882b1116216c09f829306c544a60eb87c1137e34ac88988e3058a40bc89782e3225144be3e089bf18fa38fc2bc90d1083e212a896c7c1137e34ac88989bd18e231f440088030c4e18941d1912b90ae216c4258415105640be2af80d71c7d10562ae84150add041e1878f97205e041a894c35f21d60d72893c56f224b103435e5123911a215c890c9590ca9447e20e86aca23b16fc81c511b8df21f3a88cc7830f020acc7f751178ab2166a88ac55911fd444e162836f01be0ba2434c86922231f7487a510f8e9a3f9c022828f04622ed40fb8bcf0dce106c2968447090d44360c983e8a217006400a8040a2130ba40ac835ea20f01141195105824608ca881cd73046144067798ba2a1731aec35b81c9217143fe11d88b7047a0d8405a813ea1fb1c9487b50fb8e621af287cc045091943de37486b8a1eb1f845d450f38e2614c43c050c983ba1a3c736875b219143c60ee8c311e2143be0ee86aca06b200481a86f50dd643b65d6874f174543ae149834c90d321a482850e98d2a1a5c5db50658ab61f044df89bd18fa2544638856f0bb2175c4028801027213542829064a1cf1d7c36e486990d240a2846d08d1002439637586f5219f2e243a78b8c90d321a48679048a1b30ce4856c2c52159434e175856d8f6615b435450cfa19e2d9c5c2861d21a6201486b8adca1a7156c4f1893d1ba62b72867d0cf21a64362871c74f177d43861fb8422a1bf04b4441898ca1bb074c0ec8de4a1b7361c43f4c7998f20baa86cd01b100a40dc82390d78ab60b1419b80dd1ba624e44a188fd11a217641a882e8a1ab0cdc642c0dd190a374a869c61d2035433e867901aa1a315742af8822a19f278c49e90370ab6374c82350cd8f9e31845698ac50dd6425456a50c78fb629c285ece5315b1420e06e8ac090d321a48144e318c2e03d4604486990d24142464c569105521a6718886920922324835908303ba0ce416287bf137e34ac17389c712d634744de8c71138a33bc4028fcd07360e941d18351217a2e1486390c0a19707743478e6d1ad243263548bb509ba2f3a863c339058a0b9c1b585b715ba2d547f382b107d2068c32c50c192a239d43d985d8a17b077419c8d2b05ce0dac175858f217a16dc813907f208e01147f380cf04620ac401c83e9034634cc097885b10ea042285ec9511cea1ecc2ec901aa0831c8c0308996919341ac84181dd058a42f48208baf174616e481c8d2f0fa62d545d6832915ba14cc02288c90ca9410682e907503ba0b142dc8cc3207234bc3e990c120814316022885b091612341aa90c387e2116a860c3290b7234ac17580cd1e3a1624303843f003e10147fa85ab033a3f2432586e701360c6c10c50bda12a42f45d78b2b217f16e463050bda0ba1a3c0ee82c50b721f4c1948e75208327844028345208142ce5568a6d17a142c60ee8e7592f234ac3548e7505d538c68148e312107187480f50798ace254a831c1a90cbd408610081fd176d38c6814902110d238c45898a7d157a2be45d7833920f22e8c3df89c5137a271c6778c7112d620144008d69074a0e8c3a6874f10ae2eb45d487251d8e1c9451a8abd16aa2b7432a85250a5a1eb4158865920c63f9a83cd079192e20043a6892f0dba1b7c5aa844708de07dc85a87bd138a33bc6c38add008a122c119853305621ebc5d650798dd21bb45d68e6316a938c68269079216642c436088011c621d343998eaf0f4e1ea415f8f2f210542ce83c90b1216542de2968654a1671b0440288011ad238c41d283a30e9a1bdc82e907f0f7a26fc4e289c71a5633bc4b590070672319481387330fb6411c538804510ae1954292852d0f5a0ac432c823520c7069c8315079a16241e4402880120ba1d34859892f0dba) (ReplayFast.packedGroup 6 0x482681391210cb2407642b815d203946f65308aa1238a46f4567520787460e941628371240236dc4ea89cf13b2232c68688fd18e225ac6318f11215a0ba40e987c114f22ae456d9205a3ca033c901c61d224219545da8bcf104e134c2b385d6a40345e45c15169858a0dc48b491ff14c22a845ac8db7139e2444638835d1006201460182930c4e465a8ffc61d23cd45ae68b8804a2d30e848b5916916b22c6430e8db713aa273c4658c71148620045ae83b70dd61bd48fecb5f0e9e2d8a8b4c2c506e236dc4ea89cf13b2232c47e8c7112d6318c7889113215a0ba40e980d722d218742ad88010bae23fc282840123f628e6256892900c228e400651fb89a619528b4c0d71b6e27644b589cf18e2275449e83a3074a29845509168a2d745ac8bc8b64a3ef14142008bb68303060405d813ea3e3011409751eb8a4e113424551a9830e05f409751a38a4e11342424f49830646a245cc8b90ba621a47a48aed23d646341a6caa514ca0b141b89179171e36dc4ea89cf1196244463882e906be200c4028c0302b202d48d18185069947ae8c683a1163e0e8c1d28b5b154a287453282c522f22e3c1a283b70fa616e42e28ad116d62d240228db713aa273c4658ef518e242b45218f91170e423437586f50c662e245c68bb508a22f3c297848a986330c41744f499172174c4348f4923d62b9c8f891f723cd47e600b8972a3ef0ca43108ae9227e334457b51f1a3ce44245228a85058a0dc431386251b6e27544e788cb122231c4174835f06ba200c05a90eaa3d747ac8f8832906720cdc8f991e6a3eb005c4d951f38c422b6c8e887d2a3e3319c884c2c506e244228f7c77f1409319e2e982c506e236dc4ea89cf119624446388f11215a0ba41af835d100620140e980b50526189c63351ed8f8229e28f5d1eb066e2b2a884cf9913aa273c4658911221147ae52c8a990ba60b1456591e523d3478c8f3d19b100947967cc8d5d1f21478e3128627058a0dc46db89d5139e232c4888c7105d20d7c1ae8803019e43aa822d04501c53d267a491d484bb06e412e823ca3ab1f8457941058b3e166405f81049e9322e44348f4923aa47241d0833706522b1452083a3074a0e6c3f4834b18c2474454086211b6e273c4ec8c7112d645b28f0c0b30aca166a8efcbcf22422ed28eec71d0e322d745b191db8dea0eda8ddc851237621bc00380e2a3b30afc3d851d590d222e48ea8f48a3af03342c351d58672469a7a4cf49237d473e5268a5514d20d144ef4f4987420e6c8e780a30142029454c8a8d068a1f4c2dc8a81153a1884813896710fa22b40978f490465473e1d0839b0ba6471443e88ad239e46f401b803500722934097834503460fac1588232a37b0dc416288cb05d23e4478881d3215a36dc4e789d9122231c44b591bca3a7074c11e51cf91960dc416282e90742174c6db89d912d629048e7815d0cb21884565918123a316e456651cf9b6e27644b589cf18e224441d183a522420dc44658f1103a60b1417490ad237547360138025000204b28e5c7e1164947263f08b60a38f1f8456b51c593aa36da8dfcdb713aa34348df91c38f822ae28dfcdb713aa232c4ec896b139e31c44888d0d237d47061d183a5058a0dc431291baa37f0b143e091bf1f222b6a8dfc7c106e23c440e982c505d242b42e98a79237b0e8c1d282c506e244848ddd0ff176946e62468a94a36f233c68e812ca36b00ec01b8f3d14f146ce21c8582a3633c4485691af83a62f228d6c5650176166a8d5c4330b0546a616290ad05d220d405a888b027d469e3f08ba6a34b30c486c48df82fa196245cc86911be22e48ca51a3858a0dc43ab875b05262e345c4835d0dde239447488cb13b63c4452187ed03a2389c5c351a1858a27544e788cb11fe24441af835d038a08f402d81d9027e467e06b82eca33b300c8cdd17513c1465e1b88851111636dc16289d5139e232c488919706bd46563f08b8a917336dc4e78c71100a1894313880306e20b14488835d05260d7c4ea88cb127a174c6858bd911722a145228851176a222c09f80df05da15cc0dc9150917324f45ec88050c4a189c40182931196174c16288b9066e2a045209194a333037c176519590a22ed444591949173201431388030526232c2e98f11215a465c0e988b8a32f0b1488982e901ae04fa8cac13f2327037c8b9c2ed0ae6074c8a84bd98abe2f6246fc86922e6237c8c8caed231f46148c6c33715a1462e4c48896a31318cc2cd51878d1e391a8c2c2c506e22b448c1c0dd05d245fe46889db1b6d1f5e37d87d685cb18cc1724fa78a121662673c63319ce35a246fc3a307420e942e983711b6e27544e789d9127a21f4465891118e225ac7d3917f067f2b841a28a4513fa2a143dd82c52242215c5da885b11be08ec43a833f01ba374c17685791c16157c8a88ae9021206e40eb836115de04fc7df81a715ca197c2408128a2ff0b1484182e89f4f45fc19b83291b6e27644b589cf18e2275c76689d5119624f477f83a307420e941cd82c506e2342c8908a8114822b145da8fa715a6077417680d723053e9e1db86f90dea1bac5648ad915aa14cc3a78fa6a307455c2b688fe9f4f1e247d3865ea2ff36dc4ec896b139e31c44ea88cb127a0e8c1d282c506e2318c7889113215a0ba40e980d701ba45fa8c0cc61158945fe5408a4122d1))))) (q (q (q (ReplayFast.packedGroup 6 0x271c57a8d2b12d6444c174865506da3fba882c80507460e9419b8ff121ab2d9c5088a9914b22d94758908d102a26fc4e38b631a5625ac6ec91669fe30cdc40283a3074a200416280dd237a44145d78a3114f220545d58755240e08ec7f8836d03b242b486a88c70abe4544488823906c2016c09f4ff194f228c419b80dd1fe2259c49e88cb22a644a60e982eaa20b0cdc06e91bd1d6246944e3896b22411e1e2e982c50c4e18948828af9150a27f45228af715ce0cec75880dd137e271463e8d2b1d9a15e488982e905d610341b681d1102a2bd43c3880322522bcc577872d0d791e1e312862707461ffc90388571fde2f3c45f84dd056e1e1a882d12d22093766162836f1bb144b619b80dd237a44b42e9833701ba46f489791a6a3d3002434c512f81ba0cdc3128627058a3ac48d289bf00fe34ac89782eaa37b029c05180a10cbe04c443e8966a25b0e8c3128627225a469606e8337058a3ac484689bf138e31f46958d1d18ca0bac0e9915d006e00d409648b991724752755c9c513121b4245cc1bd117247248d28ab91d56409a8d2d1a722d320141d183a50672423484f905f137e271c695896b18ca08ac32c865514fa06a440a888f14ea14c45e748b9917244163ee8b66917306f445c9105014e028c55c865f1d57350482f48b9917245a405380a31d5544b63ee8baea20b174c56d89f9148206fe19c912d037d22e68b49105117145a6686905f15b5441656d909f86721f045fd91129173259c45c8adb211b0ce48d250639fde418a45cc8b90056009c51885790672320c63248b994820e8c312862710ae22340d4865f1fde21a656e881515b106f643481bd15be2c1c45c8b0122d2483c84689e313c2279c7268e4912d647a2846cb07160a18745448a4914023f344028801213e2bec1d283a3068a44143e98b090b722c0c2b0900f0fd61fbc84683752379483e56f8b111b162c4490789d51a1a3874561520f960e2c1430e880507460e945888a89149228043f587ef04da0dd4907833d0f7e3504832520f96222a245248a011cc22c1a906c23d06c509861b987ed04c20d72905c75720d1481e1d283a3176947a666d8a8914021fbc3f5836b06e60dd48f48ac3240e2c0c32c86550346069426d8bcf2416483457d82cb06622fa2906ca8914920edc1a287d30b8a2bfc7298527161e2ed437a86ef16122c2c347845104021b3a905c39b07420f9c1a28afaa40f16e466187d306520d1457d83a11fee080c5858d2f0dd6296c58751f792b2142424551bd95122924500871d0e2246f28f9c71d139547a630b8621160616e460487d301ea0ca41a28afb210f0b2c84351bd979e2c3c5da86ef1ad22c2a8b4c1bd17a5419640283a3074a1fbc3f5865522420dcc26d8bd09dab0e848a14e619cc23b525e2c203178a1efa45cca8914022c1c56f8bd3160a18742ad88b9162241944f189e113ce336c4a8896b0fd61fbc2ec85d704da135c1ba835300c223fc4948401095a13e432a5065960a156c583861d151229245008fcd100a200457d83a507464414584900f0fd61fbc136908d06ea0d445e785d9176a23f44b19120a01f27544e788fd0bb2175c09d83570a0a403c47f48b98ab618745448a49140241948b489e313c2279c49e8cdb12a225ac3f785d90bae0dd409c8353117223fa832c55b0c3a0cf43e08e3f137e036c66d9065230b0dcc3f751698c3a20141d183a51512292480c896519b645a2137c23904dd45b62708550a2d30e8c1d28a89149228043f787eb06e60dd46c4896713c63b52882c3b70dea1bac8b250bf9516005400c80171355423638d87171612476c587499f8f82271c4b589c519de26fc63e8bb510ae02248ae8bcf117e267c003800b0e2e136c26e82b90eba197c2bc902122093c967fb8afa9dab448442b91df111a136c8314bd38fc22c32493c4ab0bad22e6200865509f2249a0dec8b9069621a43f481bd06522f4c5768a85148a2bac30e91ff1b6e0e6c1d283a313aa273c4ec893d19ae31c44b58ed515ce3c9457b8ac10fa616e432c8ae902424022792caed15d618745228a8506520cec8b64ed58c3a0ca42ad8dd322d92f4e0de88b910d20cdc5e98ad123fe2b3a5e9c1bd066e2b440de833706720ca445c886917a647cc5208db713b225ac4e78c7107460e941cd87e90696409c8b64bd387460e941cd834b0fd236dc4ea89cf13b223f4638896b159e18744008bd3153229648b64bd38c3a24f41d282c50ab623fc2eb85d90a0a100409b89278ade196432a84d9124d06f645c82c510d20dc45e98aed150a27f45228aeb0c3a47fc6db83a507420e8c4ea89cf13b22b844658cd71a1a23f4638896b1e220ba440087c115ee0d140de8ae70fa62b042dc865915d2046c80441bd8ab6035c47f85d7037a47da5e9c8b910d242fc8bf8bd322d246145ad8a43170e36dc4e78c71100620148728cc31ff12f4e5bc83a1163e45a41a2918516b60edc3e985b90b8a3fe45b58b490ac23b545c38a5714862e344638f2517a53b56375908d1712278c2288ed4a2d345e45c750bf917221a485f91ff1542298488491e9159d42fe8bf9169240e0e8c1d083a5058a0dc46318f11215a0ba40e991bd0c3a36dc4ea89cf13b2335c47e8c7112d6482c8f280cf0c3a409c32c9203023600ec526859f217e2972905cdb713b225ac4e78c711482) (ReplayFast.packedGroup 6 0xba48fb81d3019e481c413923b081e14b42464a3f90023f344028a3f164e28145468a4d0eaa45fc8504a3f90022014162833723ca0d1480c8a3f007600dc53a859f1296468e6c391a4947f0cdc16291e5100a200480c874d147e295c3aa874f238a21f44658ef5239a428405380a1155a2a54554912d20e5428619b8c1b03a642b41b882c505d20e8c1d291e5240e3fbc87f90a111cd28fe19b82c523ca201440090190e9a0e6c1b88a2d156a2d440229241238a232c77a8cd7147e306c52182e9173e07440e98b97019e41cc35d8447081a16648d1856324414906402839b238a232c51f8a43173e1bac5cb50198b8a27ac4e9924114ea4062920ca570e9e2e4a80cc371058a28b455a8b9f172e35a478b92070e361c745e74c67a09206fc0de8c6710222d9c40d8bad21ea2e1480c924115b9406630e881b175a2af453e9018a48b111c921c5590b3149064f28ecd13c6232c49e82c5066e037417581d103ba15e45cd840d0d7a1aec38786f90dd62d545d18533247f1d3c3c05211808a484291ec6f3125d48e688590d782160c8280cc2c5100a20041d283a321ae1d5480c8bb4a46f0ff422c5211a1f2122c208845aa22316fc5de4c67a22248dc5c281bf037a319c56e510391fa258a633c81b175a187488189e313c2279c4b58c67243a2d52633ce4d066e0b1463383a1061e425407a80ff174631445bb4c678b8a3bd440d8bad18ce4842881c33710362eb430e8a35157a29f42b58fcd100a200463383a507461d343aa874f0522481c5d1890913d62d540228533247248ec4668cef1b0e122c8818f9aa4770cdc6ec90ad179d48e602290b712ce3bd487c848b0836111c8398b9aa46f06f440881bea46b14442aa5103888e07748815211866e48445aa80450a66394c24586170c42111c2d58b76a42327ac4ef8ba324222e6a919c5c5236548c62dc8f1d0b06487c07784050bda01c43f091bf8a2e132a633c34510222caa0dfd1bf15ee06fc8b78c66a44710e437b92058e4a1ada633cab914f228c45c78af706e20b146338b830c3a47fc6db83a5074627544e789d9119623f4638896b18360ba485681d3240a4822910c827240d46fe0df9109909a36da633d1bf221246fc63341bf837e134a90ec9e7243325ac72941bf9b1606fa8dac3a117d1443e686905e837f06fc81450cb808a3684861c12f019e042281dc1370bb1299e24590c321f106fe0df84d3a0ba2eba0dfc4d315ba134c57c8339037a208451a8abd14fa48640df8eb1211a26fc4e289c71a56361c4b58dd921ea2e14865903b14ce2dda865c801100a011485b921c94cf2e1419c8eb1137e34ac6ec89c712d625e48468a35157a29f440283a3074a443c5d18d692196481c5cd8bcf09a242dc5aa85b70872299a887cba906723ac44df8d2b1bb227146c38cef211a28d455e8a7d10021d3440283a5058a46d45cd81dd21e20d4486085b716aa01148fb910ea36b1c943748ebb0d6e1b745aa912f881a111c434c0450911134e80381bf243206f48da84d3225e06f40df9219236a134c434521183ba1a3c73a51698352214444844d3867220141d18eb1211a26fc4e289c71a5625446c3896b18ca3764813922124221f749119169240e2f3c32a84d30bae176c1a890a903a63c428b4c647100213dc6b4864b033a48bc8b48c51102a2e7a917c04523ed48b610b86e6a457103487c522186723ac44df8d2b1bb231944e3896b138a361c677908d10021d34402874f0fba191c910803500724694536823103ba3aec534522981ea04b2913c0f9104e158c4a983fd0b3146d690c81bf037a46d4434912f867229043df89bf138e34ac4b58c6521b2409c89751b5837a46d440a9076a44b084418f5223902a2e0281dceb1138e25ac81389bd190e26fc4a88d2b100a0e9440082c50ac2254c2cc903b0d221b0c1ac51b586723ac44df8d2b1bb231944e3896b138a361c8468801100a1d3c91091a5236a3bcc5365221a04e0e8c1d29166a43f059406380eea43b47dc83351b5a36a297290dc5b70b55486630e920f242f43d45c25215808a484e24590c30919484640a8a74a41f18748e9c7dd2035469601d8035208629528b4c81516a143ae10187bf17863fda86acb1d21162df27f8d1d306c106fe0df90289d771bb449748b9858a0ba41af835d01ae0614875478787460e841d28c7d240e40c48a3885b10a22f3c005835512ba18dc2ac859d12a615bc34b841908b106fe16281bd0f0e06fc4028801074a0e8c45c8af9150a29145758af715ce156c40a8af50eaa481c4918dcd1d7522e640283a3074a22e419b90d5100a435c7f848b991722d9c5b28339102a2d8c3df89bf138e34ac4b590d914b22a64508912f900a0e8c1d288010eaa214444882c5225e48241b782e8917320141d183a510020b1445c8baf170629e455c881517561d54903901992463aee2ad901912ce259449e88ff12a215bc2eb83f71d7522e682f9169138e25ac81341bf8c3a189c3128a1914c22a845758b8516b22e0c45c908d20be427c0df89c7074625ac4288891102a06a45c08fef0cbd44be0d48fef0cb944b6223848aa20b111c2458a9493fb1f7453e48b98c4a189c8d283a3225d06fe19c905f137e34ac63281be8f0f174c16281bd11721e1c40283a50746441457c8a8513fa291457b8ae706763ac406e8815137e)) (q (ReplayFast.packedGroup 6 0x31c44b58ef120c9496e5e98b04a4b31ef45885257846608c413182b8a4ab26843ae5253823e08ca533cef514cd492e1d08d1aa48b080c7fb5231837e4142904c69703fa1b328ffc58323cb101c271843ea3c725ac32d51d58a6213743c0512585d615e40e89124a38f156c2b751bd889230728d0c4392321467e066858aa32316dc2c1518fa4762ed25f7c4390b6e43ec2c481d117dd0d361468232867f17e42c341bf837a06fc40d8229037a06fc4088b9115da2e3419f834d231e2d6a8c6c7e116f1460e8ca8b78869b46348f382c514ae0d345c385d31ff216e46db89cf19b631c48a18803163e439473e433f867e08a45ad81bf037a20448c88b909e9307748cf915698cf214c45d8371058a3d2219fc1bd037e08a440883a1163e0d145c68b9115da0cfc6db89d513ae232c77a8ecd18ce2b42743c6952041319e3ff8371154a287453282c5066e3e4452b82e9215a2e1c06689df1692011463390670a5e39be38b878098cf18cc28384fd16d6121c2dc8e6e947f46547fc433f837e06f4114881107422c7c1a28b8d1722466c1d08b1f07362b4457688010e9e2e244f58b490e9a0cdc0228a57170e439483986df0faa111c10a85b921762dac2068489122a321c74383208473300c40181d3030a0a4c6174229837e06f46338371045228fc5738db713aa273c4ec893d10fa232c66b891118e225ac11c82c5074a0e841d1881b15ea460c30e8ac101ba0cfc17451839002394c3a6874f15ca2bc491e86f315d2418e92286dc947f08a46338a3f047347fc11c4a3f845206fc0de881b15ea0e84570834507460e9452289ff150e2a146338a3f0c2e187431286210ffe2bac42b8ae9117e16e42d58c090faa48c408785f70bf636dc03a80ef13ae096c2c48ecd056e124c3c4853315c928fe57a83a115c20d146db89cf13b231c44b588011ca61d3c57289eb15e108e68ea8aea8453319c0df81bd147e08a48ff83710472479c313862520c636dc4e78c711006290454090e1858a273c488835d05260d7c4ea88cb208602244288bb51176222c8d0855f22a204fc0e99198a0c708e45654ff18d721af437c843c84730dc4162919b100a08e46e4d17f045508e619b8ff1058a47948ff8a5923c508ae19b8dc88453206c114822b15962a04520861d15b20b141b88db713aa232c82189cf122224f431283a3074a481c42d823b21c2035c06f813f06c2418c11c9151105623fc1fb856ea0c70b146db8371074a037c31283a310a222444ea88cb208627644b59062a1c3410c8b9422b86e20b1419b8ff10456460c52c4d5d9aba0ba27f8ca9901ba46f2115c2c5066e479430e83711b6e27544e788cb1222306c17490ad249508a67f891c7148236dc4ec896b204e273c6388801058a0dc44ea88cb20863bd449e8acb0456017406f82ed0452074c0ee920921c2448490350e1927a240c8a888ff21c215da904d1f70ae64544903422b87460e9411551c79b6e27644b589cf18e2275452091c6a40743fc90351c786e20b1446582e907460e949044ff187460e941b882c5066e47946db89d5139e2764465891111fa31c44b5904318360ba4856880103a603740678a9914b22d8c3aa9207240643fa7a4cc1b1e923fc2776c759089e3bb46b44c1d8ac6166251fc1bf18ce06f440d8a3f0c3a30745c091c7159d49466959142a38f18745508a611432189431382c5066e47948f187ff1b6e481c4ea89d711963b3491d90ad0e2e446260ecc1d238d493e66d9142a48f34242c451cf8fc22dc28e0c2b50e321e0a821c02700520bb260ec6270c3a206c1b882c5066e479492390431b6e27544e788cb12220ba460d90ad06be0d7406781d3027e222c60e8c7110061d5c11e5043866e295c16291e506e20e846db89d513ae273c4658ef51d9a244463182e9183642b40e991c1007600d482191cea3831ffc1d186270c3a3fbc8e0924d814a1e22925c1d3238148c66048f1d018a48c2923c2c5066e479431086250c3a185c53a8a2d156a2adc5178b7323c616e42d58c090742481c2238b27068a043c3ea92310bee17ec6db80ef00ea27542c4825b1dea10342498bcf16a214b42414a3f98ce466c51f501988a2167a51fc1bd037e319c51f90191482492c4008755100a0e8c1d281bf18ce28fc0de901906e236dc4ea89cf13b2232c488896b204e491a925c1bd037e319c51f901910362b6280cc81b2032466c19b8a57100a3f3492591cf1ca639fc6db524b87460e94162833723ca471443e88cb239a42b47f78db71cfe195280cc2c5066e47941b88a75145a2ad45c091ff1b6e0e941d189d5139e276446588fd18e225ac1748c1b215a033c0e99202947f06fc0de8c67147e466c80c4fef814e3fba4cac9950e4140665209018a493321c48a5019900a200440d90190eaa36dc4ea89cf13b2232c488896b15020e8c1d28371248f481c45b92470cb2016c162815d02ae3fc41765247a2d21962920c7e1172942863f08b9ca0331f845d24a3f98ce466c19b85d3037e06f440d8c671f9a200451f901914ea293452e8a570e9e0d142dc8a69199629b280cc1bf18ce06f440d85d3147e40643f08fcea033200480c874f0eaa0cdc52b8805068a471443e88cb239a42845568a9d199a2aa280cc8011f9a2014162833723ca0dc45168ab5164e0d1480c8b51008a47144658ef51836) (q (ReplayFast.packedGroup 6 0x257431b855b179e49ee20c856ea4ef205c5d78bad231f49d45aa89bf138a26f44e38d2b1d9a361c6388d1d24ee2b7419c90ad146a2af453e8651008a376493e8b7724fe49ec4018757231e2d9c06e8da102fe214444881aaa31f011430b85b50b5616b422380f5091604bc297817f231d49fe4ac8507091549f66ec8045215a18d4319927b10061d5c4288bb5112248ec0d5852f0b2f165c097527b8ffe419c297878109ba43e293bd275138e34744de8c71190e27146c38cef137e2d545d68baf146a2af453e8651100a3f3440083a507461d544288bb510ee224456e92739a560ce416280451bb248ec0d5852f025e432c24592270b2a074c4a981c304612f660de8bd924e544ee31591d29173216c89d88b884730d7c11c835ca41b17fc8d94bd9902e2ebc5d69275137e27144de897918fa34ac63882218442300c401874d0e9e1d5c5d18bd915b922e65da88b70476436419c82c50ab2444c45c88bd1c160b1417180d7046204fc0e1920c97b30ce430b82c517b22ddc7798ebb16ce2e6c5f7c0dd1dc52f6619c8a35157a29f41628635176a48ec533927b173508861108adc8f0f18ac3198d2b18fa0b148898bd90f0d08863ff8d2b21b226247668c7d12f20ce455f8a35146e2af453e82c51bb2013493b8ba324120884903906709a2299c5cd927b16ee16ec5d48bef16ce45446e64bef88722fbc5318074a4f718ac5c28dd516ce49e62e0927c844318bc4ac86330a0e2e143c48b771ab61b442dd8b9b044249f417580dd16cd49de19c8dd90ffe436451a8abd14fa185c1629279240e419c5338b9b0dda49dc3158b8524f617046ea8b66a4f749ec3c084dd1c222d9c93ec5ef236549ee29284d9094e10e47088b66a4f3185c319927796ee2ef62dd8bbca4e749cc93b8804a4e749cc93bc9e31a1a205c93ad05f175d49ce400874d102e29f455e8baf175a0ce43a787550f7e2e8c90389bf137a321c0e3cadd1a5625e419c8a35157a29f4162923b14ce2e6c37686df0dba07dc22381c71d762dda0e3cd2b06720b142cc859f0f66489c0e981c7069e0b9a533c1dd0e260bac35380cf22ad06f60de80b91036299a938c45124df1b2c3d9859894cf06fc5838a670c3a496a936cf2524d7307c42592678e2e1faa60fc3750fdd299e91881bf161e02e45838adf183e299c90e880494cf06fc56f8b07246202e45878c1f14ce34e291cc427120a213a533c1bf07460e9456f8b07246202e45878c1f0a662a24524874f0eaa0a444899239158601149338a6713a9499e79283a314922a241d2875510ae28049338ef522cd48e691c9219a432276291cc3a3074a2924544875510b621d442b874f16161d341d08a011e4a459c77a8cd724ce48e408252678e9e2c2c3a68533008a122c91cc44720e6296a8b3c9671de242dc4254f2586e6399e38c87ec983f2a245248a0115fe459c40289e313c2279477f893d115a393466b8e4919b63b3491c91c124d62bec1658c1f161648241018e670da21b347928ff7062a2c241fe83311f7e2c0c081810108aa20cc413889d108e2ed40f28049056608ba60fc2cb24ce0ca4792830f158607dc07f8c1f160549ae8b3880513c6393466b923913ce25ac4f28ecd13c2336c724893d1dfe0d149338b0b1cce2c244ef8b01158619649348fbf160549a666b893d222e046c7054e679aa21c447338c12a4cf1bcc4f58b010fd6296c3878fbf0d6e2c0c2068e10a4731d343a78b0b0de648f436f86dd160607dc2238f2513d6490c5804f2586520d14792516795122924500839b074a0e841d18afb068a48e440089e113ca279c66d8ecd12d647043f7837522cd48e65458a030e9a1d3c58586f30dbe1b7410a821708c2119491c8040a4c7200492ec9e313ce415e49e8cd712d6382c82b9116a44719544cfce7f0fd502e691887e9037e2a245248a01160e2b7c0de8b1110421ddc05c92230c2e189c31286211606267c57f87bd137e27144de8cdb11c633bc6c38bc118e2200c92e8afb20020b2c1878ff71f2e098407a81fb176a215c45f92630b66111c561925f913201147f380f7091207942098826a4bb1ef44e28d8719de26fc66d86250c4e2a24524925d0eb62ed442b8957117e498c561833d008a3f9c11986c90912122c26c87ef0fd60dcc3518720a4bb0c045448a4915860cf4022915d24b30a3c14b8232a2bb215c42d88bf1142498c855499f96222a245248a01160e2b7c92c89bf137a31f466d88e3178231c4401899f15f640041658ff71f2e098410181fb15862c2c8ae8ef31601267e3a68a891492280456f925f16161d6c586925d16021fbc3f5837306ea398419e899ea4bb16dc2d585ad08be118c0878111135642fc10882bd076609341575223817220144f18d0d24b102e63bb8b11151229245008b0715be0e941d083a315f6497430b86250c421ffc903885710b62c0c44c88bf114249644df89c5137a271c63e8cdb19de262468e8ac3067a488c57f804524c63f9c8558233241202e434781e506e6499613587ec817301143658447089616cc81080f505a604b405c88bca4c70ae4133926186e61fb2911cadf067a2a245248a0124be2c2c9049223160246148ae52238b6e16ac22386cb0d1e2c249118b0ca4bf2a2c37884671b56380c2d9810f135549765888a891492280458387bd137e26f44e38d0d19b6) (ReplayFast.packedGroup 6 0x19442e185bd0b8e2b745b38b7716aa425431a863313c64a3c5da88511122436c4678c911ba9436e06e8337222648ec0d5852f0832368486d90f8a11f318462b8b2b17460e84195908e98ef31dc83b513b96c22d3c2ac912381ba448a63bc7db18ee16f489d8b7098ef2074630903f06560b1440e8c6118ee40fc1d0913b0c2e452c4638bc1061e03d43ed85ad16e1452e3ed929e86070c0c31b511b976a164c08090a7a2ae22f263bc81d18ee207462b8617058a429c4f18e4d2276446c1d0830f1fee03d410185ad16dd446e3ed881d18c22c92853c7db103a31848e9862b164a2dc45df8cd50e9e429a84ac0450ab2037419b82c5127a21f446588ff0aea04b41758dd9215a10641fb80f9235d424e343868d0a26154a81ace4919ae49c27fac1c7058a06f4940911b206a2e6c0ee8ff50b8616f42e38add16ce2ddc48e8b549feb40d45cd81dd103a0b146308b2b07420cac7e6909513c62e8c4658e4d20720bac18780cd01ea2b7406e80ff16ce2ddc78e85891fea17f421f5035903a40d44f18cd72296170c2de8add16ce2ddc2ac90931c2e3ffa8a5cc6116560e84195914b0f9d446e162918f22361f6c94989e311964a842e18dc1972a2b5c6e08b60a5431f6c162929f903a31845ca8b2515ae077419582eb019a03749418b60a53b0c3c94ac0ff15ad4a4e40e82c51f9e2e545a78c6103ba170c2de8ad716c22dc448ec33701ba107448e5291990615d288dc81d0fb64a444f187db103a4a4c94a911b253716f45b8511b98c2446a94ac9e32526335c3ed918f25294a5e44781aaa52b2d3c8e98ed117394a4e3ed86eb19aa2dc440e86eb076e335c3ed91d3164a39ec56b52919f9e41ec743518f903a171c81c8c610fb6446e5ce909516493a1e400874f17392f6640e85c72235071e0e390488f0f190431f910a838f071c5ec81bd25021e1c8c78bae8f0f06f4743878720b925765f588968f0f44ec19c87bf138a33bc9499299251626f4638928f1b0e26fc6958c7d252a1e1c9488803074a4a5c86c8339058a318c328911312ba2564283927f0906011420e8ad2a52f0ce43df89bf1a564a5481b529186721efc4df8d2b252a27146779299251626f4638928f21b20b146318c7d0ca2142c8e9863125224a5a94cc035007229a40ee8230a52f0ce43df89c519de4a2c4df8d2b21b20b14631897916ba29648788bb506de2f3c389841b21dd1e1e1628d2b18c625e452a8b4b1686077445382eb0ada1e1c4a9529586720b142ff887103ba0bac06687db0b0e16d45b8529386721efc4de8c71251e26fc69590d918fa42ba926c0a7249942be30b90af058a318c32887db23a62d3c5388ab116c218bc3189291a2262572857c5ff215e02ac0578688a15f1f6c5b88a2b215d4a3e1d1928d8eae200a857c5b5215e36c4138c73d04e14a2e89b81dd15514a2662988cea50b05ec0d550af8bfe42ba743c1bd20ba1f6c74352738832120a8ebc72d006200cc35e4e8786721efc4de8c7110021d5440283a3074a3f3416289bf1a56318c4e38d1d190e27146c38cef0ca22d3c5388ab1176a215c42d8ad7111a21d4939450d8a1a4a22533c02f0066284c2ff858c8a1b02ac057850d0d191e1e348869314cd08860d590ca838f071c94084d3037a0ce43df89bf138a26f44bc8c7d1a5631c411083390f7e26fc69590d9058a318c4e28cef12f211e40de878723ae444c743887103ba229c89b82eb179e03742b6884712a601243488693046200e45334e87837a185c16283390f7e26fc4e28d2b18c6475c4c491d30ab641642dd89530c6218bc4e387db0b5a16ac07a844708ce118c3b68855250a29c4558874f1d0e1b4242ac55b058a035c09d8854a51302ac057868aa3af0ce43df89bf1a560b148eb81dd05d6033481b92878b824a0e2ff8586a3af21c48cc90368f0f11e4328862b0f0e475a45cc03b006e16723c3c3390f7e26fc3158c7d1baa22e43c387dd14c122e63ee8aa08f0f18ac319863506721efc4df8d2b21b20b1463189bd18e2321c4e28cef11c631f43c388030eae22e2906c8450091475e19c87bf137e34ac162920d23ae47a293ac4d920cd475e2e085ff0fba475c5bd520da33247a63ee8b58a33317049064895846a0d66118828b0571071e940835914fa2af45d79275137e26f46438c71100a20041d283a30e9a1d3c3aa8bb5038e2e8a1acc1bd112a0d6482e513980c224da5e5c2c506de4662533c2c5215a444c1758bcb1095229e20f871321dd0d6623c82c506721efc4df89c5137a25e46958cef190e31c4631880510021d343a78755250640dc1ac928515a6077489b82eb0ada035c89c8829240d0d6640283a3074a3f342ac89530b320ff422c83591226028405288a7215522560de905d066e0b1432887bf137e27144de89c712f234ac6778c8718e234746318dd9100a3f3440083a507461d343a787552506299c44a928514d22d74554920710b6215c06e8875111a0bac0d581d30256454408491e912a54a1682c8ebb20e922561628c7d112a4a12533c3371bb20b1463190ad03ba44dc17580dd14b2481c5339066a50b37545ae4895866e34ac6318c7d0d3640dc06e8559222e0bac2ba8953006e03e40e983f7001a2252941c2c50b8217fc8d9887123af07748eb82eaa50341dc5d65277937e417a5ecc1bd17b249da4aec851176a)))) (q (q (ReplayFast.packedGroup 6 0x8e41138ef714e5017e16283711196410c49e87ff0f022564903805f0ab604fc7a791c1044a2f2c5e7413f89b215ba02fc3a507460a444b082c506e2232c3ff9207127a18dc2ac88ff00be0b141b890432382071202fc05f027d29ce3ff83a307420dc41628a7313b630bc6db89d513ae273c4658ecd122231c48898c1b05d242b40e980d71e921e0438b90670c5e319a7a4c93d07460e944ac9146844f089c77bc3a111d30cdc4744c7b903a1a0a113c0d30ffe0e8c1d083a504720dc4162865114e6276c61788651b6e27544658c1b05d203348a58c7b0c5e18ac903885710a2223443b88e924763e4438b81ab044e21f48614227844e3d3a63dc699163923a640e918090cb1a6458c45df818a03ba240d1cf16d108e6069848104720cdc56c4239956a29d41b882c51b6e27544e788cb122231c460d90ad0471120655a8a2d14ea21942e185bd0b8e2b645b18b7316a242548e240d381a6170c2de85c70902479c162837100b2177c19b8a41159623a456645df87420b141b8805914ae36dc4ea89cf119631c4400874f18f608ac52085df159931ee5ae8b1916be207483d405981462a0454c805915292526013802511ee318c8db89f8924f04bc361c883129d12061b882c514ea28b455a8ad916c62dcc5a883370456156484a8045119a231c45e89d513c633bc64388051f9a20042cc83a507461b0c284915c81a7479c1d08c2f01a50d86388878a81a725241d089db1b6e034c4e78c7110021d54162837113aa232c8218eff07460e945da836103ba1c447a486a686c3249c1b040d3939e31c440087550e9e275c7668361066e0e8c1d083a506e2249c3888a4101a6029c052878a81a7275477f81dd0d4e1ecc46582c52086273c48889d71d9a403c77f81dd0d4e1a4434990ef11960b141769043115a2ed442d890322ae2284069820f2376017c15a84210f1612041174927866e2074866436187460e841d28371058a276c5398c2f1b6e27544e788cb122223f46388c1b05d242b440081d30eaa2ed445b823d06c2056405a8bcf21fe209c8548926985f1a645464a738d3228124edc699149925268f3886587422c9c34cc81d18c1103e13e82c0880331dc0de840124a245ec432869922de103a472cdb7139e43846264699a2f60dc4162862b1b6e2dd44ea85b511961a62207d17b11ca2ae453c8371058a36dc4ea89cf11962444638894918360ba41af928f18062d940e98185081e2ed2472d16f11c9265606f906691cb0dc41628db713aa232c60d82e903a61a642da88e50c662dd202cc0dd045601646d04865a2f645bc432925122f62ae453c8371058a265431786311b6e27544e788cb122231c460d90ad06ba4a3c0e98c2e932b49448bd8ab914f20dc41628b831b6e27544e788cb12920ba45b280cd229525261b882c5122231c41af928f180606148cb4865a2f645bc43241c5a40e0b148c99066827f08ec162805d09b215dc06b90ff027e07141b04865a4a245ec1a58a7322fe45ec3ff8ab914f20dc416282e9019a36dc4eb8ecd10ca18bc9038699157228c456d8589247610e438b8b530a5e1e02432c2c505d203345c1914b0d31100663b81bd080249448f3917b22de2192474d19b0bbf45fc2ac83a110021d3c3aa85df1b6e035c4ea9031129121968bd8371058a45fc60d82e903a621942e085b516a62dd456d804511ca1d54294844d100231ec24548e587460e9455c8a79240e103e207885a90cb0dc4162869996ca08ac56d440f957229e451883710b822d4c56d80cf247620ac38b852f081e1fb477b90f88957214c4ca440198ee06f4928840123ce45c48cd917f100223943aa874f0e9a0b141b882e9019a306c0e98c63069645e453c8a7316ea2e849038ebb16a62b6c06e80cf24762d9441387170a5e103c8a587ed170627642558864880306f463b925122e210022efd20706e20b1417681d303ba36dc4ea893d11fe15dc1fbc3f70d3110068bf840123ce23a42ef856111ca466c40087551836074c85682c506e20ba4631920722ee1efc5b2911301ae419c4138db7095625364e788fd0bad177e8cd88e911ca177a474c03b14f22964473c7bf0ab2428a472d1791571177e400875507460e9460d81d3215a0b141b882e9240e45d44df87bf16ca444c87f8db711d2276a200c371058a0ba4066914b23ce466c1d183a11836074c85682c506e20ba42b58a5710021d3c3aa929f24021584200889f041e177c903803b006e29e469a85a08bbf02840528ab90f7e228c119440190d622dc11e92a106c2239447388ff129a1a6420085dea54304ec09b80e2a53f20043aa83a3074a306c0e990ad058a0dc41748c631f22033c94f85611b6e27544e78d0d11fa1efc53c8ab910b6419c493882aa53f0e8c1d28b8314c22a843df9207137e238c87f5251a2f62eaa88dcc971f9931de63b9048a1b732444954ff58ab22b9a63bc1c7037a31dc7fa508f8a1e154a63bc81d18ee2eb486d908f1736077488d8b77103a185c1628c6119aa1f4c5958add06520e8494f925105d54a7e06680dd16ce16ac949cf1d0b1217f48c7c493080a10fa88dc62b170a18cc31a881d21b6423c5cd8a35157a29f41628c6116560e84195918f118e2f04638830f251e446a938d0a71769463e0ee82c505d603348a58b6701ba2b728a5c5ef0b0d436e51a8abd14fa) (ReplayFast.packedGroup 6 0x37482f89bf138e31f46958d1d0adb0bac0e9856c8d7f20046b4874d17461ba436e87a70d7e153c2a68405087915b606e902f1baa38fc8a8887284431ddc1d083a306da08841fbc339058a1a6c0ee87bf137e27144de89791a5633bc63182eb2532035c2b6882912a6227c46086930d1e241a110c8130a1a0884438833924ee204c39987fd058a31f469583f70a7618ac409836d07460e6c43b86f7215d21de40987330ffa3cbc79a82bf07d219f43d8453b8be62b3a26fc2bf07d10fde6958c7d01ba4492110c33920be204c1a8839b137e254429d85f3069e2dec3998220869f156c2ec422194362682071c3a1073608e40de80e314662aec5d78b651652204c2ff8587044232641c9854d0d1a0f4c2ef83208443204c3fe834f06b5038e11c81bd01c640f419c82c507ee43c426f8b9b0f7e0e8455e8a7d06720e8c1d282c50ca226fc4e38d2b1a3a0ba4066914b170a18bc315885110ee22442c48add087237641108b5489bf0ce44ab43f786720e8c1d2839b058a0dac1b7836d07ee137c4ca81dd0f7e26fc4e28d2b19de0bac89b80cd25062b7406782c51a560bac066914b170a18bc90391571ce926561b583f70c2e0ce43bb8651132a2af455f8b9b15ba01344358b55008a1efc4e289bd138e33bc6c38c711a3a49fc4288089112223140d582b902620b8c7f34995902617fc53392830a1a1a1c6b087fc81c70ce411c82c5037a038c55e8a99102617fc3ee8aa112ae0ce4162836b06a21ff43998aa903ba430464d40e386720e841cd8239037a038c878899516ce2a6c5098b1916ba204c39987db13420e4464c8f350a9a1a3434183d307ae0c7c6af87ad0dae0aac29087749343204c3fe8f35057e0fa433e87ad0e9a30fa4cac33904720b140de895715ba0ce48788b9b157e28d453e83a307420e941628651009a21ac5aa80450f7e26fc4e289bd138e34ac6c38c8718e234746ec82e905ce20048fb80cd03a621448a5887711222e140d5885f2195255e2ff8587121f03346184903857e1eb2435c54f121d217e2b0859b0b32489c284920681c70e6c162836b07ee137c88780e289bf0ce467443f793da28ec53e8a59102617fc3fe835b0b0e0d3e0b583e90f3e1a32071d05f069e278c400895506a20dbc19c82c5137e34ac1fb84df240e21ac2ec85690ace038c89488268e3f204c29dc7fd0e6621c21fbc34f23a62b721a7d05f13c620044aa834f06a20e8c1d28777058a26f41fb853b240e0a444d085d90f6615a42b3882703a6217c810875c8a77278c400895506a2137e28285da884b15842ec43f790020db41b783a3074a19444ca8c7707ee481c833829110a2240c4918957126e21dc44881ab18ce0db419c83a1074a1ddc1628651137e34ac17581dd138e34744e28da1025614ec0848009084a1c7c259c4b309bd0fde63b8c6707ed241e10788e5857208b21fbc77718ee141427f8759138a361c4df833907420e941628651245e23941fb895291cb19444ed8ec087ef26fc69582c505d607740e989c506da0dbc1fb800910ce224c4838853132623921fbc9bf1a560b1417581dd03a6271c68e836f10e60fdc77b4ec1937e34ac16282eb03ba271c68e89c506da0dbc2c1840d1dee02fc09581ab1d82223a77bc9bf1a560b1417581dd138e34744e2836d06de21cc760c95724761c7c26f487390e6223c08481ab025526564de8c8710020db41b7833907460e943bb82c50ca22654903829110a202244d08891118a06ac15c8ec123c20b8c3ae89c519de26fc11686c52042158c4a94ec1938e34744de8c87137e34ac175812b03a6489a4cac9bd190e27146c388010eee13fc2828509245e167c2cc80f90ac6265463bd1e916cd26564df8d2b138a0ce44ca82eb18cf03342c389db8bfe17bc5c2499583a6077441588231326213c48088e58e3e109426f4239858a06f463b837100b22a145228af5047223944ca91770f7a2bdc8cd85bd100a4a3c6018ac115d218d406e80891b6e22ec4ea89cf11962444176825d06b9265657385c322f925863158ae891d303747588bfb05d123965228a8506e20b148848af723ce45d44f0928f180636dc4ea89cf119624441ae835f030a022445d825d18360ca441fc81d0fa508e61d08ae122fa1a642e185bd15822b9c5748227907e36da0e2c93d1ba904fe3aa844d1d81034e8bb8eb080bf156469a859a80b331dc16281bd0ca21004069823900be04fc2e185bd0b8e01644fc833712910166162837100b2071419b8a4115962b3411386350c5623920e2c2c506e201640e282271b6e27544e788cb122231c4115835f1006290456681850c56438209fc13f065623a209fc13f14ae2aa44b08aad103a315a4b0c74f1f6e493209fc371058a46746db89d5139e232c726891118e2306c856835d06be4a3c0e98185047a22ec0448037061e276a02fc23901a60dc416286510ffe04fc2e185bd0b8e01644b08337159629044fc82271b6e481c4ea89d7139e24f44658ecd122231c48e0805f22e61c5c4ca4961858a0dc402c8949038a089c8bf8960985f00dc01a8a4114e70374096496187460e941b882c50456444c60d82e9215a29040e980d71b6e195c8a342278c66141c27e8da7159a0114115928909150716162837100b22b2c52c8b57168636dc4ea89d7139e21f44658ef51d9a31c493e413f81a6)) (q (ReplayFast.packedGroup 6 0x33de5e088bd061e0c3434a80f701f62ee2641c37105d2320c2b94c67832a044a605c50713b7062c5da4957861e0a54188491d9036476a435c5870b1205d467b47279fda302a29dc6b10d6613d2212c81f066e0b142a7853b084a037439381dd05d6231c46788d118e232444e488050c2e1a0c82f8573175e156c2f98b828e4f207c2868b991736288c82f89bd18e2201440186170e9a1a0c6d88f3506b6240a212c54f103e143419b886b16ce2d9450987bf137a31c439388051006185c3a68683084a1eb2483c435232121ae2a7881f066e0b1448390ad1bb224744ab81dd10d60bac53e80cd250d255e40f850d1736288c2ff87fd1a4a1a3248ec2c506d63c440ee8b9912ae2e6a483c8c711a231c44e4880520be185c5d785ff0d0521ae0ee854f18c60bac0669283157a2ebc82f89bf137a25e463888051006300c30b868313b618ac3188b772192440229dc54f103e143437b886b094e103401984370a762ebc5b380dd20be35d44df453b903e1ccc64c87fd084a1ec2110c22106e208e40de89070a762472533d17f148514ee8bd853b15b5265600b8019007d14ee1b882c51b920cdc55c8a7914620dc41d183a5058a2d942e085b516a62dd40228db713aa273c4658ef519ae24446388c1b215a0ba46ec81d3019a033c29d8b830bde162c2068995090a2564901499588921134910490794ce08841b88907132a299e5338c6698ef05d41cc4a6784420dc41628dc9047206f4110881f0a1a013419b8371058a299c5b2886b16a601146db89d511963bd460d82e903a2074c06680cf18ed33a63178d6898ef2ae453c8a331462161c2c48601081a1d0c87b8ba10912113c22592208a7731c42b0862b0a7620042cc86e91ee9319e56d8a67867245e4110491d923a241a51bc33921e1286e0fb89a18ebe1b7a483cad3120e43c456d4995844224768e283371196343452187c11731241e19c8ada90ef0afc0f748738a8e365a3cdc7e11e2a17b238fc5af0d7f1474684453b8c56166401d845108921134556922084430e8411c82c5037a038c40c822116560fdc5b3853b06d61afc2de85c715ba2ddc5aa80dd045615644678c910aea10748ed8b9a8d7f2064630453b844220641d08b2b07ee2d9c1a28abf146a28dc55e8a7d07360b1456e83e707ca0cdc0d181b1057e01d426880dd18c216f42e38b7716aa42542ac8da113c621ec63e8d2b0aea48ec175841d240e07445cd871f0c661afa1fbc5c318c108861d082c504420fdc29d85bd06d620641cd891b0f36281c4fd8a17076e08ac2ac86f50dde231c45e8a230d1e289a3cdc5c70b7a32643ed879b10e6233c6488d1d15ae15ac19b80dd10ee44ec5b8487796422d2c1a2804524520c82439c56b1b811e6e40c86f50fa20f446af43f784420fdc4ca8a670f35219620685828f3720642868c990a9a1a341e987d284430e8416282210a76171c2de88190736246c3cd8865144627ec50b8a0f03ba2472432c81910ca21cc3fe486590321f6c1ad81b107ce0d14592479b8dea21da29dc8190742318481f422184420fde2e19036844320642868a6710ca4a0c2ff87fd06b61f3c0b5879b0d19038e11c8777058a06f4071822106d614ec5d7833907ee2d9c4748adc87ef417c4de8c71138a361c67789bf1a56423419c8add1bb20fda29dc53b20b915b621d8eb88a770dac162833920be43c44df8d2b05d214ec06e8ad30a760ce4162836b20be26fc695909f05ce27146c389bd1026074439990f706d61f6c35c86bd120e1bdc20680331932134442f856d007600d42448a5490bf029c05091b88adb0b1417480d718c643748d888bd0d2a2e7229dc36b06720b1482f89bf1a560b9c0e98c63137a31c464390f10ada2d745348aa90b6a1f745b68ad316f614ec42f88008adb0dac19c82c520be26fc69582e703a2204c2b649958bfe180c2f98843142632622b6c73321ee1f6c2b68907811e02343ba8eae8adb0e4c1c887330d7a00cc3ed8fe316c108861d083a50eee0b14328822114fa28d45d78add0672417c84689bf138a26f44e38c7d1a5633bc6c38c711a3a37641fb8b6701ba15b238fc72517510fde51a8abd14fa0e8c1d083a50b8216d45aa8b77008a0fdc228844d10b6022445088c5057242aa1fbc48b0912256493a4221a0ba08841cd83f70cf217cc421881307d20afc79a8a1b0ab637344fd43f78eee0e841d1908d07ee1c7a439c67910e50886409839b044217fc33c85f31086284c439c3e9084b0afc79a42218442204c3fe87dd0fb61c3c8238339058a417c4df8d2b18c626f46388c87084a43c41738b5d14d22aa45bd853b03a616d4400885f16d9109619c905f137e34ac4bc82c506a2109429d81dd0d5a40dc175840d233d14ee5ae8b7b0b6a134e3158b6c884b0ce482f89bf1a560b144a88979084a077435682eb081a03342c58b60884b2d745bd85b5084a2db2110c8130e661ff42ff903681c708e40de80e309a60b1419c822106d623a456e82c506720dac47490f10a762b4a414c54d0d1914ee3fd82c506721efc40987330a1a0dac4df89bd1a5631c417381d10d7a00cc64c854d0d061a3430b83d71d662002110c339058a088487888e915ba2b4c40982c5067223a439987fd0a76156c39987bf137e34ac17381d11d9e1af2110c33907420e94162865106de088453e8a3515ba) (q (ReplayFast.packedGroup 6 0x289c4d8875f21ce1b7c22381f7090608b4972c52505621eaa4f6c06d1446004c008800f004227b438892b6a5c7104c34886a8a56f003c0098011256d27b60098011001e01b451192d10f8a26fc4bc8649135626c40ee8d2b19b61ab4353841308361ed434982e705d64b8c0b08011001e004c32489ab00da288c4fa89ed004637244258823019e27ea971c7db136d34de07a8d36a5c318ac2cd52df8a8e1e9a96ec9590a714b6e2258488a5b327944004cd381ea334a96bc62b10094b562b086190b354b4e0368a2300260044007881108f626da968c3290026004400786491356267419b89fea59f1f844b752cd90221f4295bd2b7136d48062ac859ca3af0bec5014f8b82fa05fc4024ef78552086a0e3c1150b7a06ca036c011001e004c0e38a33240226ac01980311f1625cc02c897100da1af2517c2ab0435071e0198031145e289c35e86bb0dd21eec017806d14163bdc3f487f905fa071a77bc0130022003c77b89b6a2ef167450b4ef79dee00cc01886bd0e1e004c008800f12e64b3c4e8406d80d601b43f187df0e8d3bde01880130022003c017836b05fa26ac4d891d7136e0dc43f18970945f3bdc5178f8ba2ee28aa77bc0130022003c4b992cf25a226ac3df89bd18e227147668777006600c43a7805925a64b347c58ef6a5a7004c008800f12e600cc01882b31f161e0a968ca07005e00c41a082faa59f0ca419c91e6a59b281c18089f513da200c4ac880103160152965c1af0d094b26167855f12a54b1e27d8538a58b197c27e8536a58710445e4510f883a443c4125177806600c48bb52c181fe445a95fcc7d1c214af62998788a577141c36552b99142083295bc7db136146be0ec91aea56b18cc2268598a5671a4441552b1882e20aa957c80518060c0a956c6191c2d3dd609581a30d0d2f6e06e85591eea0ba446388cf190e34745ed494181ba25046ea4e158ab637543158e14a277037489d50e18026004400786fb0de64382955c5bd0b594aa609688d306214a9e10192a588a23e123ebc81b0fad44960ee9124a54735743f6528984321b9a503d289140d4a861d4830f0312201294fc71b0fd54a4605a813ca513004c008800f250f1f8c4d8527d8fca25ba733c3771ccd49de1d480fb061d49d63e092359c361672914ca13001e004c008896f23d3156c6e65193806600bc8c948ed86fa20d447650af8d42254a0e3c0130022003c0e389aa9e5f16e47934a078022003c0098a07136e1f6c5154a079416281c9148f2f140642bc9008a32a15f281c7978a0323d20e8416589f513da1f044df89bd19b6238c6388bc110063f34601830f061a3e5c0c4808911760b2c1d08261005e004c008800f00620bf41b5897306ba07ec11e4f2f8026004400792351e5e45e44d94f2fa46a0dc41d082cb0026004400790af0b7a170c50b8a13133a03fc06e8f2ea15f0b540098011001e25cc02c92350596333c1b88033005e004c008800f215e16244dd525185aa08e291ac32d13f548a650580130022003c91481bf135548a601780130022003c018920105f60bf44d983291c79489e17d83bd05f9480e46e83109d7f03fc75f8e1691bf156c90146238c46237a910c83511da0dea901c0dd19054806017803123b533e6101833319f21efa8fbc02f00620e3c17e51e986520cbc8f3c6491405476e1a382faa38b0a841604f93874a3e4a474c33b11d146ee0098011001e17cc4b791b98ab615ca02bc75500ad46de26c8e10a3630584705519f8eaa1894400413f8c6604fa8cec6191ca5466e42687eca32f0e9c7cb8802a32717e42c5518199b646043f551878ebe45828c0cc7d12a61a742b7517d83aa1a9a703c1dd1c0e1efa8bbc7250d7945ce2de9171903a34b28b7c6dd22bb1b8c3b382189d671a3c1018ff711aa23644bc8cef1b0e26243528233091a1b3438782b10a4a3aca8a7cef5091944260ee89f513da008c45391091829451e3488693104544ee0ee914f05d5449620e8c1505d61ecc9484e1f8026004400786ef1322387c4b95113928215e27a7c74f1e9d43868708020a21f1ecc2ba51098d221a4c5e446c38d8604b2880c6890f8e1a1287fd1b705d542be37a90af1445438623d89909c1f156406e8e0f1c2d38ce2ac8e32a19b00cc016806d094648d425350cb883a0774787499f933e394a861c29917a1430636780fd204142be0098011001e1bbc37d899112e6461c50750a9883e105c5e450a3917a273a5f0c55917c1427e2da8586a12b1cc43978074a11b080c34a8311020220aa3a4c07100de1d22823c59d1db73b6c36750438df6129a818c45308aa2eda817c395072e01d2807c8dd0f713ede2ad8dd29eeb156406e89410ae93d262a784a488ef101423b4f2f861e2f765ee88d499771a3c736820319753bde3c08c6b0f7d3b064bc89a49d5f3bfc4658ea98d4e39d63da82e692bb10742ad895d0d4926d65538017002a26d25e3c1d7178d37261bb871d0fd9370634982c712a511ee23d8ea89ac304b4520447b8e22358423d4d2586860c7a4c1c03b1a4911ee3a78dc11002141c23d803b1006260c0c5868f0e2249343c08857052224c44898bb30a0e0fc426c84570c4214d26e0c7111a41365e2dc85aa88f711ec6bac7111ac320e44d24d25979e302a23dc74f0d1e1c443c0847b1765260e3a78711052a0a346a889830f05) (ReplayFast.packedGroup 6 0xfa04ac00f0129010600780409faf003c7eb4043801e010a527c00f149d3cde0078f368e87003c3a14f35801e3cd27cec00f1f393cc60078f3086b7003c1ad4c99801e3262603c00f180d2f560078bd480eb003c03a517f89e210fa8bbc62b100144960b3814ea1e31d3437350e184b20a1a866c27504a134fe0078d3ea15f10747654f01871e0f1c7804f7582d60fa279cc16f03653c9e0f882f69e0305ac17c4e1f865e0b0c6e2cf390f7d276e27e89da9a7f1d343a78a4f132132260f882fc97bf188432a4bc7883e105c5e34a338a9e1bc42504a1f921a2ed422c80fd0b39272e60989cb143d28ae10091330d99289e07e859b02fe04aa511c1db143f07545e44a178ab215d40ee8a13082e0bac17787b5059246c4353882b04da213a509c1d7058e0baa507c6fb0c91282e2e39038940f34fc2ba4a0381ba27fa1fbc5c70fad01a640e83f6804745fc60d400f8046281c00783411405004e02290f9258e1222008c1950229003e95b92d1002600440078023140e0d144d989730f8a26fc695806893ff1074644847c93f71d3469e49f5901e19262e387ce8a871144212c5610c321662200c5610c56373a17ac0fd0c5a445a0e3c45101c71074434409d8e9e1e22036c04525b501ae318880480d301b451180130022003c521928712e100ce1bc80d905dd00be3198d68805b11ec0104023805a01b4511806925a2281c03580130022003c4b9802300421c4423d8a27005e28cc32490e113d626ac5098a5712e20eb46a7831f01ea085c16081c7103a287c86685bf0fd6285c4ea803199ae4552017c0130022003c0368a230046008401692d111ad008e0098011001e25cc01692d100da288c01188cd138a00bc0198a0a805f01a450380130022003c6a787bd01ea28cc071899c80471ddc016806925a2281c0098011001e267404e8971075a353c18f80f503ee038c4d987bd137e26f466d8c71005e008c4d5402f805e00c41bf82f4804701b45118cef13ea008c0ee929f1b923e641168853118a0ae4147828d1005038e0098011001e19243eb89ab0b8a171c2df8a13143e285c8aa8bdf1ba90276016806925a2004c008800f013a28cc32487d7135617142df82c506e2284c4a08a16813b00b40368a2325a21f044df8d2b0067290c8f3402d80d24b440368a23005a004c008800f136e47dc4d58033259a26cc3e089bf1a5626743ef8a0b058a25cc20081bd03ba038c21282eb0b82037450940338022003c00991f7135601a4503803314661bec40889730fa616fc02c8dc512e2387c6a74033806647dc3ef81bd141500ce40b92d10f8a26f463889c71a3a26fc0368a230022003c00991f71356281c01983b5035e0f9c1b58385141643c44b940338026003c008899d1a5631f40368a2323ee26ac03492d1140e00cc2e085bb1426285c08a855901ba353c2ba8a0b058a42bc1754033902e004c0078011133a47dc4d5806925a2281c0178033013a0c8407a9283142603748dd8f74813b205c008800f002647dc4d58a07076602742a186830bfe17cc91440338c2e35f45038033005a003c190831f022a16a431f849f013a19c405cc29d07d501a603489fb00da288c5078a13083a004c008800f1366004c008800f14561f844b7855b1d9501a696880b90026004400789fb13661f144de8c71137e336c503864913563c0479385b5143e01a41cd83ad1416201430e89fe80d33c9c2da8013001e00443248a0700d20c8408881b3224a26dc3ef9231141544963f48e2522130f9c1f187a310413c060098011001e27ec4d98a1725a21f144de8c87137e336c78080f522123cbc93e51098022003c00986491356282c0098011001e27fc797c56125c13c060098011001e27ec4d9864913564b443e289bd18e226fc66d8a071a9e0c84505839b25ae27fe4b791931b6e26da4fdc0b9141e4b4450380130022003c32489ab13fe27ec4dd8f2f1e4e1f1c6e28e1f1a9e06fc5054e1f940e01ac008800f022a0c7404b818f04360fac37782c09b8b281c007831f06460ed408a49fb80da288c008800f002619244d5841d12e627ec6e2806d144610740098011001e387c23e90ef0042037c06b8715221127fe0368a230022003c00986491356283c503881d133a0fdc509841d01ba3c044bf8981192223442ba87b705d607744ff4f018026003c008899d0c9226ac503881d07ee284c06e806d144627fc23ec1dd224a1ed460a40b9941e02e45198c3308f927ee0368a230022003c009864913561edc89d89fa88fb003c0088013259a26dc5038649135601b4511897325a2008452b89711a9e0eb4035847d144e0c7c10b82c123ae03d438881dd0faa3c043f587b313aa1b7466b84470b4e45da8ebc74d00da288c008800f002619244d5897303ba281c19081c7102220744db8a1f0e2214cc7c387811386269c7978eff223e284a0e3c069001e1f641f5818f038d27b60c783ea88fb4b4c3e840b993fe00bc01891d7141e27b4968806d14461f144e28d8719de26fc4bc80130022003c0ee92e70172304c51392e9136102e60368a2303ba0b543878a2b001e004c008806d1446283c50392e9132202e418f81f71e6611f411840b98f76281c1d683b3076a282c04e80b90ec2207c96f52e9941e1d7c36f81f7046201144fd52e780da288c0ee80130022003c8778c5b0e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c5c3e289bd137e31f43748ab70baa2a5c6bf9315037613fc54393170f8a26fc6958dfd0d3628ec046808b13e6023c6389063225242fc853882b1126159405e88bca2534c8454741f9856607e411950a7858e44a2831ca87262e175454b81bb155e0cfc27f86e9156e16146388a87262a28ec04f87c5138a33bc54180fd008a216c3ab82b310120a541194dfd9bfa4c526bfd3130b2b4c647058a9a8b0b31c468144ffa62a37f498a90a70b2a158c2b287b70f662aac3de89bd18e23b9c98985d5137e25e454b8c7d138a361c6439063153620144008299030e34ac046808b011e2a3c99190bf264a13fc241840d0b0a2a1c0668d7ea64b28ec04f89f3176a216c413887503ae0414354833b081a284c0668584a14f2aac3de89bd18e23b9c98985d5137e2a5c98a8c87100a200414c81871a5628ec04f808d011627cc04792b50b322ed442d8449214e2a3c99190bf1b822a1c415833903ba02cc16482eaa14f28ec4f98101060e429a991c7bd137a31c47739313262a4c86402839b262303d4659506381ea10749918a8b150603fc5478d77900a0e6c659433f8baa2a5c0dd8aaf10ca1f044de8c71137e31f42c7808f067e2aac773931320c62a6c400874d0dba35dc23850638ab22f9a19fc5d503762abc43287c1137a31c4643833f262620043a690632356163c04784710db9418e8318a9a867f0cfc55f85d5152e4c5443287c1137a31c44df8cdb18fa28ec05780ad013e27cc3f587ef0e1e09b498888051002061c3a682990f562adc3aa93190e2e2ed454d91b1179d4c4619f8abf10ca1f044df8cdb0fd61c3c4218621154e17bc54d93111d8b103435b433f9d8a17540dd8aaf10ca1f044e28cef137e34ac63e808d0116023c35b86b9081a074499090bf26462a6c19f80cd05d60b1471d53238ab215d406e8a82a6431ae40e886b710ca2a5c03381eb150e4c8421e84051506011411881f70dc54c86219896d01d60cfe2c3833f10854c7e7628abea63b10346bd87eaa6372adc6b58ab2a633210c2f78aa70c42398a98ac08d0116023c3de89bd190e3cbc771cee5154535fe19c8ee28bab06ec5578a3b015e02a44f984790baa2aac7739313262a1bc43de8a87156e26fc4de8979190e35fc2cf859b1c1a111c3d985650ac61d5424f8459081a243435481d5104d35fe0dd85d5262a1ef44de8c71137e25e46bf5317867a2a0a6bfca8301ea2abc7739313155602bc05480ff01fa03e45478d7f262e127a6bfc6d91afd4c5e3788ab7156610344008a3b013e27cc3ab8755176a455c35287110fb62afa98ac5d51dce4c4c5558a3b015e02b4054809f13e612942538447081a21943e089bf137a25e46388c870b32167c3d985650ac62004402874d0532061c54386a50d521c3c0ea87ab104e2adc3aa8bb4a62702bc05586170c421a1455345d583762abc05780a90dda17542538a9b081a4c462ac856f18fa26fc3e088659ba22a0a0ddc0af015221943de89c5137a26246388c8703764c4c54b9311153615642cc8447094a1bdc4ee8ab6a627321c6388a3b013e27cc2288dcf0b3e49bc3d985650ac61d6440286cf030e408454341bb9dce06ea988c6c10b1e38e437b8439156e3a343a7926e90cb1ef44de8c1718e21884553808b011a023c3158aa30156185c05786850bde2a6c2ac85f3157e18cc31a8a3b013e27cc3de8ecb137e103463e8cdb1d1a15cc3f587ef02c213741368bcf176a1d6c3688295100506ee5558865154e1884555886503762a0a986c82b030e216a432d30d0a1906ee55587bd137a321c4df8c7d154e4c4443287bd138e25ac4de8c71137e25e4686868f1476027c046808b13e6023c35286a904d606ec55187dd157e37fc23d8ef10e3600bc6a5875b00c22f3c49b8bb5030e3e2c79d85370cb906ee3de89bd190e31c44df868f1476027c4f9856125ae3cbc74889530b320a6407e80f9037640c2988ca9b0ab21664746840d0add4c3e35487b505d511de2528477094d4c3640b881f26172afc23d8ab699cb0eb41a0806f261205940b5836907c61f8c14d8ce505ed4c261a082f8948f1edc523530786463bdc190530582e636b4981c01d01e14bee17d82f702e24bea980c2f725ff0e1c1c48074a5fb0bec17b86b90d7605c427892fb850a01d2946c28d2519430660b8c8724de16642cf87590f66158c2b290c0a4df305c643926ea5f30ab41dd80990ee14bde2dc8582a5eb13cc0ba80749193159c46452f38bda1f940c68163029d4bc63b2863f0a454bbe0628586a5db25442eb834f100a14140c180b502b20a64428885b176a222c4159157027a0b444a952eb8ab6187a974c7fd0b161ad417e52e78a9e170434152e18b6a16aa6f6c71b1bd94b6e40d92d307ce06b403a52d390360afc1f252d186e20ddc1d588f110954ade85b86550cb2149c0af8bd0a50f2a3c00b8015003226e293ec54f103e1a32918c02b00521ab2914c6df0dba118410a8042a3ef4b24166882aa3cf066c0894d7387422efc186874d1ae5475e07580ed02a146ee5418017003200544ce519396de49145984c1d893636b2393c3f11839003e0078726a05f003c8174787801e1e1a4cac00f132909c60078270a12b003c84a486b801e21aa895c00f2255442e007910aa27b003c89e4fe3801e3f8a049c00f01253f160078fc48123003c048403f801e) (ReplayFast.packedGroup 6 0xcfe71a808b022a2abc54f850d154e188454b84511506023c3268ee7015a02ac046806300ce42fc077858b087e101c71583451a9e0fac0a7833f0bda38b42b08aa29c572abc5478e2b1f09395e1618fb09c7334b407749ef803a27ba71acee700c6019c78e85b925ee34b421f89c1803a03ba48dc81110364c2a054c23915363b9c2e280a9155e270455b847b0e9e2afc408891b18c22a3c71a8cc31e3a4bdc7538493186d38d655785c50a1a2a9c54f8e390c42395c6fece4b1011270640d8f211e1102a611c8a9b0b8a143455380af01520234045808f1cbe27ac3799039153e0d1c1a284a7094a204431090bf151e2a1c541840d088e2afc7528feb1bfa43ba11cc50d154e28ec04f89c1155e08e455f8ea50fd627544e789d91dfe24f4638896b1c6a2a5c72f8a9f0c42352c6ff8e0b0cb24484311829924d2407271ac41d070b3e342b7423993822abc73489c1155e2044543808f011a022c61590bf123602b40558e3507da0e1411c8a92a6a70cdc5414e3583ba0ca41a28a8f15060b0c89d8e59152e231c72f8bc11c6a2a7a4e0c9c11833391455f49c193820234045808f08f62adc40d935106520d1c1a290bf151e2a1c54182c303ba38ac72c8c19266d4d4605680ab07d60fb41cd836b1d36200a4e0c68f015e02b43a6874f13822adc55f881b0f5a1ebc38786fb1c322a5a9a7c7df157d3ad631085591d694d3620f8ecaa697136c32f53378d1e1b32752c711156e1bbc752532586d6074417b4ee5839207c26f8c50d0379287e38a884a93831d3c55b880d1be1210e20484728e971d5c3c4450d943e2a6c0558843015e3b9454b85c10d0a14343a58abb011e022c7228abf1da62aac40c8ab708f62abc72f93368e97219428689c1143e2a6c7728a970b82210c05580af0d0a023c04593250c9e46cc5558e45157e185c054808d00ca019c3bb847b0f7e1d2c55789bd08ce31c453d880109922acc3a6870d0dce1f8c8a24bf18e1e2fc29a4d03513c54cb63f28aa29dcb143440e8abb1086287c54d80af01561ef44de8c711dca2a7c2da86850c2e2acc996850d103e2adc40e8abb0f7a26f463880ab108602bc50f8a9b1dca2a7c2da86850c2e200440287570eaa271c68e89bf19b62a0c9a48a87067a01148d453499c8a2afc286881f156e28ec04f89f310ae49b49a34ee5811602340478ee50c563b8a9a3ca3b013e0152772c50d103a2aec541881f156e391455f87bd137a321c63889bf19b628ec04f808d011627cc0478801100a16143ab8ee5154615849998e1710ae022447c926d07554d1600d814e8a1b3b9450f8a9b0a1a16d405780ab10861a24045808f0c9d210e50f8a9b0bde210a9a1c805030e166a9a0c36b0652274299fc5591d953c167828aaaa67b1bac3e8533ba302108a99cc451218224526bfc39b195d287e6bf8a1f015e02ac77393390d113a2e047808d011642fc05680ab068a08e474583eaa673163c047808b266f3b94327533581ea33c27d7c7571f5d4cce07e86350b353e9e2858fa685cb321c63882e4a66307ac17e4dd18eb6200a50fc08b011a023c77185d31086391455f8d7f1506163c2b580af0156022c047864f0d0a207440f8abb0b9a2adc23c8a1f1c3a2a1a50fc62b0ab228ec04f89f3137e26f463e8cdb12a231c464391b90ade1fbc3f585d71002036c39384d504da1d543ab874f179e287a6bfca9f1ba22aec40e8d7ea657278c4f0893d19b64c742b74d7b881a35ea861c6572371374654190c31556374454f8a3b013e023404589f3011e4cac30b86391546156c3e08e3f137e26f463e8c710ade200420b92eca6573b9c54f80af01560234045808f0d0a16ec54b841d0f8a26fc63e8ee5238e2a8a861ca8310ca3b9c54f8e45157e28ec05780ab013e023404589f3011e4cac2dd86850c2e18e4551855b0f8238fc4df89bd01b631f466d895118e215bc3f787eb069e175c400880509aa430a995ca9715062194045808d011e4cac7718e45157e156c3e08e3f137e27144de8c7d19b633bc2b787ef0fd6103420c841104da1af46ef81d1150e011411881c3038222f2861c26d03061414861532f83a208c2995c70f26554cb67e68ed8a6571ef44df8cdb1c8a1fac55f53298fc22a8a27ec4fd0a161e02993c75717694c9605780ab0d0a18e40dd8a9ea647107445a532185f603147985319834a196245ac7bd17fa1aa211fc9f3013e213c51d823f10c707f4415423f9476027c4f9884f109620ac45a82c7047e218a89cd1390a6d4c56499853697671c445d9531381ea47c2894c98913ca37fa831c5591dc1386620e8bb29bfb25e44a34d7f8b7a14322eac9530b2b23545f444ff928e385a19fc2c3058a3a2c54741bb83762abc2ea8a97067e13fc3748a87156e4c5c3e289bf138e31f44968d7f237a4c4c70c85949aff0cfc98a81bb155e13fc54393170f8a34344f189bd138a361c6778dfd0dd22adc2ea8a971476027c046808b13e6023c6bf80cd01662a0c07e80451c32161483188a1225220ac85f81f901b2037442b90ab15360ad498c858d1096103429790f8a0c72a1c98b87c5137a35fc8318e1995060cfc0dd8aaf09fe2a1c98b87c5137e336c63e8dfd151e1ba455b85d5152e0234045808f0c5618849898aa3154e4c642f98a9b157e37543f78a8b06d60d0470c4d7f867e06ec55784ff150e)) (q (ReplayFast.packedGroup 6 0x22c04790bf26a6362411f8a829b132a1c047808d011642fc9a9850d151e2a0c06e8045025a03d41a28d4f037e2a4a60ccd891831391619f8abe983330642868aa70a660234045808f1c8a2afc38b871915661f84551861d0a1a2a9c4f1919f12ce28ec04f89f31de219744008bcf1f164c9a60cc33f183137c69958dfe867f37c454f833f153614345538a830fd618844ea905713b137c66f8850d154e0cfc54d80a9155628ec04f893b15760d1c5438fbf152e1fac4ea89d713b23bd4766896b203a2adc2998df31ca6197c3c082b5051e13f40bf8bb524560114541522b8a1a2a9c04f89f3091a10645e781a71505407637a8c3a9be337c449e8fb193aa1faa6f8cdf11526023c046808b217e0cfc54d8a8301ba46e49964f8d86e24a8a7b5c0dd065a0ba2789c6251ad13b661b887ec988b3c740628c08923309a4132822c867f0cfc49d8aba867f2a1c0548aab0a1a2a9c541833f0b722a7c48c8aaf0dd6311422386e30dba07dc3a68ed9151e0cc43108dff13c6393466b8f07948e385a76cc0a915561bac36e874d1db2247455b4c45950e0cfc48c8aaf01522aac98d8a87067e246455780a915561bac2dc8a9f0a1a2a9c7698a9715060114046808b011e14cc24589151dea31c44d387810e9a41cc36f8471003a007c21981150432311485d49198b722a7c2868aa701522aac7698a97150601142288f13156e14cc48c8f069e2702a45558ed3152e16e454f8451150602bc056808d0116023c37a881b123a1f443d78a8f06520d1c3a6820301fe42fc784c6d11df30b0c746d20313190cfe0548aab150e0cfc6658aaf1d1a3be455b4e8d8a1a2a9c0548aab1da62a5c54180451dce14cc7838ef521f2122c2068e8d25ee2a7a783c50d154e14cc4d3923e847f080c161850d154e14cc02288ad1c9a3bd41198231062243e424582b303a60fc4227823e867f0d1c19f4ed98a1a2a9c0548aab1da62a5c2998a831dce1e047c389a7153e3bd491592f69c331a3c70c4ea98ab23c0a753c0f525a93a960e581f09d1727543f6438598fa25e41c24e6992f234ac7544cbb8e2232ea72fc7110fd538ee00d81c91e6138d600f84429c570b0c1884359883a2eca11fca3b013e27cc07d80f7176d08e600f8470815703341b582f8815308e44e28cef137e34ac047808d011602ac85f80a91576027c4f98a8306762a1c0ee823f0f661edc70388b505ce0bac72c826d09ba0fd406c806110a6391448488c5157e1084388804506b23f9a11fc23f155e023c046808b015642fc54381dd01522aec541833b047226fc66d89791476027c4f98e2b157e3e646e4929f1b82213c71a87b50592381c415871125c62adc7898a969c6b27cc04f80a91576023c046808b015642fc541833b047226fc66d8e2b157e37247cc8a87253e213c6e081dd1a5628ec1758953019e4aca715c08f011a022c05590bf0a1a06fc71d423f811e023404580ab217e14340df8a93269e08fc11c89bf12f2023c046808b015642fc5438e6d03ba316c26e868f1506143455389c712d627144c48cdb1476027c4f98f991b9211ec6e08953109601841648823126e0fc497186cb0eb2432429b81a50c4e197211fc239137e25e4047808d011602ac85f8a871cda07740548abb18b613744e28cef13122a0c19d868f145614340df8d2b13921edc1fa82e705d609b406c80cf047d27be3ad8803052a4cda055c0a91576363c66d8e45157e143455387eb0fde1c6c38e836b156608e44de89c718e22f044b5912101560ca41a08a8f1d1214345538f951476027c4f98c1f177e0b2c4258f9710ad02ae2868aa7015a02ac046808b011e0f8c1cd880512371874994423981521ef455d42258fbe1fd461e40a9815208e454d8ee70d36018c033891b13de161c71c8225067f2acc047808d011642fc28681bf1db108960548a9710362adc2868aa70a660cfc4088abf1d4a019c34d8ee704722a6c48d89ef15062a1c0228e2b153e3c7497b80cd081a10fc87c846d122e247c77a85af12f2220c4d380f50d5a37cc112812c9c570d1c40d8ab70a1a2a9c05680ab0116163c31081151c560f8c1cd921d1a9538ae4088abf06d60f0c1bf87ed19e22a4c4e78a8f133f31c47e6491b867e08e454d85b9153e246c6158347157e3a944cf850d154e02b405583eb07da0e6c1b58f6b1a95267e11c8a9b0b722a7c19f891b18562afc752850d154e18840548a971036267c55b491b84722a6c2dc8a9f0a1a2a9c3108a83067e02a454b80ad01560234045808f217e38ac2238e35150e077419b80451566246c7458a8f01fe0b0c66381f70dc61f341f583ed07360dac68088c705cd331e66383109c6b08e454d85b9153e02a454b850d154e204440d87c7157e2adc36e8ea50e9a3e1a715c239153616e454f850d154e188419f80a9152e38ac408881b157e2adc752899e9c5708e454d85b9153e1434553862115060cfc0548a97150e0114559891b156e3a2c2998a8f091649247f5491b815e02b4377875f0f5d0cfe0548a9704722a6c773869b0a1a2a9c05680ab011a022c0328063011e019c557868f123638d454f862108a22acc541833f003a10fc2c580eb217e1f8c3ed8e2b07320d141f6433f955e38d454f8a9708a2022c08a833f0a1a2a9c05680ab011a022c1a383eb07da0e6c1bf8d4b0776278c6138e491e0d) (q (ReplayFast.packedGroup 6 0x29be5378ae098cf01bc30a4c45967a1c4459b4c3d8192053a615cb2f01ba2b1a614c063002a265260cc50f09c215525eecbdd17d1302e0318017003200544db4bc78336300255fc2ab01152aee08885ac8117018c0454aaf80022aba55bc2cb1ae52ace2ac902484430b541104a8f866e44ea51dc55b151d06fe16a81be93b70b0c51d476f8dd6276a3b6c06302ca01d2307c76d01361dba305c60b00e2183a557c03724bd2aae2ad85d6954f0fe480b4a9f8f6a47da54dc37925a1288e0148a22952f00a45e34a93807640c2547c2c519052a2e01490dc950f00e481048df858a237a541c3391c0d28ee1968e0e93e7028c8b449db9d7645324c8ca25216515b639a856c92db029c4ed491b8076302a432c5b52505210e1519144900f145c42146c983964332286c0c918cd08962518511094d02b60318017002a00644c840a99b32023a008c0c90021023e03180150032005c527408d80c63512045c0172215019e5b3915516ed0196441894280c7023c046808b00c63a2485f406380c62aec432806480c7019419480a91556018c54b86f91f7e2a7c6158abf123624e464380ad01522aac0318a971da62a6c03283291f7e2a7c2ac86f91506385c5478c2b157e445c07a932b1aed01960548aab00c62a5c2868aa700ca3b4c61586f9068e2a6c55f8fbf153e246c2ac893918e2321c0338599044a111c36e833f8e9a37fa112c0a91556018c54b8065068e3efc54f8c2b157e1be448d8939190e3b4c54d8067222e03d419f870f0d7207ac2ac808d04362a0c70b8e0080cf02a45558063152e01941a38fbf015a2a7a032c06501522aac0318a970dda1bdc55d808b011a023c2868aa7155e2adc3a78066837707dc1a08fb3063d019e7488ee280cb2aec0318a9701522aac2868065153e06ec72284390b9501960548aab00ca1ae40f58063152e1adc216896d150e02340338a8f04321f0c4de8bc1044a2abc1018ab30fc62a4c11fc3a11fed08960318c29152d019e0318a9701522aac1a0810f14be4c1c1cd84671d7616cc3a687c50c2e31cc403406580ca019c11f86c9044a1d1a48dc33f0e1e018c54b80a915561adc48d84391535246e0548aab067e1c3c7628e10815f006c0f58f30815b14343108aa6813f03342bc40639bbe027c0548aab015e02b403186f510361ec2031cab3011e02340318aaf156e1d3c2868aa70a66022c3f08aa30453187440089e712d6415a031c22900ce11e448d843d01522aac04f808d00ca023c37586b900c6006c3f189f304a21f843a684c90e19018e0548aab0dd63b9c031896d03d639cc0778f1c93e714345538ab70a6608a40338479123610f404f8ee70116023c3f0864b188a2a7c6ff882d17bd246e6ef850d154e02a4555822908662a6c04f840d011a022c047891b10362adc2998ab30fc22a8c2ad90a520ad246e00f80a91556027c114808d00ca023c48d8ab313e61dcc37587d10d720d1c0f749f3880e007c04680651c6e1c3248dc0a9155602bc0568c80813f3a245458c19156e027c40a87df1879027e55f8ab3157602a45558c19156e35ac557850d154e1ef44e3896b137a31c44df8cdb067e28ec04f89f3123620043ad90698fde19641368f8b256d246e2868aa7011a022c047891aa0af187432a4c1998322aea782c0cf05d51d2e946874a9d130b5428681bf1d1139ce047801f039211c43714229845239160548aab1bbe1ada71bc7e304a108a671b8abb04522a7c0548aab0dd62abc37a8ab708a2143455386210e9e49bc4b18e529c6f14341148a9f08f21eec2e781ba9bbf2acc364c0a915561c3c3968e448ca718842cf8c471a9508a60548aab04522adc37a8abb150e4c5c1148ab7047e02a455586f50dd22abc543808d1bbe2a2c35e81eb043602a4555823f0d7a074455d8a83008a32ac1018a8f15062aec022850d154e0d04191831f01ea0e6c3e289c5137a271c6778d8718e234741188803100a04bc36486530915377e1148ab7047e02a455586f50dd20b546ef8abb0f86271c68e8a8708f202a45558065011e1af40f7801f08e62a6c28684791506174406e80451ce5377e77380a91556019403186bd0b1607bc6c4c01b01dd08fe0548f0484533b9c0548aab011a022c0478c1915761bac97b8a87155e2a6c11f8967134e278c6ef90bf26a608a45578203011e023404590bf058602a45558d890e1e0cfc98f4d89811e023404590bf153602a455586bd03a22a0c664c04519923962114ca87011e023404590bf0a1a2a9c2998a831b12011443f8d870916113c3a782291002200c3c4818b051a4d1a6efcee725ee2abc54380a9155602346ef8a8f068638da6efc50d154e02a455585331476027c4f9820315060cc40228c2b157e0cfc38b87190e1e394c32f86bd02fe069c0e88bcf046222c4629848b089e2ed43a99068847f3b9c60c8abb25ee02a455586eb150e08fc6ef905706622a0a82bc329155e02a4555808d151e38de91581eb1856086c9838abf1c6e1d3c17c83d526a1377e60c8abb01522aac3758ee725ee08fc77a88ad10fa14345538a9b155e2a1c2999057151e2a0c1a1804521f21064208922b03a207ac11a8231260e0ad40fe80f51bbe04b2915cf312642006c983505781522aac3758aaf150e080c54180450462074461586bd157e1c3c19f423f90fa2a6c5578a87011a) (ReplayFast.packedGroup 6 0x10f404c801b287550f63f28099003e006c1cd840d088636f42208071029e50f4a20c6fb0de61f843ee85ed287f3c6430b9411975229dca08543d8fca02646de801b003e110ca1dc071029e0e6c3f085ed2873185c9ff5437a86a50a678c8eff285150d64f18804a8673bfc5ca94319e3250be354942d961a077457943c587920f143d6542b974e3fa468354298d522e52a13cf19284b2e5445a8ba6a8472ea4743cf1914ee2e94a078e86a8432ddc3108b90a83f507423d93f5a7ea2db2a0ecb890c422dbaa0dcb730c422e32a0cc45116e1505e2288b4ea82b2e7c2288b509e333c645ca5413900a278c77f93f8a8232014a07c9e3281b3bfc9f9540b96e22e9c3de89bd18e2352c5c5540996ea18845c754078f7a50164de940398e23a1aa00cd8b10094ffe40293fd93c64fee68693f6a7f31ab45ca53f78f7a2e9a9fac621170d4fce3528b94a7e313a421e53ef8bde43a640f92e699ef33dc45e83a721d100b60168974a7db154c34284cb25e54fae22885590906314c495483180e201cc1cc439f90624cda1cec39d073e2ed29f4c1a50cb206240974829903e20a29f3c4e909de1a329f2c3b307d53c1e4a388d51e0d243e487858aa7c71d843b18c28a7c338442b7855b16d1138621484a109c2102a9efc5c127ad4f7616988bc9af73b346c387811af6120a825c13720954f6e1548218a7b336f425053d78dda4a429eacadd175a3f2c5c853d38912011456e525f802a085c92f53d1863a1b9a9e7c5b725214f362db916ca797162453180eea79311b402153c78dce1d943b38016a78b04441da8326a76f11bc1da83b3276d3e6e0228f9aa78711b437353c18d1a18fc2a953bf8aa61a329decef30b6e144c53d53bb853e1eb29d8c2151c061b9c29093bb1e8a067461493b11fbe07ac38353bb8a42067c1568016a7730ed40468341076630a419153b7802e4eba9dac31d27621b9a9d9c76b0ed230a29d8c7650ece30a244dc89b109d4ebe236846f002a010a4e1c019002a005c4e153ad842e44ac2d953ab896a148c274840aa75305cc07852c789124b1c24653a780ea10ec2c153a580e205ac2a98684a7473cc4078806f03e1347e19e80450f8a347c09653a1914608b29cfc33d008a32aa9cec6df042e02a29cdc27b05814e662888470a72f07ac17d539585f60be44fb853b27114e4e64f8574a72307b497d86bca71f0cbc3e1538d8ab238b29c5c29d058149ce8db9272a46b156491a87bc8f471e8c3cc8286a7130e341c580749823393447f869518214e1e40d8f20a70b09dc12a5383842e0c7a9c0c6f325994dfe3008f9ca10b1b7c84286e2a6fb1c3c6fa537b8b8620fa9bcc1eb0d794dde4df89bd19b631c4947937726f21d543178800a6f30e94935cf2524d54dde4de8c71251e26fc66d8f25100a300c318926b90ae49aa9bad0cd093d09361268016a6e7362c65b5371842a1c123d0c7a10d0d4dbe1c1838100e94db637680a8a6d70eb418f4dc39006300c6e152db86520bec800406380c64b6a97ac06325e94bee03192faa603018c98052fd80c64bf2007c063001d40be031902e8f0f018c3c3499580c62652138c06304e14256031909490d7018c435512b80c644aa89ec06322793f8e0318fe2802f018c00b401580c6005200cc06300313cde0318f368e87018c3a14f3580c63cd27cec0631f3936ae0318daa86b7018c1ad4c9980c63262606c0631819301e0318c069803018c600407580c601d29b4c26d24414d9e2ac861ea6cb15742af8bb8a6c71bc43b284650dc14d8696b8b84a6bf018c2fd85f700e94d7614182fca3eb018c00c91f4a6b714742908e04a6b3018c79b8746a6af305c5e08de726ab1ed41885353963e080c5c453518d0e1a2c2758552a69f20647905347992e4b5a97fc06325fd4cb6142828305fd013603186f3009a12828fcc063003247e25e3c06306461b8c5e386de9e9b3d343c053298b5a4c9e0628112a63f113c293848aa6370aac10c53178b0e162c2e0843ea617018c2fe860100e94bc600d8c27068603144fb52e390124b467259336a567018c00b8015003225c2951c9e312ce18846ff8f95005e1d6c32a8ef10fde1fac5da91b704da2f3a948c063087246cc35b86bb14c613cc14180749eef26244f28f76a5071884761485d8a2e10242644135979e209c06a813510b9497e0878326a493007408a4c3d832a30f291fc46f0a8e4bc2911c6e90dbd47de37686dea2db118c2d5516986a617626efc19f1bbd2a7e54f8952830b17742eb81852521453615f83eca28b018c3d487a7057e153479a8c990ff904360868090a2771c3c29287a6a2171884714855913c627844f3893d19ae336c4b58e111c1616643f587ef17be107c0b084550e3a44e286ec7af0f5214943879222a19b018c02650b38a1e45b2852c9e1177d428e1d082cb062940c62a98682a04b06f457e502188f62c3a80bc0630ce206c47ce87ac9e5349a432c4ee782b228e2771c0451e513b4e2de85aa9d13085c36f4e7392a627844054e458a3a023271bc81d160d383e31a8805030e1682700c6ef0dbd377e31d90be9b3331c447e88051002175c14c85051b8535de10b8345063d35ce03186fb0a9e171c341804d208612942028da49ad72bf41658afa9a8b186432a4cbba1461faa641cb3d166e2b8c59c8cbb1629320659b81dd15c5)))) (q (q (ReplayFast.packedGroup 6 0x45c43e9832917522e54a18898111a22c3478f8db905d20dc464054298f361e54a1483ba8f2b3bdc3cd84c507663b643c98ef700d20ecc40f879b25ce4794381881f0f2a1a2497983cb002a1d94a3747958f2a151c047544b868227da77bc7930f36131477b83bb01360ab414f8f5f0aa21eb440d94550afe512aa2ac79b0776026c32682a9055a51542c387032917124c2158c37018a024aa2ac5870dce1014a4d80429def1e4c3cd84c50736103477b8617293e15fca45864d0a42144c1e293ff0dde206c3d683bf28a9522e1d986432915527e30b93ff293b206c63053b5803200547eb4ef78f364ed437d86ef1036479477b8c610bda15fca4053b58f364ed4a4e85870936173aa4ed45f0bda3c542038095293703aca2953b587664ed4a4c849b0e0552662d685ab1852525e087846900854ed69d793b50b655256249948ea927517c2c35429a9063d7a335c6690cd61eb29cac6f128511e6e04c879a9ebf1e4c1cd809b012e0ab4154829f1e2a17b4a2f858709364e547af85c30b6a1bf4a14d48f0dcd3d7e78a85ed28be161c24d840d29223c743e387cd1ebe0fb40b3814f003a10fc23888310dce0bec0e8946d2852278aa48c49b0e0d523e2028470a9033c743e69440a72b1e4c04b945f0b0e126c14f82a9055a026ca2585c328de13a49ca843ea89715443d683c507860be4a295395880a1b9c3814551893213a42a847938fca1e4a76cc63b291531ee0f9828694a720144f18d0d0f7e2e9a3c9c7dd18f650f4a128dbd098a3b640cb85eb28f6126c52985230f261bec379860e8f2717ac2d581970776517c3c9860f0dae4e54a20d48106454e561948ba9174e29dc7474a538032005452984428f270eec3788ef72882148c3c9868328a60d049ca544198521dd41e283229db336f41cd840d0bda520ca208c7b1b7a17b40cf83bb098a520c1a28617287a0e6c2068441088a0064039863b0a42512c5d4880513c627840f88eff19b63b64a42836b05ee4092a25c3450736206c37787ad03e20efc17b944aa91b11449c6548b8032522600a89b0a90f20543d654838c2e0e6c9ff543f879250faa2fc0c728bd5206064811498f70aa41568097284a0e6c3ee86e72902520c63d543f878e1a3263dc40d287e50f4a128dbd081a17b4a3d849b0b5650445ca8c7b1752506c23d941ca90b29dc3f65483a9020ab414f943d10361eb2a40d42505520ab437394370dfd51fe23d8baaa8fb362ca365437855a0a7ca1e943728de514aa3dc441088a0074529543d893213a42225437a86e509415482ad0dce2e9c78c840d0e0612641e2943d05ed51e60e888b4a86f0a7c1569389078613a43d6542ba5e61a12a12c493080a1102262c7e5098943a60f38286a00b20148028ba6898b13143cd8017054a023487486b3039d4d6e5cf8af516a22c9c56c92a716e51e6e0cf81970f3543a63f09425012e0aa415290e90936073c00d84c51e2a4d6ca15840d286d4d6e9ad85eca1d350ac2628f15012e007c00d840d087e01c40a785ed286e43a2a15c2ad2856124c7ee542b898a3c5404b801f00360e6c206843f00e243a40a781d10bda1f7430b942b0dde51d4a09547794ee1ab43f68b3706e22c22a15c39b076650aaa12c7e52849092e12581cea8233c64a08547594ee2ea2a39c47b1749509626294250d6643a43f08f14a8e34e2417b8177065203343e2857516c951b6402880328361d3ca0e5425898a51b4249801f081a110c6de942300e243a400d814f0bda1f8430b8017055a07447ee8f19284a1bec5d28b950d52500c4bb5425802e3f74a12546f903e1eb2a12cf1903a25092a1bc1d10736185ca1b546d803e110421e86b309c643a68749423833e065c2f650e9802e023415281ce898b1f9426294230936124c21c84350fc2026404d90e907754d6ea2f8586a1d3026400d858728be4d6ca3290e928d718eca2950e98b0e51943ee90e90df601a4a34d45b28cf06f459b8b3908f62cf2874c6ff21d2514aa32d45101da079c03a535b9c0a4d6c28d85eca8bf05940a7542381321f9404d83bb098a508c359843b28a2517c31d94638fc2514aa2fc7e10132026c1dd94590036517c382946180d2514aa2fd4530a8e207c34492f30796517628d87aca8b706f45a054598136026400d87e1042a073c9ad825500de053c2f694578a2e146c702542381321f9404d83bb098a007c00d840d087e01c427184e9029e17b43f087dd0c2e18ec290935b0e06508c1cd840d078a206c3d687d3077e15fca2ac2f9289706f457e8c81286d50f60e888b517294e5e16286289db329dc76c8ae321de2cda262c01f073650f43599397096e145c262850f0a323fc421e849b0b56502ea0583cf8d060f3c3425445940e1ef2a1dcb630ab22dca9a9d35315d94e5ea1e86b30fca026c04c801f081a0eeca22943b0dea3fc41a2944b0c2e190c31d87e10fba4e5c17b9453837a2cea9cbc39b10624e5c066880513c624f45b08575289b15645b8543b8fca50f404c809b07760e6ca1d944d0c8618ec3f0940aa8a34e24a27c34105ed510e5988559165d4dc600f843d26e2510aa26d4452897026400f801b0fc217b4307814f00e210f424984990a45512600f801b0bda053c038843d288f126c24985aaa88b1acc04d801f0fc21bb410a843d2887073c0398254a8771f94a1e801f0dee) (ReplayFast.packedGroup 6 0x377c2bd85ab26be16042f7839b0aa210ac1e29481167606f49c486fd07764be40cd8197244e032c37381e700811bf677b82f8878b377c2a8849905be13bc2f782a90b021bc4a2993890dfa0eec04c8775078a0be237ec4ef28a64e24984455185be13bc8c78ddf0af616ac20685f90bde0aa49af858123ca10fc00f86fd0aa202643d183baa84f336c1b594a88f47512ca2946fd84b20e6c9ff86fd28362dc43108b91170e3b5c5c746fd87360afc3ca86fd0a46023ca3586e685530b7c277918f1bbe17e49af85ef081a026c15682a9054a0a7c2a887a308561b9c37e94371036240a37ec6fd284e240c0e8949e8f470b7c6ef85ef01361544277918f0af64d7c2fc840d087e1e8c37d86f3292e34b4a3c5497853e0a941e183c9050e51e40f38a3d012551e6a338ba88f470a9415482ad28fe1e8a6c7cb8b0c422dc23d1cd8f12062e9c5ca83c328f21e8aa44c09b0775521e00c8017291151fe3738f189b1f51fc6c7899fa8ea267aa3fcb99175e2ecc5d54ddf8fba377aa3ec81118c150fe15f9486a8732d7499f8b98a84b25fc5f58c91138a1ef45b28e1116e9377e16f84ef088a0e6c2068ddf28fa50e26efc40d05be13bc6de9425287a3694222849b1bbe50fca3ec6fb0de650daa1fc5ab1752007c1cd943f28ea1fac60789cf18e2200c3a685230dce0064a35c3b5043150fe1cd86f10f2a148c00c8f19174e0ed45928fe916762d845b882cb26cd377e16f84ef088a509420682ad05521b9c6ef86fb286f2ea4a3a8c0f9e32303a6efc2df09de111424d94250b5610346ef940d96ce2ddc99f8bae9bbf0ab4a1282a90dce3c64206943728ea303e3f5940d13a9267e66d87eb17510b7e3f082de8c534bfc17e44c597322ebca3f8ba0879f1ef445a89bd166e267c59042df8fca1f7460782df0d6613146ef8433087210ec1e786f50dd618a41dd809b01263c542a984731ce251aca3e864d0b862074a1f87d2a8fb3c742dc80c50b5d51ae6dc940b8b86514a314c00f28c10f3e1cd943905be1acc6ef843b098a10cc6078629079e0eec0498e7101363c541cd94a4879f10ec2198c0f0d660e6c1d9800f079e51aca058ba728fa18eca44546b876651aca5143cf87360f3c5d38c758f7a31d4802cb9d0e9e2e921e7c6b30876003c1d98433181e0e6ca51809528a60f3c2bf94a1026617b4065851b0a2e4f42314c2df1bbe10ec2198c0f0d6613141cd94970776024c3148617200a39c69c48e708c53303c1dd809b1e2a0e6c6dc85ed0afe04cc9138628a92f0e6ca1c9496801f0d0400782f6a93f0f0c143549785be1ba46ef8439081a527c9cbcba70f7a27146c392ef969e2bcc5ce8b7125de2b5a6efc2df0d66377c9cb86f5292e1e4c30b839b068e0bdc1b594ab900a278466d94a98fde2ea2a4bcc0f0776026c78a85ed28be520e9138792a88314342d9539785be377ca418c0f0776026c78a86b3073617b4a2f92271e2a17b40998629974e400c4df88e3161a3c7c59d86291751377e1d98c0f05be1acc26293970dea1bac37c93f72882524c6ef9452a9270d1491554418dd6086c37a860f068a1be42f694410bda524ca4b85bd260e30f42d38071294f155c2915397873650e49cb4ddf8c76377c92892b2a9471dc4047540b8c2e0ecc1cd8643002a50048fa53978766303c16f86b307365244a5194a72952502c2f68133272e2ea2a05c39b1e2a143c9fb849b281552a637b9453103e3ee42748547003210f2a53c6e90dda4fdca52c5ed02665286a2a8ba70f7a26fc47194a11619528e16f86b3181e52441cd9447294604cc2f693f789c6101c21e5397a72e4fdaa4bc5ad292e16aa9cbc9bf18ea238c586939716721d3c59e54a3961a2ea49fb89bf11c652869cb8b3aa93f0b7c3598c0f098a52441d986f72926514c2a3881f0d120f2c0d883c728de4c1c28d949b987a17b2a49cc291a1216caa48d4510682138c17d945f0bd9522e59f92511621464e58d919315d151de9c482fca8ab2d049288b12a8532cc49288b02a5df11444344f5fa6420c8a76cd1cd13f13196a218b311c2e2b1a607c0991e2a508a3cdc6f50f272c349288b3a8cd7319450442df8fca1f743c9879b098a0e6c3358ed907764be404d82a91ebe4bbc31c949505be170c40e86e70fa650fc24c870085bf185c2068707093610ac0498c0f175220144f08cdb13c63bfc5299477290a0b7c58652ef8f363b641dd809b0c9a4bbc78e948b0776026c326839b081a1c042dc861728ea503ca149412a5df1e6c76c83bb0136193415492f925de126c2d186e70df94bbe3cd8ed907761c1c21580930dfe4bbc628540f8b0e4c9c07593c90b5d3b663cd83b3281e3b64a07861707361034a2a857f27fe0d14a3a880513c63bfc9fc81d105f650a2a2ad40f0c2e0e6c20693ff068a31841e19475073620144f18eff27f2074417b9429837a32066408afca81f503c0349491079f1e6c6dc8f150a1e0f3aa07c3b30f360e6c20694291e3251545d48a77281e51b2a40d47d174d5156a4c849b0b721bf2a14c3b30f3650a437991e50bda36e4a2f948101161b6436b852309d2155aa14cb3b285252446dc54299e2a101c04a8ef7147a06f277bc34128a536e6a4985ec8f2b1d349fe88028cd71e4c3cd840d1dee207c3ca83bb01360ab4154829f1ebe1eb433586390ce24e54a148587019a)) (q (ReplayFast.packedGroup 6 0x1a1461e83e106425354a4554ef8c2e18f431d94a3042e294aa15ca4f1fba50ac31e863b002d4d063838493093610349a094ef0036539499f54ef888601c407854ed8c2e294a9a0c6ff0e0e124ca76801b268153b638384930dfe512ca75d4d5174d4d063739475149e072417d82fd174e4d045d443cf8fc20f3a37ec6fd13c553a60d7927ca9cf03b4075938900ea43a40484bfd837a2cfc59b8ae319022bf459c833917f953962d780c51fad2f161d08bc497fb1efc5fe8c5aa9c7517c17e4d6b96ee2e8c6e78b54932b3c7c6b5421186420c7c01f821118510f3e3ee83ce8b270e8458c43cf85520f3c30b8593132a126c24c8a53174e530431e863b0c2e207c93e94e30f5a1d3455f8801063e278c74ec3291d39538e1ee82bd29c330a41904995879e164c30b82a9132a294aa6fc767057a51ba4cac6390c7618f44ca8702a7fb4ff44005395842e0c9a4cad395002a26540458326a72b1d9c10b9394a9a3190c32285af14be30a49128fd68b270f3c30b82a90b26126c37894d114a553761d08b24a9b72c941998af2a9a3178ca68840d28a62e9c78c8b95116a0744a6cc341245553364de94c798e23f4a9e3cba71e321ef44df89c5137a34344bc8d8718e2217c4028b95116a1a94014826b175229c459d8b71173a2e2c0178ef120cd164e30b87030b26294e9e38b3f15ee2ca456d83a10662294a9e3cfe924bf535c5294fc596820e8459545938882164c2e786430c8a169492f83271e8a01022c9c5e30b0e164ca2980eb1f863d147e245938c86191492f8fd7042a3d142d493c6879f10342c984ef183a36942c094c1231e10fc2d586f11e32514c9c4947705f207441a08ba7116a4fd41e747a3a8a61e8c0f394768b270aa42068593103e4f4c8f2843f0882531c2f6807109a204cc61e94c92999535e59283a116755336a6694d396822ebc5958b7715ba0b2c1d087bd1fd22f0c5f454cd974e1ef47f489bf138a26f44e38cdb11c6361c6388bc11a3a217ca6b53d3893612643414593a9a64f4c37894471e322e9c7f487bd137e26f46388bc116762c9416583a11f9a421c4a9859323254f4ea6994cd23ca10fc2f6807109a230f49e954d79db25362a62d4c516494f4e8f285ed02661034a6b85cf174e1ef44df89c5137a271c66d88e31b0e31c45e08d1d10be16cc2238fe91db253645aa93d315f153665928b3b05960e847a38bbf210e4a841308c0306ea3e5c01b8bd0a9af1c0c8f28db90b5a0264a4a93ffa9aa2cfc5ba8b8f165218841d093fea9ab1ef47f489bd18e22f045928ab71675534ea6694c70936534621a858728a632cca67d46501d600faa66c443088236f403886f1288e17b461e945319662e9c3de89bf1a1a31f466d8ba914522ac45388b2516e22d845ce92a31715532e2f68685031a36e2a64c5b51a51531e8f2843f0bda01c42748c3d064e1c0c7a286d90dae085c0208523029a0052a62cf471675530e0ee8b12a98317bc6d254bf81323c52154c7e5055152f6802880313ca3b343c48ba4a9770d1c17c54b98c76148aa56cd97295a16baa5bc6f50df610faa5ac2a5053e0a1a99fcb6116e24cfc5d34d839b0616aaa59c7bd138a361c57994b1969e43e456b54af8c422e2aa56c643185152a65bb8b131656395c56e42a98fc20aa2952c1bd166a2c545718afd165a2ce45988ac7040618849524c1d8af6307297cc1bd2565337e66f87bc85bf0ccc5e242a985be178c15450e18bea01d26c1c19f0c86023400c82ad0dcd0f1e5b3855916ed0c6631c94890c290aa615486b305be10341e3801d080a10b421987dd0632360c87092f928aa4914a148e11127a2754a4052f98b5616f4a294d838fba1acc8708705081a52942d9819b1b064be4a41808d0dcd360e20694a51b065152a52d48b23cf50dca149251267e2c026c1c39b081a16cc18e90f11b06313659f8b1106e23132870d48921c131ee07882fc86330f1c16f801d0fba0aa421984050d6613bc1cd840d0dd21bd4a4f85f50632438463d91e70b6531ee5d39001109a50dc63d94279b6e2c32870c0f1244d0c66a4f85f500ea007c00e9427294a19e433a867721c20e6c2d98319057e240c1f6874d06d623a2626cb65167e2bdc56d8b1101ba0cdc162911291d331343f78b4116ce2ebc5898add058a23a2626cc4d139d529600f85ab21c32e9c42694a10fde0dac15f83b321c1509e5d380f1284d52865b3933f16ed509e17d82fd06521efca1389bea93f1854a4bd453291305cc0ba82fca9070264a4443c785be0f1c2c082a90bde1acc9139452a9032c34a3ccdb7167551ae59880ff158d0f1e15486b305be36b460e84990dee1f741e35437965e510c76543c789de520c0b98615078e1e4c9ddd38905ed0f1e1e383c90d1549165979251160143ae64f8e1085531f8415449b78c423a624d9c9b312ea26dc76b80209bbf065c065809098f72d045958ba3175e43ac57c46fd9c9a34343df8b3f15ee2e849228b288aa316ac24d84ef088a15ec2d542a985be178c15443c5a7120bfa1dec2ad27750aa616f8ddf26be16042f784ef078a0aa42159453068e4e2451e82ff03ce26c2154c3c505520b7c277918f1bbe15ec2fc935f0b02103421f801f077a50dc12c855125f24a222a8cc6128960f341e18c7a877b096415f881b0fa634b41de8c7a878b0aa416f84ef231e) (q (ReplayFast.packedGroup 6 0x2cd459e8afd20be14cc73189c50c2e18846c38b311f02120a079c08f09de03bc35980f30dee36b42c085ef28ee518a18cc7e1167503ce8d3808f01de1c1460e84ef0d661034249843901e60c642d586170c7206f45718b39167a2bf43a78339187d0c6618c944681e7479ca1b945128ee03343de89bf137a31f4638857916be2d8c8718b18811f1f7407787e1011e1ba40798bc49ce32e9c0b1c7bd137a31c40b18dae978b2e9c37ec16317390f860b18b3916462bc4a5f83a106661bf20b1cb3b15e62f1459240f381de023c37486f701e61f8435982a902c60f8474e94530fc203bc04786f70dd2058c15486b301e60f8421d86b328a10f861f0863929b2514a1f0c43d00e24fdca2485ed187a16cc19384730136086a0b1c0ef011e1bdc37487e1081a4e5a047c0f30fc203bc154808f07c2058c74e8e7128a544f628e84729ce31acc5d3843b1ce23fa408987c5137a31c47e98617181a16b2847c7bd18aa43e274ec6390b6a36e478a85170b55058e1f0913d0d6610f4038816304af53b49fb85ed187a17442d641638e0a10f4039807127ee18e42f6945f187a058c2d9801b0db21b549d78257055e1e4c17d83d105f90f869ca913d0d661c141f08ba70f2610ec9c48e9d181a36e478a851727fd0f8689e86b3174e10ec3c9938907c23a7630b8fd313c63a7417b43e1887639c460693891b72423c9f6850f0d0a0f8417b5395a27a4fdc359840d174e52943de89bf137a336c6388fd30c2e17b4a2f94d305f94b6e06682fca11f1a0c8478db8a27b2e9c376821da00a08727efcc7125b53f3e5df8b24811f03cc3f080ef05523f3ca0c87050d660aa489e810f007e516478a94a31fbe023c2d485a71b72512289ed395227a0c9aa0cc49b09261bb4a2394d10652185c8028c3f174d4dc6a0c8b8a9f9f3f3c07987e101de1acc15493710876003c3c953b1967a494458740c9819200fa9b8c705081a4dc4a5283411966524417d864d0a3a4ec4a795371887a13a403893f70e0a4dc461e85ed0c2e18eca4a94a3042e1b9c3a6831f06520d0461f948aa6e34e549b894a30c760c842e694c987c21a129b8d395294618ec7dc4fcf81de1acc2068439086e5144a5240f38fc203bc20680991e2a053407986f70dd211cc65393969b5f5074a5f4c65903e543210ecb250f7a26f46388bbf167505360ce821c81e71f8404c8f15055203bc079843908761acc3828c651f9e19142f68daf029a065403a80910b66532436c882126e209dc0e74fcf88721c1404c86b3292a3f3c9ff53fd963e188458d4fcf813210e421d85532a1630343c94c658e0a003c63293c50c8a044436c85b298cb1c1404c80970ee23c54a4a93fd029a17b431e9452843b06542f640f381e6026478a80970d66087421e807309d20954a8a951b0c2e19145d387bd137a31c46438fcf18c9546e04b807304aa1c142f6814d032a02440e786d90b662e9c3de89bf19b6208404b8073058206341f494d386d61fbca6955158e0a18f4a8585ed029a065404881cf0db216cc2e6550d8c7a54542f6421d81e6026478a80970d66126c24c86ed086e0874a8588212a1a4dc430b8ba70f7a26f46389519a9aa20029b8c5ed1b5e05340c6807501220fa413981ce81e7025c3599519087a4dc40388091029a042c0658cb301e55466359849b093210dca859517a8a2514aa8ac18d0d11544e15d8286978b0b2c1998bc4aa232cd43108b30aa1f00e4368550d86d610dc9c481bd291651545718afd06723382a85c63d259550665ce8b4f1d6e5064241550996de541e70b8ad4949f293c5b855058f12099c3c055039b6e2cc2a80cc6314013eae0b38faaa9ff11446f354fd962e373c5914163829e01c40b1843d29f7126c24c8684a9f32dc47088b60a9ef2d7c5ab8dcf16853dd60b88f749137409c55240ef8fba03ba0f0c89b03c13f761658b28949f385c56b408f811e3f7452754f582022a4a632cc65162953ce062803e81df1f8407754f1865e0cec56254ef966e2efc59054d5a97e1d3c5938fcd167952fe59c8fcd164500b600a8c0b015a005c016540796ee2d9c5898cf315b91dce04b8772a7a72cf46db8b0ea683053404852dba9ae200a6c6c6390b5526ce590847b164d0f3e5d39407174903be1e782a926821c1c24c849309361bfc4d98d8d2982452c07786e725b6532c30b863914a60c9c0628fc281df1bfc38394ef0932126ca6593d30d0a3c540d883e1013603bc00d80c5064208626c6d45313671c1c9a084350932126c37f89b32982452c07680eb00ea363436b92db299618ec3b882a7012650ae0f381cea5b7146c78a4d8d8932124c24d8a4f2856079c2f493d30d0a0f846c649b3a6821c1c249849b0dfe26cc2f1858701d653ac9fe86d70a420c9c18f8771007e0bc47ef49b3a6821c1c249849b0dfe511ca5f858126be179c5d389b30e9a1b5c96d89f70652363c61f52db83ce073c13b82fc93671b9c4d98a3d01960ca418d94d493672e9c4d993fd03ce4b6ca6acd8f24bd52fe2c380ed01d653ac9fe86d7064e30f408a94bf0bd94ff67028a4ea6831bfc9a086d70e9a110c6d294d50c2e4ff2a6ac0711b7a1c1c24986ff0bda30f45d3832729a94d0622180711b4a1c1c24986ff0dce4d04a2994f10c2e18f431d808f042e522c800925ea9e336f438384990926126c37f93d30bda) (ReplayFast.packedGroup 6 0x50f4222868d00e61f340f88fc31e620c843d0c9950f41294e40c85c30b0e1a343d28f751c711e8678c87a1280650ba3d0cb4b16ba2db4a468b9284af15642ba893918e2321c45e8805222e0c1ca7e4163a672103412b87e102c61e842159447267d1e8638387a1080e1f843f285ed003a101420686b308664cfc2d9814d14a517ae9c485eb05fa051407847a1803a101c97994fb0e0e101c3f087e50bda00749798405086610c41e78099029a154c65385cd0d090f3e35985eb0f25058e99c82570fc21f94154840d079e1e8437b84290856511c3788f1917fa4eeca6981d1281251440b147a1880e007c3f087e50bda007420287a10e0631940a694531ce332cca754c65829e01bc0f88a538bd6514a3d0c407003e1f843f285ed080a007435986e928a617ac04b814d0436329c1938e708bd74494a7143cfa6720074203825725e60f8424d82572672007420387e105520f3c2068c650a4a52cc5d343e18f421a121e7c5ed0fca4bcc892881f07d21e9434442578fba1f9499c82a9081a1f841f08257079e1c1c2159459267e191400c86ff0c2e294c77b9382879f095c3f08617080e007431d86390c7a006437f947114a5095e2f587e10c2e1acc2168433086252941e7840d0c2e101400e925f04ae51443c942579042514c12b947700de47147ba54a5886210cc35985eb0fc2185c00e840d0c72497aa38c21728160c9a92fc79328ee51447e989e301e224f468687bd02d651c45b2855916e944263f0948513c6335ca5243e18fca4ce4a55925f081a1f841f086f117fa10ac2148617003e0aa49c494d30c8a4424a76944b02d63f92a69cf1914a64eeca68c1d128a1497ea5593390fca1f841f082a90fc2185c202801d0e065344321864524bd534630b945314a63f0c65954aba6721f943f0801d055218ec31e80192956126431e86390c76185c40f82bd0f5a2afc08a832714a552ae99c87e50fc20f8431e87e1080a534438143e18c2e1acc216843308621ba4a558ba72a2e0f82a55c6390c2e52aaa68c6170c76497e00c8767245a294a884c61729a244241948ef724bd534640f863b07d20af400c51c5a38a4e2c37354c59602077457354a5a94a2d3aa61c2432a2553063ae899922cd52ae5d38b4f128a52965b08b9d16e2528e2ac8dcea92b144c29087aca9232e745a78b7117162e948028f779eee20da4edcb2516e2276c56b5485a00a2002a30cbc11c555166321933ea80b50145d2486390c6213aa24c51d0a421b9a125c24b0426005aa1cc247039d50de8028e96a5072d3c5d29283171550cea618af8a83f0b0c5924d6d9ada2842a0cc81f1f714ce63f28440a5df2ac45388b4f173a28a456b8af326724bbaa09c7cd1e614eee99294250d514c96a1c8b6c8497092c00b44418fba11027efc2cb164911061e2808f055211047ef93bb0dde398c37991e5087e01c427780730dde1034992857f0f8e1f3417d8a3d03a23b9469287e128ea506430b94131fa64fe47e254198bda4bcc0a783eb012e0b02992c58701d61f84a3a9325183a19143218fd70c2e528c1098d25022616bc22383471fa6278c9fc8ef516aa2eb457c8add172214cc0228486a7f3278c4f08eff19b64fe40e88e9f05ed4c962c387e128ea03ac1a3940b19e22ea4a0c8fd313c6278477f8cdb290a4c949fc54198c2e17b46dc92f30266025c16083e306d61fb44e789112989502e0a68114a7773f7c0478441078a4eeca0594629f8f026c7e3540b8df6103440d83470fa615fc2dc82fb03a21f8478c8b950d52500e4bf8c5325dd4eee1e293bb0e013a1e3f08ba9174a507c74353ff97525074a0d93ff08f62db29ffd41d0c4211ec5c353bb9fbe0f14a348441086a023c1e28347271228f49dd858126be0bfc0f393ed81260254048802ca777110421a9389011e0d1c24d8fdf0552161c076807505ee09d413d83e329ce06ca9b8c47b166d3f7e04784411fbe36f43778e629fbf023c22085c3078a53042068fdf296e206427486830d1a185c3f087d3068e01a41ee946f0e9a50cc4f194d710153f7e7318441011e36f62e19170892726549cb91e7092511066de808f078a110437d8e638fc21e4a6dec08f078a110437986fb088636941548073178a1f84a3a8ba9200a1fac7ef89ce978b0d1c6de8cf11a4a0534772949105ee185c1b587e117522e94a429403139d0f163ee83c48bd33bd49b843c5811e1acc5e2843b0bd216041e28e62a72f26545a08ba3175a2be45898b2b1f8a080c3a78bbf065639428f3d251161e2c2c56f8ac315f6080c3a783311fe30e847288bbe9f031d3c3684e638bde518a1e2c347078917a65e2808f0df21bac7c087e12816161ca308ff10bd2487c73185ec9fe3502c2c380cd0df21bac37a9453103a487c9ca8617167640145d494291002479c4f183711fe14e562f686830a1e3c528f3c995285220044f188cb1fe249441748ae306562c527f8caff206a2c2a2f4c8070bd2365a7c0cbc50876023c3598e9d868e4eea731c6450c864c9c23985ae9907154c04c85131b712f1604786b31fe21f843cd80710df24fdc6d686eb0d660d1c17b82fb29262f1260ed49b0b592f161b580f1018e17b430b94d72955124e6418afc81e74d6c58740ef8ab23c3a047c7dd234e03bc07986e9011e1bb46d685ef0b02307427786b3081a51dc0de8b2d15c6))))) (q (q (q (ReplayFast.packedGroup 6 0x29c455885d30b1e0c0c56b9325808a05fa952c07327211e863f087e50dfa0d044de8c711002200c30b839b19660c7c3d08fed0e8630f435e81ed03d64d7c03a821b251217b425d80928f4326f463888030fc21f944e2898907362cec1d1880103162e7418f81f70c2e1f842e986d10f422ac45388b4f088e113c5b885ab060619442e84d8f8fba1f943f08d8f175131d61cd8c74a51303ac2c551f59d9a2e945c58eb70f01449659e8bbf164d4386358872f25f53d5634a86ca9d2b114474a8f54a11b40144de8c711f9d41a60488093068253827d5c2cb05bd1a1607686849c730a4449b8e3882ff06240bf4ef7819e2a1a74ecb1b0742464a743c697211939c619c833d15850d36100834c82ff05fc0974e398912122c26c85389c672b8c1998b149b731abc0474d8f961a1ef46bbc9bf1a03336ca3c4c7b866e04b2633c617280931368028802981f11446e786cf0ab22f124d8c2bd055d23a65aa845116ed21666c78d00909b34844014685a6be162a1edc68307b61a123d1c01523e91e562ac88588cef17c48704615875e3bda2f1c5ef0b0515461bb87ee89bf20144008299113629c45148ba9169e2e2c83487ea8937173c2c144458eb6215a220c1ed0c510f1642b88bf05710aa60398c6684b3240c03a4163897626c20a6c14d09de023c0b186eb0de61bbc2f4843f0b02007c3f087e50f26095e1a389f682c7023c0b1814d09de0aa43f087e50882007420282590aa2095c2c0935f0bde514c73887a3022d0966374879308661bb435984ef260a51da047c7dd02c6023c0a684ef04b211141e294470bc6126c3f287e1133e2784a42941327fd0f160478259029a13bc2228163081a1f84a2384df011e05342778259088a1f8478c8163288e1f9420683c50c2a514c9dd81d129110f162068259011e1f840a684ef0886058c22294470fca007c00e943d0bea207c03a890301e20f143ca89f70682535a26fc4c528ea303ca5043c5a84a50c4992425984b20534277808f0bc61f941e2801d0d661f8426f8793271231ea26fc5f5292d09663ee87e5078a10b438287e1011e1f941e286b302c60534154840d09be007c2778e330bea01d412c836b1b7235da12cc2bf103e0fa4143867d04b20a9c48144df89de10142d5840d1c6617d433b867509be01d4481836b27121d34474884d16262d041108af8909b1fbc4268c4c9c6713bca4f44df8bea19e433b84df00e936e69fd89d49aef1fbca064c6596b614cc5a14bfd8cfa0fa25e2cae704062c623d0d4170da117ae2a394b8811f023c0a685ef0bf2058c277840d0f4217ac8c78d971d0d1e86047814d0bde15ec0b184ef0dea1bec8c78d970fca206c6308efb25491e6e3478836811f05342bd816309de023c2f5918f0b55183e021803f0b61023e0a685ef0bf210342f587e10fca023c2158ba717521ef44df8cdb0fd62e5438d8d8f278d17ae21993388bd31bac37984448bc71bd437d8444880f101c5ca4499965a2cd45978e331671101ea168f0e879f0fa43e483e284af103499f41638bc605361549339003a007c203840502c61f843ee879b0bda1f9412b87a1079e12640a686f3288e183ca3493ff178a025c2f4414da8f6026404b814d0ee21c043c98cf12511126600e86b3086217aca2943cf8fca17b49799101093213a42a9943d01320f3a3d0c257080e007c3f2801d080a10cc21587a0978b053ca2f912500de32223d0c7010f42026404b814d0ee24a246788e628f4317b4a2f91251b721f34a384257880e007c3f285ed003a4bcc202840d0dea1bec37787a128f61114a1e8097029a01cc10d8ca703e20c9c5e286f50df61bbc40d8bfd068e0bec0668f1916c22dc45c5862104ad2ff641883e70f9a38e25e2c8192a191e86203801f0bda0074979842f0dea206c632921f0b0e1f347d583e707d609f403a479b8fca1e8430b93390fc2058c00f801d05521034a018bfd0f363a746bb86f327f251a41a28bc500de03c44fb53f9a9ae50426bbc40d0e022ea4a3a8d770f260d1c9fc8fd29d3b1acc2188e9d28a51e6e5fe801f003a1e6ca07849b282745c43c9540f888a01cc0f88793282645c23cdc6b308623a743cd4bfda806025c04d801f086610ac5fe864d0b72025c3808d77281e1e4a5fed403013610ac2178553103a170c5fe868ca807185ca2c948d294a52b42f4d4ab1752007c00e85e928061bcc10d8d2528cd500e2068ba928ea11143c9807100e607c463d836b28061fb2a56c6430c8a0062a55c01f0dd6086c2f48d2528a55296202801f003a10cc21594a5291a1c049448fc319e21e4aa52c6450b7252b2a46c5210ee151c617c8792a8b318ec31e8018a85f11ec5ca540393aa24f4a7c45e9880a007c944948513c6278466d8ba90bd24b4ea3a87ea8bd3103421685e8a4bf2c348778af2a38b2e545a78af316e22c345b08ad70ab2280a7f2d36f298601d23d0c7dd0f413bde15e83e898cb4e241a392d31e4d1e860b182a92672007400f87e10f421f9437786fb0dea206c63284451c721f3403981f11e6201c44188fe507cd38e6696945298cb31942dc87cd0afe3f0c4fb8321254931963e98a53868e518a3d0d3390fc20aa40b187e50dde18e440c86fb0dea185c00f801d081a294c3368bfd22e231843d04bfd803a161c0b58e3894a71bbc31c88190df61bd430b840d14a6) (ReplayFast.packedGroup 6 0x2e745d4821d0dea2e5410e86fb169e087437a84070df62d8478c841d167628a45388ab115e62e2c0de897b28060d1c56b8d29164a48ac0e88c1512ee25fc5f58c7112d6275c22284de9a5301141d083311d65261e5b08b4f172a2dc45c584758c4238a2203c407043a261c203821d0dea11d437d8b710b7a45cc69487d301ea0ca45d48b9516c2487c5a7841d2861487e4bb89811782234459d908714dd261e94d8c608bd700740894407843a11d42038b9c88eb17bc2e1858722e2160c90f9394880f163c10e86f50df65014a68821d07361bec4c385470b1e087437d874d080e17c425b910125e617ac00e8474a80b2e74a418b4f068a114478c8b610ab2413e8279405208d164e2c98b2e930f1bd44c354d196e25344a418b9ca9a30ecc1da9486a9073c645b08b4f167615642288af32a362c924c3cb4f1e32261c41b4407843a520c03486f51e321bec5b08559172a2d3c20e8f0f29a2101aa8fc27b05020fa264fcc9f1c1554765fc8d58aa370b2c8c58de6aa2f392436854d981be536288ad11516e954560f686bca53b4a745b8551396322bec6e98ac484f32c243478b0a84ab09e412a550d973e542e72f8b92a9db50eca768b26a9f72d045b38b771656156416588bca93f2cbc5e28ff716310d7e85f8371256506e634787ef13aa3bfc9e389cf122224f420e8c151c3215bc2bc871d0f6e15741af835d02b206e4a4f54ed8596254aa75caad284a2a52a73c017003225d2a71c1b10d111a16037868494971edc52554d981ae2a5a10fc2a3039a087aa69c68f1b25530e16e86a8a96711ec5c646ff8fca2d022f1c7e1290908762f1821d0dfd52b60b5816d05f152ae2f885490d0552965b1847b16cd52865b9847b16ed527e42593dda1a24f74411510d833e443280bc2bd0ec6405aa4bc8dd06254dd63369374a9131cec1c887fc936b00644da547ba6de0ebc1f450d392f234ac8698952a8f3006c07854719532107442f546785ba5112a2ccb35058a2c1aa23cb450c422d22a1ec0a70146197aa16c2690fd9509605380a1153a1144245541788a23faaa09cded0f6649eaa08c2dd0ae94ffe93093fe897f153425f4de58af215bc06f8de4888b18943138c1f27fe212c2228802a4c31c74930540f82e60bfa2f1c5e3234d14de0308bcf126e14da704c75908aa1b2a29bcbb50a6e3822a06c341063d50160fb831e92f747cc38e897aa8071c6c4bd93c6a1d3092487451f9802a47e29ffcc1f20cd4fbe4988536a6730dd48335133a7120f9a05ec0bd02550a368998803051a0a5411644bf8e52053425f521b8a6e197a8b1c7ef02be197a7bdc34108c6117c9dc8a5f04213a96100875b266d12fe39484bf1ccb17c427a4e6199b64a7a472c03b00721b3a2f1c7e10bc51e8626e87ea8bc7087438187771e324ce45ca8af30f42239473087dd137a31c42f18ba89cc32bcc99f87be8bc72e74400875b1ad228a45388ab108f226fc4e38d0d12f2336c4b591f3011e178c5c58ef1253e01845e78937176a14dc6c7cf8b0cb9178e2e085e2811f1034732808e91cb2bcc5ce8b951e321f7447249ed84ea3a92472c7bd137a31c45b08ba9145229c455882d5137e26f44e38d0d12f2336c643896b278e23945c5933f156229c45148d69100a20043ad89ed16e2445c9b38559030e02f42cc830701122a4c47c82d1075523963f58ef120ca4da43f747a1973a08745ca93391e321c0c3ee87bd137e26f46388ba915e61e8499f861727de2e2c3108b71138a26244728af30b6e363c592921b288e16b422f85830b12043c01f85f728c9363e4de8bc1138a262410186cf1ef60c4a472c7ff1b1e39845b847a1a67e25e45b093c7138a26244f78cef23e6336c63e8a2914e22ac43bb87a118064ffc5b889ed1716189c8b1808903aa07f446288e4a7ff18d45da93f9179d27b64bc91f319b627b49fdc70f0fd5458e31391628f4325e48f987a0a7f346c43f753c7883e1c6c35247a196c228a45388ab10ffe1e822c8c5070b220fec22b53398fba4ce2409c8130ff94eee2a785bb0d054ce65d4821d172a2c3457983390f7e26fc6958a4321931f9459d4fe392121082730c6170c424fbc5c54d8f987e1b2c2238617243527b64f6874d0f4127b640f854f0b7618e448186770d051e863df89bd18e227144c489bf18fa30fc36592091006141c0c591628f2b1d64864421d8fc208745d346fd81ea0c8a10ecdb90fba1f9437e87e10f2608741a092a50e0a1e5493c935f1042464494487bd137a31c4626839b19660c7c08a938b13d91e563ee87e50dfa1f843c9821d0f7a0d0480289bd18e23134a42839b19660c7c07a81f716762e945ce89c51d9a49341d18989137e336c4e486cd0da229c45148ba916c21ecc3da86950d2e246c7928dd70e2e04d237ec7dd0fca1f846dc8d8f0dfa0d049528ba90f2a3fb49af80751fc6160c2c5928903d64c1c61e94f3097617b42d2940a8f2b1f846dc86f71b1e2e743f087e50eee1bf41a092a50f7a1e8459d89c71a3a26f46438c71138a33bc4df8cdb0eb21d6c5588a7114522bcc5a78e6117161e54402839b24562b5c18f81d11f7307dc9cf4e618fd6307c7c987ef0e1e02241b986bd118a39840e882b91fcd1e5630b87e116c22d3c1a0881f0cee4ce45b88fb90f2a151c07a9391a7720c8299cd339267f0cf456b53398ca2)) (q (ReplayFast.packedGroup 6 0x3e4c9478ad501ba44841768bb503ae454a3b9cb9f0ee61f542df8b4d06b30d643d98f028ee74cd46d745e38bc644eca3445e3a2761dcc2f18b4116ce2e6c5bb9421175a065c34785591002278c66b8e4911fe019c6a882cb28611dce89d800f0faa16fc3b945e3a2764fac2f1814f16da2b4c9fa92628bc7528423d8621145a2ad488585e2a7d752945ae513b801e206ca92952706520d14a4194cb0f9e16fca23479b8ab21a3c44b8beb083a1e6c9f586a50e9a44eaa93c00f186554960078c3aaa47031c0b280f0aa43421c570551b8f6e2fcc17c54ed8d1e1074a3944df89be2cda23acb17163611d459054e786e2391aa23c1bd288e2cdaa65c995299606f4a218afd1902321456354cb837a2cba977cb87166a2d2434792eea92f037456b400f8fba003aa48c10f260d520e0de8b38a8e7436c2b754478d1e06f48128b2f15c62cb46408ac7083a2a3c3db8f0ea7db10747875395901e51ca641cc832995003e00790a0a66b2e245b7946d22aa0e6c99a4e6386560cdc562400f801e398a99cc7e10e814cb60a685828ee71f843b94e63880e398a5e5cb41146a29f455e8bad17362d9c57c8b772866065c162868f0ab2408c3dc88bd130a278446889771d4a38245e588a720ce212c405863510ad0c169b8847b16ba2d2c5908b6d029e15641d0845116422aa45348a2129de278c09f8304a5e7171c34c528997362d545bb8197290549ce23d8db9a4a22c223b9d4751752525c5ca41978e9e2eb20b1c47b288d053e3a78b96826b02643b9400f843a04d40078db90d0a101c3f092732512160c3e687c7254a01d40a784e70d7a07ac0b1414fa5e617b40a78097032e0b041f55273843a003c09a8db926be0d1c9524a3d83da4cb435e400f826a087420387010b8a003c3f08741029a160c2c480eb068e2ea42fb938926be3c642f282f703a2079c9f6840b088e2e9480286cb130a26244bc89e519fe53ba007c135043a28f46dc8343254a4d7c94492f70d0a01d493981eb0d7a139c007527386864c1c6088114947b087409a840706861f843a0814d0e0217142c18589147a17dca329307182204547bd8d969823025c1da821b1a4911162f785c30b0504d63f08ba9026a1f8410e8c110df2101c2228315a2e62d3c8028ba5167629c45798b8b164a36ec75b83a105962efc101837513c627944f38e4d1c923b344b583151fee1b443c48e530cbe0624198844f056627ca222c21d026a45cc3f0821d18221be45a78407043a304437c87e1068604d48028ba5015e4c1c087803f292607b46dc8b3b145229c45588af317162b5c75b80451e9a1c6438b9273088e122c48b891519b631c42228800a4e70d0c2d5840b0f8e130425d93b900ea4e24a5683e6826b1f845d487e1043a304437c8db9080e04d45a78b3b164a2bcc5b08b710742080c2ac8451272a2b5a09acb4f174a40141a1813516e22cec228949101ea28a45388ab116c2156409f859d128e252c66b8c7d19b6361c4f192731e4a1fb499c8802a9230d0c0579306826b401438787190e2e1af459d8a2914e22ac45798b6116e207aca268451027e4c1c07a859d1296253c66b898913c6482441b88030f6a1a5409a9206a50752445b887b325055346a7989f6a92f11eca528e1916a1304660890f4a90710743cd92bf130930463f08c11172951ce2e3857098231f842039472860b335c7248c110b3a0c143685447967a2dcca1d941515b22c9c6ed94ed128d3d367a687eaa86303d40fb8c271655502e00a94e69bc307446f05371a6e22cf20dcd4a1294a11ec5168ab5171a506c0dc8b26880f1f84203486388a2011419b90c112ee22a446389151cda08c48568dd90916136c43153959bb603fc1989497129d4a6e496892aa43f0d1c9c488869d670cdc7234e9d883a34a2443c41d05f20bdc06681d1110d34160e48040981f114468244df96622cbc5968475166903be37d877701de283454a8b4916862d14a238b170373442c7e640ef8d1e4bbc0dc84df01de27547268cd7181e2ba458d83311d3903be34792ef01de1a3c9778c1f24c225e494d88811bda487c7fa44df8d1e4bbc37d8985131626244bc8cdb2536314c4b589e5110237b47fa94eb008a307c9308eb30076137a977caed16d62d6c58f84510ab2546a0dcc6fb0d1e4bbc4ea89cf13b23bfc77a8cd71c9231c44b588811bda53ac4728f93181e2ba45ab8b1b1d4a47cc1d091df06ea06e2977d2ef130a03be4f080ee981f188460740ef983e498434787eb0e364e540158029142a03bc50852ef8df61a3c4bc929b110237b49778ff4a80b392c6f352ef983e4984977921e9feb3fd4574521fa72a279c4b589e319ae3934347921f0c4e1964607817b1636080c85153959f26487c5708d4315d1487e34788e51d4a487c228844f153a2f42977cc1f13162624629896b13ca53ac7c98835112206a432c862114ba111294dcc7d12a60b2c5f38b1884234ee4108521f91ca379c3658a8d0eb22f42759cc1f24c2122c24480a7083a296426fc44520c9101e203881b0439101e5ce8ba9043a1bec37a840709be2e5478c8eb3169e2cec5b88b8b0c423bb45b8862108a22bcc5588a7114522b5c97790c1083625dc4e791f327fe307c6a5884b13c6335c724859f1d4a03f442b400f801e17dc2f6940b029e065c6784eb38b722cec77d81bc89bf) (q (ReplayFast.packedGroup 6 0x1f741a381630c2e067c0ce819319e20f9c1b58fd516ee2c6c68b87ee9fab058c30b85591faa4d5e595904f15b93f560b186170ab23f5458f904f15a13f563f789d5139e276449e8cd718e225ac70591170cb2046c7ea53058df237a27e1c21b00363f0a5f4cc7d19b62fa44a952898392086a827c2cb2536385a65fc81f057a1c943b187a893b7469c115d289260a32fc18c863b0c2e42843ee87b50d1e47248279251045624743f089da84572e6c5b68b4b15a60dc4a5189471a5608ac577504f88ee494278fc8190df6153c6c887b10d72005c13d81ee997f32fc78f87dd17453c7e5af8b6f0ab22ce416288bd118e0dc456a822b15e132fe94493050c7618f430b8cbf165e4acca218b3105aa3c7c5968451271a26541a283b3209d3c7ea2185c708ee2cf43a788010d32278c78f88fe997f1f741629289260a18ec30b91c9197e2ddc2ac892b12a624b44f094a316aa171c23b819710161a647e244778df611da65fc63d0c76185c928837123920b149ab8cbf0ab224ac49694a326ea1bd437d8b4aa6eb11dc9ba4cbf858a2b345b6891d16363f3465f8f6aa6eb1564716845126b31f845a744778b8e153c8668476a6af0dc4162935913862b349ab943116894d5e2e38d910fae1c3c9ab8ae8a6b30b142ac88bd139e36da9abc3291e2d364640c86fb0a9e3642982c1bf063142463d990911759276e5d4837113b53cb679687a8a5eb1bec1db4d179a2e3f3295bc01500324ada976c0150032005c4d752b7802e26ea951c4ed0aa94a260b191a6a507037c2b951d58ab647522f1c2c30bc549ce00d9490a4c719440df4d8388da360a2eec55b0bb933961c48ce4a0cb409c83251d5804e4bb250bccfb142d14de8138536a317409c95b51459a164a8a4e5d23113954466926911899930cdc66445858c661612673c45519cd44ee338937484230d0410843c5814a0f12016c019005944ae0b993a49ae7206c6b9501784064d5a02cc2d500b1081634b82048ce719cc80b5069812a41a2853c4632779425e40f91449f1b0b147c650818e7650fa7ffc4f326b13dbe19c90a69edb085c8954f67902a52222fcc5f90b053ca61a08d9a9d3716049824bf5850a4bd23a9d1d5084508163a982050d99058e3ee816294a750ec5b98ad9283642024f8d5091645089e7b78b5682c7003c1138cd502c50c565fa86d082c7294c3f0816317510bb635b8f670815058e3f08b9d0fc22e2c1138163001e1f4440d82ed09263efc802831529264c1ca4881ed007e2e9475b8f4d0e1e1adc9fb8431271201d417c816502e617b218ac7d110363efc18a42ed8fc22ea40b1800f0fc2472459d8b0d29020dc416289d5127a232c56b80dd05da41f42bc4227801e089c4f88df1903a33124f8c00f02c6089c1a3849313e237c45d18b9116ee50840cb880113c6335c03380f51d364c1c5954e9b96ce156484b4df1a39e003c0b189f1189137a63f09282989347243f09005171615646f84be99c4a546a5e5c5651bd1124e0f592fc873b15641ce8b39166a2cf458a8ac70c421d3c7b68800873b15641ce8b8916465074a848c471a850e76249874f17960e725eec6211e512f2e2ac932a8927124c5c649f1801e30ec11346d389de1ada113d0f5001e058c5e583b7068a1f5440e891d044e2dbc5988b73153a29745b58b032a060b141b8874f13aa273c4ec893d11963924638896b28da3e4c400928f2242481c42d835514ba28545ab85c9159a11e406e8dd305da1ecc2c89151036e1b4a113c00f02c62f2c1db881d123a089c5808b07158645943109262844f003c0b18bcb076e207448e822716722cbc59a9443167a2b1c3108dd30e9e27c2113c00f02c62f2c1db881d123a2f743f0822715ad2f761b88b5f16b62d8c310874f17b73a6c4004bcb97962d045b38b7716262cac56e832d01fe421c46a8c7d1ba92f2e4ca87e117962d5c5988b1b16062b341d0837101ba0cb417488c71782464a5e5cb3b16c226545868b2506e20e8456b85e381ba0cb45ee44938ab2188499594d51bfd0e766ff8bbf163d0c160f58c0482c7003c2f18cd502c62e6c5b38ba31682178c0078b77103a0e745aa9289060a0b2c7ff439d903a2e6c3478b411ae6171c3ec8329068a0d1ca7d8b1317962be446390ac860b1564347913a82c7178c0078cd5073a178c007881d02c62e4c59b8493076e2e5c59b8b2105960c12249cb97103a171c3ec834724e5058e85085e3103a003c1db839d09261a3c0b144938bc620741ce800f0b8e1f641a384928f370d0c3e84773a7d62d7a1cec5e3001e20643b9832923920d146b9834719aa26541ce8b3716422db45848ad3169603fc1b88bda873b2654a52839d28862bf45718ac714062cb21cec68f073a2d1458194e715d10e763478559117a254c8c58977118e24544a3898517d24f1c6b28a6f29d622e4624879b073a2b9491d8afea94b2dbc5858af115aa511c5a64be98ab21a3c4a988d5130a2fa43cd8b16a88f1564501c337140550c67598ae8a66b1a3c46a88d91c9a254c4c489e30ac615947048d591dde2ee28c5c68f15922b342ac913ba3161e6a3b9c5e3001e20643e845e3a2761dcc89d85e322a72e445c394b317111dce1a394688bc7178c89d8ba316be2e4c5cf950d13aa24f466b89cf18e227644b5800f0ee62c2c59c82c506e2232c5568a6d144a) (ReplayFast.packedGroup 6 0x555e37694629fdf06947f7555589b21952aa9c4610815554686684a0a1f707b487d554f91322ed20f4c1e90d71553638e8b94a9ff2e745b88b4f29fe2bca97ad38925e9552e5cd8b1315062be2aa4c4771e2a1adc8a294b2aa8f1abc0a65545829a1f743a051f5a3ea275aaa1ce5315fd435e86b8090aa8332747f54f0793aa336c66b8f071fd5312e37c8c4aaa7f1d040a6553daa7611443d98ddaaa771144101833101fe3a346f3553988e212faa9bcc05217607bc039843caa6b203c3e75507aa0e2dc2a99c477081212fa2f4c0b90bd205329d1d3a313ed54c638786b728e954be59e8ff7164d54b640d83b6aa57085c37055299b66005a620cc411ca5549e28e85210db917a627885e885430a8414e86deaa4b0a8c15386deaa2f2e5c56c8af514062d42a86c46f1da554262e390cd0949541e7548b4ea92f525c5865503897e023460086de8083010402186e2a9f7119402653e3a8ea26de5c58b71136e2ea24d5c019002e26aa5e9d11f169d2afe58482c31641137e37186dd05561dc225fc6e3157e1b7223bc51b0a2e1b720b1c6df0a3e1b8a05cc0ef017218e43f2816284574f8c7ce870c817303bc3dd84bf0fca08ac0b18bd30c7620741a387dd08ee137c05c947aa9eb529456e54e785864ace1018e50a213080c3a78e50897f03bc3dd910910321f94115816317a618ec31e8347203a02e495984bf1675511e5bb8b6717362d545898af9288e2b7295bd1bb23f2502c4e192ed256e511c85f54e1803e42ea884c7e5221151ee59b8b39167a11ec5a0510982c6185c88442bb857651eaa6ac2f900ea532e0b583eca967518c35b84e700e931266248b6e9ed70b0c7b554a595aa2b6423d8ad2a8c71aec14186b6a7a726cc59152f583da0bf2819ca5b27a503be07787e502c6185c3f09033270e4bd43ee947529494bd60779033270e1f940b186430c2e52ca819c7e10fca40cc40d946325ea2d845ce8b95164a2b5c5a7841d167634a457952f5a06603bc40d87e502c61914321834518c24ac42d292f4a8c740cc3f2901d28c540ce3f287e102c6185c81954b38b7e3efc37c8345068e4ec4a4181bd219a1d3ca8c8ae3162a4e944f18203088e545a810cb0b1626408458452b1857a0ecc95854a5975250dea1b87eaa9432d3c20e8b60a06740cca425493945229c45588bd0a92328845348aa917a126be27987469357010c01f85b2933b26ec4b989af12ea26e44ce943b135552265898b2b05862c4c5958add287f0cb472c515f9746457c5cd543b85862a3aa18c7b714054fae0888c28a77b037409853a5894a128c2748554a71b0ca43ea5375aa1a2e8a9abcc27011a33c2819c9e712d640cc5c5531da3ea2792982c04501ba4aa297ac08b06454bbe01f8041064503be3dd87e501dd4ac61f583e502da06ca728ce51100535766ae87eea1b7436c6e9521f90364bd28e7c93d11fe15bc16782cd256132b62ac8caca34f1cd47a5514580e201bc3a3510b80de07b46034a4f93c6335c5278b24a0c71af40a686b8a05b1f8c5d24f5588a63d527e5c4511f953ff620684889fab1bd49024fc1834e19627c4d18908b100c601889668cdb0b0c65d44df8b8e1be43ec40b982c618f431d80b90fba185c336802d09be2d7c5b78b230ab252fc4f18cd72a0d137e14487dd09be3126a508b6c89bf26cc9f5855909bd26ce4d98b2a89bf0e747e6868f0d2e278c5548a2115de053c7268cd71c92080c26f86d1020653d24edc5c722e119b60b1863d0c760d1c40e866d015a12fc5ce466d82c618f431d80b91892276a05cc347103a1a649dc831f0cda02e4a704c4982c618ec1a3881d0c7a31244e18b71097f0af43b1867307da4e2425f8f889893058c31d84770c7a185c6244de9a7120fb2624cc490d1e2d2c59094a3188e3f32624c559073a2c849438b17057a487c83180710a9a1d345928a9f9f3a51ba4edc477068e207495b82bd13b61a649dc866d07d5276e5ae8b4316ae185c58c84510d1e284454c8fcd073a3bb44f1856319ae39246ac8bf90b3d137e3d985a10d8e428a24cc5c713a503be07791a6873b0b2c81641b998fa336c98e8e1081df42843ee90f5073a276c0778bd30d1e12640dc891d0fc23c6224cd01d166d06e64ed80ef17a61a3c3d981630c2e40740dc447581fe3f020dccb6d16422e1c1d08d4b13c6335c70b8ad281df42840b18617204a1f7407781b916622cf45a0849908ea4dc20dcc7dd01de058c30b81b9073a2e440cb880113c6335c724806701ea309c0fb86cc873b473c1ce8de908eb1be4624439d8fba058c30b87e1290a51d469041b98fba03bc0b1861703722ddc5b38b91146a2af40cb8b2b0ab2200467389e319ae39240338599020604042298bb90d9906e68e780ef0fba06e48e49305073906e68a981b927d62c842ac82cb1ffa350a077c7dd02c6206c077901d09be11d437d83b71629261e24b86b688eb2cc45978b351682510c6738a91141229443bb8617166e442c6ff8eef158e1d6c42d8ae301fe385c1019047128e114c54f40ef903603bc48e83b70df61f844c340ef82c63f5432685210a26206c3ee8617203a11d45bb8b1b16da3f3407789e10f4e336c9fd44758fba058c8e486170ab24d5c80e91c90ab2058c30b8c3b0df64bbc23a82cb125622f471688ff1922314c4e7803b29d645127ead1c91036)))) (q (q (ReplayFast.packedGroup 6 0x183c2de8017002a3f5c1af85bf004226d4976853301722a8c69f82289817183c3e692ef0b7e005400b80191fae0d1ca9b899c8c1f005c9da435f8032005c00a91f925de4a1c1af90bf068e56ec30786fb0dea4bb44ba8c0b13863f5c9d14c0b815a1a3c10184511ab2262c49691bb2a761edc6ed460f86be30ec85f435f8c1e4bb400b8019002a302c4dd835f0fca2a8c2ad91f905aa4be44ba8a0323754be600b80192c09183e1af8c0b0fca2a8c00b8019002a26ec9779287008600f4b00864b237638544e185bf0c1d4a9e101832b058603fca9e8f1f9c5e38aa605d1f925de4a1c161881b0032005c00a8fd7138646ec43b92ed181626d42e187cf1a5e1bd405689750d1e54ea605c87725da46ec00a801700323f5c4e191f925de4a1c0218621254e580c05648778b8a34621afd2ef250e47e419582c305aa005c00c801512e20e8443b8fd7138646ec72b80ff11aa236c695892d1e5e25bc3ee8c0b06be0ba4066914b25f121de00b8019002a25c40219603002e006400a89bb25de4a1c1d091f906560b0c16a881b015a02e41018aa3061a156c46a90230d1e502ca4386f50e4a1f3ca9b86b91e3e21dcac352ef8032005c00a834525dd3f5e2dc8fd6ac0b1bd4a9b560381161bbc37156018b8e1bec7a4505f8a9229fa4b9c54f093d08463e08019002e00544b98019002e005482f8333217e08444dc55ff8dda1b82afed0f1100157ee85b8ef123bd17862c185e1081557e63f18ba8abef16242778f1c9a2b16ec68a55f582ea184a8a4c4e909de1a22796cda305421d9c796500b8b52067425f41238ab64474360858f02462d2c5698aef0a6618740228e5312ce259477a895121f2122c2eb84190822140422d900b1219048e2ad95f5223a156c5648ae50c3a57e432c86551f8214c4295834702462c5c7b1839b100a278c4f0893d19b615cc06695f69ec70d1c6928cb3042a0312091c1a30c3a295454a8a0d024627847e68805165a0e6c7b141238662069430e855b18fa15bc2b9841701a2048c51191d513c622b411a8231056a0acc8a455f98c3a295454a855b12ce25944b1893d18e215bc2b9841723ab475440055f79e520be47128b54abeb10742b78c7d12ca56c2af9c7e3166557c65ac8359170957be3f18b7e89bf119c72e923d0a2a137aacbd07326374c6c371533ba19a129a4cbc7b706760ba2070ccdb18fa156c3f787eb0ade09b40b084dd109620d4030886f1212265caf7933b01c20b6cacb8952a677002405b933aabdf31f42ad856f09ba10743904503801202d42ee834f0a0612b2af6cf1d0b1210ec30855eb8e9e44a431087b31d8557a631585611d85579eaa38444a25344a441b4bb18fd62ec48774e8b9d5e3a2aaf2c1c92a6d452e2e1914aabc72d846618b70abc301bc30855df8c3a2e12aeec61d16fd576e5b087e3165d5766aeb81f0a57f4afc4a355d7842a2f1e5e3831eabab25544ea89e30bae176483295b4818b27dc06293a2aba7472c58e55d18fca2dfa8b7c01f2109322600f840522dd1cee40687fd0e760d6c39c80ed0b16322400f843eab9f3bd487c55cd958e1f8c56b55cb8fc62c92ae4cb5b177615baae3cb352b8b1f8c5c555c396d615645ad558f8c56490a7abcf572b1e2d5a535ca6b16d157065aa841d173503c607881730ff93d5eac78f56a2bb11848ae55bf8b162fd417c4da38542368a8aed15d2ae556f65988b2f1d6a2d021c4c38906d156ee3778c3aa557190495555b980ca04c23a8c1971001113e101844f0ea21b42adbc5d90bae56d63f587ef09ae056c9b455b3963e187458e55b18c3a394aad3c5af0b560674ad355abab564c9aad6c5b92b5956be59a8b2d1ca62cf238fc5b90e3d56b69e595ad0e3f1c7c60455ad8b72569cad5c099033a56a66848d96ab4f4c9c0898587003a181c21f53cb8b124f2c062801d227b302489e85ae943f1c4c50f55a58b8654d2ad1c1ed00e9568600f959f83924212acec44720e5566e225844f176d346640d8d18ab330fc422b5597a28e1c827d4cde10ae939ae5988b15166a2bf47d48ac688ef11dc26544598522244c2ac91170b3239ac004845898030ed4600559588c210b42504f4b80ea09c47a54d4d96ee35345c24c6f8f7a31bc6ac559388ba127aac8c5732b1f156c2ac8b688a7b119429e84a089c31184270558d8ad2254a782c33b05923c12ac5c6ed0d6d56261a38fecab0f1adc7da87b1092e42d2ac2c28300e94ab62b092acab072cfc7c68b10ab032ccc30e8b34aaff0874aa392f70171168e32185a309bd55f60be817b061d55ee19a87c0a7b34f645b2557983ba2e52abbc1ed0d7134f669e830caaeb085470187c9063d1cde39b87aaaae71ba436e5571881a15e2ab7cb3d166e3b5c5a049ab802a26aaab6c1cd043155ae1018232a6cf0cbc9b35569909e212c41595690202255a13ac27504a54d9e1619366a40300ec01b920114b955a642b882302024622ab3c41d28894f665a9841d17312eee5ad8bbb170d306660c93d8aacb1bac25f5563806e39aa705c559137e26f44e38d0d18fa321c4b58ef11c16490c88b88b90caa196427d956287330f941f5936f27120a140b68398aac705ec08d89f2aac30b2c7164c6598ca2d8aaafcb8916b62d24a518b6aaabb0afc3d4528b95124a2c542555b98b62e6a9aecbf526b955665cd8d491745) (ReplayFast.packedGroup 6 0x3aec28a93a4860b007c18254cb8c3a4182078c2f301e14e061a393808f3b0e3c1ad879d29960be224bc6f521ee562c6978a0b092e1244ac387a70dc609ec68281eeac4b039c048473f8e7e55da9f8c48f27e1588e0fb8162ac43548c17c561f87363d8c2c94ef7866e04bc09681a51ded587671792ac8aab565423085550a2a41ca836c72520d9586e1f383ed053e0b027a5c6f91e95573eae78966ac3314740ce80149cff39fc8ce56178b8a4a42a70c12f026202cc072416382c61b8c842948f29c1341600f801b1a0a1b5c35c47638ec21d8c00a52298036380c914851f0ee1403e56c8b2716e603fc623500d8596403c7fb4fbb8ed23eea6adc46f2a4e365a060c68f082e107c0158e490ab635443a78d5b11fe239440081c113c225441a785d701821404806504f95921f7c596862b209d02ae4b38965127a336c8dc80ab0fdd58565a88b55169611ec5a655f1970257c45bd5411a8223052b09cb511e462e5ab08c74f22ed2f8e5838be316d5583e30e8e98ac1b05a403a560b8b864e9c2c391ab01d303a4048543f858650fa935c62724d51b0e3619116ac131f8ca4247518ea22e8aaa7ccd7127a3d5cac894f68e172d6c5ac8c6520ad0bb635b83430926304498381ed1ae21e6c08a80910b4e102c3fa870b203a0bb2861d0c30fd5113e2278ad1008a2b443758e4d115a1ddc2638b1f26a60cc411881d11f7a08fc59a44c78f9a16e405786eb01721f1c939922b18224c1c04881ed0d66169c2058fe1098e3494a6ad38b07d53f86a5681b2898f0eb49dc83b3098612d49cd87e7205e5352227c6eb1c9243941a38d2d089e2c7c26381f706460c7c1ea93b905ee0be40f586b329e611a47ec85aa898f1bac1a39273171243945c586d121c2111c7f081eb0d663044048840b098e16ac261864a9fc348ac7f09450889f2e24724920905aa1a6c72688ad154a2994101844f1caa1ed4b0482b3056a2b440228331046249dcaa781e4ac132e24b04833115a1582610188ad0466011456852c38ab646e42b7927b01b6034496156078eb60e8c401494d929a1faab02cb1f1f9a2cd2a71c81f29c5580e3f0885d0e1941e634a9078a5971904965554588da4bfe2d5863f2a79091e039824725fe0da2a9ec5af201616aa9d3d30b274d146628c84ccaa6b1ae435b81ed087601d2a43c0ed0c02161aa05c28303e14ed6a9384be9a2f187468b53a38c3a2d6a9b0c61d16914cde5c3861d16f548c69188a20a5f31da43b58014a5df0ec400a52ed8c562dda967c6df02c61dc278dc5b30b5a119c2e84095833e3c6a049c8111989024604880950126005295bc7eb0c56345a943d36116ed48ce394854d0f4d48769b783b107d11d9e3b387650029483634486870a9e17323c3c7870b6547e63158b84a37711947ed51b3959a2ba45a28b5714062db2893cbdb175d09ce13982c0a17f2cc41658b1aa13b160c2c3843520d303b403a50458b8246ca81fc61d1f2a40e6761918a996b32d48434fd79c5e3cba7a4c1c90431311e96b8c471e5d284e0eb800714260b9c0b090449e17209c8a883f10ae93be601b80391c562932761c8010532201269fc5331e9934e681f93d298b345dc58d4c29868e2fe640e87d895471be421c8c4b219a129c33d9232938716f4a9a49b9868e323a4d5c4f10b0525c620e8ac88f470d0c17c435f8b72119c3798ef304233fcc9d240199ca6005e62c8f22802b0d7c01091f90032005c00a897104220e6c11083a1217e41a44dc42118032005400b80210f4608444de8c71135523b617582e702c209b447649bbaaaa15ba4d5c8051356270c4dd9486940f011471c49bba5ae4b3a4d5c617135526d61998203047d26766b487590a0e1b424bac7b5058e0b244158a8710b61d6c366496f8f6e1ecc72a87ff05bd257e65981bc91f717047a4460f937a2f041018333138a262436687b506220c340c386950da248246438cef1d2a03fc0808a93104648341a645f998fa449a1afc7e3290d097e1b18f4704be08f2056d121011f27cc32c40438ab63212020ceb101ba281a01ecfb3064d00b678586d0804300f401689b5103a1f3c30789c3007a00b44da881d002e005400c835f0042010c8b88d3f107e42fc194834523f24a1c8dd80ff00824bb495380ad2aca4adc045896f088a1f84aa2408b9e5e18ac84e40418032005c00a90390df202b44ba82031df24cda01ec02d136a183c00b8019002a010c2e185c700821f3401e956527464ada020c019002e0054020803d8c1e270c00b8019002a00b44da85c3137615642e392ed06be008405680b9154618ac761402d933a4bb400b801500320d7c010803d015a1d3c00a801700322674976803d005a02b201ec6f3008100b630789c30c42267497686510d8220044f18eff005a3924045402d8c1e270c1af801700320054021803d0f6615642b089bb12de17149d286f912ea00b404785f88117183c4e18f550c42267400b80150032257c47d8c290116200467389e313c224f466b859b1a721b345fc89b9184e42fc8118971075a0c9a69cd2ed0ca2183c4e1835f002e006400a8043007a30a4045868f28161be49d285c5237626ec70b8dd51372309c85f4c0ba43a37fa4cec017002a00641af80210c1e270c3108d3f1a71183e00b80150032010c7eb860f0b7e4bbc60592f92aca4e8c4ce52f98032)) (q (ReplayFast.packedGroup 6 0x1884708893918fa24f4638896513aa201476190b70fde188c54d408f8c4224e463e893d18e20b944b28ef11dde3b0c0475141858607748a05645a05a4ec29e4cb810fca4ec29dac01f08da565a52fca5f27914eb69db83b50dc64ed418e93acac3b0e341f153c9a79216a47a255ad833e540a497c6f3125d4c7605c87d52bce277c98e87e528a54c7605c87d52a8e160c9af87d32b5a1bd41c581ed200a37dc43086bd001e1c3c30b931d1fa556b605c95e710321c02888d4751e324014b0a91291f0e2e7a497d111125d4f062e38c249e730fb41f281911e711cfe375873ea53b11b436e521196e22b5cb0e929c993b197464e8e16990b19440de93b1165a2fc6a658b32976310743888bb087e314cc6e98c7d12ca197c0d386550c4a189c49f8d871d9a24e460b8aa114c2286419b8a03008a122c87c8b7b07e2103420c93c1122648443a789750f022fc464253c180c20a443ab9504a77f2bb45018b86a7532cbc5638b2d15c6280c59b4c2b932a40940de8c2b1ab942b656e8b67215a2d52978c099035e19049a8483190620f4cafa93bea18b2b0c9288ac6a15b2c4c57c8a0317352f3656e8dd316cd2f169e086869257278c406c93d0e772d8456b8b7f1f6e2c3233acad51ba62c2a306cb33165e2b1c7db8afc80af278448b853300ae4312078d6450dde1f6c5ce87dd178a20346308bcd0b72170c7fc96450fbe1f6c33a80f10e761bec83f86ef1e322c3459d8b950dde1bec3bb82c5125622f4629892d12ee53ac6e7965511022b340ee860c979b4ea43ef8b2f01e219d45ae9645298a2c043778b5f15ce1bec5a18a9914221cec3bb8acb0c1b0cdc02282c50d1e408c45e88ab130a25dc46382351d4a1aa48568dd90572106c5e640f1978a0d144068c610fba591433a95ad071e1e743fe8df72cca183477292f101e159a63ed8b3a92570b14495565f88a23b6c6e755618c562baa5e2cbc52c8a1bbc83a4bc58fb62c94b2287db0df62d3c3ef96450dde19d43ed873b0fba2f14ab055ad901a591437d86752cbd558678c956104063c6456b83312b5a114459883a1201956b678c8de7130a262cb2b892d1bb642faab0caeb15d22b8c228862b2ac12f16ad687df27521cec33a8b5d15ce2c645658b2f178a1a3c19885932019448e8918ac0accf18acb2053a9acce59142b587dd0cea20341a3838f0f3a1ff417c82f71a5a599430681f100364ea2b33d6450dde19d43ed87df0e761becb335037972640dc5a656679e322d3c5868b3b172a107416294729f870c847e1831eaccb19e41c852738c06326281bcb0b15e2280c56a473ba06e156c93996450df61f7439d86ef0cea20343ef8e9ca06f1cec81b52738fba1cec4068f5710c6591479886fb2cc21bbcb3186752cb21edc63083450b7a49cc0789647066e25240ee966515322d645ad85672cce1f7439d8a992c8a3cc433a965903ba0cdc37796630df659843db87b30eee1fa44bc8d2b1cda1aa417382eb083609b406c9040accf0cdc022887b1156245c118931f03ee1bf477b56658f6e2a3a9d1d3a316b1598e5be855b16bd59865a3855b168559665bd855b16b93cc6575855b15cd218e565855b159d1836039806f0c1a3d9a078cf290f3a03c4798473bac8a1bec33a880d2cb231844318f29071e1cea431c7dd2cb201a44068c610b723fe43ed87df2c8a1bec377867516e215842b1856516f62d1c5758a19160a2b3c5308aa116662df40ee8862950f03f454355a78b5616bcad3819d264e1622b2cc7dd2c8a1bec3778675101a5964b2e95ad1606597e1a38d2d071e0be439dc57d0e7556b6b2286fb0dde19d42dc8efb2b5959763db87b30ac22d1c5758acf163a54ec5be56598fb61f74b2286fb0dde19d416a95ad2cb2596e58d8561163959663ee96450df61bbc5b88561168e2bac56792a716f9595e78c8952acab2b945748dcf15e1594e3ed8f18aca32bec5708b19158a280c58b5645901a1f441a39644ac9f15845bf5645901a1f3cb2285c32c85591640687d1068e591274ecb7b168e2bac5678b3316b22c7474e8b7cac8b20343e796450b7a590ab26c55b16c1592e0ee8042ac932dec5a38aeb160a2b3ca1d8b58ac8f2c142ad8b00ac8b591cb22880d0fa20ca43ed8675238946ce8d98b02ac8f20346625645901a1f441a3880d141e590e3ed87df28a559065928b3b15e658ac56b563f8132025c3ba563d9c9a50d2065c0cb0121042e30e8b8a807f042c01f558796de18ac5be44d389a62dea33ac6f5101a1f3c33a86f50e661ae413d81d10d6e20343ee87db0fbe40743e8832903de007c1a283d1132a1ff42bd8dad0b7e3d5c56b8b61190a2c3233ac7330dea20343d88db50f9e561c33a8c990ff958ee155829d0f5144462df86f308ce4444290953ca0634d44038816f20614ac604b92b0a34f1bdc8d34cfd864233f40c78fe0ac73336c4a887ef0bb20dac099836887b31eac1ec87a69a831ef46a088e0a27f44fc56f563795c61f8c579514d93aa335c79743919e6a0e448a653e5857a4f92170c8bd12ee24e460a82e10ae958d634b895303821b3a4b8c9711595204e2ff8812a6374c6c36e563386624aca7f7c6591fde1952b18c38f2c5f205c3fe5571aae21282b16c621160558ae07f83311c2e38bc84356299c963952b13c40d2a61084610885aa8a2b16fc37c8e5d08ce) (q (ReplayFast.packedGroup 6 0x156c4f189e113ce473c4a892c912d622241a78fc1263204f2b54c62b1c5130ce37a8c32ad4f1f8498e56738ca259cab52c7dd16655a8e3da86c706215a860eb967f1b815a7e6388eeead3b11bc2d5569b8a160a3c42b5699ad2a2ceab4bc71503b6447ab4ac7db16815a461a39690ad27063c9934e5d8b7e433488e8e5d0de6119c108866f1da55a46647968fa6e22d02281ca090ab615cc3f781610ade1fac26e8a9104da212c6df88850bae0fcc2ad85d90bae140c09e808509595a362ad82d514122a443f787eb0e364da40b0815b0ae624e447e834f0c561874598917316695a2e06d8e3ea1d7085401f47a18f8226fc66d87a121d55a2673089ef17a157f662287ea8b53185c2d495fcad0f189c7c58658a633189c98c40e198fa03848dc567f8f661edc869567ba12a54d2b3cc4670b764bfa86bd3b921ad597e9959176abeb06749d945538aa6144431f85aa9ec3111c7b045198b6a11b48d590710b5617f428c55b98b6a56e431f8641002a0aec2c18587087603a4063936f00ea090c1b442bb8bfa4c2c3328667057556e62da85ab0b5a11bc06494f3021a161c00a85fd2616090c9b78368ab031a3cb2f550fab7215caa7ecb910a662eb23aec0270eb9048e2b58122898f45cc2634ab399f62aca8dac58f29f9457600f915c82a31eec11040eb859646d2048c0eb0121051e0a3809082830504048414b82960242087c10f0121031e0638090816302c4048401d803a054200dc01b02a1044e00d8112822b006c08a41178036045a431cf312cc243e4431548995f24e7c5aa539795ba2be468f8b54a49f156c20c8eca978b180484f816b1789403e5b48acd218603745814751abbe1d427a7d48916cd38de3f195189a7f2e045be8b472bd62da2160cb0524a22cca073c725212a0b0447c80e7068a01a4b0b87e31a7e16e453186af0fa934fe0de94832ce64ec247cc72d01ce1c9447c87e328a923e6160872d0fc2039c39787250e1e23e45878b0522ca1fac42689d7139e0e6c7668c710f062004158861d068a38dc1cc48f985821f84392870f11f234fc8078f4f15b2493c5c0500fa01e2df27a7c7e10e4a49447a792b38ab657ca7a7c74f068a3d3a927c0dd21853d3e37c8fbf09323fe499588009a7f039c39287e3248923e616080e70e62425439787250e1e23e45b18b5f248a2d0c3a78d3f16b60d1440e81b126de586a47cc72505821f843878f4f159e1fac4ea89d7139e39247668c7115aa494456c88f922131f8c57148f98e9e0c04926878305662b546749251109a20040c583ab11f2022401d950e9e9f1c3c3f080e701ba430c57583370fc65a1a615cac915a24bec85e4831819a46e2160c8312c2e1c3c39280e70e5a0b044188c2b17b259e42df968a8c9320743244c8595d644245be483185821cb43f080e7212a1cbc392870f106230acb448f4f190a2df45af900f8fd6275449e8fb715a93d3e8b2884c990b30ac426874f15ea2c9c8078e6305861fac2de924e90630b0439680e70e4a20c4615cb1317462cac57c8197256520c616080e70e1e06f44188d21100920c63f087e32b010b063f080e70e4a59ec16087e319090b06160939701ce1f843928cd50fc65a342c942c1acf64e5c07387e10e624254397872d0e4a1c3c3f182c08f9b19d45af42c187365a3c4188c850362586c1e787cd0582026c81886172cfe3484a8c4831ad1e0dacafa816d1e9e0fac19487cd106230acb3f483190621a3428986869e9f0ac4160809b012e154c7a7868d220216f43274f4fa9064ec47a7967ead1f2074642c1bd2906321459a567b8df21f8c9cb87e10e5a1c94387968f0b8e16fcb3d568fa72e039cb45568d932a479c862942915fa2c5470a8b32ad171be439687250e1e1f3c40e87e320f959eeb3d967ea72f585c39687e101ce42540aa872f0e4a1c3cb4487e3272e1fac4eb89cf1d9a31c4a8c95b303161ffcb4183a1224a47045048a5122322cd2b44c81d0c02170c0d89092a5670b0c19592b2ad0f2c147c68b32ac2f1be4b0b54fd93e253f42cd8dcf01fe2b22b05c6012c155a160f581ce81cf1f8c84a958901cd5a0e576861d15d55a0610182eca5f72b4430e8ace85db393445683310462047418840e78e5a1f8484a872f0e4a1c3c1a390e125f61f4435a9389103a0be406680e705da59fc3f589cf18e22754724893d2a324e8cad9857323721ecc798966317021d3c72a567f96822e8c57c8add1f8a2cac16581972c6559f65d68b7717462e14af48b5492c32584b2a509996822cac84c8b76acf73fe47ab96792a324cac2c9429f853e0fb2b3ccd2128d9403e8078b80a0fb515483e81bd162941f60de9245218a2bf43f580dd13aa24f4465857920fa50fa9d2c769274959de3de8e93137e26f43128cdb18e24a3c93556759d622b527bbc74f172250847bb5091972250845d181971eef2ddc5aa90911eed59ce5968b352bd62cc27b8d28f05663dc20a4c149012159c6249966fac4a0be2b36c55905c959ae00a8769015140ae17585750e4e46ba14fc3e7053e4e6a705c9bd1c1631c4761501784da40aa743c333138a26f430789891782321c80b8de702061ecc3da8e871f4e3e5c42d5665a05a2cf2858c2c30d1e0cac8584bc9840622ac46a898513c208b49508ea5133a0f123aec5d90bae05641f98bc88107020c042875c8c47) (ReplayFast.packedGroup 6 0x1ddc072834500d227ac2f24d838d7254d40f681eb2c1509261a38ac71b7a360c07289eb15c609243e985b916624cf4add8b1506622cb459e8b350a662f7c31085e512c61f6ca634d8395c636f45638249162a0cc407289eb165a56ec59e8b350a6620442f286eb17fe124c98d8b31088e2f7c31095408bcb2cb40228b3d166a14cc07286c1152229445a08c452bfa3d344ea89d919b61d5c43e896b27d256bc2c2cbdf0ffe015a124c0e5068656ec4f58b3d049210345718b3b0fc22ccc0348ac7165a2cd4299861d188243e2124c0e5068627ac59695bb167a0c045488a510492170c2dc8b35166217943f8858b01221fdc6c18cf1249205e43108e5312c631c42c28d4b1f933b0c02a4d83863a0ed4072935708d6102c2618b3a8fef0d0c18f8c27033649223f8c343042a54222f2c0e5068627ac59695bb167a170c59a85330b722cc42be82f905f60dac0ba828126be3cdc5998b410c3219544b28cdb0fe2311459d86eb2cf5092656380e5068627ac59695bb167a1b045488a510ae2332c57185830b121fdc5a08c450fd6275c4ec8cdb1d9a25ac2f28091042a0c7c613839b033604542c78249166a37cc98c82b300ad0926222930b0fce079c12445e581ca15c42c18d710fee298c6c186d90816179427280690c21360e2b88d71068656ec18f8c27033649242368d831b2e1b9c3328fc8aa130c7c6139461833604529b8d3b30e1939ae07286ef1676439c73589a098172cc459a8621181603943a686dd0dbe39ae22381f71cd549763ed87929b1b07240f74d53ad4a2d02681c0f901a215d4032812c97b30114b1192a897af207450548f98c66340a35fc4671b1918365f287b51ca908a66ea8bd72c21039607286bf17b223e43bb80e50d7e1be411480b9167249741948345068e2c544ca860d15c6433449c8203182e2f046a985bf04221d3c22386d0a4bb08a45978ac7166a23e407286bf01722ccc59c8fbf16623fe492e961091f32cf447c80e497e3206450745039ca6259c4b2893d19b6254428146bf81ca1afc59e88f9923a08a405c8b33165e206c37a8ac7203a1f4457e89950652010c0e8906d167520b60e8943e8d7f2ce459686bf166211441148b2f01722cccac78b390d7e2cc411480b91666335c4f196108d7f2ce45968229165e03944168b35103a45cc2de8afd18c22b8c563833701ba2c544ca80450406332495481d101ea2cec2d785ad11f21afc35e482d967208a405c8bf08453039459c882d00d20d1448e8b3513be2cf459685332ce616e43a796a704522cca6f3c6f91ac5092612481ce98471bd4611491ba546358a416c91b16722b8c6f38b3d162a080c072834713be2cb441685c3185245ccaf38b310e9e2cccb2e84510c5600b2416c0e512360d1c4ef8de7167a2ce459a882d0b7259ca416c0e512360d1c4ef8b2d1bce2cf459a85332d4e2ccc30e9057105a546248dc0e52c2e246c59a8b3915c62c546f38b3d15fa2b1c1958203165a59cc29985b92796103438f9335a1f203d4a30891492372ce45718b151bce2cf457e8ac70e9e0cac4ca820301ca28245488a510b8620746258b2d254e01145988cc327964bc4af384330e3e044c59980f5016238ac66388d511b239340e9907919de26244f188271ca208cc3689519251a246a6f3cde715fa40740724de781ca1bd459c8ae3162a206c6618b31158e4a9c6258b2c9aa7080ca35831091131c7c2c445438c32354c2a1417d88a2158448b89470b3a310c07e8e38825310349e540e5a09e04a459a88890b8603949b88b39166e2b8c0be8b39166e039458a937116621a3c59684511bce262c4968401115f0c64599417d90321bec3ec83290a9e2c541018b3114122a44a848c2928d6111c57e8995266a38aa094c889209e04a443b8b2c82534dc4598862101ca2c5459c8b370d1e282454884511dda04a466b8e490b3e46f4a8e41299672413c0788b41166e4dc4598868f22521d6c3108eed08a2039458a8a09152229444b389e31de242dc7ca8bb515c62f3c6f388af23e503969b88b31166e413c0788b41167222242b5868f14122a44528806910ee0d1459a8ae3158e2cb4310804508a244a477690c10eb625dc43c89151bda47cc6f58a8713c63bc48b38d4b109e215c1cd817d10da05e407e91a9064204a419b9249022a02c40724a8799ae39242cc859f1ab202fc54353a98fc22cca9b8d04f111216e4a4e8ae316722c5410188890b72413c59b937101ea16bc2238d59130a42c477d8afca6e3413c59c8889162a080c9b886fb165a16e440d8d2d0fa62b1c4ca8c810652011466353718b72206c3e7504fa09e2ce2444c0b916664dc459a8b2f11122c5459c855b166e1a3c1a293a9165a107478781d1245632029d4cb37275216fc59895d5167a206c37d87d0abab18742ad961113c624f4060856ea753323c3eb968ea6e3222458a80b916662ce49798b2f0ab62cdc59696a9166245cc9d48afca09f4dc4b4c4889967202e45998b37165e2b1c44495d52d1a4dc48278b40abab0c0459c855b0d1e5752827cb37165e156c3479173068e0e3c59888872d22171c82756ab990250fab46d173068e2cc41fb96a916595756b558afc91130c0459a861d1672156c3478a09152229444448f9519d23b0ca8c885b01e2473c5a0896713aa3bc4b4695d52d57265486d48898c3a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc1da8015075a206c829949d1bde3f246fb922728a248ac1df85410afa15fca2e84f49f9307c47728c27022a16e405c87e69bdf206cadd807307160afca288def03ce3f84983806901893e9e7e18451080e593c8234f4b95e60cc456b4ee980d23494772922a9cfb2bcc56b833d06622e9c5928d251dca37da735c81f27120f9c1f281b1057e01d26b3c6f10a8a1e9a6a9cc73196d33764ea89cf1a1a31c43e08805170618745c74c5f86fe33941a083ad1a9e0c7c0ca83690546073413a8860832b317c0ca801a98bf03240ca801c981716d4b4e4bdd89de10fa4abcd690eb24aea023c41d0f6622d441281dd03be075c86888451096136c2bc848d01ba011a467cf8b03551cfe3de8cdd1f31155619782c325410cfe3ac8c5e86330cbc124c37919c108460888f7a81cb0cfc124873f1682155424b8c450fd627644b589d501ca084458a8319158e2cbc59a83970b7e2f74598482d901e282a2aac5550e7f204418c8211162a039437983b68aab2d0418c8211162a2b1c07286f304922cbc5488a51067e2cd41cb85bf1662510c0dc86212656251c4b28d4b1d864ccc8908054872f1bcc73e433f919e0c66072833f072e0c64281c6eb19a90c665968497167a2cdc1248b2f083a0c645d99698872f2cd4b348b41115e125c59e8b2d04922cbc30e8502867f2cb424b8b3d04922cbc0728b31072e2cd43108e5312ce258c49e8cd718e23844921841d088e2cdc19f9072872f2074b4c8249165e2cb41089443162a125c59e80e51e0641ec59b431981ca20b459b86eb072e2cd418c8b330aaa3354598455581ca20b459b86eb04922cbc56387b314122a443158b3b0fb62d0499588010e9a41cc2238599195a251c06e8cdb12a256da1cbc3970c3a22ba1cbc497167a0e5c5968249165e59a45a08503115d0e5e072882d166e1ecc1088b15092e09245978a9114a22b1c4678b3518160e5c4ab8afc872f1bac39f83431e96124c8668071072e1554b374c0b84922cbc4168b3704222c5456388cf166a039437587b3152229445a0932b18162bf41a18fbf166218846a581b91bfe3b0c4a38fa726660152605c249165e20b459b8211158e233c59a84970f6603945488a5112af374c4ab85151661233e10892f3162920b61088b1501ca20b459a88cf0de62fe62e38a27868a2fe2467c249165e2cb420e869b16761ecc24b856f127a2754afe9694905b2b8c24b865116761a4434987b30422092459780e514122a44528882d165a233c598862112ae15cc513896712c6335c63882e522aa47846a58ec32619289e1248b2f0f661944072849704222cec4168b2d119e29445488b31144e1a742068bdf0a4a013422387db2b79255e31087b3127231c464382e512ad289e31087b30ade24e463e8c71190e25948908957a2aa352c0c38fc8919f1bcc2df8467247a43349d2482d892e2cf41248b2f083a14cc2b7893f1b0e43e45634211842220b41248b2f01ca1bcc59686eb166e107424b8b3d0f66156c5d98d52905b092459780e504221bcc59686eb166e125c59e8b3b1e065a52108c211105a3312108c249165e2b1c1088b3128d60c04a2180e50d822a445288afd132a03741968dd51272250c5e08c87110623447158957231204b4513943f036e216c11192b8905b0844a358b31092e09245978811103a2d0459a9155128e336c0dc95fc8423125c072882d0b7e4474233881d219a0842416c82d166e2b1c1248b2f165a233c57e943b15c5233e24b8b3d04922cbc0498359168120b61808497167a039466a8b350a2a2cb429988cf1682024c9da882c919f335459a8497167a039428a8b2d0a660924563830114122a4457193b5008a20b416a83052b2e111c24589171b0e336c4b492670fde1fac32f81a726d120b60728249180a07445638b2d15c601145978afd2a6e50fc0e488cd0dc6361c8964515a19a14522f2c1b912c9125e24b80e50dde09245978c3b10362bf43ec8c5715c632041a28b37158e2c54a1f943b119e2cb4648911d1baa2cc224bc497049217942df9443158e2cbc07286ef18762bf46e9894311a254b4b558b14892f09242f285bf28862b1c59780e50dde30ec57e8dd3127a275440d80f116824fec24b45e5958e2cb441689d504922cbc07286ef18762bf406e80f116821fac3878c0b127e250c5f588d10bca2cdc571833708f9179607286ef18762bf41248b2f123a179435c4c0b84922cbc2bc8ee9081a1adc59b482d84922cbc07286ef18762bf406e893d119615e4774840d166e247435d85e5905a2c52176c5c318490926b3485e5167a039417686eb199e2cd4563824915c643346978b2d18160114299834517fe2cc40b18bdf042a259c85d8ef5081a1232697c6eb0b8a10e425184a708ca246a667c5c3199d302e2f282ed16822cb459e8b350a662b1c571804501ca1bac1248c0b0b72356ca9e84470916245c6c38cdb12d2520482b93a88bcb039417686eb0492206c48e8d2f1986170c73542ed84922b1c07282ed167a1bbc40d88770fa254b46618b2d15c632041948b15132a0114a358cc703ee268459d42ed966e09245718c810bca2c544ca8ac704922bf419b8b410e2203945048a9114a21fac6b389d506ee0de477f88cb0d5a1a9c17580cf05da451c0fb884b09b2106c7a68b2d0e9a1bcc36f45e5958e092457e8ae3066e) (ReplayFast.packedGroup 6 0x8841d5887511e93a163e189bd18e227146c38ca7008a0924896844d12b2122a63bca77012a09f457987e900c61f0c4e28d8719de26f45b88597194e1ddc1a08c77225a016c56b80451d0a07447f38cab00720f1279ec39b26223cba2cbc7e9012a09f40318af319da2e9c2cb87c3138a26f46778c71051a07441248b0d1aa70d047424ced91f629da2cbcb710f8226f46388ec3138e34744e28d872312194403c8ca714ee1ddc5148b950e3a2f3c447893303564b7456b80450b2d329e38d8b94992b367c56b4c7798e211344ac848b18e7011456b4497aba2039213ec27d18e6125c088832715e61b641908447007a02541a28111064e07dc190832914ee1c3c5d387c3138a33bc6c38ad7008a08cc972848a892f125c639827d08de111c04a8a771eda0054193831f051203d491e83290dde2b5c5d38af3008a1f0c68f89c5137a271c6c38c711a3a122c09791a909b6256463b449798e609f42378447012a29dc24b8f6d002a0c9c18f828901ea48f419486ef15ae2e9c57980450f86347c4e289bd138e361c6388d1d0916300c402812f09b605fc63bc15d2259125e639811106420d145d38c7302220c9c579809503ee32cc56b8497161931ce9db827c8db718fc32080148327381494e810f032509f601e8e05012a29dc3f4827d01ea043c56b929d0dce1bbc579806303ee0c6c18e8ba7008a1f0c4e289c719de3474119812f0562068c71e83e28cd33b0c896427d807a29dc38787e90b6616bc13e8b8b0cd20e6c6f785130c862dfc03186db174e1bbc40d87a68db7354c3e1466999662c3404a8321064e2bcc1a281f7174e2b5c24bd579273d09f6320863f0cd2537c00a403d94ee1d9c13e8b71022200f45c586410b6629dc24b8ba70ece09f45b8811118ed00f63f48a77092e2e9c3b3827d16e204443a680630f863a445bf89bd194e31c436d803c892f29dc3b3827d16e20444add8b0d25562e2c931849684fb29dc13e88fb8dde54b213eca770ece05e43a680950d822e9c5ca871d14e22ac43de89bd18e2200c8bb880116fe18cc3f28b3b0746216c45083a30fd22e9c3de89c519de05e41808a770eee2bcc03183c515ae011485541938dc2085c3c3409594ee2d3c04a80bf8eca46ea04acb4f04fa29dc37880bf08c212fc04a95bb032606f424bc0e5077233b20c9d0cd2c01025656b87e914ee118437886dd174e02545b8874d04fa018c3e090cd137e26f463e8c711bfe200c5c5839b146623ec2068b6119e632cc58640bf94ee2d3c37880bf03261d9ca9580148327433456b8193161a31cc24b8ba70fd2018c5798eb1137e34ac5ca8a431675125e53b9601092e498c5c54c7394ee1bc413e809516e21fa403183b906421f9436e8b7f0e9a0f341a28ba6879b1f04639917683270d043f48a772b762e9c13e806306420e6c3e089bd18e2200c3a68fda817f111c5a7809516e21fa40318af315ae064c5c583cd174e1f044de89c71a1a321c68e896b1db252bc4738ef10b3e16645ca889b006e02fc3d985630e3a1c6c51180611fc622d21e6c09516e22e2c53b95bb161a21dc93180e516c21f942ac8dd316fe24e4643958e8327433453b870f0a9e0f3464a8ba71b22171c40c82ed002a410c0c993e70885325630b844704fa02545b887e900c61f044de8c71190e20142cc839b0ac20c9c5bf82170c7a00521e6ca770a9e4334378870f079a2e9c64a881f0f4d325613e8c778fd2018c3a686db064e0e6c64a43cd8a9e171c40c82ed20863694341427d84fa1184232844701ea02545b887e900c629dc378870f079a2e9c63b92df0a9e207c0d7819d0f4e1a243d8874d057e19dc706c08b16fd31de07a8b71295e3cf21e6cdef10360d1495890eb063d09f607a809516e21fa40318a770de21c3c70183cd031e066c0ce803f219a1b74371874d063609f4a578e0d01161f045bf8ba713d64e9213ec6f12c02153c47d8a33103e10a41f3920d0f6239ac13e936f18ed0f3653b87671fb5025653b86f108ce380c04a8111257102563f4870f14ee02543788467219a2b5c0318c510b6616bc5b086170b7616fc5c58ba70f8226fc4e38c7d12d632cc32a8b0d0a4a0374ab840958de2119c04a87670dc202346b38545079a1eaaa5cc71b14e22ac451493ff167551ae2da8b610ab63b2c20e8b949f6b1ea47da8774a8bb03aca21ce4f1a8545be3f48a77164a2dc407f80630dde30ec58680992886007c8b7847103ee1b74715874d1c9a278c6ff5443812e2c9407f8a770dde08643f286df16fe1d3404553e981fe2d3ca9d84510f6e411a9d4c5fd1e394e9605c95bb26af1f949a1c1bd01c94c3615f930aa5bf207c3b392df25614aee1a28d4ea5731d9c94e810ea5631d9c00a82bd0f5148f6236846f022254a408751e18fd2018c8c4d4af17161f044de89c71a1a31c44b5889b1de242dc89087c1137a31c44008ec3100a343453b8777225a061c79d8b950e3a28a4a60512d972a1c74a4950cb903e151ca5c863b120612dc03a867729c541ee5ca8fc98e3a2ac4b448b9c9f4f18d49a14f4b98be1f9a774d0cb172939f640d90529bdf0ecc1da801480c73d2c5928ad715e60cdc586833d174e0ca4a3a870f10360edca4e90530df63c642a08d2519e207dc07a80631dd239f477292b106fe48ac2dc8b9d16e23e9c5a7406380e60e2c0318dee8a83)) (q (ReplayFast.packedGroup 6 0x207c32887bb1452329c3878479008a1c0c26782b1057e0af47f38233036e080c10085970f4e1d3461f8803106e1b2c0c5912d009e566c181805505a656322cbc26b0a4a15342a390f900ea0054351815502f25242267c7bf138a262401e8f19089a26f4638895714ee207c653870f0f621ea47da854d0e9a0a241568c3f100639540c58b25225a092458683411cd5113601e8b9c87ff240c985427d8ab6329c3f48c7111fa20044028ec3069e175c0c18505225a018c1ff4105961a0d1c8b983f727d22dc204acf23172902065018af2807b2b5c3f4803d164a02045d38a770dde30ec58682c3020a278c465806315e602545b08bef1729025653b8081174e0bb45c5803d012a1d9c3778c3b103621dc0de8cc322de0392082c105007a2c9404a874d01022e9c5df82218fca0392082c03d164a29dc04a876702f21d340408ba70dde329c5bf8c3b161a2b5c08289d513c62004401862f074e3e64896410581022e9c53b881b0dde00f45928cd7020a0bb46618b8b255a2dc2082c8cb127a02045d38a770dde30ec586803d164a0cb41618b61172a03742ad8e590d4615da04ac081174e29dc40d8a7701022e9c377870f0f4e149408280e5044229dc0408ba7012a2b5c5c595d114ee02045d386ef007a2c9482b8967127a335c7db92ad2bc508860408ba7020a039453b803d164a0bb4add8b610fca2c345bf82c30ab62b5c19680dd237224e44a188bd11a2396434f8b94820b00f459283a1020a2e2c56b8081174e29dcadd8b0d06e20bb45b086ef007a2c942f18ca116e1041653b8081174e498c04ad5bb161902060408221171502063f4803d164a02040828095099e06bc53b881f0e9a05e4653870f137e26f463e8cdb18e22efc40088031676185c1d3827d0d121ec415f87ef261619dc5b08b7f237218bc0b0912c84fb06bc40f87970a9a487204ac10502f2025c04087e9007a2c943608a770eee1c3c1108b8b103e1e9c3d48af300c6153c2a682bf00ea29c455887bf138a26f46778c71012a370c1cd83a116764dbc0a1836904a6073436f422184fa2dfc328822084fb1fa401e8b25099e18744de89c71a1a31c44b58ef12242165a082c081007a29dc387876725be113459d827d002a19a45b8810523c22c345a785451ace4d8c3d583df1e922182334c27d002a29dc0408d8084fb29dc3b3870f01024b7c5c587e904fa2dfc15e87ab0a4a415c4b38d0d099f018c3e0444d807a2c943878a7701024b7c5c5827d16fe187488d87e900c509f63878a7701024b7c110c7e50fd200f45928b3b05960e845c586c100c61f0c4de8c711782465c1104105964a0cbc5c58ca7295e1dfc3e089bd138e34346388bc12d3e25ac7788ec31df2409c5ca871d23bd02063f4803d164a1b0453b87770de22bcc03180810f7e26fc4e289bd19b633bc6388105012a133c5588b950cd21d9c00a84f704fa11343f294b88cd32ac43f4803d164a29dc3788af300c61efc4e28cef137a31c408280950d821ddc0bc844d07424322267c1050fd200f459280630f7e26f46388fcd219104163348081099e00540bc87e916fe29dc57980630de22d3c3df89bd18e227146c389bf12a2329c7618c3f07fe041489643ff809e33840ad85db0bb20ffc28284ad14e2456a334c081099e00540bc87e916fe29dc57980630de22d3c3df89c71a3a26f463889c519de00f45928ca70c5e02548968ce102be058464a4095874e025440144cf96fe133c5c5861d099e2e2c3f480630f7e13dc4de8c711a1a00f45928ef10b2f329c7ca8668899f29dc27b87e916fe018c3788b4f0f7e26f463889bf12a200f45928ca7103e133c7618805075244b4670815b0bb617642548561247e2dc2267ca770a8e02645bf803d0c2e18ac5b88eeb247e133c272946b0d050a3e2ad90ae84fb00f45928a770e1e3bbc3188f9516e22dfc5c5846f219502565a781ff051e31cc11940818fd229dc031803d164a1b046538777051202041cd83af0f7e26f46388bc118062cec16592a1012908866018805194e29dc3bb8627012b44b4027844c810329dc15e809701361fa4031803d164a1c3c3df89bd18e22f0404a8b7101023e541d4855517162014586881f29be185c318854d1dd62dfc9c484cb07d21f94340867d03623072040c7e914ee018c3df89bf19b6343414486f1169e329c1108b8b010244b47788c1f0c3a09f2226ca711b8502063df89c712d626f463889c51b0e343403d80810c4a3084aa695fa844302545b887e914ee018c3df89c71a3a0af414480970de22d3c579803d164a329c387881f29be1534110912d02aa0c6403a8b0d07160fa40d186710d0219f456b9329008a161c09880db16c1088653b87e900c61efc4de8c710de22d3c579803d164a300c11083a10c5e09f68648b7e812b1fa453b80630f7e26f463882bd05121bc45a78af3007a2c94653870f23123bbca6f854d012a44b431982218f7e26f463889c51b0e30fc082d22f15ad025653b9189103e1efc4e38d1d02aa0c6403a8b0d07160fa40d18ad701fe47c201eca770e1e1fa404a803d04fa2dc40318ced174e1f0c8c48105137a05e431a8c71190e20147d381870ac2167c5bf8447219648b400a41058b2e1fa404a827d00c62bcc5b88301194e1f0c4de8c71190e31dc5868e85020a092489641058f7611343198c03020a) (q (ReplayFast.packedGroup 6 0x3d8cb0e86eb2a92526a76dc36b0f4539d61bb92651ce93a361c7829f05ed392e2dc86eb0df24f2a435c2fb03da21ac17c491bac22392c6a844a388721be42e284a70946144448d4d318eaa18bc61f46098e9a1df469886e6872b3cdc1ca86089a6f347c69b939e8c133cdc0f6860905f93a1621986bc8c133cdc0f6860904e2160435e4e6d8e2a1a9a5eac0730e7a2f526fcc7e30e7536460fb8fba9ae703fc7974ced988e496a653cb8115b23edc5874c95848a1c3215dc81d05753076afc9454857716f415d8ed30b5e190433b8c95264e4ea24c0c9c11b12539215dccc3130219dc15d49818b7a4a4a15dc5bd0fa60ca46618dbd019a0aec20684051d36463c8bf93e707a61ff460e834b0fc651d45798b9524be2604468879703ba507c17542bb819a16f43e98329198636f49e584450b06298c23786d508da17f498585ff1b121324a7992f11812005415d80e50fce0914386870f28aa3e343674c958b7a3b4c2d7864118ef4c9c2f5843f0b1131ce3f18b9498431f7c92e4c1d81ca515492886ce97df01d4985868309d2160a55dc2031d1a395253bc1af0029296e59287db165523d67318ac306622bea41bc163106e026c04b82132a72559420290ba906f426c0b1479b959e03745ac479795fa1dfe3f18b0c8d9f2c3c52d89d51a1a1b3c3de8b110b7a06f2367c9d51a1a2b7c3678b111ce21efa367ccdb06961b3c4ca8afb074206f440e87d30652450a367c699037919de2de86988cd30394a2a81bd01ca4ec46dc925116061a6403485c716023aa457f462d9d4245da2f1cb9515e62c94034952d293a16e43778f1910ee04145388ab114522e745a78b8b15ae2dc43108451218225dc4e786a71cda1fb40e88df91619165e30b8d968ad3158431680fd0b35150631f93cc89ff190455d44cf8a3e1dd214bc6cf052e1b2a226c14d08890416226803d1e3209f45d38105099e13fc5868541169e15a42dc85c316e22e2c228926301ca165c5928345075a0c8418f80f503ee3b6c2cf4597889a15045a7827d174e133c2b485b916e22b5c27f8b0d254e2bca2b4c541169e13fc58687e904fa2e9c2678a771036113401e8f191452329c3878c6115e6018c59282030586165c5b88cc315ae4f2c022814d0e3e2dfc07a8e2b198e23540ee8d2b12a641e45348aa91f2215a48d7459784fa2e9c53b881b18c22c945798541169e13fc586844d254e2b5a2a0c27d174e133c43b8a7689ff133c13e8ba714ee0d1c27f8b4f0b8a1f5a27fc4ff1296262453b87e904fa2e9c267844d0a4e2dc42288347007a3c6438786cf15e607dc1018b250a82349227fcad7089a29dc13e8ba7099e149c5b88451020a13fc7f58b248a4f16e477d44ff8fd209f45d38347099e041453b881b089a1c3c2b88541064216e407a901916e1133e2678b4f0a4e2e52267c27d174e133c1a38b61007a02e45bf855b020a29dc40d8f190df63c843cd8ad716e22c945f484fe8a4f2ac438e8597171609f45d38b61007a02e45bf855b020a11345148ca7083a3c8c56b8939127e31f449e88fd1b0e25948b385d70caa36fc579852700da12b22cbc27d174e133c1a38b61020a113453b8b9522e60fdc5b88e29169d133e5868b6104fa2e9c01e80b916fe156c78c8a77099e2e2c57985970df63ba45a7459784fa2e9c01e80b916fe2d840828a7710363c6451487770e1e165c3a687a714e22ac4292905712ce259449e8fb701c1165e2ad880117b6278c49e88ff05b646e2267cb0d15e609f45d38b9516c200f405c8b7f0ab629dc40d870f15ae43345018b4f0df6153c6c885c71ae61e9c7f98774820b29dc13e8ba7007a185c0828b6101722dfc30e862b0ab62e2c5b88b951ae645cc5a78b0d15e6280c56b41058fd229dc13e8ba7089a00f478c8777099e2e2c5ca80690b861c745928a7115ae2bcc0318203020a0b0c0ee90b11791133e13e8ba714ee206c01e870f0c3a18845bf8b711e42330c2dc814d067f3bec9e5427d95ae00f478c844d099e09f45c58b4f0f7a27144c488e5138e25ac4de8c71137e34345148b95067e165c77893191f91165e22684cf0fd209f45c58b4f0f7a27144c489bd18e22e544e3833f007a3c644728d1d137e336c51486271f92069c3f7816115e6018c6cf433f889a00f478c833e899f1ef4226803d1e3226fc4e289bd138e34344c48c7112d623945ca827d171611347898cdb08f228a46538a770eee1c7455884cf1f165a240af87ee899f27bc78984cf0c4e215c498921a899f3bc489c865c84fb1c3c53b803d103e133c2a787e900c61efc4de8c71219a165c30b87bb10021d34a3787a712060af410e8b7f04fa2d8498585c10d1a53a40d8801500ea147453f44cf899e2d3a2cbca77103e113401e8f190e1e1fa457980630f7e26fc4e289bd19b6262463888e512ae133c5a7854f0b2e240c3a68c3f10061b3472a877f040219a40278c1f00a9165e53b84cf169e153c01e87e900c61efc4e289891e3211344de8c7112ae26fc63e8ad7103e1eec387859716c2178c334877f187e09f433b477f8f761c3c0c58631100619de5bf874d043a1e9a334c03d1e3211344728a2920f5178e53b859716c2055403a80db2d1615648dc8b7116fe16eca554597a6164b9a267c03d0fd2018c3df89c513123c6422689bd18e2255c4728d8719de26fc5798ad714ee) (ReplayFast.packedGroup 6 0x2e5267eceb7169e1824802874d1ee6122a5d8c4471f1d25763ee8b7f200a18243a68811259a024c1db8329161a2c945798ad7058625745b08bb116e2592c0218b9503a21dba5d8c55b0c5633f24aec60910220edc3ee8b7f2b4a330c7fc8b710ac233f2304cbb10c12113440887dd16fe25745b8862b1b2a0d1403487df0b461e4a6cacb7119fb1f7cb20495d889a2ec44ae8608924f249c7974bb1889a1f745bf855b0ac22d845b8895d8b7226e4480460996c218244ae8ad6935f25e463e8fa90d51257680286eb172a1bcc5a78af30f6a11345018b0d0fbe03941658b2506860e3c443460996c240143758b950de626bc5868b4f083a182463e856e8c13401457986f3169e2b5c02286eb172a107422687dd16fe2e943a688ab122e1234244877d0ef2111c4ae947f0c1207dc198822f164a07441c78df6935f113416a89018fbe1e4a2d1ccfd1d1a0ed47f0458592ee25fc5f58c7112d6275c6a590b727fd113680286eb12022e54a3a87410b462e945d48585171611345b08ad7169e107457980451d522dc42de86391da6111c244891712f245c492f4585a00a1bac5d485a3169e51d43608eb7174a1d5c5798ab114e21fac4ec8cdb12d62b5c72993190b09240680286eb28ea168c5d48af315ae2e945ca8b7f169e2404586886317161fac5d889d516c2335c03482bb164a35cc5b84901974a2dfc5a78863171645cc8b885c32a0e2d82431c7eb0c3a48622d1c6f32009159e2e1844d0fa914ae2de8ed30b5e19042f5451b8dd64ed2077c02301721bac2d1892f0fba55243f280e5276a03bc254953128c626bc3a387eb0bda13444e789d902665104638891112d62e2c83e830526824ebc1448b251f2a3d1c890837307e30dd4a4940ef81721bac01193b50b4624bc3ee95490fca10346d685ed2a4609bc0778b8a84df03943f7836b2976509a077c0b9125e275477a826e804702e44978da701de008c4ea8ef507e103be00485b90046275477a85bd01de369c3f485bf0a561bac2d180ef0dd61f94254954928c645144d7851b0bda42ec61e8f4528464d12295cb95294209ba254c6eb0d6d0fc6206826f95e63adca5840238b721f9407285bd0fd216fc3f787eb06d61c3c3f0942728ea146c3d184c71d361ada004c5b900122d641f8826f16fe259c01143f1801216e45ac89d912d6008c5bf426f80122e042df8b4715d6369c2998acf008a3bd4246840d0b7a1fa42dc95f114c22a845ac83010fd61c3c5bf80230d6e25a44b186eb1d9a31c45be920b0e9e3c4c1379061037a200c31380548013369c2dc85bd0b7e00241f892fb15b22b2c729896712ca24f466d8ad723721fbc066836b0f461f8c86243f18b7216fc2de8da7001212a457a8b630c3a01141f8893d115a46e465380cd06861e8c17d836b03a21fbc4e789d918e225ac4028659073604946ca8d2487e3259c4ea89e307e112a62dc85bf0b7a369c00488630b1e14cc30e905712ce25944b1893d1dea336c4a88c710fde1fac72f826d0e2e12a42b38f310ab62004213874f0eaa2404485921489530dac01585d90bae056c1f984a9153248e2254c5331f6e46e406687a315122b7c03080451252122c28084ac80131fa43058b5126c259845a18ac9001212a44b38965127a336c7db91b90fde2bfc27cc0cd1db512a618090150caa14ac2988525141a295420684f9127a3edc8dc8aff019a03443d182fb06d64e240e887ef139e23f42eb84a909ea1c3c1f984f91dfe3bac25686a712521a4c00644f992aa275472f8eea8013218c52a8b5126c2283454a966116862b242b7893918fa24f463888fd12ca2754778834f0bae195498c87ef0fd6499c27c877904da212c40488851b7e419c25680090279218e4318acb18ca2b9cae7870a9517453c4b348638ab615bc49c8c7d127a31c44b289d518560fc63f787eb04da4c6430e8e5314ea28b481c40238b7a16fc6158da7287a2bac5c08a1914c22d1c2998e530c4a008c87c89171dea31f466d89a70ade482c93592b28047369c2de85bf18562e045a385330cbe069c3f485b92be22984575943d0b1e103420c826f160a1f8c1f883371516008c072426f898e1adc3f1870f0fd603946d385b90b7a16fc4ea89d7139e276449e8ef518e225aca1e870b1a1630ac0de8fb50aba157c798855b2cc23e4c8908b8114c214cc94788630cbe131c42b8bb5081a10640d386bb0d6e212c41381d10e1e0ad41b9826e9f6b16fc2de85b901ca275449e89d912d61c2c0de85730ade033420687a3098e3ed2775c61d0bae415c729955507e613e48084da78b7a2e2c8c685bd17162bb456885b916b6369c5838bf70fc60cdc51d80e49b4f16e42de8b5b0ab62e346d38b8b0b1e1c446d487170e321c3c5328a1d154a16fc1a180af0fc603947758fbb17124c1c915810f03da131c35b932b086233a4401807502aa419a7ddc7e306861bac97e86b703da4fdc9d68d2519e2210c08893709dd70d0c5c6874d0e9e43945c4929d0dba043c23793909b4f16f42dc8b8d0b1e369c57685bf1dd646343f589d5127a2d6c2ad90c30ade57240668bf7081a1e8c2278fb58d6e0e3484a4eeb8b7a2e2a28dc3450a36026408893908a370d140778fe10a363ba66f793830029146e1a287e50136190c23785b326424e6c77493d10a3617b4a918c3d071a1e8a774c3450fca)))) (q (q (ReplayFast.packedGroup 6 0x3ea63fe92e901da09c2775c4570a0f140428385d69dcf1a4c16888bc9cb7057c0b081309c1b0a040b880749853015c9f14aad8fc2015a527c4d315a62c849608b6c93b7312426995870c5611ec5c2425793b60d1c13782570de602e4304877322a6267c5278aad14ea28b455a8af5172e2b645c08b9f12f6156c347940317d225944c289e126323f047528f1317a12ab605c82d5155a2aa45bd8b9315de29a451096590e9e2f6c400836b13c627844f294bb127a392466d89511d9a033490492670bb2175c8e085772b6a0fcc8254aad817211ec388966316fa28945568a6d18331fac4a689cf11fa176438887eb139e31c44ea893d10022014761875503062ed44918c1909aa105c2564c19976615dc05a9156949f28d457c8b9b175a2e145d190ed0ea2156c34789e313c2279477f893d1c9223fc06089511d9a556caac92090aee17642eb90f303b60fe428080b71dcd267e8a9933720f61874aef847b16f918261a384ed902212560d9838f1d1a0bdc7f082a9812e4e6a12bc26f01260d1c72d82a904ae02e4a7a8f57092a3ea46928fb519e112567fc8c4927a6385c66b89e31c6d095e1a38e5b055209bc049849513c6278449e8cd719b6095c3a687690b32294c27693f51cbe5082276c7e109d916666f78f6289db3d5c4f18cd714a6137c06694bb06d60dfc5ed909889bf3d5c4f08cdb13c624f42b98b671cbe2d7212bc3471cb61b7436f84471c76095c3f080cd1eae3fe42cc857316ad12561a387d51cb6137c3a686dd0dbe111c24884951c76182412b87e1019a3fe43f1880501ca587c1d08cad1635137e79888008553015c1378093068e137c66290cd09da1f94072899f0c2e508452789e1177e4ff43f88f63289603146f783c32a46309c23282f71dca306415485ec933f015c400899f13c1293e66d92d292570e6c7b144ed84de51d402b8ff91d322ea226fc0b91ff251d43b99153189250dc5cd8bad170a57545d1426f8df227d477584df068e3efc249892b1eae13b44db8ff9290a278c4f08cd719b6293c6088c5f260e492407a94f30b3609bc5bb4a4f9ff23d5c5279484936f171c61444ed89be0d1c7df892b1eae1be424989f51dd6015c5eb8ccb09da3fe4acb8801088e12444f189e12a62335c66d85990fd62dda495c6f909be0d1c2498fbf13ea3bac02b80b917ae332c2769597092254c44db44ed8df20d1c97e81ed2086562c30484ed0e8d137e80c8eeb219a383426f8bd712553f268bb8b709257015c7fc892b10013836706881d1dd63f2283dcb810c3a2e32706ceeb0df20edc6608b0d2072383458c8ac5163a2c6c1148b229c1b015c56b8b7101fe383281ccad916c62e045938e1516e5406605c87e520720392775d0191dbb1be41a384931dd6039c35c86b703da10dc21693891dba01d2775c6f9068e124c665907b2b2e11842488eeb2b1541ee37c834725fa07b46f88ccb2086562c304849525461da483950438df20d1c2498437085a4e2403a96250f4540668219018a0ab1f8c9a1504399fa40e60de8c57141540663f180e52032409e4ca91e6a0331be462b83b689bf1be426f50158c562dc2808c5491fe710dc25349f58fbe27d27e4c057171620344f195dd10012f8e5f18b5a99831be466049f59f9203940de86f913e93f2637c80929f7713ac24f4fb59c7603127d4c347076a3ed49248fa89f6b0d1c19193071c7607242e28df7078634b27d4c11529a13e36145871b0e3a4152798c7e11ff13c0685c816298ff31fc87c4edb9db60392775c72f212a4e2476ed62529753b6e1b88d5c951f50c45474ec9819a1e8a19fc5b91dfa0cfa63bc5b91b2e16bc0ce8c769d6f42c44c2417d88a223346958989052e05f2693cd2718b5369e3db953a9a5f06bc90e4cfd8fc6039262bc81d037918b6316878892bb171c61144a3a19a128a3ecc0fd01f22eda0d9c811068e0e3c1f283ed03223c040d9477b8ade1034254476f881a111c24b4609868a0134a7d84611bde4e0c18f832121d6005224bd2bf2485120e2e293d680af2e943048057171637c45868af309062d8402b8b8b15ae25745d490050c12207424b87d918ae0d14a3a8b95164a1fac0ee89d5119650fa24bc0571716207456b8b0d15e60cdc2418b61200a18243a685c70b7a2dc48e2944d1baa41cc49c83b7088e321c6ed8b248907182402b8ccf171503be2b08b7080af25745d480ef00ae259c4b2893d1dea336c24b87eb12ba2ea4802874d0e1e00f43bc84a920e63b24206844709062d3a24bcba90e761f94a404057a00a18243a6895d17522b5c02b8b6101de2c343288cfd16e24a7406e8af3066e125c01e85150ede579476e4497a1863e3424b405781de2c3456b865112ba2ea45148a710eae40143608af3219a0cdc3bd9475172a0774745837906ee015c5a7835f16e218847f74057956229c43aa87571ca6189c3ff862100ae3984a49477b961a2bcc19b895d17521944802874d20e634bc2238edd169e3adc0fb80450916245c48f8cdb108208cc3bd87ea81df2b5c6d380ef15e5369e30483470faa25745d485bf0b8a2dc45b08cfd12ce259449e8cdb29f2589c3f54cfd8c422f7c32c877924d23ec2077c60915ae0d1c3ea8b4f1d6e011467e8d8712d2394c82b862116fe2dc45ff80ee9b2b0ad438c8df281df2d3c328895d17522d842e4835901de) (ReplayFast.packedGroup 6 0x1e4028807b009e014c4c88451014a0284053874f249a18b44d38aa11dea02e4222840d090d02760948a8922e6027445681c51dea019455a807700f2014403d804f00a607cc4c880a1014e2a943a7847b249a2aa44d189ad1f7e31c44b58a951002415c24586171542111c6cb80b8838b04a4544807700f2014403d804f00a607cc4c880a501420ca41a1823304062a3204ec065156a01dc03c805100f6013c02981f313220294053809c8253019455a807700f2014403d804f00a607cc4c880a5014e04a404ec9a7013904a60f981c503ea3bd443e8a9505aa028c540822f1532217c09494ea845f03746d041f59dea21f40f980a1014653ac2dc8a8115320cdc9de41c5845e16fc2e285c703ea2a7454c8a81038a259a117c065156a08bc55486f9080e07443c589a7115a343c546834513a51e2e55a80a5014e389c3c5440780ca2ad41178aa90df202940538407115622b48ba89a715221e243f18056880f4e3489b422f80ee01e4028807b009e014c0f98991014a029c0ee871119fe3b043c5406583e6028c2038a89193a2a54117885f29d6103419f8a81153202e406e8aa11b4201948dc422f80ee01e4028807b009e014c2038a89122e247c8ba88411522343c5468345123a0eb418f949103ee08ba687c07700f2014403d804f00a607cc4c880a501420cacab54c9d80ee01e4028807b009e014c0f989910142028c37d93872a5a2a047318a9d151a03fc1018de2880f07cc2038a8d193a40746874c9d868e028c05386fb136e4e1c3eb8aa515022a742e2862101723d5c64e4d0f80ee01e4028807b009e014c0f9899129221a3c2038a8d04062a546ba8d0e880f206c3f4807700f2014403d804f00a607cc4c883b7123a1beca488a950d1e35bc1d68d75153a50946878451122a07dc6438c271f1e03d4550859f0c2e101a6bac34722e6149c5528a99017250f40558aa09adf01dc03c805100f6013c02981f313222474a48868f10360edc37d8a95068e349467881f71a1e149c7da4d0f953a50942288d0f122931ae1a192fc83e701ec03c807700a6013c02881f32925314e21585828a5711b429548a380a201ec0298079009e01dca49485daa3e07ba1b0c0a101460cf409841f38fb62af41b081f310ba2ae405080a70f7a27144de8ecd1b0e321c451844709162a542338a9d1f1e498a451d0e70dba476c55a485d814a029cadd8df1156a07d44b389691dea3b343c5870f0e222aa476e84a9081a217a0fad43d154907ce0f988a3151107ce0f981f521fa2aa23c2c7e3108507d654487db157a07d40fb822f18a622aa117c1dd014a028411741f586c226820f9ca8906c201ec03c807700a6013c02889cd10ba52440f981f5039201cc1418785156a1d7cb0186e08f0b1f6c55e8361014a029c38886df0e9a1e144d28c53a2ea22c2271c72509c6481242eca89139a314c0e8836110ba2ae425490b918d31c2436f4c538d6a0d8427188a38fc64944548485d867220fa271c75f0fc21c34271885d21cd20fe3df88a3226d0d863ed805100a601dc03c807b009e35bca4880a5157a0d84552883f15721bbc3798ab5152a1c446ba8df2907f2a943de89c712d650f21b0cabd06c248bc028805300ee01e403d804f1ade52441b08329014a029c37786f3156a1c443c589a71dea20fc54a85c328e122c63f18a9086c331ac55c86ef156a0144029807700f201ec0278d6f29220d8494588ad134e441491c436198d62ae43778ab500a2014c03b807900f6013c6b79491014a028405388b103ee08cc45689a70fb60d8455e48b198d62ae43798a950dde2ad405080a718d222c44568c53134e122c22390f0a3b71d349264c6998d62ae4028805300ee01e403d804f1ade52446349136a20b0294053836098d31bcc0e886ef156a476c54a80a50142028c05380cd220a217c24586a3088e1b9c3a68a810f0a31a40985105819a0284051891f110648f2635c05100a601dc03c807b009e35bca4880a501421efc4e28cef1b0e4a2c119913703ee07448828ab518d6497c17e529382224eca882c0a1014e1d7c37891050dcd31ae05280a7071e31ac55e526588da1b9c2d595f50b5d498e3f08aa0a4bf033405080a324bb1f0c4e38d1d247b04c454052398fb62af2878d0f1249935be37586ed152a1ba46b786eb245f478455c4d6f956a2ae405280a1014e1f0c4e28ecd19de361c89b848d03a210346b786bca437094425c870ca3e31b9c9d98322a3c30cf454051bb900620040c5918d23762ed45509177153946ee530917714b94636319862f16d146265c08f8f16e545be5c28f8f16ed456e90481fd1ab2142422b514fa58a196289cc1af0cfa1d8ca37513180ea4c2c68846bf8b761afa896c601180d43ce2e0927ca1d73db436f50e598e23e4a865c2d5067244fa864c68f16d92ede53c8a31176d08e63d387a90dbe1b742a3854f054208e410c50c5aa4e56b218acbe504060c52858c5c31845426e16a88f515c20cb45605083923a2c7283ed0a116f9290e5658a43066e2b9a521c371058a0ba460d82d51486420ca62507b83a241b2635c71118d5410e3f0810487eb0fd48984de39bc638aa80cc5810af621aa7c4c6e90439078613481e110960cf4511890b01f23e2493a4fbb8b6e46442c48a63219a024403a845f1f7531ae3de8c6b0f151d1e35b94630e8d)) (q (ReplayFast.packedGroup 6 0x4b443c8515990e22e2110ca410b4229b428a911d14aa08845348a450c3216f42dc8a6514b22a3c52495bb14ea29c43f0812314c118662d08a6d0a2a447452a822114d229046968a49066e4a6445589790c3229341a28cd114b211f606e847c8c3308845208337253222a45e08039006e38aa28ac811107e1ddc2d08a6d1cba295453e822114d21c443bb881d14ca218c53091a51dea269c5568df4844318641a2822114c2293430c83290b4229b4375885f14920b0c77c88db12d621043e7881b14ea207428a8a652b62295242fc3470c31088630c83470fba29f430c832914923be446a91750441210630c83290b4229b43758039006a00dc2dc87cb14b2290495480dd198a292230cc5a114da00e401b8fbf199616f4532861914c21f945288841149256ec53a885f149a428c8d188d890bf16845368841149256ec3758bff0c32298466587e1004627f2420c5a114da1bac5ff861914c21f945288a4114b203741628a450fba0cdc76d8a7c8c33168453686eb17fe296466585bd0ab629047df8039006a1864526885f122e247c63e88410ade103435d8a4503a20cc4118485f94ca168453691a51cfa29d230cc5a114da332c2de8a651f7e295499e86eb006a00ec30c8489234a103453a84a92b761e3485c92228c33168453686eb17fe2964665855b0ba6290448b8c7d1f6e15cc52480cd2b76366c0048a7c8b43168452e88b110be1b0401c803b0c321a3c5388a6901ce262c368874d0e9e29d437a901d1982330c35b86b927ee2734386461991ca2634420898b0c3222c452488e5131629a44c28979131a217c2d08a5d0d82291454c8a4d068615c454e8cd10b7e074452c8c1514a92a664588a4111ba210401c8035006e0cc4188823105960744550498b931a237442085a114ba22c442f86c1007200d401b898b1492291454c823103a22a74526831105962a867de80e4953b0d0c668922a9533217c2d08a5d11622904522832906621f443e98a4d0dea131a4c5c98d1316347454c8a59006a00dc5208a4501ba31ea54cc8dd1162217c2d08a5d19a20ca41a28ef8916322c453c4a9588f21ef462a91a4951b27143de48b19482291419e885f007200d401d87c3138a33bc6c38989046622c46ac86d1056229d45388a690e9a1c943d487ad0dee2954540c5250915228e19e8a4090bf217c54089c5131222c242fc85f14f200e401d88a318de29a2451c85f14f229d44518a49007200d45228a9d1532295454681d103da2a8454a842d086e01d4b38832919552a864518a4915322954548d1a727112a3654c8a55114629245488a8c953b013c34d885f14f229d440a8a7d103e29944f486f71f122954530861d0f7a26fc4e38d0d19b625ac77887eb0fde42dc13684aa951b228c5248a9914aa1aec21b945105ee29341948a8c9533217c53c803500761ef44e28d870912103454ad20514e12a469c487351f452a3642f8a79007200dc3df89c5137a26245e0935511c92a262db8d3a950b03346b04a8190be26b63de8a789147217c53c88a313530ce452248b1807200ec7c048a3935229d440a8a7d114626fc8ba88b114a126a642f8a79007200ec3a78eab0f7d268e3f18a50914747b442fc83f10be29a423d88a290bf217c01c803b1036207462b8a7514ca03943a786d113122794400861d0fca2982458c7e314e1228e4088a7c90bf217c40e8a6490bf168452e86c110be298405c85b9114655fc3e4954726be43ec98e48a38b42297444dc34717fd217e30e83470b4229747df8a5520c220fe40d8a748b431b1c5308561007200dc4f4803b218e29f431585a1128e252c66d895113123564368874f0f17013c3f587ef0bae176413684d702b612aa363c7e114e118b6310859e8c33291494c83371481121e2ec835110090c1e0278c87222e0404638966d100a3b0c1839270880f58b45834361970203c45c141f5a3f22dda0f9cbbf27fa20020e2c929095904a61ac8b16824f3f146278f4e814b1c4443140a38d76101460240a19cbe2d2a03dc711170d00960278025006a2f42027c04f150901e63998c99102501de8ba914280cb17f44144053872a162c21d902f05f9014639e9630809f019455c91e100ee01e4028807b009e014c0f98991156202940508065157204a455e87bf138a33bc1198203151a028c1a08a8922f622c2051ca8100ee01e4028807b009e014c0f98991014a02840328ab902522af43df89c519de08cc1018a8d03ee271c68e883f03a2028c9b58a9122f62a2418f832301ea049c06692268253019455c8c3502522a241c780a100ca2ae489b81d101460bf4066925c83730e3ca274129814a028409489bf138a26f44e38cef190e34744b5823303722a943ee8aa10c3a226a0dcc065157201dc03c805100f6013c02981f313221f743ef8aa1152206e454e8a8106c2033406e8865153106e62b08f8f0d8e408a094c0652385029e3c487db00ad027630e948480cb019455e87db1145019603b807900a201ec027805303e626440328ab502522a2404e8a9d038a029c2e3825708f62a8c55440a7956a01dc03c805100f6013c0298991154a029c55080b908f6128c55440a7814a028c05386191352196c387871112ca2aa437c8de703722a620e2c09d153a019455a807700f2014403d804f00a607cc4c88a95038a57ac55241c580ee) (q (ReplayFast.packedGroup 6 0x27ca48fc03520c9041e01a804f020d20ce01a8832801b00d4006482f806a20ba413c035104d20ae01a882a904700d441148e5806a013c5da485b806a013c42d4857809e00d442b4291806a013c1484851806a013c4284089806a013c0444835809e20d2429c04f10a501860278060909f013c42748b9809e2f3a425c04f109522c60278bb891470cc4420caf115de11ec57a4413868e06f20bec04f006a18ac228868f15c20774502909b158a01140be8d272b0238b486080330836104c16489771152272c7c68234907f1bd4363c7432a6918b62288cac807b336c5d4803d0fd5186638684e52c05168637896788a330c8ca30831e8a174c2c8349316890b4c2c2e0909c872f2e145cd8b670ab65704787429ba616427a140cc2728c2349213ec5610c5658aa139cfdd167d097e58c8b2f27463f32125d30329e5088671a81f08177013c01a88e305962efc7e683a1210e465c950850b020e022405d88bb04bd034e14d8272815b00d47618ef1015900ee0278cfb007501f61ae836302b6060201dd1b126d100e602780350ab61c4460c403799b6410c3f54035806a01f453c8a41067a291201ac03501a600dc3168a6914ba431c53e807d14f21684536827d0e22461c53a4035806a299401d8281137900d601b83970b4229b42e093d7148a00ec4e28cef007200d411982b101a629a401b90c714fa01f453c85a114da09f43888a750de21d7c7a840d380fa29e48638e8f14f901fe886868a806f00dc03e89ac806f26fc66d80370e1e431c3f58a7c807701f48f6403780fa29e401b803b00fe29743de89bd190e16742b086c714c101fe03e8a7914aa034c03f8a65072e16d411084851b0e2a32110ca5501a6092c194839700fa29e48638a7d00fe29941108a492616145476b8a688a2b07b480c86bc84970e5c03e8a79218e29f403f8a650b6a088452487bf138a361c46b824b14d112161cb803500763ff42c1424b872e521c01d93a7148a07b435e840d10d22902110c51514d201fc53285a114da1ddc1cb82210c721904125851924a2268a110c07d14f201fc53283970b6a168453685ab08da092c27f94f10441092e1cb851514d21684536807f14ca12143bb8015148a494441f8a5103a2092c1d795b88a2b145452240d381a629d228ac1dd107d12161cb85a114da07be31f8c0a81a729540698a6900fa29e48638a7d0f7a00d401d89c51b0e12244df8cdb007229143f586a3273e2902069ca550b4229b401a803b0dd243dc35b840d01a6299430c8767114607bc29290b5090a360448a8a5d0503321c28a41ef872e168453686e90d6e10cc87b856d05021e9c3d5884107be01d4b3881ee8c33034c30c83970b4229b437486b7086643dc14088a31172292445895349173074441f8a44916306b442f42818b4229b41cb856d27124dbc0de8a5081a7168453686e90c320e5c35b843321ee15b48638a7d00fa29e496f81af050201d4451885f27124dbc5208a4901a62942451c1d103d6291441f8a4890bf03a40a08176907f01f441f8a78850306bc04c881f0b4229b4374807d057e0a04885951f07da37bc1a44619872e168453686e90d6e16042bd885f21ee074430c485f872e01f453c832910d626a452446198c322912420c07d14f207442d08a6d0dd2442c5248a45107f0ce430c462d872e29742d08a6d0dda4f3a30cc07d14f200e401a8caa872f0e5c5224567857e3cd226cc76727390e5e03e8a79114601f453c87bf14b2271c68e8397185e29221cbc397149a00d401c89c519de08c40e889c71a3a01f453c8037068206e453e8a41025a0bfe0668e3d05fd0e5e01a8039138a33bc11889c71a3a26f45e08037214638ac52481d114a20dfc01a8037150a0bf2110c7c317863be203fc07d152a29e203ec07f14ca01f464382210a2a297203fc5a114da01fc52a86f3199e088403e8c872402296203ec5a114da01fc52a86f3006a00dc43c807d136e171c6678a451492289c52c8a411cc629ca03eca650b4229b403f8a550de601f45248347198a27ac2b38a5880fb088452e8a650c421684536807f14aa1bcc01d839714b2490c4a788dd00fa4b3425883291df101f60278a591272088452e8559250618844b189cf00fa27a401d8a7d1c223ad46e98bdf0fde196426c90168acf088452e86210076490c66b89e312c6206c4088a7514fa3ad46ff877917bd0e5e1108a5d14ca18842d08a6d00fe295401c803b0b8a0e5c5208f851499145601b803b0c5901fe520807f0eee14541108a5d0b4229b401a803700761864315862114c22994222914b0b8610340668489123e220c09683290ace332c3ee93388c33088452e807f08f200dc01d859f1296361c30c8a49107e4694532483f9b7a145230cc03b0442297428a80391f0a293430c806914c9186601d822114ba00dc2cf894b1b0e01fc23c91a480ff088452e85150b4229b453a82ed14ca00dc01d86210b3e194c4a38cd712ce42dc520804f19b603c453e822114ba1684536807f007201f44f4803b2b7629247c28a9b0fdd1456520847904421684536861906521454665933d103a172228aca6914b210741108a5d0ab200d401d85148c33088452e8a590ab211e401a803b0c3229a420e85158912145448a461994b2088452e85a114da1bac30c8a49068e37c42e48cca8c33156401a803701ba) (ReplayFast.packedGroup 6 0x2c741958fa29b37312c13744998f760d140348499098d1e6e3bb8bd916f2406c5c2879b163a31841db80090df234fa3cdc7bb0eee2de45828aeb159e0cdc5ec8b7d0406330469f8b47098e330c725871f0a66103499a44c7898e3ed45be44c7968e2e0c57586c1159e1e6c6628d2d203a2e046cd84c7163a0cc47d1d5ef01ca321616583a11909366e80e8b810e9e0d1c0578b59159e1b045758a191eae2da4228894f163a3044983924901ea53cc2ce82f91b36251c66b837f27122e1463e8cdb13c6039426893f91e4a4a3c45c91ba8f372c145a38b8315d62b3c3cd8337008a3e8c5b48451254e2c74841834517021d3c160936b1a9e07dc07a90df0da13e8e5c195ef01ca06f466a86f5058133066258cc116b23e8c5674fb597062f66375933d198a0edc1948bd9037a57bc0724fa396d23fe45f04bd9960a2c741618acf0dd62bac5eb8ccf19aa2d1c3cd8a6b17b13e363ef82c09f13216c450820a97cb567c35c44e38dd2138a33fc67f0d020a7a517c33117c91b5e421870d0dae28ba5eac07108762f546c4cd890b153e1681d91031f813e0664c962e9efb45847798c510de21d9480545a381e20d0c40885a29ef303fc647832901d6236c68e892d025a385c022956086cf0fcc26a892106cd3da61a38ccc9e9f56ac38f4c8d991a4aa2785c3a101c9269e19880450916245477a8c711782269c71880e50fc651d402b87809c633f3471890869df314749944e458b5a309c67885af033e39122b8c5c3103215c277bc10f260d3b760488c1124913b6e277918f18ed3b0630b8d972835377e6ef84ac9d57192cad44e8780e6578272bd30b0b1538e604885869c6b026c04b95389c5f2044661483d8a6620f46fa4e2d81fe3c7c9564e2794da176270fc35b0ffa3cdc15f8f389bbf248c4724dc388da41c2641c5ad2256177a39bc06f0e6e09ec6034629ab4651422f3cbf50b151406076951500e9132e6c087671d120052222c283003e07c2213cb770b6a2e421b3c4d5084d08761b38445043a518a1b3c283050a01cc93c87e108660bf417b857f06520d9c30b948513c634343df8347174d0d9e2f783670996143ca64868286cf17bc64143658b5611bc9a8427780ae2e9a0ecc1d906ee387a12ac1050fd5054e191832103ee370a046c16b0692586a029c46f08da014c04880ed04ee07ac04686bb0d7a025c36c90952d0a0d9412a405388de11b43148ddf2a06014c2d3858908761acca3b405388da18a46ef80cb06ce014c2c581690bce054a029c62908de11b421d850100a5377e0868dde8c5307ac9134277812215fc046819b033e16b2046c015011a0a94b42405380ea07b417e862900a609dc142953520c61b54b0187e68a03032c0b3814105fa1acca8140ad92ce02b20e2c95119b61fac3f785d90bae1c6438b815b07f2140403081c49bcf128c1374de5960615845824de39efa2d7a6edd0c916dd370e1cd92e29b33080c7ab918d1b3228545b48b4516062b3431882c301ba0114954857301ee299449c4d619ac203ca67bd02701c90c1e5be8b5f16de385456a42cf840603fc198830706220ea41d387b5059a0b3c67b4d998c5655845a3894f159d183660b8bc10c19098e1018045066224f44568e49046208cc7b48263156935d60af80db2a1d35be5b78b731ac31d3c5db4d3b92aa27544f185d90bae3f3455243f7868e0fdc12b4d279046212a687c857109533fe574956115be2b045728e571c5e505a4a7c451040603fc1988ddb208e253c3da920299ef289c8234c9d96ee2d5456e92a7162531ee5748aeb15e22bd4af48ae498df2bc423d8aee98ab2dbc5be8ad501fe022a5dbc2031002278c7268cd71c921b347b486d10f661ed48da8a15168a2b341988e5124ee5a8c1d380f71571276e624862b13b62e02183c0ff06620c4a01ac035060d013e0278bb68957013c25541e1806a013c0f04047806a013c02340e1806a013c07047d9806a013c3ec4c4f806a013c9574585809e00d42c24c35806a013cb3b4c2f809e00d4b4d4bc9806a2f22543c04f150d015601a804f00a9306602780352d111d7601a804f0eb9023e01a808e8c47013c3114c0b806a013c7434bdf806a013c8154bd1806a3c2a5e7c04f1ded287e0278a1e9427013c5094bcb806a40fa5dcc0351fdd2ed601a804f24d52af60278035235d2ae601a804f2b352ad601a804f2585183e01a804f0c1d2ac601a804f23a925d6027803512e9116601a804f08b12aa601a804f21512a9602795b491db013c4764a07806a013c5034aa3806a013cab44aa1809e558a54dc03517952a660278f78952f013c8204a95806a473a549c03527b92a36027803527fd2a16027803529b129f60279220878b00d41e24537806a14da181c04f006a0c0a53cc04f006a38e253ac04f006a3792538c04f006a370a536c035009e412a534c035228d299601a804f19ed2986027803526ed2976027936894b3013c9b24a55806a013c6cc48c9806a2322528c04f006a4302526c0352315285e01a804f142d288e01a804f1445292601a804f152d25b601a896c9397013c01a89ca948b013c8b34a41809e49b2513c04f1525260e027898293fb00d48a849f3806a43424f4c04f247526de01a9156935b00d488c4795809e00d43ca49a9806a013c90349a3809e00d4833498d806a013c8ef498b806a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb428190f50e3f2e44aef8e528a07140c2de917109062b745aa8af9008a43b40e98b6716260cdc06e895d01ea04b443c8c710e3e111c6718ed28e3f074c5b3848315ba2c4c06e8af9066e2d54022895d01ea04b438f887e92bb16f487685ad0b5e185c22392d90e3f2be45d190ed13121b44101867716550ace771857483a72eb42418b55146a16e457c895d22e6333c034881d1626392c37595e7165623d456e92f108661c7c5d190ed038e080c161804501ea044c6638e2b0162074c46c8e4d19de26244f1823317521b4415987e315723f14318880a92bb2eb42418b5517222f245d1895d20c2577c30b862292bb120c5aa8bff068a0d1cafc895c9793120c5aa94fd17222eb42dc86eb1ed233346ad953d068a111c4ae87e30fca015caef8d7b25b125765958bff06522be42dc80e519ee356ca9e844727aa24546388bc11c611afe35f80b88907120c2df8ab2890732144ae8bc9190a56ec589848316ce306c5958b7728422f8456e4c8584de120e2418bc898372f241a2891d13d609ba5e4cb770df22f2456e8345123a19244ef90ed1722508405c8b671002278c4f3926912d635325ecc7431d8d2f265958b770df22b7407f86491722508455985c501722d9c0338be119ae2c4c4f1901d0ea12ace37c86491a32379a51fc2a32ad926be3f18b4092ff044c2f594d0881f103c1f3473595f22c4ca19833704611b4e39a86d28fa301d49c4817305f1188e375862281af035c06f8d268f9728fc3108f3116e1188e3f2800e8c1f183c3e145e588d23d62006c7b5058e0b24354800d1fc515c619c85708b2f214c462454588ca1514252457183ba324a23ed5ef16650d660e387bd17050b0619b847c838f0d645bc82c116f6406c5c285711b7a45cc5ac83f716d22d1c0e38ea9170116163ab8f70838f0b045bd835916f215c46de8b5907ee2d1c20e91731eae2da4567834715d656ec5be868f038e26bc48b4571a0362e141ac8b79103a57bc0728aeb05822dec5829175058a23542b88b810b0a23345f58acf066e165c5ac847d141e2d1a2cbd5ef01ca0d645bc8aeb00d20bb486a4585a0362e14af780e515d60b045bd81dd18360cdc5674571abde03943bb9250898f0d0cadd857124550b9e0ee82c306560b9c78b8d2b0e3a2f221b0d46f0a8e1534697801486b31944af780e5037a2b3c1608b7b0f760d641b08b85170256ec5be8aeb0d1e57bc072808f16b2194450c88770a4e2d1c5b48ff9008a11447768a510b0a273c48a91f31bda307c6f589a3150e50d21acc777098e0b045bd901b170a11ec5be808f16b20d1c4f58b7f0fc62d1c29982c116f6406c5c28711011e2d643288aeb143203941ac8b691ff23e1c3e587552432394c520896321ca215a1acc2c116f61c445758acf10720d62258c75511c90d660228533122e259424584470b2e394a047cb7f0fb612c458e82c116f615ac3288aeb170a17945b48f571ff2188c5c083590e222c1475a91411d322f84284808f1565188e2f28b690ca23fe42588b1d0c462c145f08ace8c4717945b486511ff215ac7ab84b1163a2bac1608b7b2b762df41019581168e1bec61d4359970a15ac1608b7b1702095c1ac8b468bcb2e141608b7b0c462e0423d83590bc9188e2588b850ad62c741608b7b270e206c5a396492b762df474e8e190c131f8c08245e5968e39745be44b18ad612c42f28b85159e0b045bd8aeb068a18249c38e7d168e2df420e8a8f160a48ac0e88c5b12fe2fac64889d70af213e627c87ee8c132e141608b7b17020024af8847b0faa2d1c3798b7c8bcb179432885a28bcb03c47c644b1860219445b48ff909622d1c80d82c116f610742b58a19170a38a431195f116fa56ec58244b185822dec2588b7d0bca2e1423d921f1701179632880f10c123e32258c3450de615ac3e885e501ea12c416087c79036353c3cdc2570cd117965678b690ca23fe42b58f5705822dec50c9155128e335c63e8cdb12ce278c8098fc120362e143f58dd3123e29743f744b3a5ee3d3c78e44998b724bdc5318610882b4b4440142c1abde126440e8b790f8e189c312879b16b20b041a385e51f7e2d1c40d8b810a6603944088b8514322bac3e58bb510ae23944ea89d713b2248c49e8ecd12d6197c20a8d951096069c56744158a661c5c20a841909651f2e9058ea1251d1f1e24c881d16f20b041a385e51f7e2d1c072881110362e045c28e5312c631c47e68b1d0012332c8308b7c8bcb12643cd881b04ae126440e8ff916d220443cd8b5916f2206c5c08b85168e34fc72986eb0bc90b0624c881b05811e6e24c881b16fe1f8c072879b24a22c123cdc499103a2de440d881109461e6c3758d3f0f921f1c43580ed159e2df45a38b8101ca1f2c58e86291c8a1f9c039872f0876044435e92f703d6139483086d70c2e34941d994988f972bac1988c848f37126440d881d09462de43cd87cb0b722da469f8bd909262dfcb3d87e3071a03b407287a3163a29acacb83a1088e194a5ecc4991036131a3cdc49910361f541a384c7abde0b0224cc49917021bd461d9083160a131c5078cc0898f12645c086f5159e30ec582908317b22df457587bb168e131c9538cc316d112665ec8b7d15d61eec50c87771b362d1c2638acf09320d1c6de8cd116f22da47fc84511f96294448a44998f362c145ec8aeb0932) (ReplayFast.packedGroup 6 0x2b7406e8b77175a07d465684470de637740e981f5024e137c400427783ee2f1a0b8c9e112a2278c49e857302b2176200bc1d316ce43d40e3855b024e42b45aa81d321ea071c13b812717360e5cadd80170cee05c40e88277072e2be409386c106862d540e98b6715ba43d40e3855b2b822e6c51a8b7703ea1fc44fb81f1019a0bcc03785750566221c9818939127e112434980b111fa2fac4158aab124a2a9a0b8c277072e2be409395bb1736074c5aa90f5038e005c1a18b6715ba156cae08df705f63d7c99080cd02e251e410b8cf10aea0acc1cd8939088e31c43c39286872f43d40e98ba304ee049c5cd83430d1e48ac0e8839684ef09dc0e985e10b7a0f1c87a81f52bf242622f0d0f5024e2e6c5aa81d316ce2cac57c8add28762c4cae081c7068e3c8c49f8beb1b0e43e4a7e95bb10362e8c8af8d2903a221845a04017975a2d9c00b871e84ef2cac13b8adc891b1d5c0ff8e5084ef2d540938b9b04ee2eb40e98b672b822be4022943b162645c45d494fd091a361c4b487e10e3d09de0e98b67024e2e6c77d8af928762c4a0e9c5e1024e2d5439a86ff04ee074c19fc4b30b72206c19f8edb0f9d1cd637f8b2b024e2e6c0e98ba30d1e2b745bb8af91b4e253a37fc6ff00d22e4237fc2770dfe2ddc2dc949c8dff049c5cd81d317461a3c56e8a350b1e188437f85c516aa23a4776834515f201145288879122a37ac54389e31a960e6c19080f50b3e252c4c48d5903ee2f3c6928b128dff527413b41d383a62be22f0c87704ed0f564ac885727dd074e13b81d311f62caa0e9c2770dde30ec5898127173607741618add066209dc377881b10ee330c5aa8b77008a03fc0e98cc686bf2e8c876868f15750c2649782ba84ef09dc1ea86ff068a2ffc18493b70db20c7a184c12707aa09dc37f87bb068a2ffc2dc8c6115ba43341af8b55057653f45cd85ab0b5e06744bf9575021e0c2400a864b042e1784932953e86132be402294491fb207dc20683090e6925fe1d993d1134e37ba3ddc345219a0d7c15d85b91c8a04447f087bb0b5625fc1d993d12772269e3b4948c92ff16e408887bb0b5656241a28bff18c24e0caba8015021e3f642179451271201d413d83ce8f774edc7b68d248dff049c13b83d5219a0d7c15d8b5529fa2eb457c85b915ba2cac37f83470f76249e2d585af033a25fa37fcb2b28aa1f9458982c3024e2e6ca198af915ba0cc45aa8277057653f45d685b90dfe03d42d787bb888e269a1afcbd706bd1bfe5d6812715f209dc2dc8add16aa0aec02294fd172243fcaef80cd0b12120e2068a8b1ca509de1ea8bad15ba049c5cd8b7704ee194457c8bd700d236f45aa8b2b162650cc47a804501fe0b0c87f8cc7019a03640ff914b038e15846238927027e0ea40d58851112109de57c942116ee1eec24182770fc21bfa50dd443210d1bfe1ea87bb16ee50842418277175a1d345c88127038e191c37f8b2b068a27ac5aa893722de4b5422380f51c0a353c9a1944b272202444aec4c32756529a49bccd712ce467237fcb77038e1584a1083010fc64262241cadd09062cac07f86ff0116071a37fcadd09062cac198880113c6393407586fe923710843544483975a049c5c883d5068a27ac5aa857b10022eb45c889e51d9a120c6fa457b838e45dc4f3896b23390f565d68add024e2e6c51a8ba321da1a3c87a81c715f20f545bb96111236278c10081fd1c9224da1eac12712ba58542e28af917362e8c87683d500d236f4595857b16250f56093895d2c2a17148668af921ea2e6c5d68ba30d1e43b45c8875113c639246a48e551aa2111c59581f7186e16ac630834526d60444a34864b0a260f5453d8a7f0f465194087495da1ea2e8c5d6812708f259f415d8b91133e418249bce091eaa1f64045487f8a6a018449b457b8d1e3adc72a44838fc251d20e9ca1b1751049e093848303a62e8c2bd887f12ba247461d8b2b193a2be22bdc1d31746049c87a81f509062be42bd86f515722d9c0348dbd1ac22caa55cc1d30af61bd4876848316aa2e8c57c812711d243d40fa8b772946252c66b898913c6202c368839b03ee080c59583451a4a0c9456e8b13008a037419b80f50d8515ee57c881d03a62e8c09384831be20edc64e8b2a83a7049c5bb848316aa1bac2bd8b2b15f22ae46678df116ce2c4c0b188f515ba0b0c0e94ab995f215ec59586eb21ea071c0938b7709062e4455c8c3b1626058c47a8add03ee38b255cc12716ee120c5aa8b9115f215ec59590f5038e2b7495680ff1296022c6c3874d2b3a4f522bdc6eb21ea0d141db891d103a071c2418b5515f22e4437587d529fa049c5bb8add0b9201145d4857b15721034246891518e2321c96b8cd325a92ae637584a90b1642540768f008af71bac2bd857d09522fd43d18f0092bb3ddc5d6487f824e120c37a86eb21222eb2281d5e7199d074e0fb80ff2609049e24181d30dea328457c85032b7636045898add066e247477e881b1656146c2dc8f2d058630145b381d11e92010c9118b850e9a1f94093450389062d5457c8ba303a61bd456e891d103630ec5958cc31626080c5b382c3199207448368ba883a7120c5aa8bad03a6140c43f8b91174602e4aef906090ff2eb42418b5515f2140c5c894fd15ba011443f8ecd1b0e4f542468447081a41cc254874d26f921fe4b4848316aa)) (q (ReplayFast.packedGroup 6 0x30cc45389e313c205c449e8cdb27c230e42b987eb0fde1374469ca5d115b037407048a78c3a156c400874d21ba0afc1ee83d1234e01d4453870f0fd6430c4e780cd11fa39dc0bb48a7930e1e9a43cc15709224e1c021480d99b6098e3f18254808715ac05c81c70fd209bc12b90210fd24f4c161861d0ab653d484d80dd1ba6436c4a480432186357449c8c7d0d3e09ac1bc8c7112ca098c5cb4491925e12442b5880d10f2095c82a480d89221bcc0ab856b2b7606f407287e5114e439c12a880d13a9229e22386091d6a403a248c6f30ad609bc55995bb270e1f2c0de80e50fca3d5c99588010e9a1b7436f8491217121e63f48c2890ab3974a8c42b3a3022782131cec31771055e2b5815704c609bc13187e922a60acc0e38263171a2e1c50e88550f9600e242ac2631cba055a159c26302ae397413187e90ad61f940ab8b6b0f960d7cb028b1f13c6335c9608ad084c7055c9c3856b0f96055c37d95c3103630ec1db885482af0acc0ab82631719055e0ab8b070ad62b445a48a1d0eee4074add8b87177602e45c48aed038e1a3c022855b2b923c3c6e38939127e07440ea871b1b0e3ef4963806d01ca203e549893082af2b445a482d510f2229c0e387e501ca51641b8917510f623540ab8b1f123a2e1c4078aed0f663aca0abc2d5038e1f94a2c80e501ba0cb47b59277210e231c4888f4715da36840ab8181035608ec44748a790f22b4406e855b2372203c4a1891d11a22c7ca1f81d120da2e2a43ccb8d04c6071c3f28871a4a20392407cad1277e2d223cdc26d09550ace8ca81c684c7156c5a4856b101e0d1c15989d5127a22b477a8ad104c6572466586eb237215bc05785c9019a10343cd86bb163e565c57681d10662111c02294bb046a122c1b5837f0efa36ec072480f837a571407242b38fd61c445c3870f0fde0dac2ad85d30eee2d242b5834715da2b4440780af0dd6332c25485c900121034acb94bb088e0334159485597c62c7a407c56b0eee09bc131479b8ad61ddc1318023868a332c00487e10045098e2b580b916f22d242ad8f03170e2e245688a1d0ba61ddc86795e916d61e6c49e857317ee0d1c5768263089e2c7c00487d48f372e243bb90cf143a27544f187eb0fde499c67488030e322e2c3aeccfd0ea30dd44d1473593c6279449e8e491d9a1c7e90491c11569071638f855b0c3a1cd456a8b4d15e214cc729804512ce259477a81c509151cd630e855b0e9e41844008ac915ca278c4f089e5127a392466d89511d9a15bc2b9920924ce4704068875c8e3f287451294cb14191b0e56b8b4f0d862e7237fcb9d164a2b5c5a786c384c62bca35fc61d1aaa3f3226fd12315c90e5e3ef8016862b16f456641d3802e1f7c00b81d3101e03c407287db0fba015c0e38081072e137c2de86770fa62654194831516122b4c5a58a2116420aec57783a116ba596402286c301ba1bfc22380f501ee0acc2d6841108321c7a18ac80f0b7a1f4c19480e501020e5c33b899513861f740e387db01e21bac35f964d16c22c9402b83a1161a1b0c22385bd15ae037418a8a25169a2bc402282b30822106437f80f501ee16b438fc6171016278c0b888cb157a50fa37fc30f11a604b2361c5bd1da616bc30b80f51d5a202a18ac5bd15e62d3c02283150406323235fc5ff0965137e00b87dd038e1f6c077801703a6039404083970fba071c26f86bf16122b4c5b68b21065a03ac07f8fd68d7f1f740e380f10fb6015c2f08b710c562c941d0880b13c61f740e3862b19ae46d22f0c6eb199e20da26fc01703a6039404083970fba1f6c40780f1068a0edc03484df16e21bac0e3805716c22c345a78af315ae0b1419b89490c561afc40589e70bc203e442a46bf81ba18ac1cd832101ea1b0c0228af28bc303744f18171127a232c66b8cf32caa10645ef44df90e2005a1cbc7db172a0d1c8b8880f01e23a3433c81b104e258c2040c7dd038e1f6c0408dbd22e63d5c1cb91731be245c41a3869b101e03c40dc87011d1a1fc433c940b2c610e5eb338b7081031a6c3ee81c70fb603940788081057617fc2e180690b0e03345a787dd16e215845928f7915ad02063ed8b610fb62b5c3ed8b4f0fba071c3ed855b01022c320e9c01701e21f6c0a993951201054e3ed81530fbe5374072415381e220b42e3880f0fa60ca44dc87db173a015c5798b2529ce2c32093d1871751005e0a981d3024e56ec58980170df62d9c40d8add223a2ddc9e0942117c254b45954127802e054c5f8801702a61bec0938c3b1625049e0e98b67072e2ddc05c8b912bbe071c2ad812717362e8c34782d515f250cc787841716ce28d456e8bcd01ba436c49c8cad182e321c22a933312e90e5e1cb82d52bf2516a1cbc0170b7e054c77d8b1282a7005c0e98b67024e2e6c5d68153072e2e4472e8ba301721d444cf81c713c6095ca198eff0182316a1cbc1d316ce054c00b86bf038e156c0938b9b15f2095c589839716560b0c26f8ba321da1a3c65c44df802e207488e4397802e054c2df869882a7074c0a987e5002e095ca2a435f8fca1e6a0fac94719ae31f44f18e110ae6105c558415383ea071c5bb8bad002e074c5b3812717362be412b8b1315ba037419b8397174643b41af8b2b068a054c07a8f2f128e25e463e8d2b114e285a1afc33701fe0b0c1af439783a6005c12b8b1316ce) (q (ReplayFast.packedGroup 6 0x156c49e88cb19ae02ac52780390c562b345748b1b03ba50fa0acc7e30251055e3158038824b00249a787e90ad6002409287e5038e156c2e387e3020a24bc8108f190d3219b49e94125a69e095a055c02b004e15da054c8fd069d01369e885b28087111c02640379d8a15ba018ce811ca5002600480370602055c2b5952d123a1bbc05c81c70ab6187401881bd01ca008c4e782628063055c2b58009006e54b437780b9038e18742ad86fb103624741a280ab0cb2068c9f28031251234941cd880513c627840b8893d19b625445f4856f0fd61fbc2eb84d50d3a09b4248403182ae15ac00480372a5a1bbc05c81c70c3a1bec40d83451bee0bec54e836b019a1fbcaa789d4804731c447e880510023b0c2eb85d90306141402a40098ad6008c01880b90012278c021893d1bf1002600487cb004600c42b580b91eae52144009165014215ac05c89d5127a329c3a78674814336dc67e404380464d0a018c023001200dc2b58031008609bc3758163062e0c746a79342808700c401b800900461fa41d68668806300dc00480230fd200c437586690fca071c1a28d4f01ea010c02b809f81162dc2021c031006e1fa400480230dd61f8c3344031806e1fa42b5800900460d1418f8215042e0edc018826f06be1f1c0e380f5008600fc23086dd0e9a022c5b9900f0e222db2021c0a92cd61d34082808b201d00c601b856b00120d142e487d48047002401b802313c6278449e8cdb0fde0dac3d180cd0ae656443f0944c804700242b58257004600dc3e58343100a1fc42e4839b199603146784023806e0d0c00487cb02ae15ac05c81c704ae00c4a36802307362d445168b9f15b22bd45b994151a4a150c316922b008a29440fb812503a232a2018c56b01721f2c01b89e313c2553c66d84f8804751b4400839b0e9e33c45a68b6f01ea00c47294009806e15ac021802301720d0c3f48257001235c438080af245607b435886b31e96023e1a18ef7182235c43f185e51bde192c69285ab100e1b5a011c0370086055c2b58e5d011e027c0e38023014235f47b1409f806e15ac3f080230251023e01b856b0086055c30e808f0fc2008c0828057006e15ac495884c8087055c04f89d513b224f44b581591cba4d5c02141c595fe03745644159813e273c63889d5127a055c2b580b9038e329c2ad861d13ba19d204fc09f006e15ac01182550fc640cc072409f8fd215ac3f787eb04da027c13782550fc651a204fc56b0172071c0ab81c516a2055c2b580b9038e18742ad809f145a2e7c56c8ca7127231f449e8c7112ca29147898ec3027b4c6442b409f9ca6259c49e90610ce9010e0e38ca7185618747db9542806f15ac0ab813d011e1f9407280b90c1615ac01b8157027a023c3f087e501ca02e437587e900ae010ca9894dd1099010e0ab813d011e1f9407281bd02ae027c3e586170ad6010c01b813d011e1f8402b80b90dd61fa4aa487e501ca0c1428d9597087a36b423784d10bda4d0400a82891f9e189c31289e119b61fac3f78c1f04da524a04fc56b006e055c09e808f0fc2015c05c86eb0fca03943f48fd317b6278c4f0836b06e224f466d8b0d0fd654c41a382f9081a027a09ec157027a278466d87eb0c3a156c4a885d709ae1fbc13685d902b6279c4b580370d36056401583f300c224243e6842282b304f44f1893d238d04f60ab861d0ab6174c01b856b114e04f42b7840d02b23f5480e873a82b338dca42413d82ae010c01b88a70ab604f4387877a827b18747618801100a156c3f5894d139e276428288fd12d617640c188e50476234c7e68573016a056409e48d38d8218742ad8b171ca62952453c61d0ab624e449e88fd13aa21e63f580950fdd1f36729878a812b09b42ec815b0bae135c40288011d86121c0c1850501ca1f8ca4940378086055c01b81c70ab618743e68095140a2c5c5908b23114e1a3c70c8939127a3bc4776871b0e3a31c447e88b9100a3b0c2ec818311c902560ab861d0ab602544f189e113ce24f466d895112d61fac3f785d70bb2135c0ad826d09223c8c5068b4d10a61a3c47788ff073a0b0c1bd409582ae18747e680e5012a24f44ea8262812b055c30e8fcd01ca1f8c04a8b4e8f9b055c01b81c70c3a156c02186c10f9a1ddc43c89d5139e24f463888d3114f2c5c7918b2090f3206c37787eb04aa1c3c3af89a10f4e58ec8598219039a1c323e6c7cd0d8218742ad80a110023b0c43c88a72c262c9c49c88d39f2a2952453c7ef0fd609b43aa8e5f24ce2c845848f951f32524243cc61d13aa276449e896b2c26394c506803916951f3630e82d5068e56ec09480a1100a21e43e689d912d6394c58b87e31e151f3672f87cc90f318742ad9613145a2c9c49e8d3a8f9b1fbc3f5826d1696288459080ab179502864f189e113ce24f466d896b2c26394c050412980ae3a5c12a4037808615ac05c87e501ca490401b93572b761f8402b9125177e04a201bc03713c1182eadd81bc89232d2c5108e530955010e305856b092202e443c815700861bec3bb81c7187606f407288a704c61874761856b0ab627544ec893d19ae25ac3e695131872293c890868f1f2a2a5442d48a78c3a156c4f189e102e224f466b8cdb187215cc52787eb0fde4a7c469460b90f2055c24880430df61ddc2b580b9038e18742ad87e90c162acc61d881b037a) (ReplayFast.packedGroup 6 0x2440e8183267a02e40e391730162049463d87ef0fd60dac13682f703da0a7c0d8807509a202545b98b6f168a2854566874f0e6a33a45b8875d100502561b5856b004600248b98347103a060c99e80b91eae071c092862b012a24f466b91b91d9246d20c1c1832482008c004917316da15640588b97024a2d2c51082d5038e134caf48b93038a25544ea89e3069e175c3f792d706a22a920e2c1c7127a335c8dc8a4f019a1fc4a2541838012008c0929173068e02c42b58183038e3d5c0e289d5127a02ac9f0841d16a2055c5a241c58fde1fac1b5871115b22d445b9841d110e18ac2b7868f03ea24e417a8a54830702c43f080570ad61f940728023001202e46f885e9068e02c409287e9020a1d040c18eff17a6074417b836b27121fb44e78c711f9e166425b853f1cc9060e2b587e501ca008c05c89e3177e2c947d98f6281e702cc18740b1804640742b58023001256ec05c81c70ab6206409281c5198a0d1c77d9173041a02c4387810501e625544ea89e30fde0dac0c182f904523c9a0c1c073057e39ac0c1839b195e51ba114c36b10321f8ca3c80e5036205cc24383ed0c2e1e94880420dab76131c9448c27050203120e2c023001256ec2b580b9038e025c0e2874d0ec609544e78c7122ee45cc5b841c5812e026c2b58023001256ec05c81c7103204941a38efb22e60af40c187ad0e1e02c42639391022a502a0c1c6810a9a37a2079c1c70ab604942b58eff127a335c44085730ade293c4b8869d083a1c7406880db11fe2c5c1668aa88163156c2b587eb2186275477f893d19ae15bc5278971082e107c20e80d101b62b944e58b4c814305cc3464023824a03cc0588183038e008c0508b4b15a62bbc02280dd066e28ec8dc80e51286220c09680f5257502860118183038e156c058800901e604942b580a113aa3bfc49e84df038a2b246ea8677236507160ee91348143028412a40238306071c2ad802300121ddc07981250ca228045848aff15862b7c20e80450ade24fc49e8d8713aa43e412a87eb0fde136c38e92c7126622e41ba8cfc83070c74011c0b101e600243f480230fca19dc334402381e604940e3802316a207145a587112185008e0e3855b01620c040798125001219440c195171e06207433b8c6115a636e46d484d30045060e2ad8314816308a4004881d01e604943f4856b0ca20bec84d925101ca1f940e381830ab616f466a92f12a2e1c04360852b0fc604145928255025211347a682c313aa185c318862f109a149465d8eff10fa3934a8685ad06ca40c41d38683246203d408981a312da215c42d86131c5602c449888a109a226dc29a8ad3038608bc10642fb8ad60cac2ac964716061f9417d432b824a2bfc18acb0f1e062c22114c229047323d484d8ade84530c740e3855b024a03cc004822913aa273c77f893d119639341958239062a374c56943158f6a31c42ad856b0eee594434784df254240dc0ee8a55184a50fc31583148473156c0558b0915fe2b0c56f8693047244d2195c55b127a02ac77f856b11fe2afcb2882c3059a2bfc5618adf182a08e60ed8ab4845303cc0928009063a08a41a581c70ab61ddc40e82550fd61fbc387826d065608e41af8a0116122bfc5618adf0e3601146ba8a7c86bf15ac7cc835f2ca20b0c47f88bd112e1ee44f189771272262446e92a109be40dc6b287951ca90d7e5108abf09561374a39432b80120c740e387eb0fde09b438780f304aa156c0928777103a08e413c90371f321a3c34b8a2116962b4c57784ab156a137426d8c7e84733094377875f0b7a08e2114c1c70ab604943bb80e5132a08a46db87ef0fd628045848aff15862b7c1ba83730e361074022885328e64604462869f11562252114c99501ca04944ea82291196393447f874d14de08fc0fb86c51c0240da18ec12501e615ac004881d0172309482985bd06521f848e2422993aa273c4658c71177e29ba079c12500120d0c09280f3001216f4611831d0846071c67b87e300ae08a4318862f065627544f187ef0fd62c34626826d06f22c941d38ba524ce524a195c009024a03cc2de8423038e0c746118cf70fc6015c592855b127a02ac36143078e2e2e92114c55b290a278c49e80ab0dfd02562ad895513aa278c04a40f3863a108c0e3855b024a15ac1af80f30c5646d44a38cd719b625444f18878812b02543f540f381e615ac092831d06be2c0c58d8b4515d22dbc56682c30406332483d8b7081e715ac092831d08460d7c114831d084604942b5835f01e508a60928ae916062c6c1958b6f0ad636646b740f3838e049431580f3024a071c21e83070452135a183c56b060e2c8a21ec4f915fd0c7621181c7024a0c7437586f5087a124457f8b03161e13e6af48b0a89230c74375843d0dea108c0e3812524a203942488ad909af2b3456495e915a912460e3855b024a037463d8337068a353c07a85731272250c64388831e5e04b40228b44887b19dc004431d863a0022011cdd5004624e2211c1250ad600241a180b886bf1bac41b43438dd633542f0831d903a0eda092c56b0012171c0928c2304dd04960048bf102490bee36780e4824b1fa42b5800904ae049440e887105f50496004856b0fd21f940928bf104ae207417d92f303050bee50590208307071c2b59039030627543f5871116da2c8470a8ad28307)))) (q (q (ReplayFast.packedGroup 6 0x4e2c04b9249064918b622e8cf48bd310ac2f081f104f62dfc2f3845d1eb1179e1a08def07c63f840c793908bc30d047f68aeb0a7e071c5c185e726120bdc56790cd019a07442f094650c5201d4048940b16f609ec2f4860b168e10ac46b8b8105f651bc4b98c011cd5182e0e38b83068234da2f4c1c717060d0429f85c10f7e2d1c4e38045273e34740fb86fd025917860e88acf0ca214fc0e38b83143213442f485c10bc22d1c0228e1d138a271c6778d1d1fce04b472d813104ca05ec0d58835112117a62fe81d1159e0d040e38b831a6e34445a345e786d6178629f81c719c22e0a2e3ccb11c71150e9478857148114fe0e38b8315d60cf4567452b86d6337a28ac68f12ae3062287c16114f90ee641788908637071c5c185591d96071c5c18a1913a209ac35184aa862f1a5c41542a1838e1f045c141ad8d4615ba0b6c7c1137a0b943d08d0e822f0b0c3e089bd178231c48cb89bf1a56336c4a98e751f320c3c7208acd0f4249d44c1805e81d305ac1b4408d8dda4a442e293df279e10e435d8d63011a1d0c39280e9035a07ac0e581c9022e0d249b194530fca14aca94864702860da40b681a0835b03a404686ed279e10e485d8d630e8603b42c581690d0a1c94399955702d6457406587e702320ec41c440e98dda358c04687250e861ccc21c95570a2a03a485d80ed0d0a162c3f3816902d60e2418b83b90ece488a0b5d52504a503a63768d63011a1d0c21c82151b66488c9b180151bde06b43c687911eea179c1f4408d8dda433421c95570d76358c287831b0e7a1cb41388f370b1603a4706816b011a48a43fa82a10a6b0ecc1f4408d8dda4a442e28d63063609c421c95571e6e162c39e86bb01da38343fa808c86371bb494890cd0a1e17149ef84392aae1aec6b1853503d614fcb3d8709104203b42c58bf502de05a417c80cb0dbe0c6c9ed938b07d1143e9ef84390dda358caca95530a1e4a8a29fc6ed08721aec0f595571ac63ffc8a2858b2966554c04845358dda10e4aab86bb1ac6363485d85351ffe45146c445358dda31a46b1452b9e821bb4a81819123ee0ab421c86bb1ac64f7c38487710ada1d0c3c687910a56162c70683ec8a5705d479c451b89260244adf45158dda2f1c21c95570dda1aec6b182151b1a4334adf80ed0122138403a44f98dda119c088810f085a54cc205448387360ed41d988030e9a4db210ec0710b6a2f120bec9c712d60c548908054815b343418a80ac827b1a3c6ac82971f11006652d813d00322c8c10e87e9136620645078b170a3619445928b2108f636f457d87e1163a0cfc58d965b02f904f610e851b00322c8c3f489b3027a21dc58b413d963e087428d801916461fa44d98b2115c22b145028479027a0cfc58d413d808a1a3c228862122522944776875b12ee258c48a91f31bd62a1c09e8a44843b146c00c8b2315c22b145029617162e120c58d8451043a2bec27c8b1f27fa57ac9ad8a51122a21a42068fd5164913e600c851b2c2e2c5c2418b1b164642c42818b272bd22c7210ec21d203a2c9a10ec0190a36585c58b848316362c8c3bb95e92bd6071c58f85c32bce1f94a438d83043a4e9a241c51b00322c94073848309f21bd4593961709662c5c59183471b7a145458f935f0a5513e624186f509f1120e00c851b2c2e16e458b8b230f9e120c62b8ccf1036039458f8b270fca14aa241c89b0a35010e5ff85b92796162417886ba8033150c59384831632002459581d310221f7458f8b1d0ab6010c88e8b170a6656cc32a801912ce2c8449e86eb198a544a021c483163200240e98b2b00862bec9c085c91371010e58d8483163200240e993fd158a2c7c59587dd163a150c5938ae11cc6375449f894318fa2fac46889651ca6351458b8525008627d4590404381ba07749878cad081a010a241c543090627ac1a384f98a6a2bea241c543162e14fc52d8ae111ea2bec59384831642295c27c44838a862c5c29f8a5b15f62c9c5708ac5008a1bac1a18b1f0a66120c2dc8d5b2a7a111c24589171b0e45d44b480e520ae1f940e344838a862c9c58b853f06862c7c2998ac50dd62b8402293fd02c6120c85c453f94b6150c59385c71b7a4ff458f8533158a0d1c57080450a7e1bac249931b088e3104245453f8a862c9c6de8b1f0a7e2c822e3cdbd163e0d1c2dc8ccd191e2c84595853f8e22218c29f454381e22cac0048b19164a56ec17690548a7f472c0e34535a4a213e2295d5b320c1146e58c800914b513e6ae580e489af259c4ea89e31de219543f587ef123e136c52e44d3975e2cacabd8adc898f13742554491985a2322226d2851a3d0d962dd8364887b1c6448c87ec88470cf4883436588ce1bc47019545021e16ba19acacf16660cd407583a105960d7e93b8c4e865741d45d1431d8dee10e42e0854f26750c564e3896b137a31c4b4342fb868215342a38def1cd50bd68408f34859b2a0c5794229937a2f0463889bf047e07ec05d420d9d8601520e2c7e31739060e7a99244824b16f42008b56816303149c84095a92e46e2011c62b0d1e305c64388fd14a23a9470493330bae114c6ef40098162008c09280090ad60d1c40e917303064cf405c8c7b038e3d5c04a89d513ae273c49e8cd71c923b3463880ab038a18ac79792d719a646d20e2cb7316de2d14566874f0e3d02562b58023068e) (ReplayFast.packedGroup 6 0x38e218dc29124a90c2e0e38d0717050ab63c78791103e1ce41ad8c990c0a06c41f48689055a067c290801485ff207c7cf8f80859f421c93b80f711610a861619196845708ac5bf42778a9e1bdc3d3411d96fe0474127cb0523a62e14115c359137e45d4af941e1903e078464c86030a9a1ce434483d70f59078640f81ad03c20d6c3cf8f7e83c3153440f90971f021e945fe41ad903e0bd43fe94e306b505761d792ee823b071c5c1901f0a7e057458e87bf138e34744de8c8718e227146c38cef137e336c63e82a117020bec3288aeb064a2d6456781ad16fa07845bd822b16d23d5c999966d27f209dc5a386f7049e0474a22840d240a2dfa08ec0cd023a4c2491a9389088e10dcaa8424f849e215c44681ab02620334548930884ef01142288a07049f1d6c1a688028457407c0ae8b1d064a0d040f08b7b015e06b45be8b59159e2bac0e38b830a7e1efc4e38d1d137a31c43288a1904563bdc5a3922b260e0fbc02282ff03a203d4655968b1a6e04bc0fe80d11f160ee40d541e1835a2df480f815d163a0c945678aeb038e2e0c29f87bf137a321c4e28989137e336c63e897923e63a940f0822b04ee2d1a0f0cb590a7e071c5c18a1916d23d5c99993f902d906b680f815d163a0c945ac8acf15d6071c5c1853f0f7e26f46438c71138a33bc4df8cdb18fa25e415082d514321b041278b7b04ee2d1c1158b691eae4cccb3693f90f4206b4146816d14e2498402a41ad8a7e071c5c18a19063607540d681e10d222fb213bc32516b22b3c57581c71706107417f8eca849f057458e8acf15d6071c5c1853f0f7e26f4638834105422e0437492fd03a2093c5a38277273d093e1a08483234e39aa0ffc3b51cd5057629f81c71706325c0e38b83203e14fc3df89bf19b63a3c5758acf038e2e0c80f853f0f7e27146c38cef137e31f44de82a1170205743a68803074e200430b8bbf049e207c16a865103fe2d1c2a782cf035e1a2c2dd85c10fde2da45ac87a100750b3e3b18b7e83ff011493f830303fe099c1e2415d86020a845c0881f203e14fc0e38b830ca21efc4df89c5137a271c66d8d871a3a05741678acf066a0c2c292854f168e2bac022848b088e3a3c38783610c2a068c3408671025e03d42d88a6a8617071c5c1901f0a7e0a845c0831328dd0b3e1b593890fda1534387946e82bb071c5c1853f0f7e26f44e28cef0ca20ac457582cf168e05745b48acf03ff071c5c18fe701fe0cd40e88d1f06fe4b6a0aec2a11702163c1678b4715d60ac40e38b83203e14fc3df89c71a3a2714677824f0ca228645678fe7008a108c0fb81ff0406313c5be830b025e347c911815d16f606ac0ed888f1d1e11f638d88b8859f0a845c082bd057e207c2a782cf0db616ec34581b1035e01d400a8b7f0972118c29142cf838e2e0c29f87bf137a0a845c08acf0a9e2bac5e089c5131226fc40f8a1916d211f43d386f10dee2df45bd8a4b059d11f60e38b83203e14fc189c70f1d1d093e0e38b8305422e041d488050312200c3a681790a7e1efc4de8bc1210e0c4c59981f716fe11f400a83af049e26c223ec3a9100a2b3c0c4853f062611f45be820315d511f677780fb16d2364418942a188fa0a8458e81c7170614fc3df89bd0ca20d2c19a42a18542178459942a1838e2e0c80f853f0c1e2df43df89c71a3a26f4638866d100a0a8431a8b6904562d1c5759325159d0a8680f81c71706183c5be866d0a7e1efc4de8c71054226fc66d8a190a850a8629f8c0313c63434150466d8682071c5c1853f14320e6c1d2938319661efc4df89bd19b631c42a184f711f200540888b688c1f407c0e38b830a7e194450c87bf1a361d3c4df89bd187e336c638818b0c1e2c741a085e116660e8c2a1853f038e2e0c3df89bd18e227144c486330cd9183e0e38b830a7e346c3a78c3f03161efc4de8c71138a26243288a191f5e2bac3078203133a0c0a33ad57d0355014603a8f3500a119567798c51213e1904993422b8b1e194429f81c717060d0432a8b7d0cea17841158b3317021efc68d89c5137a0e8c4c48c710cd919d62dd83b31bde1b6c8b6422b85f60d0418f8cb30bc239ac088807310862dfc03887630e5208aca3784b9053a0052336c53f038e2e0c68d874f07360e94400831f060607dc4ce4655868216ec1b28467177a16bc36d897f27050cd65998bc118e2071c5c183350596465a305c1c7170614fc3e08d0d1432135c5bc45e18fc6317a17fc53f038e2e0c17f839b008a071c5c1853f0f82271c68e89bd18e2271467789bf11c6336c2f0817f10090bfe1a0831f196607dc07a939f1a3e074417f45e1808a071c5c1855f0aba1edc29f8a1907360eb460188031666150c92c826110b60f144158fe7036e108a192cacf15d60c945a3865503a217849c49309019a182a2f0c1c7170614fc2f08b7915d60c945a380450caa074465586690f8227146778fe7051626f46388a1909a2338415882d506d609942f38a7d117213dc7c988e48cd31f044e38d1d1cb6338232ac1c7170614fc6a94325838e2e0c29f87c1137e336c1a083251c4a0bda192c1c7170614fc3e089bf19b60c942f4ce2526110c960e38b830a7e17845bc87c1137a31c41a0832503920c7c1cd8def1a9620145b4861727990c9617985e106823fb4048842b0bd218a40f691a71f7618b46f785e72736)) (q (ReplayFast.packedGroup 6 0x15c04f80c9003104362e2826e819331ec5db8c54818f072c13a401b8192031c40d801a81931f8c06380f10cd9006e0638f21003604cc04f833e818f1f7c00d87e3002e04cc816942f1739010e3f18057002e0414099821a80431f8c32f81d280371f7c30585b9003646ac219858914c61f8c04f89c10fbe20fc00b87e500ae010c8eb93290c2e3f6432580212616090c1c381ed06d252d43878e988087006c21981330b72298c2c489c12c2e010c3f287df2356007c3f180971e7e031c60492ab03320322063c09701321f94b0b8a63107e1f7c2c487e3013e14340c7819d018e03263088e870ce2094c35e82f306d1031e98593510f924a9200dc133013e006cb0b80c7022602640ce84731b2d031e2dc913c8037006c2dc81330fc6031c07a94f3021a2a242c48587019201bc2fd81750c023aac04d825306d20e6cac4815919860f245ff4159813e1f8c00c86f500ae200c4f18e4d161a0b0c84d830e8193031ca79816900ea110406394f302d21f942dc858901ea032437a86b30d5e1f7caf68133013e1f8c02b8019103a3f9466886db0652365c2238b0d173a2bcc1018f08819316e47178ccf2bd9031e2dc8133181216bc28e961708e5006e2dc81330036031c0648a891111006e0b287e5032a006c0cc8c088267027c30786c502661c3c0ac81b5011a1bac25486b9087610cc4e682190b720e5c1b4830903d21db4b0685868613056436281330e1e06d430786eb0d72273404f808d095210cc10c839706d21f7c66187e5028e0c221cbcd5b1e7e540a184c5b9032a031c60495ed0cca161a10ccbe502c638d410c41b582661f8c0da415982661f8c0ac81b5820a0e5a0acc1330e1e183c254843b26dd04ce3f183090fbe005c3f2813300ae1b0c08e4133823a03c400b81590c1e15b4375808d06121b1404f8019103639f49b78cc31ff20ca40b181f7147e42e42198e35043206d40998ac316063c1c3f54133813e006416189490d9e1fac41c960f139e45ac46a896513c23e5c47e839b075244841b4885b026623242ec46cf95a22dac07f8f1f0d41056634287e306122e2c0ac80f1002e1fac4ec896b139e31c43bb86c1013e006430e960f1f2a3b0c340d121063505663ef86810612005c3e581588d031f8c02b83090fbe005c72e86808613183c3628309011a0d0a184c7e50fc6183c176805703a60c2408e8d211f911b163078dbd0fbe005c30787e32b120d1c73e80570fca047435886c3ac1e2e2a358c70f020a1baca9a46a18f961a7673d8b6a8d3316e40b48589087e101463b46858fca047233bc8c3112919c627989aa8b37158494d859a8bc313cc272870c8437583c8a941698b7257da04fc7e5072e047430786710d0a0d141d6936b1a9e178433b8c3313be1f8c04f81cd043616e408893cb08764dbc1b4801b02cb05940b48f1c84371f2ca428b7113c21584b1c409f868a183c33b89df0d0a30cc3388d4f26d61f8c02b85e10436026c04b811d013e16e475593ca8cef183c18086770fc6178a342c11d0d0a183c3f183451cfa353c02b8ccd013f03d404f46858ce2183c30483451cfa27ac3f180570d0347d43f546778ce204743f18b8b0c3a04a2338c0690c1d0c2617683088cdb005c32fc00916c1183e3ef860b802e180e0048f528a7f039459f4531864638ec983410791724c52079d34b0fd502de05b80f2800f300c16580bb000e041a295c7b30d425112292c2c9105514863138083100112e60ee828c856f1b34368869508ad08aea8282b6823b407c08e822b1609122e14a80548907262c32f437b9d8605f21acc5311cdd0c9607b8a64853b0e9c6e8424f84da23ac498898f06f601740b0815f053a1c820e3c373098d04765bf87e31666093c5be81c7170614fc08e87c1137a2f0458e89b515d50a762bc841d229d093e5bf86c120362e1408e84b91639047680d824f170204745bc81c717062e1429f87bf137a31c48cf89bf19b62dfc50c83150a8657ca127c29d0602406c5c28b7f05aa04740e383250c16185c7fc9187049e17441ac85aa853b406c5c282d5023a0a747fc860a853b406c5c2811d0602093c1a081c717060c94915928901360a7429585e6816702cc413446983d65a1417b886127090d661a0846f08da085410b90d7275d0c2e1a08cb307c604447f0424f96fe2c7408e8b79281a0e6c1a0936b06b226f463888050c2e2ccc7c989c51312361c6f793c50646120c5be824f0fb62e141858b7b068204740e383250b5602bc2e8810f085a1792127c4f7159e2c74223846908c6043c5a381b5049e2d640578b7b01c604f2241c46f23e10c2e0e38b83023a2de450c853f06161efc3138625137e27144de8cdb131231c460f848a849f120c5be811d16f2071c5c18a190fb61f8c5c28b330a7e093c3df89bf138a26f466d898918e22f0460f8f931e26581c42b8a411702122c5bd81eb0e4a1af421d8aeb136a514458e448b99b6498460c44838d8204740e38b8309160e6c3ed8b850a7e1f044de8c71100620143a68ff90fc62ccc2418b1d276e381225cc4832be5122e0e38b830d821f6c3f18b85166614fc3e08483137e2c748ba8215281a2c12241c2cb074214fc0e38b83023a2de450c911b19ba1f043138625137a31c45e09197176a29c2151c7250ebe488c27182a30fc60ebe36490f686c316d49d3433598a6) (q (ReplayFast.packedGroup 6 0x39403b86f90c9209bc80e81bc80ef008c08a81b70036039403b8bf9037901de0a981b70036039437d821b00ed06de90f825682a7054cadd825682a71bcc5fc809e822b008c08a801b0032054c108801700122d740db93c107ee49120dbc023001228445ab801b01ca0e8416587cb16b6350c4f189e11dfe393466b8cdb11c645d460f8261253e2c04427884b2b762414565822716c6167c70b90a30e220fec3d98a9b084206dc35542118036039441693810379054e00c8115042201dc0a9965301723fe47ab801b01ca0e7400c4211822a02e47ab801b01ca03c45f880171ff200246f1839c822b006c07285bf022a3bec5f881bc822b045449785bf0036039403b89b902a606f208ac5bf068a51f449787d700ef005c00487728047008c03b88770b8a045472e83091b7a26e42519153219a0cfc10883971a4a33c41ae81111ef6365c1c38ba4872f43342e28d2d1bde0f0c9e684630a2652ec61b8a7f14f6533a1aec5c51372005c23d8a210e9e31bc67881111ef6365c30b8801172a278c4f089e50fc23924766811d24120d6413a421186120cfc86685c5137221dc6de84a31cba454c5128b9f17262bc41ae839b1a4a33c40888f7b1b2e084478c83878fc2192c04d8513251229fca284211803603941d285c51372005c3888839042226945f589d7253e3c9460f8a8d0eaa26b21aec8771cba2e7c2e283091372005c6de84a317261c4419f835d04222fac4eb8e5e842343342e28d2d0d4e1a940e8840d28a237dc8c884eb0786127c1088cf086bb2e4c5cf80171e321f844cf916b1cbd0cfe18488771cba17144dc8dbd094653d400b801b01ca006416583a1067e2e7c5c98af10e220cc40df433f8036039400c83a1059621dc72e85c5061226e46de84a329ea005c19f8c6f0e9e58ca19fc01b01ca00641d082cb10ee397418485c5137236f425194f515ea2e5c1018a2f11b239344c489e31ab221542238ec0861321dc72e85c506122acc810801b10e10c2600d80e504371fa40cac1d30379045600d81950b8a21dc82c8ab3189101de0118b450b72283403b8b49022a149c1a389b916a22ffc00b821b169a58543a78ae5046e20044f189e113ca3924766920906b2090c08e827592a2336c00d80e51e4a307c42787ef119217641a9907914d9090e2dc83472d4d08de30b861d0c46047210dc023168a045429385b91372005c5a8801b01ca3da45a58ae50f762b2438880190662073616583a1037f20e48a141998c4a2ed208ac01b01ca2bfc0df807780462d142dc801b01ca074c03491730032265457f8ac907420cb403b40238036039401181151692074c034881d1b7a170c00c87d31592265457f83a1065245d42ca4115803604540cacbd70331045643b85c5022a0d1400d834719ed04d600d8c5701c904564e987d3191e20748a94023832a008c2c78651043604742e2834513a6006c07289eb18c206f443b81290a3207240e694511bee01cc1e1832101ea0454045813500ae178484e421b8b8a0d144e9801b01ca27ac63081bd0faa003c0948fc71f8614640e483c31bed08662ec89a902760d5c4db8cba804741fc0118017032a0d1473e8b510ca2163c00d80e524a22bfc0998b4b0e2220e44a389e11a962d3c1cd87e119e23a9c08e4133868a3fb473e86eb026618a46359535042e10ec9cd95bf09ce146c179907108d6179a011cae50b1e2d3400b8a0d032a0d141808651003603945648219169658542f181bd02521f8428c81c9023a51446fb856109a20dac0118e788433005c0ca891d16a22b945a68a0d0e9e37fc4f189e113ca39244a88ecd1eaa48241ac91c1036a4d6408e41b58c42006c07285611c4d065600c801b01ca06542e281b50fba1f6c64783290742047400c801b01ca0b2c2c79210836b21dc00c8651036a585c00b801b01ca53d407f88a3143506d600d819981ca104c4f5419580322b9456480ff0662006c50d80e482eb006c9d84169803606fc072416599ae135a0acc01b01ca0064165823713da31741ae41338dd642143fb8162825327dc76e9306821b156c8e940efa6322932064c1051071027e00d934280871f8408e4021808a495a00dc7e300362dc43f18af302661f8c5ce87df002e00243f18b610fc62b5c0108877013e006402187e3254e2d3a010c0210fc640b45c580210fbe005c3f1801b02661f2ca42860313ce25ac0948e5309462d3a010c7e50266074c021809f00361f8c00c811d01de2dbc578856100423c64082914117250086099801b01de561c0108ccf103a1f8c04f80190dea312c02b80c881df047400d87e301de04cc0e980430042027c00c82c300361f8c0868f1911fe225c4f1898902b221dca7f41598fd2276ca42410d823a04cc0218021199e207404f801905aa006c3f186f5189631ec80a8d608087010c3f18b0d03a600246de8f528087010c3f18b0d103603c400b801b02661f8c7de837f068e40740e88f19020a27b45ca86a712ee21641cd83e706d206347f040438fbe1dfc00b8603068e04343ea809f0266006c00b87cb0fc62e9402b948513c62dc4086834713ca3b3466b8019219a05644ef810500861d04a7a8781023a05347ae8fea82b31f8c02b801b0266027c00c8701263a0322086c0170012006c09987e3021a1dcc8a98c490b8a4442086c10d0fca1f8c00d81330f96) (ReplayFast.packedGroup 6 0x29c03b95eb23a21f52053c6c10fba029c091811c80ef027c011847901721b043808ad900d200246de8ad113f21d3c00b95eb159a049411b811d100201dcb074125813e0024034824329e9048e04f8ad92bd2008a05cc6c1013e01a40048dbd004602e457a906115d903c600d80e519b625448b487ee814f027c03480091b7a0d1c011801b01ca1f6c40881b3014e3344158801916e62dac1d08533297902e630b8069001236f41a3801b0f962ffc0079682814f01a40048dbd0b45027e03480091b7a008c00d80e50a4e027c1d080b9014e048c0788ae9181e2bb2091c0b9014e0024011801b01ca027c1d080690a4e36f45688c0f159903c604f80b90406029c0118069203a002400d852701ca0e84add8331129e376c80640b9813e002403495bb0a4e36f400d80e515aa2bc45c48b6f06625172053c0090046006c072809f074201a42938dbd014e2ba45608aed08a203fc32940a78f660024011801b01ca027c1d080690a4e36f40538ad1159a1144a028d4a814f1edc004801b01ca027c1d080690a4e36f43e5963d145d027e04f80f1002e01a480e80090fc2178a04fc0691df600246de80f1002e149c3e595bb203a0b54011801b01ca047404f87b30ac228545b78b6d16d647440538ae8813f00240348527068e56ec08e8dbd01e2005c3e5901d0eee0b5400d80e5013e2b545788b89144a2dbcb15801909ae04a466b85190ad2072452a8df7139e389204fc00900d2149c1a395bb023a3bec6de80f1002e1f2c011901d05aa006c072809f142a2db45b591d115d2376c1ce84d71f0a006477f8e4911fe04a48f98ded05a20b4c28c884b03ee208c2258d58813f047403480091b7a03c400b85270f960d1cadd8023203a1ddc200894719ae336c4a889e3013e0064094851903ee5604510878a813f002403485271b7a1f2c00d8fcd01c901de4f189e10e2e39249048274801301dc0348347013e002400b80f109d9027e011807700d20b5400d80e514222d6c565809f01e24074add80171bc62d7457380b916be4e8c053ceed09ae3bfc7248ded23e63a9405389cf13b231c44b588051f82268a053c01b01ca307c54688b9100a23944f3896b2631027e011847900ee31945b180690036027c00b87dd0366168c158825f13ca3b34053409f80ee008c23c8c6516c62b2c5ad8a11003603948e4811d0e16218c4b389650e221c6438b8ef519b6307c42789051f362b9a03bc069003603940e9917300122d5c5658ae700ee00642c982cb044e0cc418788db125a3cbc8e4811c80ef074c0048ae700d22b2c8b9881d068e006c07280772b764cf45b18b5d1ec61664388839b09ee16148e48a1116ae047462392d701fa278442b8cdb148101de03b806903a600248b98b5722e237c41a3802301722d7c298811d024a335c4f180c50dea58445b1407780d245cc1a38e3b050101a600d809f03a601a40049245024601dc0118479068601a40788017001201dc3778acb00462b9c0228b01066e006c072917511562d74a62823103ee26845b0412380d203c400b800902d22c0208ac6a115a101a603b801b01ca01a417681bc80d305d4034832926f6027a040c40f07d501a600d8153003601a44388ade80d3008c23c81230036045403487dd0fb60204a3e811d171600645b88ad7126e4ab2034c1150036039400b8a572686048c581801b01ca01a400c8ac3074203fc6764115822a006c4388b0882470454011847900ee16e477e82bb013d045609a802308f201dc1a186eb19864cf419483b70032006c4ca816303ee045409181b71ff206520dbc02308f201dc3758cc3267a0ca41db80190036058c0fb823f01c9065600d80e511aa39348ba89e3002e03c43ed80571c85048e58184071bca2b0c23a8e16822b01dc37583b7004611e4661816303ee006499e8329003603943ee87e1002e08fc46a9175161901de00d80e500ee02e408a8123216206f2091c1151036048c0ca87ce824701dc05c801b01ca065409185ef0379065603b80b90036054e07285c30379048e03b80b90fba008c23c85870b0605348bf87e10e92270208ac077013e02e401184790a061c04667407780ee194404f40c1a0ea005a03bc0c1013e01dc091811516bd048e2de8077022a048c00d87772489048e03b8acb003603940e98b0122ea22ac1b882c5103a04740118b631846378c5ae8ae714865314022833705ce231c1188f17003222f40fe91dd092219da08ac5bd103a008c23c801b01ca330c03484b3279626542fe8edb086652dc8f340c18182048c08a8b0c82472e2c060c077023a008c23c801b01ca030408a8b0316022c2c6f2862b00d22b0c00c83a12c5633fa08ac1d300ee04740118479003603948ba8947022a1584315812316be01a48da4123823a01dc08a801b01ca074c8ba89470802008a08ac01b01ca074c8ba88d516ae01a4566801907420cb48c940c1823a008c00d80e5160e2e245b587db0ac2005c3e59175128e373a03bc00903a6027a011c01b01ca01dc0608023168600240ca40c1804601dc5a18009002e1f7408e80f116a2074c5a48811012634b40608b4d2112048c2e440c1804601dc5a18009002e0e3c1a381d3169203c45a887dd023a4d84b30874f1002278c4f089e513ce24f44a88ecd12d615bca8d85d70c3603041fa84d512421d4a03bc0230036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a46de800f003603941d0880513ce25ac049811d011e008c5b595b116e5005e00480570fb6005c03b8093023a01a4047809f1b7a008c23c81330172029c5b980a516d9029e049811d00ae1f6c00b801b001e03942b080a7128e335c66d895113c6121c3f740a780d2002403b808f004611e4053874d0fe20d1c02b8dbd026627dc04880930c8e047404f8f8f1e5e111c07a895d272102e6053800900d201dc04787f1068e36f40118479026627dc04883ef0126047404f8a1d171a2b445b58b870eaa1d5c0608cd701723cbc34987d88183027c03480091b7a2e3402b87db002e01dc0118479011e04cc5c387111f6102e603b800900d2006c04787f11b7a2dac049811d0ac2008c56880a7013e2e343ab875508f204cc50e834713ee02441f780e519ae23fc79782d10fb1029e004806900ee006c04787f1068e015c6de802308f204cc4fb809107de027c3ed80170126047407280a7143a2e345688b6b15da2e1c2b0808b22ee1c4409f80f901fa278c2c288e51dfe1f644db917c814f015c03b800900d2023c01184791b7a04cc3ed80170126029c05c87110af62db205cc0a70126047400480570fb6005c0348077011e1fc41a38dbd004611e409989f701220fbc04f800f145a2dcc5cb88010ac21c7438d89e112a203c44a986930369029e049811d00ae1f6cb07801680af030405c8023014e027c02b800f01a651d441e8ba481a701a4004809f1b7a0d1c24a40c18172029c04f805701260474408801728ea583a05cc093003604d43f340a780d200246de8b8a812701a40048dbd232a1f84049809f1749024e3ee80170012008c23c806900ee023c04f8dbd0126029c3f0958900ae1ac40998f8716d9029e04980230a6601a400d8077013e003c1a380e500323f344f287e100ae2e5437584932636111c6bd40938fc21f7400b87110046023c04f80571f0e2dc203bc0770126047203bc077018201dc0538b93011e2dbc04f8b9f00d200246de8b89004639fc72f40a780ee023c5b7856100d200246de8b890046027c5cf8533001e15ac34d8ad515e201148ce896712ca3bd44a890f923d60d9c2eb409380ee4282047c09f00d200241a3802308f22ffc049808f04861c02047c077013e024c5cf8069001236f45c485b91372005c007802308f2006c5ce80b9014e12643388e5312ca258c66d8c711cbe52fc5c986bd03d6023a05cc09300d200242dc89b9068e2ffc04f8dbd004611e4039806f1d0e12cc3148700814f01a41a380a709de1f42053c069001216e44dc80171b7a01dc0498b89013e2e7c00780231e3a03b4729807512ca10ec66d950a812701a400485b9068e26e45ff800f013e008c23c801b01ca33343dd80190d32249c1d08fcd01da1b5423686d913c202444718159039e079c03a867101261f9c2f091ff0e19024e00480690b72008c23c8347199a006c04f87bb0d3203b4493846d01222ffc36c80e500320e840078fcd13c2238c0ac81cf03ce01d4338935f2659003e04f800900d20d1c00d80e50c2e024c05385b917fe365c60489b90c3a08dc08e800f08da1b643dd87e129a2006402b874107422efc0a689e125ee238c9af81592855024e00480a7003603940348dbd00ee2e24049809f0b721eec00c8aed15a20cc41d082cb171a2e1c4dc80170e2206fa053c069001236f43e5409380d200246de8347199a1f2a03bc09f00d200246de8347004611e400d80e50d8202e40498701026a01dc30b87cb046e365c00785b9171a433c227880710d6278c07690e3100600641cd86291a4a1f9c039843b0e5e4de436b407780d2002404f802308f21b04049870100360d1c05385b910d603b4092874d00ae01dc4b18c71100a54641cd86291a4a01cc21d88430bc24bda03bc09f004611e436080930e020024092805701ce1d643ad874d00d2029c6de8123171a28b400d83470b7221ac0768077216e3f0432c93190346215c425825b00ea10ec97b86bd0bc20bcc06986c9054a0f3a092c09f004611e405c86c101261c0409a8017001201a40538243023a36f40918b8d145a1a6c03b804500360394400960f13c627844f38ef51c92336c471895112d64c7c90490b71f824c64092820107461b3425587b504c1049642d88c90f15048e004809f004611e405c86c101261c0403480a71b7a1d3c40089e320c2113a053c09f004601a40048dbd014e01a40048dbd0b1e027c011847901721b0404987010f96114403b8045068e006c09195eb145a294448a8489081a054c09289e328da5214a8c839b01ce0c8435e81eb1db90496011809f024657ac03480091b7a163c3e584510249054e0118077017201142288069001236f42c7809f08f21b040498701026a005c3e581232bd628b45288915091210341a382d5147a162c9af8165231104d60048069102204a61c783951f51048e3608069001236f404f90cf0b1e008c3e581288127008c360809f00d200246de834717fe1f2c0918093219e04a69a488008127008c091845100d200246de8093002e0d1c5ff87cb017201dc022809f00360394af58a2d14a2273c48a931f0252278c7c98ec310ae461452241298046048c2288069001236f41a38bff0f96027c092ccd7206a2ab48c4412380d200246de834717fe1f2c011809f014f2dcc8308b6a80ef027c03480091b7a0d1c0118ad915a2) (ReplayFast.packedGroup 6 0x1bec37e876b0db51bf637d92931a291bee233922d0df51bae23392fe8a8b2cf45168b272a5e0b2c9508a5912a5082e2a286ea8383070410546fb8db62ef237cc61717791bd65b8862b28011bce4bc8c7d2822254a059cc870ab246f488b95671dce02ca377c4a900291bae43f87888dc3156c80941038c6a040c02f46d9814e34f236acb711da22d3a292c2c70a491b3e2008b6a8d8b20cc43344eb98a23bcc23381111c0a13ac08790cd214d1b0e80286b19b163f22357c6ad25ae346c5b746ada5ae2dca355cc6d0d591a868bb88010c3a2daa1fdc4e907f5142e65b92d716d511161ad873901da142c22282fc8d33171c048857f0b4e33aa33bc4b70121146610a851884d717fc3f4800f14521c3c40b87df1f021ff459d84d106d62b5c33b826b1a5626fc70e8af284d73c446ec826a8cef17fc3878f81001e2b5c3ef8b3b058a205c3fe836b09a2474c3de8c31121e34c44de80cd01b210ec6388c8710ca2e549478b710e2a15a4a49466d8c3a30fa332cad7292e0cec9c9465f81323be22ecc7b706ae1762329c6bd1d360bf2327ccb723a510ae21595528c971bb4233931a8c93183c09a40a180ea0be408a80a0879706c41e58a9e8c8f12442e99389057e1cac89c83ec882b010c0074209874e1d6c10484148c8b45d485246439f5e20044b688028c7b14fc31dc7e3001d18e6043863689631d5c25846238c561a1230dc61d0d0908ae299822b2579184e2ad80428203040c080804e8a5314a43aa8ea311f1184609a92b700ed183e2ad8dcb0f79182e3f18afc87030e041c193a6815b26f4638861d0159181e24690448c07188474945fb82460cec56642418122521cb428241274d04de4158934815304dc054856e892b46e424a45f7a7064fac190414b8dce4f44702922d0f0d047608e814b09d917d600a8767245917ce31594a28be301cc03784d289971ba426545ef88e63424742858903da27022f6c31d0c0217f431485b50b5a4b8427f85df0bc2491a2e9c491093201d22d2c81f0d12073c1eb8ebc8b2f207c36d83b3057a174c7c087fd0a9a165c2f185a5063e0f4c41445d38cce1fec1f44567903e153c37b91a70f62159c7c045978a9a207c190832707a20f4c2f185d30d1100ce01985971129178e15e82ab0f59178637492de8ba715346af87ad292a1ba43ba42a7857a0a9c3d64233808a0cc411945d18a8e128c34445cf82ca0f9a2e6c14b0341172e2a78ebc828b05141404409881246fa2e4cf490dc117163748c890d6d144698d84bf02220d1a205c437085a4e24b38862883d3102c77b41cba1ee1ba40f481cb2a5201d40a1836888431d9c13993ae818f02342b686e90b86031c37486b721ee0234210948f2b424c6a210c09b0eca3d2436f40c7a6de43dc37483ad1c6a108406383690296051c3b3953900ea55cc28887368b8710cc35b45bf8b6e10e48c8937914c60e547dd80730a0516f621b958a8b73187426b45af8a963fca205d1a708624c0c25b91ab03a615b420585a7260d02a605489388b47300c47245998966121c00a4595866e036a2bdc1371a1d114e2298417092d155e068835c87ef0fdc56e455396ee04d44738b668a8b1e0c26d878880471ecc01141f58c5607d2001c2c70005149e3108e0a8a37114460545138ba6193a281c5d30c2113b62e987e689d7174c32544d38ba6184a00ec5d3003913362e984cc8993174c264411da68204720a4c14902391306260811c898b17dc08e44bb8bf604720a2c145023912de25d811c8967191408e44a98c7a0472251c63b0239126e31c811c893317d408e44958be60472248c5f1023912362f7811c890f190c08e4475896e0472227c01f08da4c6a011c7b5004507d62b081f48897002c8ad40038006284a197c7990f390a8619782a088830e9c2464421803e2f92209d29f151905c62ad8170881f0dcc3a844058abe340a1fdc5530aad0fdea448134879f4e5c09a43c9aade14fa1e1d54b02690ede2e09130872f0cf46cf40d7804e035a1c8c0010fb10e1eb3a80c086cf205c1c8435d80562aa21a4c6f10a890d1e1a09390868b1d946b343438dda565219fc5c120bd0cb68f78174861f181c48343098e6255da176cd6d02e90b9e719853e857710149f842a5a27e06ca140c5ed023909d60bd898a84e70af43d5426b84d62a5a137c31f068206f2004c00909a5097e004940884af0024139424380123c6a027c009009d08de004920c8463002489342278012560a10dc00927b10846004911483a7002424d41cf801250620dfc009098906de004948a836b002482e41b380122bda0cac009171d05d60048a3082d300242e5416580120d220acc0091651054e0048baa829b0024410413580122eba099c00916a5049600485ce824700245ba411580121732078c0090ba1039e0048b6481cb002458840db80122b6a069c0090e0903060048ba0817300245cc40a780121c1a052c0090e05027e1d9895e81271874021408f8222355a03bc7e30a7d01a638d8839129a25948fd4057812238e45ee858880471a443498aa28037152425040199f3a1e9a00bc56f0ae6036c554400f974e002600b80190012024c08e80690036023c0078dbd01ca0e8440289e319ae045402b80170032027c007801b01ca0e8440289e712d6278c66b8093023a008c95690bc80af005c00c809f0012)) (q (ReplayFast.packedGroup 6 0x1f6c0ee82eb119a2fac13590ee851741340e487db15e6042c0e185ff102e077414587b30f6e0fec64d428b80a2070c145430f8bfe205c2da830f06b61fe40d88db10d1a1b6c3cf853485171f7c3ed8b3b03ba474c08587770fb617fc162839306b606c487987bf137e27144de8ad7169e34ac6778c871fce4e7c86c828b16e215a495a83c4872707742ff88170ffa0dac6e2430f8bfe16d42c1909f1ece205c3fe8f8107260c3c0328bef13020f4c1e0863f14be34220e4c7db0392003a1fdc9791a560fec354477b82ba00540d783e683932bcc0e187df172a2d845868b3b15ae077416287c317f63962085c7db001e072408547719fea0774b3f41c9836a0e54b2191d306821dc40e44773868206e41c78815281a0f9415f8ee48ee30e3c40a8fed1c3d04ee09d8139009d1db6592876d15ad1d763ae8b208edb0e8475f459b8c56166a37ac73b0f790fae0d783b507d5193e6ce910d048518b60ae83e88c070144007439580a206d2166cf1905990c2e219814882171f6c08587bc85532c1c9288b3480a341dc8e986f500a230840e4cf29019a1f6c3078b6082530cec53940518dea0724028830b071e3ca40dc834102520e547f681eb23a61fd4a9a86290122171c215930701a616fc31692490552179a215c08d024a370c25a83339bde17da185d1d30fb6072418581c30666023464b809c8667070c185861d0fb61bd418087c1137a31c4327919f161a3b0c5a7925100aa3e2c6a0430b8fb61db2059d66d016626a20e4d0770fb62e543ed80510666180c02886f5184206e43ed87df066631d459d830b039209ba199c0510dea30840dc81d10fb61f7c59d8f29019a0d041c787710f7a28a45c58ad716e22bcc4df89bd138e188469b897918e225aca008b4f233e3b0c7c9839b1352215c9c1826f06420ccc9cd8215018a53442f384c108551dc637a8c2106820c2c10a95d7011e503419180a71ef60e6c6c293d086171bd40288c21071e06e40f8827b06160e6c3ed87bd171626f4638864e8c072e2c5ce860316e11db60288b8a8ebb4fd488d46f58fb61f7c0288b8b1b161bd23a8c007177d1d1639d87c08e4f1d1456f4333990e3f042b092d5143e3b9c07c83910e4e0cca01ac55918e23e5401a4745a2ca33e4585473d8ad2015234ecb1f0d3a2b4238fcb1f166a438c5c446f5a41e3f4a36ccb95169e525c88746b1a236185c38f46798c3a2c7c59a90cf177d12265b7856113e10cce4db86a484e32c9ca0d911b1679042e4de8c710fbe042c7e941c39ce20a92028c2710fb61f7c02887db038619e20bdc17b13d24a5a061c2cb0ab604ec07b80d10185070e13887df0fb601440e1421d852a108a0e1c7db23a6087483b964d04e21ac43ed86eb0b1e474c3ef869b0f7a26f46388fd30c5e18c459d928f10b62bcc59283330f7a26f45e08c71138a361c4df86c1059608fc1148ab7169e41bc0e18045088e224c1fa84888d6309c43ef87db0e7a01463c98817071e06e41a081ed053e06c402842718fb609c2071cac315be038c57f427184e2087448087bd137e31f479481b9019a2d8424a96311e8651e4a05427184e219e63de89bd18e21f7ca6b8c4c84e31f7c13887bd137a31c45e094db1fa6185c59d8b250742421c5df82cb01ea1d3468a86d884e31f6c13890050d62474a2efc7c32cae26fa1fdc3fb0d4d0f36180862b1f4e4b5c761925100a9017e5b9862b16c60f349a388e700be0a642848187063509c63ed8271120110fe580855916050fee38786a31c261ff21dcc55b1f410a0e5808b030c5600d2138c21d102e0e3c138873d1e5206e41a0829f036251e498190cd28160314b1883470cf219f46d28465093d09c63ed838f102e1cf40dc834123a609c4b188f3504f60f941cd86f484e30d040dc80a72bae502a10ec21d102e04a4610412d808a0e5c09681ab01f20ee210ec2710fb6205c2ff828310ca16d421f8751043a0c3c2a08c991f021d146f78f4304fe0f942ef83290b5a319c3e1421d8b6a160c10e83fb0d0618fc68489808ea316d443285ff2c6206e407686712b0910fe2da84ff10ca17fc3ed81ef1bde005410b940d087e0c3c6288f811e86177a21fc1ef1bde16d427f8015042e50344328817043a177c1934283984209c48e987db0bfe58c40dc870f03a20a0c242843f1e322e946c98b6d169657a45c9443f868206e405395d884e317fc40b873d0b6a160c21f9199087608741388f80887f1cf443287df0fb610fc11c875104721d4c30b94cd0f851d4e0f785b51de6320a21fc73d0fbe1f6c7f4843f0ea32cec3a0d08d0f8910fe2da85ff2c6219c42c18655087e11b4ad3473da3a61f6c3ef8fe916762c943818b70862f41e418b89528a57035c29582ea8e7718742ad89bf137a271c18a8c7d12a231c452a896b137615bc2eb8ec319d20fcc6ef47398ebe488a39ac68f0f8226f463889bf1e265a8483789fd11c91cb622581d5264519769508c4e823731c47618c8718fa15647d391552486254c80988e500aa0b4c16880b315422f441ea811b0cb9042e08591d28e3f26f45e0908701ea090a015c02b004e00a49878a00865b0cb4500471599f62852385c55b25051c2625b84f48e0f1d3413b8b4e8e0b4a848cb8a708e0718ac88d47019672494458546eb8b761bb437546ffa36e21fa1e6c3cd16e51bf624d85aa8df7) (q (ReplayFast.packedGroup 6 0x336c4c48c71190e00146e482c1067617ec56a855919ce3e9c60c42c18f7a26fcb5082ad0f661ed48c042ad8f7a26fc66d8dc912f21cfc9e3884b13e641bc164835d28ce22d2145c05115ba2ddc19d826b81ba327a05ecb0900462c2c05e826a81c7038c3de40bd961a184c05e4283a352500205ec051158609e4589906f0f7a27144c48b0b137a31c44ab89c71a3a2c244df8e6112f2163c50081c315be5a2c8f9884b1832242c7c5872d1d96155c05e835c84d701445898a01160610fc3de8ce7137e27144de8c7d19b626246388c8727f23e9c60c871d285a534a0f0c1ad160107260288c7d12f22e6c5aa8051286644d20dcc7c1137a321c6388fa702d906d615084b915c1040e3af804317623f6a071c0e1137d00ce24d85ac8047008c01980e701b6038c02891870266039405c81350fc606cc29f833714060b141b887b31c8d038e007803380a200cc11c80e302062d9c085c10b0f8106863f18b3682070684071803304721ddc0da810313f21f144df80e1008506d60288add01ba06e20d0c0330341038e02880330472008c328877716262c2458087c1137e27144bc8c7d1b0e2c348c38aff28262bfc20e8ac30b1e1b0456f80e3211e004c27d89311216116c2ae8eca81ff126c5de403380a2008c01980ff035b2b2c5b38eb1021726fc8ba95da81ff0d9407f81c30f8626fc3f1805102162cdc8ba8b9a821725e4085917519022b8c5638b2d2cfe280a085c05115ba2d541608af881ff0d940618ad7020a042c758403380a2008c1b2858f0d8219443bb8b1316122c045618aff083a1ef44df89c512f231f46c39413161a1d7c56f80e3211e004c22384fb12621b9c9168e0512161e1c22d83ef021d008e0198239004602e407280e701b6048c0ac80ff0365045e1c1862c81ff0b0c0ee8e22804700cc11c81a100462b2c5ab8b1901fe1f044de8c871e5e010a011c051035a00cc11c80231442045c5cd4023835a00cc0d08239036a0cb43e089bf137a336c5e08c871f323724011810381ba0722011cacd158a1e84081802326cd072611c81b98f8226fc63e91b9008506d60288b2b00a22b7406e82c300a215c457c41ad8066068411c8a0116122c04581843f15f61f0408189bd0506010a0d0c0c3047204b63e080c9819226fa08bcad316da2c842ac80ff022d030e0288ba88067207c01980b901ca039c06d812301ba15640d9800f066e27fc3af8133017e3f6c378854f1bde111c23089a11d121e9c10a966b1f3a00fc0a081af0342185c656403380a219443bb80c30ebe070c0d694470f7a26fc4e289c719b634ac6778d1d1db206d40968b5d15ce2b2ca628b431b924a7c0228032825b01440e194470f7a271c68e8ed9137a321c63889bf1a5631f439f81b915de2b4c5b68b4b01ba33cc2ac8fa71ede104409641b980a2511c39f81c30f7a271c68e8ed9137a321c63889c519de26fc66d8c7d0ee2137c6e49013236607744258fa705ca0a3442b41b580a21ef44e28d87137e336c63e8979288e070c5848b0115862c0c57f8adf01c6504c02293f9083a111c22484050dce288c7dc41ad838643343af881f0de2153c05f8fdb134248cc74487af0f4e37bc23081f7042a59ac158870f1f3a110c0a0803f035e129c0d083210cc212a41e88177019a06b40dc90c316ba06d457341b980a22e6c57c81b583ba4e843df41ad80a22c4c8618b00821726fc4bc8c7d0db1030e5868b6100a2070c5d48b9515e6525c0828e070f6a15c203cc6d30fa101461ca8079071e042c02887330ace58c479a81ed0ca501e608580510fb6030c0d680790c0506b60858051018617fc5ea40c38fb6180c3ed80c3001d04362e28dad1d71030e3ef87db167604340b281ad0fb6030c57941ad80a21ccc08588170fbe49cc79a8367057e06bc33e83e5077a0eea061c10b102e01443ef810d132a08e4399856723a61f6c3fe8f8106d6030c0d68b0d16c2525c5928b9d05d232f44da41ad821601443998f810a9a205c3fe86e929be1ec436d83d705fd043608581c30fb604343e189bf18fa2d84a4b8494821b014408587330ace474c3ed88170ffa3e04061859705fe0f4c0d783c109960c7c0f082ab25121af42068b61161a043433240c38a9a04542d28829035e0f5ca4a851280a31f6c007810b036a1f6c02881ad01862e520d6c38f0bfe204c7b384448187042c0da87db00a207240d68fe901862bca0d6c26b035a0ab4b1840c38fb61f7c59d810b036a01443ed91d303723cd4135825b2c9a1efc4df89bd138e31f47738d1d1db22d8456b8b250186005a0dcc10b036a474c3ed96312c9a042c0da805103920ab40d6835b02aa1c3c3ed91d30f7e26fc4de897918fa3b9c0dc85df12a616845b08ad7164a1a445a786e10186288c88f41ad871e1dcc17d83b30db606b20e4c7db200e4cfc08581b500a21f7c8e987db0f7e26f464381c904d60a2c175cb15158e35cc598428b87723f7c5b8862b0ed909ae30287731e520d0417d8def28f24c0ca6882f50eca4c1a0e4c7db0fbe2cec028810b036a205cb18835b036208dc30b81550e1e1efc4df8979137a474c1dc87db1dce06e42ef8b710eda1dcc1a0832f218906e63da82cb05a61a9c35281d103b60d740dc8b18836b06d43ed8b950392042c02881c30fb617fc3ef904d0516427c2da830f019a160c4ca840d15e6) (ReplayFast.packedGroup 6 0x297411480df808a037a081c1031612068e02888d7162504f63bf9024820701443df89bf19b62c4c08190250fd601443048b12820701443df89c51b0e26f458981031d1d04c637885c129d243343b383491ea2046e15e801482070144587881f15be2c4c36080230e1e04143af803515fe040c06b804282072bfc58185b503de13fc2fa8ac3002a111c0228a8129bd037e4e38d1d137a31c445c884f111e21b446794e081af321c638856125ae45dc7d392b505320c6a01ac54f0de21e9a011c023006a037a011c0350172039c011815300a204d4072871101ae1a14160822681af156c3f590c313aa3bfc49e90130ade105c5428eaf0d4e0ddc34980d6808f4af415b4035806a2c04023833915cd011e028803516ce2d7401188d716c500d601180351612432c0288b9b0f8245e44df880d079100d60118047219600d2023c051008e2c4a043c087251a082a02ec043020901263e089c51d9a26fc63e89bd0ab259b437f920b037100d601a813d00a2008c60e40479dae2c3a01ac023161e2c240288ed71625008e011803501bd008e01a80e7004602e409980e503662a3c06d4023806a008c0738051008e030423c8135032a039405c81750eee06cc347897b03ba500c02e813121a6213c45c88ab12ca26144f08849118224cc5159121112a453c47281a5009101763db82c7059201741ae8f0e8097461c00740478172003c8c38043024607d4081403580a20784023804b0046011c01a90cb00a22c4c5008aff083a1ef485789bf0f6631f466d8385280615e43f7871d02c206f453e404780a2011c085cb9b02362c22023c035008e042c09ec7c1137e31f46958cdb1b9204f44bc802b038104f63da81a2821700d43e081c9137d011e0288b1315fe1f04747841d215e26fc38d8ce10f66157c2ae8c7d264615e40b08a2315bd00d601a804721962c02025d0cb1611011e0118035219601445898b070f7a26fc0238838806b00d40288b6702162c0201ac0510046012c01a8b9b023745e43e08b37101a26fa01ac023009611e401a87770f8226fc63e8cdb1a56046c6e4813d2a02068c0e0c2970f8104f63e089bf0f6a1edc156411b80a21f044de8c71138a262451a8ba3172227bc08d83150e69046e0288b910f8226f46388f130f6e0b0c08d858f03822b72093c0c31a02326a01ac02300961f044df8c7d19b634ac09e80351b92049c0d1c7b30d26068a093ccdb12a6156c033c04304a900d6028813d00461f044df8d2b2a021b040258479024e01445c887c1137a321c63889bf28420f1c5bb80670aa63b0c6e08953006a59b47d383fd072211620d1c691202614aa09ec02300961ddc08d918700a21edc3da87c1137e0ab45d4411b80a21f044df8c7d0e2a0b0c3db87b5138e25ac4de82ad28422e445bb94012cda046a025c05116262c1c74787c1008f014458989c712d626f46389121137e336c3f789c5131231f4584871d020a0c5450087770a4e2c0c8c38b0b13de306442b8c1f049d008e02380b90046030434780e701ca012c099821b027a068c170855b0829068e02880c10d1e04d40ba94ed05820b5c0eb82d903be068a16cc37922250b5e63c8c148583037406d413d8d1e039c09e87b705ae0b64645413d81ce1edc09e89ff036504f63db868f01ce0b749f6404b808e012c06fc0e501b60cdc0d9404b808e008c02580e680bb0b1c3db805d1f32037c16082fe8097030407280b9027a0c3c02541a38abe27cc1ae884b0af225f49e3404b80a2039409a831f00a204d4072804b02630de406f8d5c8097014440f85bb0b1e153c23c868f026a05d4197855b0abe157424d868b01b6068ca0180dd1172213c423890d10565a8443d89850262112c025432f80a211e4347813502ea254c45e887b130a27844bb88c712ae27bc9e388b9108e23947c580db01ba396409881dd00950b061bc82c10ae50c7e38e837703be3a2a187c0e5058a18f217fc65714e90b064a1893d11a2275417786a30fe504f602881230ab20304347813502ea339c1568947130a27847d389ef10ae04f410888bd13aa25dc6e48f99278e212a09ec5590d1e05d416182c70592289c027859d027a105c55081dd1e1a33ca156c97918fa336cb5089531b923e64164835d298615d205ec6352802061c79d4047808e02f458041ad9b82336c6e48e6112a218ac7cc884b1832175c41183f91c1d02f602881ac808f02f4023805117362b4c3de89bf22ea2cdc63e828b81ba46e43424047804602f414582c1008e1ef434789bf12f2001415690cb2d41011e5128b4d083a1ef402389bf0f661a4c348897918fa336cab394131b92035a160c051146a2d54ae08ba30d1e011e3de9323137e27140eb81df12f231f43798d87008e017453a4297937e5a84156428b817a008c1458297047211e41608051146a2b745d18b2b01ba1a3c9c782c3137e271c30f90d318fa34acb5092c91a3a265c4f981dd108a012c72d8a490af10a5e14b81c305831efc4df8979000a0b0214bc0510eee0a5c56e42f58b76153c9dd868d0ce61b6a14bc05117460cec3e189bd18e227144c4868f0602163c23c89570186184c0e0c05106761f0c4e28989137e5a846958c7d0d1e037451a861f269a15d416484170a4a209c4c9889f121a56646ac82970382381c710826d0e450a2e145873f0f7a26fc4e289bd12f2)))) (q (q (ReplayFast.packedGroup 6 0xc42001c051001600343df89bf19b6000c5d18e5f173d000e0288003001a002c3df89bd18e227144c489ef0d1e255c76689bf2042454c0128197175a30fc40195590c4e215c14888bf1226075c1a58055058633e44a9822b0b21075e028800300160034810945b004b01443df89bd18e227144c489bf12f2001466d915322ea37247cc947b0a2a1efc4de8c710c4e5822006c00d004a07740eb42238e363a3a0eec7bf137e45d4347897919b604c40058005137a31c44e28989000627bc0ee8f990a2a189c7ca89bd18e205f440241dd8f7e26fc8ba95c683af000c012800b0f7e26fc4bc800519b600340eb8c1f04c62bf20ebcb070d1e1efc4df897919b604c44de8c71138a262428a8f930f2d00960068c9b0016000c5858b89144a336c94f8dc91f3222e44cd88c10eee2bc43df89c712d626f463889c519de077444a828d0a42448401241ad834226f2098c71d0fda09a435340df8f7e26f463889c5131226fc011837519c1008e66d92610d1e255c7308c19134601aa001c0510016003409880df0f7e26fc00191750fc651ea001c00b00461efc4df8979000a26f463889c51312000c0d6868f12ae075c3b18103014a0c4c0da41d799b637240bc8f99183106d640f87630f4e1ea42a3811a835b1efc4df91750fc62ce2001c7bf137e271467789bd18e225e400280030d1e26244ab9175036a26fc4bc8005137a321c63889c51312010c347856112a60b240d640038eee15ac57881dd051a010c0018e8e81bf04c406f860a82ab1cf496b40df80a200340058b0b0f7e26f456f89bf12f247cc5e08e61204204c44da8afb03ae008c2da84ff0ec62b7c5008651001615ac40f8103014a2bfc9198ac301be05547ce81e1aaba01d2081c81f0205075e028800d00162c2c13c902100462c0c56f87bf137a27144c48c7112ae27bc6c389bf12f21ddc32881d718b610340f08aff08a202f45038ac283c3207c56f8c871402170456190cd12e6111c7c78a51091a185c97341d78f7e26f44e2898918e2255c4f789bf12f247cc6438d870eee19440ea81d715fe114479980bd044629e20ebc81f131227bc7308cdb140207844a98ac32666075c60c86a306ea1fb20f0c5610ac61594246882725ce26a465241d78f6e0b4c7d38a27052223947c78929104e12bc2014131801a002c58681050599040e17a937f00b3153c1ff82f4801b01440058ba30d1e2be458987bf078626fc4e289bd12f234ac4c48c7113de255c061800d175a01648768d1b19f230fc0c58054801b01445d18af92866316c26e8b130eee26bc0288a35001a436454b407f8b821bc42a7813103ae4c2c142827f0f5e1d9c0d7807e801b0dbc51b400b844e082c0058103001a089c3df89bf19b63e6473388d70f7e271c4b589bd18e226fc1168a21170e22e430e866d107212c43bc8d8e81b3190c3c4400d844e002c46b800b0eee00340538227045a040c3df89bf19b6399c7cc89bd178231c4698802314422bbc5ca884b03c22db40f785b52a7a03645908abf08824a8442b41e198e215843158ec303c108b638b8e8e84532f0463883a1196a2012113c05100161ddc60e40d989fe4be4875400d80161ddc0819251001a235c6398b36801b01445cd800b0f7e26fc4bc810315f22ea4a1989bd18e225444718d2b0eee494401185c10ad600341e190ef1cd21ecc3da86930d2210342b880cd02c21634985825b06fa036447584d5110a0612006c051146a11e438988ed0f6a1edc161800d0d522cac1f986fb25da175a107c685167907866438c711f4e0b94a48400b80160784105c7c103eb26fc66d806683c3002c0efc051242d07260d08b72836b1f8c59841a1990e31c42b0862b22ee0b947d38ec30635002e081800b034201447478b9a834301445cd810515de45ec0d0400b80163a3c028800b02062eb457c943307861efc35587b30f6a2ea43498691137e15c44a88e69039201443df89bd18e226fc4718af9036a03620e4c05109aa106c2eb8b550c56461c5bb41b580a20db44d740d980a2058451a8853109622ec477882306fa02d40a8836310060a4c11e402b80a257e2005c1030d82008c2b587bf001626fc4e289bd12f234ac6778c71178200ac06c810522ea06d488480038e3a1efc4df8cdb1f321c6c42988c50572213c48288a5117226f45e08c71138a33bc695897903ba000c116855503f62394464862f14a903660288b2b0f7e26f46388bc10aaa0a843608ba914e21f8c7e2400b8602040c36080230ad61efc4df89c5137a25e466d8d2b19de31c401580d91f32041438e871b22ea214c42788a5118a2414884800383ba0a3415c822d041e002c00186931fce246a06cc0510f7e26fc4bc8d2b005626f46388301286603640de8b9102bf18741bd8cb681b3014457c8bad0f7e2714677870f0392075c5aa80d9152e099c7f38adc81b301444e38d1d137e34ac06c82ef02be0e5c56e40d980a2036456e41d7903e1bc4098854f23b24c2a0e4c051103e2be438784dd09b62ea43af803516aa423c56e41a38a120c6a08bc1b1022d040e58481a30206496a0dcc3a10e09040e0288b131d1e01445848adf0f7e34340818afb14022c4c01181050e3a1c6c67081b9037a2c1c52e81c18c3a3bc20dcc051161e1d7c38789bd14022c4c360856b0ca2207c01a8aff01ae06e41ba860a8373) (ReplayFast.packedGroup 6 0x4cc0bd813522ea23541628151018216d427f8159211606ca094c53f026a03941b882c5036e0c7412280e70246250406d4041824e0b8c08381b70d361ddc0208a0120a22c2c57e8129160206ac581824515fe493c135ce8f075e3382122c1af103e153c12241ab8ab61e843e0934719ce26fc2078cd882532c2c0db831d15fe0f1c3df8b03137a16d427f8bc115f626d456f4041824e041c0bc82e30ca206dc34d8129058a09fc8bc8227065640f42ad826b03ae1f0c97589bf0d2e31f438581dd0f86271c68e89bf1a5603740208e5905d2106413488b910a6223c44e81ab045e078a135c27f22f2207c0d7854f048a416c81e826b03b909fe328831d22f20cac0eb83c720b60b6427f8a5b209226d40ee88dd13923ac2094c7772d3204a413f42458c8216ec3454129ad3206bc40f8099036e0c741e087bf0c8216d44df868719b6180498587ef0e860afc1b58d9d0bde16c2093c1270a7e0b8c072812902a3039c09a88df01b504a60db810705c603940948133026a45d44a380c102a205ee200812282a3041c40f81b705c604a40a8800f0c021d0c98585b5103e1d8c48185470cc6005412286190b5505462da909f0b0646ac439843b08e613241cc800e82531bdc0be800e824f0b8c08381b70252049c0bd90510656075c3df89bd190e100482d89bf02a20d9c2ad8dcd03b9054640f87bf137a31c4b4c85b50c024c2c3a1904902a2200c402874d0c2e240c97085470bdd05ee09381b70d361ddc0bd8a0115fa2bfc7478ce106e60dd425584dd09b62b7c8478ac282f704a4171810722f2207c0db877704fe180498587bf19c21d0c15f836b1aee1d8c89c946f07da0fa42a38def02c904a6171812702520f0c5858aff02f62c0a1e1c3c307930cac82d81d7078f34d420043c3a2f20f0659c8b31165a05ee4a284008253049c1718107036e1a6c3bb881f025228048288afd15fe1efc4df8cdb02f62c041ded24f0fd61fbc1d7c37306ea12aa0bdc5b5213e160c8d588731a1210ec2648399161904a609382e3020e19440db83af044e5a640eb83bd207a156c3e189bf138e31f46958d1d0e1641240ee80dd008201141cb841902f604a21dec81f0b6a427c2c191ab10e6342421d84c90732030a1d7c107024e0b8c3bb83af077745e413fca09165e1f0c13f89be875f207c0db85b5213e160c8d58873019a342421d84c907322cec162837118610e6639287630e1a0934a724127820e06dc37b817d024d0e562dd854f103e49f434181b10db61d0c15e85ca86bf2bf44ca8afb0742465c1af43938dd2138c3928cbf075d0e3e5a78d1f15ad0e168ba89e111aa0b141d0864525423e5c6274383903e1bdc2a7872502fa172c0d784a9057e174c34442e3882a0b8c0ef437d808635da0bec7250369041e0be810686df0db4007417d82fa06dc1b7836d17150dbe3bb836f06fa0e0c3a2903c87070dbc1be861d036e05f437487c1138a26f46c38c71190e20043a6838320b63dcc2124383811a41240eb86e91b02488cab990b5088e1cdc6c686bb081a21a40ee437d83be0dbe0be86c10eee0dbc1bd87c086df1a141b7435d86ba2d821bdc9c712d626f4638861d10023b0c18a868086df06dc0be836d0f8235dc812436d89c6273487e42e380861a143e08d77161905f60de863d037a05f4ae3427f8ab63734070417d84fe05f40de95db0f8226fc63e8d0d036e1a6c3bb8e8f1a160b8c1b6861b09ad0db64df8cdb0fde09b463e8d0b0d363e641b642e38f8226fc66d87ef1d1e09b44de8c71138e25ac890831518fa342c4e2898919de06f4571948315fa3e6425584dd269615bc2bc87b301ba0b8c515898a86db1ddc25584dd0ade156c3424367a07a45d4597435d8a4e2dc21adcb2f2d32149c5984127824e2c320bec17d020d0ce64de8c712a22282459c8b3115c620147618d6916761c947638b2d017a146c02a417d837a1e5c0de817d04ff00ac13f417d836e05f43f18b8b0f8206dc0be83390fc61a6c3bb89bf137a271c66d8c7112d62e747898b251f2a0a7442b898f0d0a1fac2a8905709b61c8219cc3010f820cde342815f937a31c40af417d8eee282459c8b3515c61efc4df89c5137a271c66d8cef18e225ac7cc8f1316761c947638b2d02fa2c541018f95053a076447288b9078a14b4119848282fb2ce43df89c516761c947638b2d19de0c045638043008a4dcc1a689bd18e205f49b9423d840e08f2197c4bb098a01d212cc5c10a9e43cca7492e703624334289851d1f3a29ec40f85c125ce153c87994e91fa206c43b190cd067e09620dbc003001e000c07280b9026a06cc5338076834b18ec0db4107837a18f2042c085034a041c32d405180a217c2192c0510c210476028811c863f0144324430f80a20fda17fc05109d90bbe028850285c3014426942dd80a2154a004c05100110b66028842685af01443a3403d80a200f2031c05100c50b3602890ec859301441e742c780a253f2118c05104610b0602895c0855b01441cc42a180a252a214cc05122bd0a5e0289530852701449ba428580a2508213fc05128b506fe02881be84f301446b5426780a23f12131c051280d096e0289454845701443a4422780a228d20a6c051029904d6028813483bb014456e41d780a22d520cbc71d08f9042e28685ac80070144001810a804b010c5ca400d864a)) (q (ReplayFast.packedGroup 6 0x23920cfc22d117223cc3288301010f1d3c68d8c3f0c620eac3a58201010e0d3423f86d083370df43df40fb80822c3c816819e81e718d41d28804808f214c427889d03c50036020800d20a2077419d9029059a096c3368684801b01040cd9001036e066c8008041008e28045858afb15862c3c56f90031d261c9c10189bd0c4e18943d987b517820032023c19b01f6400407981bd03963ac4023874f1d26346c19689bf138a189c31283a719b63b3412488e51cce0d6445c40fba00201045cf8a2d164e2bd456c87bf058607644e289bd138e33bc4c4896b04062f0418880f701f631c416f899d074e29941e2896f24a619620f1c1e31e0a20aa0cdc041033628045838b0b161e30d43cb419b80820c040e181bd04fe0a943e089bf138a26f44e38cdb1d9a33bc6388d1d1cce51b476c819b219e2bb45688b6b187e18cc31a805504920ada0cdc1c300821f044de8c710602011c0cd8700808f070c3a78fad008d0a9602082a52b8a0aa215bd28d052a108c04342a58b1e09fc0de80410602011c3808337070d011e0e187bf0e9e346c4df89c5137a271c61f8cdb1d9a26246388d1d0c4e18947338f9906b23b64023805484ff070c0de804106022e343df815f04c701049e440f38472010407981b7960e28748678b89171a2c7c5769353187e1efc68d81d9138a0e9c12489890da208b44c140f3847201040798a0122ca2c2c57d8b0f15be3eb461f90031a36080c3138625137e27144e383a710b6239466d8ecd131225ac1aa91c106b20adc45c853322c503ce11c80f303961d3c7d681b683972c8c57882c30f7e110412489bd03b231c47ca919f045a26420dbc2390f7e1d3c68d89bf138a26f44e38c3f19b63b344c48c7112d6189c3128f991cce0d64196898d008f018494682951226011a0d6c355056d03ce11c8041173e28b45938af50f7e0b0c10182df137e27144de89c703b209241d483a719b62624638896b133a262c47280f31171067e59e917b15e9066ea0e960882f70fd425640d991722a6406c40e582be2cd2020c041054a39c42ca80e482e731f438a827e82df26fc8ba835b1669058e3678b4882a3307c011414399b6307c7c9851482531bdc2db8a89087246840b984a70a960bba051cb9d14522dc45928b4f15e6146c3e1406588be3e92020c0a30252019402086c105c61ddc0a180e501b6039c0918e1502b1050e3e081ad022f0ee40918b03159a39045ab4107a68e416a051c12900ca06dc02081070286054440f8115076a06bc04c86e902c6085442e90f7180e028c08b87910db9050e0db810700820194094881f022a06bc0a8836d076a026437491a7243a4dbc15f8075028603a410a81cb0f2247da0a8c107036e01040cd82e2822b1ba43b3939d1d1255cc08a801508d614749cc86830d161e9c0b78742825301040db856d00ca0b8c083881f02f606bc131812907624dbc2e74129836e041c171804100ca05ec1318151036e041c171804100ca05ec13181650f8226f46388bc10252067c3a682a0833f06bc04b8099103e15b437481e10c020aec38789d106d60fb41f3879f033e538a15dc08d0dd2170c87b84710b910ab658a917915f507863a181e0854331648bb8bbf1661098e0d78099103e02342b686e902c60db417f8215243a031c85d8791291e1b720cdc39305fd05ee083881f036e01042b680650dd205f40bd936f018e1d0c30081b10c2a098c00a879f2a4e538a0bdc1b70082041c17186e902c305f417f41518366036c29f812304fa0562094c267054101960db804106de041c1718041036e04a412280650d361ddc0a88a0120a22bfc580855b0f8238fc67089bf02c231f466d927b0f361faa0a8c1b7025219040d7809700ca207c3748d8102a205746d5817b02ca1dec1b58ce105d105ee0888f450b9905460db80650eee0e4c1dd80c28253019440f86e91b02005425f95291b460aec85d4065903e1ba46c0856d00ca1d9c00a84cb2a061b7c15e963b02ca0ab2032c5b5103e1ba40d786410d0e16b4985912d0336547a020c04100ca18ea04aca07008a080492c86d080cb01041718107036e02548288b0b00ca2c0c1e3812915fd01968288a010696041c0db812715fe1efc4df8cdb02f601940a8417ba0a206dc083812715fe1efc4df8cdb14020d2c0bd815196022b0c2ad87ef0fd6493cb458a5c812b0b8c0a8809500821f044de8c870fc62e74162cb710c561b5204ac04105c6041c04a8065058a0ba60ee91e920790b163bb87c1137e271c68e8ed91ea609fe63e88ad2371019632081af103e16d40328687261a487204ac15100820b8c0bd87e30f8226fc63e809516c105ee083881f036e16d41c0817b0c024c2c3a182bf0f7e26f463882630cce19f4a37874d10060e6c1f281650bda147c970426387da0fa41d6816482f716d440f88732356161c00a8473057a045c4c04151820e207c02082e3036e153c37b831d02a20cac093905b0c56030c39282770e9a1f0c4df89bd18fa49bc2239551081a098a093c245024d054608381b700820b8c094c129020e06dc40f87c1137e336c3f5870f04ee1f8cb1f4129824e1bdc0be8479103e1f044df89bd19b631c43f5870f0e0e3f22093d0cd072a16ec18e86f70a9e207c252901108c60b8400a82bd022d0106020853f026a03948ba89470182049c17181070252) (q (ReplayFast.packedGroup 6 0x399c0068028819f572c15640618e320ad43f682691fcd009e04087c1137a2f043288c710b1e009c02a8ac30d0a0d7a013c003010205bc07f8055008e163c3e089bf19b6399c8ba89c71a3a26f45e08c71138a3b3419680810ca201842aa8faf0632033c0db8027111e1a1456381871659033e5658ae716860114067822d1171033e3e089bd18e227146c384b111ca49fc61f40618f8226fc66d8b19036e1f044de8c71137e336c7cc888f119e256c8ba89c71a3a2b1406e812b0306062c0c48c030c6d00a67d785550051011e02a804101022c3c593806115b2011c5b185b501b25992030c041161e163c0408651070a083a02ac00301020c040b2806114022b7c3df8055010f29843cb40558f7e271c68e89bd18e227146c38cef1d9a26fc66d8a011586002c34d858f0ca203fc57f804500aa05fc93f86370606256c3ab828d03f222648e081e480ab3b0c61f94010eaa46a42a1805480c3000c040800b02ca0c042c7865102e6021c030804714222b9c3df813d137e26f44e3822d1686336c6388d1d008a399c7cc884f106a21d444888cf072e04bc067810902f718c4141406193f22b0456587bf22f634c42ad89bf045a338463e895106f20ddc03088351252222c8dc8ecb030a0b6c0bd408782e6000c040800b02ca02342da81ef09fe1efc00a89bf138e0a2466d91751a3a399c7cc95cd010e3b6401486310f7e271c68e8029280246a4022963682e7000c04081650ca203fc3df89bf138e336c8ba8d1d2b9a3b6404381730e7e06dc4479637030f0374226822e8307223c3df89c71a3a26f463888cf187e50040958187096105ce02080030102060c0b7c49b008212343a9909e82cb000c005804101022c3c9d88af5075a2b64342804716c602342da81ef16a213fc3df8015138a26f410b8d8718e20c9c2d487530b5644bc2c440818006059411c800b0102296c0209281205241440b7905b050a1f044de89c718e25a7c4b5919f1f5e216c1aa81731ca6075a0b9d05b0d8211e4046903d05ba48dc9b3416f808202040b28a5b00064a0481486c10b1e077400489c5137a361c638919f1f5e3e5442d835502de075c1639215209105be0208009137e31f40ee823900164144046903d0516096a0b2c041010240a482881dd1d6226f46438c7106024a048cf816520b60a14761825b037a0554342416580820204940902920a2077475889bd18e2467c4e38d1d138a361c76680030676002c360858f209204f40eb82c7008a1d2c90a89130522189c8d48804827b3aec0e5874d1a4503ee0b98b62810304f486580810082000c00587c1137e27144de89c71a1a336c7668c7112d603ec5008b07161e101c5818ef11d86149c580808d15fe23847c5819b0e321fb41328df281f7020402087c1138e34744de8bc118e226fc6958cdb00063b640b78165171a2c7c5688b6b1cce0b0c7d7855511f23e4407d41658f82271c68e8ed9137a2f0463889bf19b6002c3608165011a068c0e289c712d64ff47298b16834701043e089bd190e2f046388b2715b2506c5b982c3232e15547f581a3100105964de8c87178231c44df8cdb00820594529416f810201043e089bf22ea26f4638816f171a2cd45b588f90d0a063e6438c71008215841e6416f80060104040800b0f8226fc8ba8301138e347476c896b137a31c44e28d871d9a336c0af816f031e2b645a88af528362dcc02288051d8647ac8d4805482df0234342816e82cb0714089cb1b0a4e2c62040c1c3037a0104001808114022c1c5878afd15be1efc4df89c5137a271c66d8ecd18e225ac561811315fe14cc0228d95241619a472986270335044e0058ebb0e9a3a4434240818f8206f44df89c5137a271c66d8ecd18e22f0468e896b01023b6408981d92b8e05940e2cfaf0aaa07120b2cae102ca2c5a0ecc0412c89044e0de95c7137a31c404081130602271c68e8ed912d6271476689bf19b606f40af818f8d0a2b8c59681658a66482c0e286271ca5044e00180410d822e341bd82628103000c0058041029a02343768ebb08ce1d34371880310020aac1cd86170396059432580810486063c08941cb88ce1bb470184f90b6507167338f990337467c07dc8e524ce22e206cc2c322ea3b52043cb2d0fc62d3a014cd31045a343a013ce67036e499c25880d88007000c01580030082096a001c003161a1f8c0018afd000603ec500802714c21ef2013d25b0007432c001877f0335003601380291a262812001c0fb0006072c0068b230f7e08b46988249137e26f466d8c711782399c7d7855513210036006819b0396000c1a580fb0ca21efc4df8cdb1f32399c4de8c711a5608b43a78d31100218c404382c3053a318c68740878f7e26f463889c5131233bc7668a0515c222e44798086831728140db818a8007066c00181c4808f156c720400383360034001830106961a6c07d86510f7e26fc66d8e6703963e6411687bf137a31c44e2898919de3b344df8d2b0e9e346c6748c3f0c62015410282950d9a1ed434a8c63109623c404380471581072e342819a836f399c933819f9f3222e20c5c18b11e6256c31c83aa8337066c07d8b0d0f7e280457e8a610085066e07d800d0f7e26fc4e289bd19b634ac8ba8ecd19de26246388bc11cce19ac59c8ae303363e6411688b9033e265458a820305be38ac0c38ce90882) (ReplayFast.packedGroup 6 0x52fc036d19718060422009c0930ca2012402c858f0d1e11ec3df89bf138a26f44bc8e611b0e26246388bc1000a27bc4ab813101be050c0098545074234e2009c6510f7e26fc4bc80051cc2037c74781050e1e26f463889c5131227bc5e08d8708f6163c09580bb014a06d40bc80130742313a009c68f162e10749918ae103aa01b4407801281772b1405d8207047d050e58c859305961972098c9790d1e336c098800518fa024c0248059209e2cbc58a92c902ca050c7474165804e1fbc28791b882871a3c328812b165a10749918ac715c604de0ea806d026e004a095c0030936041440f85bb0a9e091417a868b02560f743234109a5420c0a024c10900b240f4b4c8049000641ac19587bf137a31c40a182cd03760e7a0a1c003028616ec12281171ef6156c8668ecf12e5050e0ee8777065641ac34787bf138a26244de8c7112ae361c4df8979044e19440eb82c10532209482490f900da075426d880f0a71042602c8109166e2d745c987bf137a31c4b0389bf19b631f47478b9300ba1fbc674855b00160dd41b9856f09ba5242084c05902122ce45af87bf137e336c93087bf137e31f44de8a2515aa082c00bc55b23723b9c0688016825f000c17d881f06820fac095c70f020a1d8c3d641098f7e26fc4bc8005009201640678108822f000c2dd84ff1ef61bf2084c0030d1e0d048278b2f0a6248ac866811103a2305462d8b2d081a16ec7bd8972819f037c1054093804e1efc4df8979000a336c68680cf170e135c0498254819f1efc4df8979000a26f44e2898919b60164067810905262e245af87771d1e1cec02e410999b64984638814301be460a07dcdef04dd033e01387bf138e25ac4de8c71138a26244df8cdb18fa413c59c8b2f166a2cdc3bb89ef0fd63c4c670824f062a215a02cc04900b20cacb4c906b2092033c52d82671f55033e2da87bf010e26f463889c513120cac1668d491ec22002043c81f000616d4a4384ff010e37bc1d9863f10e652645f785fd03ce5142043c00305f60d042da9487281a39ac039867117de178c36d405980b21efc4df8979000a26f45e08c710092163c04380cf14c2002c0038b23297e0b2c5df862f01b3465c18d40cf810e26f463889c5131233bc4df8979209e2ce45718b37019e2c543bb89ef19d2080c8f98179048a2b1c1e282331659021e4df8979010d0166001804900d616d427f87bf137e25e40029487019e298406c8b9f103e01645ce40d980061efc4de8c71001626fc4bc800514c2271467785b5290e037cb038ce915de2e5c5698857103e0bec45f80d9073637bc401863f0e9a2e541e5868a81b3000c5cb8341281a39ac0fb807324ae0edc0228b4a819f000c2da9487209e207c59d80599f3a1d8c0da8059014901ae2da848d0b0e01ac2c140078016037c6748b2129de0b2c1d0823f000e41e416740878b6a12342c1840d0086041478c93f280d7126c27f86fd28be0a040218f1508ea1022024c58f009201f403587bf137e25e400289bd178231c44e28989010e2e4c57789b51641021e66d9261010e2e2459194bf0446307c7c982cb232e1894687408799b649840a18aed136a2c7a03ec22706565a64835902914b6099c34782cb04121efc4df89bd11c631c45e08cb71006300c7c9823f210e02244288007059e22ec44583f500fa097445a4081898a241a035cb3914122c5459a8b370d1e1efc4df89c5137a34344bc8cdb131231c409889571f2a306412a81c1008501262c780492d3207740019049065641ac3df89c5131226f463889ef20523e4c34789570112231442d835519de26fc4a8806b01861d3c021861d196e0e6ca0681f724ae3ccc022845720f20fe41ab85da80d71efc4de8c71073e200c0fb839b04dd01263df89bf12f200144de8c71138a26246868301008203940248061804e16e45c3404994c2037c1bd8b88808322bc015c979000a010c78c8b9519b625e45ce8b8b0262050a013c2d50005003638b852f1e99000e02081a50082000c015825a8007070c001400b874a01aa001c0030016009c02080810ca200345008b0f16062b0c56f87c1137e271463e8cdb1d9a33bc0238aff011a1bb458093f9009247044fd843c808f1f044e38d1d138a33bc4df8cdb00c201140238e5b0fdd0036001800b004e01040408651019e0034046811707721f044df89bd138e336c07d8c7117820b9468e818f010d00360678027008249443e089bf137a271c66d8d1d1f323b6406e8d31045a399c00688b9031e2b345748b45008a05ec06c40dd990e31c45b98ad90d5a158431585691ae60b9410640cf8006020432880270d0a033a043c8f91cce3b6423c80870aaa3ebc0db88e4808f26f463888f9008a08b402388b901b1033e0209429019e1f044e38d1d1db226f463889bf19b6010492893b128522b8c5638b2d1cce23e40228047045a067c06cc9bd18e2271467784b111ca200c946821c808f1f044e38d1d0c6a0a0a006c00d140a011a043cb1b15c2021c58c40cf80824ec49288ae30f7e26fc66d8e671412002c23c808d248a021e39f804880ab2dcc56c8d73164d011e3df800d045a26fc4de8b1b19b631c464385611cce3e6462c8fa7117212c2013c1c3004d00a60f78332804f011c01380291402021c3e0402980aa011c01380cf001b1efc12489bf137a336c6958c711782))))) (q (q (q (ReplayFast.packedGroup 6 0x74a000c58f00261efc4df89bd19b631c45e0803b0176002c06c81832a3218bc0c382cb177e465c843817323fa215c42d800101ee156c52083170635061e5028a61164d060e00380130f7e26f4638803b017603640c182ff00060d0405787bf138e34744df8cdb0d36019476c8a6116a20ef45b1418586e612aa032c003068216ec27f90cd1dee3dec21680650b56127c2f284bd227619bc6f79132830705340c1839b030a0e84a8c861d163d0616001834102f218a4039940d196604447f094d48307200c65b90ce81b302ec01d87bf137a2f044df8cdb18fa004c003869b0eee03640bd8181183e1fbc3f5855b06e602ac2638eca83032d7c2c9949e82fb1bdc122817c82f7000c1a082fb015e14c49158ef702220bfc392817d0ec61acca3785e5023503664e38d1d137a2f044df8cdb18fa34342c7817b0302473406c4181937a31c400580ad02e62c7a0bdc003068202bc77b817b1db20e3405e930910622d6a0bdc003260617a205dc03b0f7e26f4638858f0026001c05d865100da0604ae981178006126c1a08117015e05ec038838d09324c24a91962501a60a0402182d709823c520bdc003068202bc24d86290922010c626839b064205ec08741818f7e26f4009858f01761944036803b000e574c0bfc00309360d0417d8531245602bc77b81ed0ba6538c314817b987a055625b8280817700ec3df89bd18e227144c48013000e02ec0a68155008642320aac003068202bc0bc8155008603c46269005290a0e6c30b940d0b5607dc22386d1173905e6001834100de0e34a56961a82ab000c1a08629008631341cd8321021e12dc03240bb80761efc4de8bc118e2004c003877702aa02ec01d80070026055404ac0430f7e26f46389607178226fc66d8b8b183e02520b9c9bd178231c44df83a10ea105be17b800281772e24a5f8b231f2602ea04acf931e26239411d88b7012a26d459241558006053c1a0815500e202bc77b93031c7a4c220aac00306824e2498480cd0a6203d4021838f15e5053e00183410dee124c8668ef7085a117c03291a70d6e1284260938902131e7c2f3403b80061efc0098007007604242da9487274e01cc0a1805900061efc4e38d1d01a659ec5d28ed914c10166001843900b22a220a1c0030b6a521c9d380730c520e2c0f6881f0e860afc7428287043e51dc12085010db6301c2c0887314ee0f82084c9bd18e2001c08481430cf254620a1c00306823fb4314813101a659ec17f41318006468427985be8213001c4e38d1d137a2f0468680131db201ac06cc0bd163e4d4c11f40bd804e16e2035c00306823fb4314874300e610ec9bc8ef70b860bfc25e85e50dae37bca06403b800e1efc4e3896b1a3a26f463889bf19b6004c03e806b00763b645a68b89017a2e7c94781991ca502f63df89bd18e2004c003807d00d600ec5c48f9317821ddc01794bf164602ee31282cb01b22efa035c5b5093601ac24691ab0b0e16ac32f84728077001c03e87bf138e34744de8bc118e226fc2c780130d363b6408480d3025602ec01d80bd186a1c7a05ec0bd171904ae00183411fda124c3148ef7260e13148d584b70b4e41c2084c7bf00fa26f45e08c71137e163c34d8777005e02ec01d80bd00da2c7a05ec7bf137a31c4b0389c519de26fc66d8c1f1f263c4c47288570476226445b88bf012a011492b81fd017a0dcc67040bd804e079444a4095937a2f044df88e319b65484570818105960e8411f836304c208f201dcae5136a2c5a017c00306823fb43a18629087613142c5937903d1004e01380070f7e004c4df8b3118fa336c0178b2f0f4224ec01d87ee805f2cc459c89bd18e200bc64389c51312361c67780eb012a58441e0831d167902563288b311672181c5968451017a2b1c04a8b3d0e9e346c74a848b0da1025659c8777012a2b8a075cb392a223a4c19c8b3c802728243df89bf18fa336c0098b2f115e1fbc3f5855b04da059426e8eca819f000c41893088027000c00380cf166a16d4a4393a7002603ac59d80d32cf503ae0018073071607b43a182bf16763a1487480df812251da009c0130005033e01387bf1a1a28242dc88ae8127080c92b407d800610e4544808100b30c4c2804013887243ec59d4007802641ac195868f000e416cb4c87bf137e26f44a88c7100b2158431592d70bb2254a02cc1df0027004c02c8b93166e2c8416583a105be2bba02cc013000e082c02c8b3916461c0c5b74059800e004c10587bf137e26f44bc8c87000a037c17540498f822f0c07540258006170419a4013800e004c5c98b3716da28840248b5d03560092024c007002601240018b9316da0f1c5a580590c560d047f68c3f0e9a2e540a78f9d103e0bec481930b04b101660138b6d0c5628845c387c11a1a135a024c0250027001c009804920fa2dbc51287bf137a29840d040498f7e26fc4bc8005019e004e0038b3916621a3c3df89c5137a26246388c87167627bc7048301158e05540214007800e012402c858f06565a64835807d207a296c347865105961efc4df89bd12a6156c03640078092163c049865100262e4c59b8a2116421f044df89bd18e22f04003806d87420b2c6388bc100da3f32009c0930ca2012402c858f0026289459c8b5f0f8226fc4de8c7d19b60424930801714c20382084cb3916460e841658c711782) (ReplayFast.packedGroup 6 0x3b6453080bd171905de62886fb02224be4275414594c22d8a0a0ce8f14c2311208fd10b000504162e984a9028902ee00080bb020a16842a787c1137e26f466d8c71023e43341a193fb00061bc488591a700ea4e24b3881b1103e09dc96f90f70e9a07ac178814102ee0a842e9411f800202ec3e089bf19b6047c12a41998de21d9c96f8f5104560af415f8075002a13c429e4169903e06bc2548236823f207c3af93fb0069041605d8001020a0456001881f00fe0d041b28115234e07fa082c81f00fe06ac08289d106d6000c37883412bae031417b834728160d12089c40d29f102ee00086f1023e02ec3e089bd138e31c45e08c871a3a3b640b481990336067c0d1811316e1068e378875f09c643f43929205147e1b24aff848f04e5067e3e0819f022701240898b1e82d3000c08f800101761bc42339187025a3aec6c091a70dc612fc98d93891a0a1e343c8864e8177068c05d8003034605a437883412bae43341a480b08357000c37883412bae439c05f84d908c2069601f83468347000c37883412bae119c095c0031b02144208fc0010de202340958f7d0f8226f44e38c711782321c68e8ed90332066c0cf8049000202340958f7d0f82271c68e8ed90de226f46388bc1190e06640cf819b12d6271467789bf19b61ddc23c86c1163e2c849fe926103e64a7c60f8ec30a6e22e46998509113e23042cf82b9023e42ac570419f8f8226f45e08c71137e336c5b58b6d163642fc9308f93253e307c1d091971172168a0cdcad1158a350c5664199958e544458a8b311002385c7f5874d088e1b94523412b8006023437880a306d64e244e8854b0e1e04143af83d88147000c37883412bae0234a2780bf03e209ec2f340378ab600da04aca09167a2cbc933816480f701ec5c6406f812a02ea003c0e315950006001800700020cac051806f059a4a040958d1b0cda30fc1cd8267205218ac1a0905b281a32cc05781f72642030c0e88065061d04ae000832b00de4a04b4c812b2496296a095c0070002028c03782cd025600bc17f412b8cda40a2037c0012d320cac824806f0002028c3bb8007025606640bd81890791066681e86f5205104ae00080072092028c195812b02860c7408d905b03ae077452d8561129d04ae000904901465a6419590290c3a04ac52d89b51c9e3f32095c001014640a430e800700d6416c04a85610f8a386c13c410981a604aa051c00103bd01be52d8ca3136900be00183411fda0604314401b8212004e017803a8003004c000801b00de028c3e089bd030e31c41d086ae814701bc051801b0002004c00381990f8226fc63e818b14c22e7c5b981ab16c5066600183411fda18a40c090050f7e30fc5d2862b142a29820c0c0730e5e0edc0c0406f8086004c00d87410146006c0cc81b10f8226f46388043000601bc1a08c4d073658749c5940c8333000c00380130002006c05181990c5213443df89bf137a31f466d818b008631c45d28b61189a3c9460f89a32cda2dc20ccc6070306063e3df89bf19b64fec0c0c00301a654d2051c01b0002004c3e089bd138e34346388d1d28da0e840c080a30d42433c05691cd017906069fe95188147000c00087c1137a31c44df8c7d00360534009800702f218a4051818b00860586a42941d283630d45c540a38f8226fc66d843b098a074c9fd80a1800610ec262858b0b06358c9bc849d0e12024200dc0010026001c34d87770036028c0b083b901421f044df89bd18fa336c5e0818b0302307c3f587ef038e15ba050c0030146207c1a082fb0312063c038c00300e201bc0d8838d0141063e00186290f7e26fc63e818b0d3613443bb826a83171c54508418980060bec1a086f7219a0624038838d2ce239ac2168def08ba12820c4c003219a1bdc17d881f0e8618a413b85cb086e0af42509205099d058600180070f8226f4638811b05421d340c481b1071a03b430093310b1610cc06f885f02c10626001881f0e86062421d938903c201d406f82bf21d20bfa0c4c0030e864de435e81ed261601d42c5854d012213d425e82fe8237000c40f834105f63fb43a18629087617f49bc858b09ea024425a86bd1bde0bcc1f383e5035e046a051c7c1137e26f46868c7d18e2321c28586a107421ffc0c480a301760ee4aaf94f71a1602f20c4cb1f140a02f2051c0030f8226f463886a10a161ffc4e38d1d137e25441a08fed0c52134467083510bb63b64282840e812b000c1a08fed17b1006e000801b012a028a06cc18301b21d0c0c480df800610ec21986b301bd0626001848d0d7a162c28080910a9a12dc29d4183800612340d8838d01da05dc2c59331061503663638002812b006c00987bf137a025440f8c71000e11e41c18fcf06261c1a051c0430145025600087bf137a31c400d8daf012a004a00dc0030f7e26f46388001000e036440f82fb021205cc3a18629003612440e78617094612a44008def002a1d3415e85e3054e0aba0b9c003103e0d0403881b1093239ac2e88dee8037000c86680430dee0bec40f87430c52172c13b8491086e0af400d84f50a2e1dd2084c00305f60d047f6848d0e8618a421d937909ea19dc2c540d98002001c01d87bf00860d745c540bb8dee05a486685af0006433437b8341271218a4b38842d094e089408486b68077000c1a08fed0e8618a421d84c51d8e)) (q (ReplayFast.packedGroup 6 0x1f044df8cdb000605340bc862900e60d0405787ef06d64c24b0d93031fc20644a798cb2824b26fc63e80971872066a065c3130195043633a94e081970184065800100aa01e43e189c71a3a3b6408686c1024a2cec5308ba4824b000c082843b024a4c2c74d92f4824b000c21d9389137a044c84f930903760722089c00308764e2421980ed0afe024403a81eb21d20bdc1ef83dd2125041600193790d6e1af487d930b0b16160c048850105e20bcc25e8104821b0c4c00180cb091a01840c19535021a000c2c585870d663032086c00300c2032c0c1953500f21efc4de8bc10ca2010c0869379087651945928b3b210e4a54036410d8006123404880df1d0a46ac28082f105e612dc082c67f0a75032e06587bf138e347403c8ed90335032e02a807900c200043df89bd1d1e000c638870f0086032c08281eb26f210eca3b8c0d28ca2e2c7e98b250c422dc41148b3a820b000c38780df0d7a07b406c8b8b1fa618845b88105065e162a082c0030122140425b8dc281b3000c0a6834102f218a426285c70b1610ac04840cb8006053435c85c32a6a07ac048814902f212ec0658587024a169c98d40798002015403080d9025a01e417f8003020a1d0c0d8881f071a1ba408f85d3060a013408681690ba2005415e83e9073622cc11b40798002018437480d90eee1b043e089bf18fa01e47478119006f1c3c01b40798f8226fc66d87eb00aa036400080610dd21f044df8c7d025a1c3c35b807902250366000805500c204b417f80d8820b1ba435b93f702090436374849b089e068c082828102921d0a026c04d036d01e600180790dd21adc9fb83051b021444227810d216a108408e84b3050101e600186e9023e0d0403c80030dd21adc9fb83050382070c98495230502549c32681c5833a0d1a0e1c0030dd21adc9c48db508620f643b281a50ecd070600183411b024eb42fb41058dd21adc08f881f0bc212a40d78105229201d206cc0030ada4e24374811f00ea03b499880d90976162c2c38433029204940658d810b4e1442096c6e9023e138c421873880c3018409641bd814e575c062c0c50373000c1a08323196616cc1da8f6c836f000c1a082fb039e12a42518ee88347207c22784770a9a139c34481af25bd0136001849b103e0d0417d8689035e1d9c02685f71cd611d491f404da76e01320c3c00306820506a27930903a203345a78ad71a6e2bca06bcb5101ae2dca04bca11012d023e5968b2f051e2cda030c061011e00043df89c71a3a26f402186c11db205040e4408f8002018402a80a7028a1efc4df8cdb011e57f20a2c0030682575c9d68cb30bee043c3b4929c811f1efc4de8bc118e2010c03d89bd178206da03dc0010d8201ec59e406186260184000877700860154360808f07721f0c4de81a101ca2d148578b6c81cb2d0c06b8b56811f023c030877700861efc4de8c87178231c400086c103420bac02f8b1a811f000403080bb00c20154000877700861b043df89bd06f6023a05dc00306823fb43af881f05f61464a6f89032896094403a8091097a1c32047cb6b01ae2d22030c31300861ddc00080bb00aa01843df89bf137a31f46388bc1011e156c072855b0f7e26f45e08c71137e31f43bb86c100be2c5c5f38b2081cb2cb45f38b36811f00043608b2f00be2c62030c003000202ec3af877700860c041a08061103e0bec48187ad29be023c17b9321077e32ca047c9ed03e21c3404794570029018600086c10f7e3a3c4df89bd1a1a039463e8cdb0fde09b408c855b0156038c00b806082330dec5ad40bb80061ddc02180bb0e523e74395938901da4c2414d8118817720ec05d40578006051402b85fd271102ee021800100aa02ec3bb87ef06d6046402bc0030ebe207c2da814526160afc48190e90cc6015c23685aa82331efc00086c106f61efc4de8c71178204620a2c0030ebe16d40f7909f0b0647943868a3f13421b9c9e1918f012213a4965824c823300043608b1f00be2cd205dc00300aa00043bb86c106020d0404387bf138e34340728d1d1db201843f787eb06d60dd40cb82f9111e03344e38d1d137a31c41bd88cf15da2b441cb8b4880f72c9c02fc2cb0371015618980bb0002015402f87c1137e271c63e8cdb1a3a3b6403d80970ab609542b7840d2b15025e0a28b2e80f7000c02a80bb000201ec09686ed2b161ae421b842d03da07ac03a96250292032c3258119012e3d24967407b800600041a081a300aa04b202fc05500020234096405581760004360807b008601543e089c71a3a3b640c3805f037726f46438a6105d5061e00180bb0002119c0c386ed0d7207ac3254187937a2f0463889bf19b60004afe8ab7030d066e68680bd166a29845c64055808601ec05d8001219a1efc4de8bc1190e066c0da805505d606de0c38a6111ee421a0dac0030b82119c7798c510a820cfc36d8641290e0edc2f584c90ed632520cdc0bb0f7e26fc66d89bd000202340cd95fd0b6e08a40c3419b84e23a3c62287110eb901ee00180010682066c3e089c71a3a3b64021807b03471bb4205958a80f702ec3e089bf19b6343400086c100f61bec0a0805e80f71fac05e807a8337000c00090cd06820c0405d808d0f7e010c0bb819b0b821464012944b261617f4048858107165144230849f033f19ec33e829e8337271c68e8d0d01ca) (q (ReplayFast.packedGroup 6 0x19e09281f4800b00147f48000800b000c0028001065200ac40f82fb007a01b403386e9023e045403880750e861b4c3d381cf0eca07143b3406780da00140008329005600f428c90cd000e01ec03f87bd137e26f463e8cdb0316019c037808f067a498400b8ae680ff000c0d5819901320ed41a38e6b007e10a42308a3280df001436087770f7a26fc4de8c7d03160384072406d800600140008329005600f403c811b1fda1ef44df8cdb00a2018e7ce80ba80a3001c0318e9f030d00f60018087066602643b2846f0c7e132c70280c480570004011c055000e1ef401d800980864cfc579400580020014003c1dd067a4122002c0011fd2008c0158777000200143de89bd190e001c1dc803d067a2582003c005005600043de89bd004600243bb811b00f601440d08b6e800b00048668023005600243bb83290312007c3de89bf138a26f44bc8cdb131231c40028007067a2bc4577815115c5007e00182fb0b82007c98585fd071639aca2893091bde079c2c095930121007e001881f25ce009400f8fd1067e4e24a329308807b1ef44df89bd18fa321c0c580e316be2d5c2008b42804700047f4800300560024000832905f605cc03687bd137e26f466d8c7100de00f401187430c5251bc248874d19c6073a011c00305f6207c052812f004501be08d806680db0004194800900560624036803d00dd01ee577833d15a500f60018173103e0af415f805d0ba601d411b816907ae005423a803c80df1ef44df8cdb025e1faa036c003091a170401285830b0e10d4a32405d89461bba028c3c10f7a26fc4e289bd12f2336c4c48c71000a0542011c9bf137a336c63887ed06d6008a015c0011fd2000c004881f00020ca417d8087005605ec02080a50f7a375c3878063025e1e9c15e87610099010600190cd010e16ec1228f7b12e6010402884ef27120b84110940e8083000c2dd82451ef643344b9881f277621cc36d8def244a39ac2148ef68057021c0bf805d1275008e3d78d7f07c900260008fe900120004015802300de1ef44de8c870076058c5c4403b9a1a02b46a380bc80471ef44df89c5137a34344bc898918e2001405e8cdb170e2cd460f802280570024000802b00761ef402a804306b900ae3de89bf138a26244de8c71008100260008fe900060004004802b00d601543de89bf1a1a336c3f7836b261203343078a110179017e37b8f6480571ef44df8979000a343405e80548013000c0048001065200ac00d80af029e3bdc07887bd137e336c02d804d057a38942f3405b890e3d6a015c7bd137e27144de898918e200aa02acaed067a2b42011c0231711013600193eb068d00f6b108280801300041738b3506021ef40af88ae80030154b4c8001007a4a04004804d14b6099c0ef8107192e1efc601928f00160a444898851112221bc40188e5196e0b2c0eb89c5137a271c6778d871782347411f9087156e111c82481fb004e163c11386c103ba011407b88692426209c3be8411155e016c086404d80aa0024000804d0006017c82d862b0f8a26f46388c871e7a201202fc05f276e325c1cd8803196e1d340a5902880bf000c1a08cb3281a03d40fb82c91bc20c3a024c0a70289002602a969900020024026800100be01543df89bd190e000c09e807a8013296c0ee8009009226f482d8c711782119c55b405f80aa5a6400087bf137a31c45e0804d00be296c1338bbf047e4b5c3a681f722b2416a02fc04d00aa00f4940906b2d32000402f80c30006412481e87bf137a31c49478d31001623944e3896b190e26fc4a8897900da01ee82d8f3d268d01b62ad82270df640a418f81dd0c3a40ec0688bb9136e076c736405f8006000402680550f7e26f46438c71018605dc82d8f3d25ad00f602a8001007a04b4061404d80aa077a01ec0552d320004036903d00fe00f483581d70f8a26fc63e8f22807b1f144de8bc118e226fc3bb86c100f6017c001881f06820134323803c80f740f40eb87c5137a27146c382c1012a01ec3588a5a812b40a4638906b044e416c14280b31a9501ee0eb807b02220774078904910d2111c2fa84870b5501fe02a806d207a1ddc00081df012a01fc13385a1020d02563a2902880ff06ac061406d80aa5a64000806d0f7e26f403f81df18e232dc96b902920b60b64043822914b501fe001839b04ce0d04a068cb3042a03d44fb80cd059101ee04f8599037101b6000806d00f3207c03f406d80aa1efc4de8bc118e21ddcb4c80010d82018402fc05f14b5018600186f106823df40518519219a4e2426c80bf09c2069202ac0cb00f21efc4df8c7d19b6015403080970fde3a3c13680950f7e26fc63e855b015626f45e08c7114c201ea030c05500021efc4de8bc118e226fc66d80610ca2032c360804316762c947e98bbf059601b477786331f2e0bb42a1831a80ab000c02a80790f7e26fc66d80cb0682033c02181490fda0dac0a0414980aa01e406580610f7e033c0008b3b174a0c1c3df89c71a3a26f463889bf19b6194438c928f169e28a45798b61183e20d444888cf0292126c0dc931315ad05265b8944d01e605b2067c9bf19b631f404b87ef06d6033a030ce8f029201e43e089c71a3a26f463889bf19b6018434d8ed903062e2c7e9830716761fbc7c98c1f0c4a150c0c2418380f2032c3e081250085052603c80610196) (ReplayFast.packedGroup 6 0x1fba015c007000a268c20781a71d0500960008005000e1d6c3ac80b90c3a1a3c3f5883913aa273c4f08eff11fa3e4c4028c130bb204c442d401d8002001400380b90e3a1c6c00e89e113ce336c4b58c1f010a04b200ec005000e1c6c38e8f93100a0f5420989a313b2069c8f1401b8002003a00bc001000a001c05c8c1f24c2212a009c001000a001c05c820904060e841988a2f1ca22354726875912f2336c4f191f3253e307c7c98d0e8013000420a4007800205d2002c0010269000e01b87ea80030024064801b000200947f44001803603240008013000a000c7f48007002d000e00d8005002615ac06480011fd20eb400180070d85004e00d80c900020d2c7f48301011e046c07980550ada004c0af87bc8037001400387bf138e347476c801d00361efc4df8cdb00020d2c5d28ad716c208b43f780970fd50096000802500a2023c078809f0496353a00dc01d003600040648025000a001c36087bf137a321c3bb86e900fa047c08c802b00b2113c6c0812702ba02fc074811d028e1d0c2f0402b8dd2047c000802500a20eb4078809f2a4603a200ec0c9003602340008005000e1efc4e38d1d1db226f46438d0d069602f40298017003a00ac06e8ad7008e2dc2015c001004a07bc04985b502ba01cc01184cd0056370c04894390426031436d810a803b00143df89c71a3a3b6468680bd000e2e2a00bc02500a20eb404780f101ca02046a79383002e4e6ca79825307c60da40c6801c80a7000401286e90ada047c03a808f007600ac02980c7024a1ad472b4053804a1ba408f856d00ea00ec076808f0256113c0b58053028e02ea023caf3008e2d3a04bc13d012d01665ab8acb1ae62c6200dc7bf137a31c4000801b000e521402c862316e10166003801b0f7e26fc66d8c7d00020d2c0028ad700b22d842ad87ef0fd604f40558307012d0166064801b000e1efc4de8c71000a02745c585b50126030c0398059031d000e0038001004a014404780f100ce04340b78b61010203cc1b0938b002e0424001814d1e71024e2da80c306c1020603980230101006e000877700361a1403ec7bf138e347476c89bf19b631f4000834b0ab61fbc0718e8f238e5a2c26e80968037032400087bf138e34744de8c871db2001c5b0801b0d0a01f40498125063a26f464382c5091218ac5b7407d800203240038b610d0a046c08b401b8f7e03240038b61138e347476c87770286006c03e811797161efc4e38d1d1db2024e68680bc80fb032403e8b8b169e2b5c5ce87bf137a31c44e28cef164a3c4c14e8f9510ae22fc57980450125006e0a1800115ae43340128d0d0036039402880f1022e04a40e880cd1a6e2d3a09ec55b2d15032606480088263075446488bc825f014401e40c9800e03243de412d832e2392092cffb0d39045e05e8aec80071a640014115a6f2000a088c5bf00050436a0680028213179c001410785f6000a013c0271a7503fe87d800280a7014c00140f38c52000a078d309000503b6998800281d759c400140e5a89e000a070c30900050366242800281af39ac00140d1868e000a067d67b0005032eb1280028123024400140c5848e000a061d487000502fe182800281770e2400140b3a6ba000a058c02714f902be8708002815b512c00140a7a8ee000a051d451000502869c48002813f02bc0014097804e297204ad3210005023e672800281034c04001407f8926000a03dcfed000501be4fb800280cf32cc00140518682000a01dc0ed000500ae17e8002804b0dfc001402383da000a00bc1eb0005002606180078fc60002002c68500030014000802300ce00ec00b87bd000e26fc63e818b14c2002200bc00300023fa401280170056008c19480af000e0014199846f0c7e16cc3de9321021e033c0f684c10ba60a04a918c3d02ce4c22012c023004a000401d800500ce001c3de89bf137a31f466d8c7103163c9460f926714c2010c62689a311f22dc201dc001158e0cf457140258f7a005c0008fe9004600ac0038005137a31c40678116802f000c011800500020ca401280071fd201ec037801700a21464457806701621ef44df8c7d031626f46388cdb09ee00ea033cad9067a2bd200bc0050f7a26fc66d8c7d137a57f404b87eb24c230e4388801701c5014600183330c7e03fc0de403b8a8603cc2404025800a008c000800700ce1ef2011c003000a000419490cd000e3fa47f680230c5201cc21d803b0bfa00941b087bd137e27144de8cdb1d9a31c4028807f05fe4254082407f800614647f686290876162c04884b720e211ac6f7834727060044b0c828080a3001421d84d101a6060459d8c4d290a2e941d283a31e4a0a5c8cd84fd07e1009600185fd0b8202348d08549067e00948d58fd103d60f6ca27403b8006008c00083291fd23fb4314843b000e001402a805100fe1ef401d84c503a501fe3de800300460234000800500a201541948fe91fda18a400389bd007603ac63880a1212a05848028dff14290146001805506523fa47f686290876001c02887bd0076010c08480d90666085404d846880a304c40404023800600047f48007219a0014194807b00de1b0401180290a32512c04880710f7a26fc4de8cdb00a2010c76b80d680e3000c7f685c1004a0edc2fe838b28a211840cf8a7a80df001ca52833d108101b604d87692435)))) (q (q (ReplayFast.packedGroup 6 0x27c032401d8022004c0028001000e03043a781bf032a002430e960f10021c3c38c871713c627844f38cd71c9225444b581b317b6482400c80e70222036c091856118863d546bc8fc10bae46b451c40198026001c3a7855b069e056c058835114da0d4c34a8e72802f00040ac853f04ae3fc2009c0110002054a008c00100260044374811f001e138c3c2873880230004007800100120044091801f02b206cc06d827d00ed00460028001002e002405c801101ce00740108132802f000400380050172004c007875f0e1e006440f8035026606cc008821b003e1c6c0ac80e70012156c3f1853f04ae036c1988045238e51cc8c0893d0d3e22ac46a89e113aa009c11a9277177e30bc00b401980020014003801f001e02e438d871d02b2004407380090ab6004c3608777032a18740128027026624f48c38123003206841a589cf02c900863f586571e45007e002801f0fd62754000893d001e000400880e70012004c0d5821b238d007e00080110026003c0d5821b01ce00243608777003e048c70881a11271007e0008005000e0044009800f0356086c09981b301721c6c38e805101ce00242ad86c10eee04bc19987e3032a13dc29f8f230c3a24e449f8c7d127a02a45228c7111fa361c4b28197134636fc4cc88090bae19644478083095a06a41fc8868803b0004025801280330004002855902b214fc12b82b31a850046000800f00260a8c000863b000206cc29f80db0022056400c812304fa105200cc0110032207c00e82ff0b6a030c00980791f3a015a00ec5b509361234019909f2d261a1a008c0190026014401e807b0a3202b4048801100c60bfa008c1070026123400883b31bde01743b2846b0982148a008c01300a200f403380d7002249240ce8154803300040d981950a7e036c05c801902b2095c0048005000e0cc41d0861d1f9a278c4f08e4d19b60c346fd929f24c2307c0fd80f71096213c4648a69073900660008005000e06cc0ca853f01b602e400986c10eee014400c81230a32097c0568061012204cc1f780450036010c2b081a1017a01a47c289cf12c622a466b92610cb2402445c812101f2230451188948033004c028807b066602643b2846f1c0a02b4a2f809100320bfc7ce85e5098610bc38689ed01450066243805b098215f414040138002003c3f18001001e00040048021024618ac00981b30032039c2ad853f01821c9400e881f003e00dc09985f308a2335c01689e303ee080c40581590736043201bc0010182004c00480190042007439281230c56039c2ad853f0dee06248d3805f01c2056412b80a100ea0e8407583291d7e036a00fc0010c56156c3a687590eb609dc09985f308a2251c4a5849712a22624208834f2c6a04ea00ec01d003d0086000800f0002004c0d980090032039c2ad853f01821c94010803702f605f40ac825702660e8410180db008a0cc4517860d11aa22a499785f8806f000400280070d361ddc0ca861d2c1e0074400823104da04cc4f38375095625ac85b40218002004c0d980090032039c29f80c1004205ec0be815904ae04cc0008007000a080c1d0855b01b60cc4517900d11aa1a5c63e8cdb11c6098455a4021800e001400080c10eb61d6400987250366002400c80e70ab614fc0ca861d017a24f472691b90ade033420680ff240a1af408a81d10042056412b82031f9a428c35f968102e209d2010c0010a7e01440788ef7014212f42f286d701f500760008005000e065407386f7240a103400e91c680330004007800100261c947638009018200640918561003e00043928ec7026606cc08d80db129e056200fc001000a001c091862b0ac204cc0ca80371b9d0066000853f0012004c035814302b2095c0ca80db0002004c0d983310182080c3bb83a11fee394446c8e4d001e1d643ad8cef13c61c947c98ec7011204cc46280208027000431d8001001214fc00c81b300260004091862b018202e4073855b0d1e036c22980471dbe1154029801f112e166c4c492090721014e1d18dfd1d49011e0008005000e0304091862b0172114c2ad868f0eb21d6c00f8211117a166ca39895512ee03f420f834f23e615ea00fc0010c560b4c1688391009e3cbc09c894712a20d3a009c0010366002400c80e70ab614fc00980c101721a3c00f81590742080c80680418662036a00fc001000a001c06080b90366039c2ad86510d1e1ddc02880410266086c06d801f27da471c6e382d3127e1c6c6c38136803f000407394ed02650066000853f0026002406080b90d1e036c02381230ac218ac0d9801902b2095c1d083310ba9006600080c101724334091881f0d1e0144083807b003e04cc0528ee10e9a006400740478002004c06d853f103e030405c868f010e16d40ac825701860e840d98203145e236467789891caa003c3a68f9d020604cc052823305621ea2009c01b0fc6004a01bccd7017900aeb148800804b0004002800701723c8c00ec93d0179004e000853f001206540608777036600740ac82570026036a00ec0010366065406080db0002001400380b90a7e187434780252c1e20045ed871d0e36278c4f089e706d60dd477f8e4912a225ac072884f1d4a482436581d11192141c62d8f2b003900960008007000a14fc30e80b90eb21d6c012871d0e360074015880513c2279c66d896b01de) (q (ReplayFast.packedGroup 5 0x48c028807f00421d34b2f402180121b749ce846508c200fc06840178022053400b8011000200140098133032a05e4021861d0042039c2ad95b10062259c1b5893d17e603c2010c009001a03cc039909500a2033c21d8115003e0ccc6f781d3021a139436b401f801201cc0364017802205340088009001a05e407990950b7900363f18001000e001400980b90e2206cc29f802101ce007c099821b0086156c3f5801713aa273c3da86910d2600e42c28eff127a244431786312d2e447c2bb88570112013c05a80d5109622ec006825d0ffe0d8a00fc0010026001c002802101ce02e4021801f02ae048a00fc01300020014004802101721c4402187eb139e31c429f802502b2007c7e686f90329009600480010026001c00280e701721bec0ca861d0071008600980050002010c01081330a7e02e438881b3004a048c31585610a52161401381591f9a0e744f186910d26335c0809008804f004c000800501721c4409180271a424b5a013c0130002001405c87110736019c3f580f5229900960098001000a00440048043004214fc05c8711036601240ac801f01b6065419885b5039900860098001000a010c29f80b90e2200840ac801f032a00941928122804b00245de8c510c82433432a80d9264e02cc0da402180020024008817700a2048c01081950a3243340378071012100860008013000a001c2b0862b01721c4472f960f1072273c3aa89e111fa086496b401f8026001468b8e5e80331b0400440178002001400980b904362eca007c10f0bca0132004c001001e000400481b30fc6005a004c001001e0044000801300a2002400c8133037e0304069801d003e57a4091401f802200040098005000e03043a7813301ce00342ad80d300fe06cc77b87e307de14fc9958ce91006002c4d48543124627544eb89cf095a392476688fd0bba48248e08a6c803b014403d80ce802f000400980c102b2080c3a78041002d0066000800f002200040028013003e0564004801d01821d3c0df802101ce06cc01281230c5645dc74c802b17b6278438c87170d2e254400c40258026000400280c1003e05640d98203001211e43a7858f004a1fac74c884d13aa18bc31883a71c9206b442d40258002004400e858f018206fc0d980090042039c2ad801f08f21f8c0008013000a001c38b871902b2080c3a7853f04ae438c6dd8cb913c627841ba86951c92254445c86d1121a3baa010c0110872170408280ff212a4c2c01d858c803f00040078011000200140098009003a03043a781bf005e039c0d9801f024618ac8bb8e9917b6278c4f087190e2e39244a892090031007e008802f00a2) (ReplayFast.packedGroup 3 0x24002800d0dda023400180e6801f00040098009002e0084099801d01ce003c0918559027e010c00a874d0ed2022c07a80d0802b0004004800f0246010c31580e700a214fc0068025015e005408a876f1c090056004801100a20034057801f1bde03440869383012a0054011939b035e00fc36b83e3097a028200fc00d0136007c07980a301421b24078870d0986032a012c009002600140038559001a4cac36e800b088e150c7c18f8e801f0024028800d0666027c04d87690c7e11bc0dc8193001e1acc04a401d80120044028800d003a00a428c80af01be0412010c001000a002400686ed011a010c37d80e70ab6))) (q (ReplayFast.packedGroup 2 0x160098005000e27544f18c030016150a004c001000a0024073855b001a1bb400a812326564b5a00ac0090dd60032008c0010012004400681b3011a036c13e8123012601cc01180ff0e62029c74d81128007004c000800f02b214fc0ca80430c3a3f344f189e113ce24f466d896b0006394c09940038002) (q (ReplayFast.packedGroup 1 0x5641d082570006010c00880e70ab60024099800511fe000400c800707420014726893d0ab6003434d81b301b60cc48dc856f047e02dc20881fb0d89) (ReplayFast.packedGroup 0 0x361f8c000853f001e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  intro h32 h44 h46 h52 h53 h58 h59 h63 h64 h76 h84 h96 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3907,Z905,Z905⟩,(R u1 Z1659 1),Z2368⟩,⟨⟨(R u7 Z294 7),Z3437,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1100 70),(R Z3979 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,Z2479⟩,⟨⟨Z490,Z3632,Z490,Z490⟩,⟨Z1322,Z4052,Z1322,Z1322⟩,(R u7 Z1971 7),(R Z2696 u84 84)⟩,⟨⟨(R u7 Z697 7),Z3783,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1509 96),Z4136,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2161,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3311 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z3925,Z952,Z952⟩,Z1715,(R u63 Z2388 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,Z2551⟩,⟨⟨Z533,Z3661,Z533,Z533⟩,⟨(R (R Z1371 u89 89) u123 123),Z4070,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2004 71),(R Z2776 u53 53)⟩,⟨⟨Z735,Z3825,Z735,Z735⟩,⟨(R u63 Z1547 63),Z4155,(R u63 Z1547 63),(R u63 Z1547 63)⟩,(R Z2196 u59 59),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1031,(R Z3943 u76 76),Z1031,Z1031⟩,Z1743,Z2415⟩,⟨⟨(R u1 Z385 1),Z3546,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1212 u84 84),(R (R Z4015 u76 76) u84 84),(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1889,Z2594⟩,⟨⟨Z607,Z3713,Z607,Z607⟩,⟨(R u96 Z1402 96),Z4088,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2040,Z2800⟩,⟨⟨(R u1 Z806 1),Z3860,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1616 96),Z2260,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1067 6),Z3961,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,Z2462⟩,⟨⟨Z442,Z3589,Z442,Z442⟩,⟨Z1283,(R Z4033 u84 84),Z1283,Z1283⟩,(R u70 Z1935 70),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3757,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1453 u61 61),(R Z4118 u53 53),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2076 57),Z2835⟩,⟨⟨Z866,Z3882,Z866,Z866⟩,(R u96 Z1632 96),Z2304,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z3911,Z916,Z916⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3445,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,(R (R Z1823 u44 44) u52 52),Z2485⟩,⟨⟨Z500,Z3641,Z500,Z500⟩,⟨Z1336,Z4056,Z1336,Z1336⟩,(R u7 Z1977 7),(R u125 Z2728 125)⟩,⟨⟨(R u7 Z704 7),Z3789,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1513,Z4141,Z1513,Z1513⟩,(R (R Z2167 u105 105) u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z965,(R Z3929 u53 53),Z965,Z965⟩,Z1720,Z2393⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3508,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4001,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3670,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1375,Z4074,Z1375,Z1375⟩,Z2017,Z2782⟩,⟨⟨(R Z760 u32 32),Z3829,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u63 Z1553 63),(R Z4160 u53 53),(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2214,Z2907⟩⟩,⟨⟨⟨Z163,Z3353,Z163,Z163⟩,⟨Z1037,Z3947,Z1037,Z1037⟩,Z1748,(R Z2431 u127 127)⟩,⟨⟨(R u65 Z405 65),Z3564,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1226 57),(R Z4020 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),Z2613⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,⟨(R (R Z1425 u76 76) u84 84),Z4105,(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,Z2048,Z2804⟩,⟨⟨(R u65 Z821 65),Z3864,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1620 96),(R Z2271 u76 76),Z3096⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3412,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1074 6),Z3965,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,Z2466⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨(R Z1292 u58 58),(R Z4038 u84 84),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨(R u70 Z668 70),Z3761,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1475 u89 89),Z4123,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2083 57),Z2844⟩,⟨⟨Z878,Z3895,Z878,Z878⟩,(R u96 Z1637 96),(R u125 Z2316 125),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z3303 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3917,Z935,Z935⟩,Z1695,Z2379⟩,⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z3987,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1827,(R u57 Z2496 57)⟩,⟨⟨Z519,Z3647,Z519,Z519⟩,⟨(R Z1346 u59 59),Z4060,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨(R u71 Z720 71),Z3811,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 Z1522 96),Z4145,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2181,Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3324,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z3933,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1725,(R u63 Z2398 63)⟩,⟨⟨Z368,Z3514,Z368,Z368⟩,⟨Z1163,(R Z4005 u53 53),Z1163,Z1163⟩,(R (R Z1877 u5 5) u53 53),Z2580⟩,⟨⟨(R Z553 u44 44),Z3689,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1383,Z4080,Z1383,Z1383⟩,Z2025,Z2786⟩,⟨⟨(R u96 Z781 96),Z3835,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1563 96),(R Z2221 u123 123),Z2911⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1051 u69 69),Z3951,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2435⟩,⟨⟨Z425,Z3570,Z425,Z425⟩,⟨(R u57 Z1234 57),(R Z4024 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3733,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1431,Z4109,Z1431,Z1431⟩,Z2059,Z2812⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,(R u96 Z1624 96),(R Z2275 u76 76),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3422,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1084,(R Z3969 u53 53),Z1084,Z1084⟩,Z1794,Z2470⟩,⟨⟨(R Z469 u76 76),Z3606,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1309,(R Z4042 u84 84),Z1309,Z1309⟩,(R u70 Z1950 70),Z2679⟩,⟨⟨(R u70 Z676 70),Z3769,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1488,(R Z4127 u53 53),Z1488,Z1488⟩,(R (R Z2139 u44 44) u46 46),(R Z2856 u127 127)⟩,⟨⟨(R Z894 u84 84),Z3899,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u1 Z1644 1),Z2357,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z945 u84 84),Z3921,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1704,Z2383⟩,⟨⟨(R u71 Z312 71),Z3489,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z3993,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1837,(R Z2511 u53 53)⟩,⟨⟨(R Z525 u76 76),Z3654,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1354,Z4066,Z1354,Z1354⟩,(R u71 Z1999 71),Z2768⟩,⟨⟨(R u71 Z727 71),Z3818,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,(R (R Z2191 u44 44) u59 59),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1009,Z3939,Z1009,Z1009⟩,Z1733,Z2409⟩,⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1187 u32 32),Z4009,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1881,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z596,Z3707,Z596,Z596⟩,⟨Z1390,Z4084,Z1390,Z1390⟩,Z2035,Z2793⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1572,Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3384,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1056 u69 69),Z3957,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z433,Z3577,Z433,Z433⟩,⟨Z1272,(R Z4028 u76 76),Z1272,Z1272⟩,(R u6 Z1918 6),Z2630⟩,⟨⟨(R u6 Z638 6),Z3750,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1442,Z4114,Z1442,Z1442⟩,(R u57 Z2067 57),(R u63 Z2823 63)⟩,⟨⟨Z856,Z3878,Z856,Z856⟩,(R u96 Z1628 96),(R (R Z2299 u46 46) u61 61),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3432,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z3973,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2474⟩,⟨⟨Z478,Z3611,Z478,Z478⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4046 u84 84),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2687⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,⟨Z1500,Z4132,Z1500,Z1500⟩,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2862⟩,⟨⟨Z899,(R Z3903 u76 76),Z899,Z899⟩,(R u1 Z1653 1),Z2361,(R u125 Z3193 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3908,Z907,Z907⟩,Z1661,Z2369⟩,⟨⟨(R u7 Z295 7),Z3439,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1102 70),(R Z3980 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1820 u44 44) u52 52),Z2482⟩,⟨⟨Z493,Z3633,Z493,Z493⟩,⟨Z1328,Z4053,Z1328,Z1328⟩,(R u7 Z1973 7),(R Z2697 u84 84)⟩,⟨⟨(R u7 Z700 7),Z3784,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1510 96),Z4137,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R (R Z2164 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z954,Z3926,Z954,Z954⟩,Z1716,Z2389⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3503,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,Z2560⟩,⟨⟨Z538,Z3663,Z538,Z538⟩,⟨(R (R Z1372 u89 89) u123 123),Z4071,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2005,(R Z2777 u53 53)⟩,⟨⟨Z739,Z3826,Z739,Z739⟩,⟨(R u63 Z1549 63),Z4156,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2201,Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z3944 u76 76),Z1032,Z1032⟩,Z1744,Z2419⟩,⟨⟨Z391,Z3547,Z391,Z391⟩,⟨(R u57 Z1220 57),(R Z4016 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,Z2606⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,⟨Z1405,Z4102,Z1405,Z1405⟩,Z2042,Z2801⟩,⟨⟨(R u1 Z808 1),Z3861,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1617 96),Z2261,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3403,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),Z3962,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,Z2463⟩,⟨⟨Z443,Z3591,Z443,Z443⟩,⟨Z1286,(R Z4034 u84 84),Z1286,Z1286⟩,(R u70 Z1938 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1454 u61 61),Z4119,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2078 57),Z2836⟩,⟨⟨Z868,Z3883,Z868,Z868⟩,(R u96 Z1634 96),(R u125 Z2305 125),(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z3912,Z919,Z919⟩,(R (R Z1687 u105 105) u113 113),Z2376⟩,⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1824 u44 44) u52 52),Z2486⟩,⟨⟨Z512,Z3642,Z512,Z512⟩,⟨Z1339,Z4057,Z1339,Z1339⟩,(R u7 Z1978 7),(R u125 Z2734 125)⟩,⟨⟨(R u7 Z706 7),Z3791,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1518 96),(R Z4142 u53 53),(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R (R Z2168 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z972,(R Z3930 u53 53),Z972,Z972⟩,Z1721,(R u63 Z2394 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3509,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4002,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1857,(R Z2566 u58 58)⟩,⟨⟨(R Z550 u44 44),Z3675,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1377,Z4075,Z1377,Z1377⟩,Z2019,Z2783⟩,⟨⟨(R Z763 u32 32),Z3830,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1555 u32 32),Z4162,(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R (R Z2217 u105 105) u123 123),Z2908⟩⟩,⟨⟨⟨Z164,Z3372,Z164,Z164⟩,⟨Z1041,Z3948,Z1041,Z1041⟩,Z1749,(R Z2432 u127 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3566,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1229 57),(R Z4021 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z618,Z3721,Z618,Z618⟩,⟨Z1428,Z4106,Z1428,Z1428⟩,Z2049,Z2805⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1621 96),(R Z2272 u76 76),Z3097⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3413,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1076 6),Z3966,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,Z2467⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,⟨(R Z1293 u58 58),(R Z4039 u84 84),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨(R u70 Z670 70),Z3762,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1481,Z4124,Z1481,Z1481⟩,Z2117,Z2845⟩,⟨⟨Z880,Z3896,Z880,Z880⟩,(R u96 Z1638 96),(R u125 Z2318 125),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3918,Z937,Z937⟩,Z1696,Z2380⟩,⟨⟨(R u71 Z309 71),Z3477,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z3988,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1828,(R u57 Z2497 57)⟩,⟨⟨(R Z521 u76 76),Z3651,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1347 u59 59),Z4061,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1993 71),Z2765⟩,⟨⟨(R u71 Z721 71),Z3813,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1523 96),Z4147,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2183,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3325,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u52 52),Z3934,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1727,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z370 1),Z3515,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1170,(R Z4006 u53 53),Z1170,Z1170⟩,(R (R Z1878 u5 5) u53 53),Z2583⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,⟨Z1384,Z4081,Z1384,Z1384⟩,Z2028,Z2790⟩,⟨⟨(R Z787 u76 76),Z3837,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u96 Z1565 96),(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1053 u69 69),Z3952,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2444⟩,⟨⟨Z427,Z3572,Z427,Z427⟩,⟨(R u57 Z1235 57),(R Z4025 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨(R Z630 u69 69),Z3735,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1434,Z4110,Z1434,Z1434⟩,Z2060,Z2813⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,(R u96 Z1625 96),Z2276,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),(R Z3970 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1795,Z2471⟩,⟨⟨(R Z473 u76 76),Z3608,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1312,(R (R Z4043 u53 53) u84 84),Z1312,Z1312⟩,(R u70 Z1951 70),Z2681⟩,⟨⟨(R u70 Z677 70),Z3773,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1490,Z4128,Z1490,Z1490⟩,(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2857 u127 127)⟩,⟨⟨(R Z895 u84 84),Z3900,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u1 Z1647 1),Z2358,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3308 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u84 84),Z3922,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1705,Z2384⟩,⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z3994,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,Z2541⟩,⟨⟨Z528,Z3656,Z528,Z528⟩,⟨Z1356,Z4067,Z1356,Z1356⟩,(R u71 Z2000 71),Z2770⟩,⟨⟨(R u71 Z729 71),Z3820,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1534,Z4151,Z1534,Z1534⟩,(R (R Z2193 u44 44) u59 59),Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z3940,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1736,Z2410⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u96 Z1191 96),Z4010,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z599,Z3708,Z599,Z599⟩,⟨Z1391,(R Z4085 u53 53),Z1391,Z1391⟩,Z2036,Z2794⟩,⟨⟨(R u1 Z800 1),Z3854,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1586 u127 127),Z2254,Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z3958,Z1057,Z1057⟩,Z1772,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z434,Z3578,Z434,Z434⟩,⟨Z1275,(R Z4029 u76 76),Z1275,Z1275⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨(R u6 Z641 6),Z3752,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1445,Z4115,Z1445,Z1445⟩,(R u57 Z2070 57),(R u63 Z2824 63)⟩,⟨⟨Z858,Z3879,Z858,Z858⟩,(R u96 Z1629 96),(R (R Z2300 u46 46) u61 61),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3433,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z3974,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,Z2475⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,⟨(R (R Z1319 u89 89) u122 122),Z4048,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨(R u7 Z691 7),Z3778,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1502 u32 32),Z4133,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2154,Z2863⟩,⟨⟨Z900,(R Z3904 u76 76),Z900,Z900⟩,(R u1 Z1655 1),Z2362,(R u125 Z3194 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,Z3909,Z911,Z911⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨(R u7 Z296 7),Z3441,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1103 70),(R Z3981 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1821 u44 44),Z2483⟩,⟨⟨Z495,Z3635,Z495,Z495⟩,⟨Z1330,Z4054,Z1330,Z1330⟩,(R u7 Z1974 7),(R Z2698 u84 84)⟩,⟨⟨(R u7 Z701 7),Z3786,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 Z1511 96),Z4138,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R Z2165 u105 105),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z962,Z3927,Z962,Z962⟩,Z1717,(R u63 Z2390 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3505,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z3999,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z539,Z3665,Z539,Z539⟩,⟨(R Z1373 u123 123),(R Z4072 u53 53),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2011,Z2780⟩,⟨⟨Z746,Z3827,Z746,Z746⟩,⟨(R u63 Z1550 63),(R Z4158 u53 53),(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2203,Z2904⟩⟩,⟨⟨⟨Z161,Z3351,Z161,Z161⟩,⟨Z1034,(R Z3945 u84 84),Z1034,Z1034⟩,Z1745,Z2421⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1223 57),(R Z4017 u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,Z2607⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,⟨(R u96 Z1408 96),Z4103,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2043,Z2802⟩,⟨⟨(R u1 Z811 1),Z3862,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1618 96),Z2263,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3408,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),Z3963,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1778,Z2464⟩,⟨⟨Z446,Z3593,Z446,Z446⟩,⟨Z1290,(R Z4036 u84 84),Z1290,Z1290⟩,(R u70 Z1940 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u125 Z1469 125),Z4120,(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R u57 Z2080 57),Z2838⟩,⟨⟨Z870,Z3884,Z870,Z870⟩,(R u96 Z1635 96),(R u125 Z2310 125),(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3301,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3915,Z921,Z921⟩,Z1693,Z2377⟩,⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z3985,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1825 u44 44) u52 52),Z2487⟩,⟨⟨Z513,Z3644,Z513,Z513⟩,⟨(R Z1344 u59 59),(R Z4058 u53 53),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1979,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z714 71),Z3792,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1519 96),Z4143,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R Z2169 u122 122),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3322,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z973 u52 52),Z3931,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1722,Z2395⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3510,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3677,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1378,Z4078,Z1378,Z1378⟩,Z2022,Z2784⟩,⟨⟨(R u96 Z768 96),Z3831,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1561 96),Z4163,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2219 u105 105) u123 123),Z2909⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3373,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1043,Z3949,Z1043,Z1043⟩,Z1751,(R Z2433 u127 127)⟩,⟨⟨Z421,Z3568,Z421,Z421⟩,⟨(R u57 Z1231 57),(R Z4022 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1902 u69 69),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z619,Z3722,Z619,Z619⟩,⟨Z1429,Z4107,Z1429,Z1429⟩,Z2051,Z2806⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1622 96),(R Z2273 u76 76),Z3098⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3415,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1077 6),Z3967,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,Z2468⟩,⟨⟨Z466,Z3602,Z466,Z466⟩,⟨(R Z1294 u58 58),(R Z4040 u84 84),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1947 70),Z2676⟩,⟨⟨(R u70 Z673 70),Z3763,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1486,Z4125,Z1486,Z1486⟩,Z2126,(R Z2853 u127 127)⟩,⟨⟨Z889,Z3897,Z889,Z889⟩,(R u96 Z1639 96),(R Z2324 u105 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3305 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3919,Z939,Z939⟩,Z1698,Z2381⟩,⟨⟨(R u71 Z310 71),Z3479,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z3991,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,(R u57 Z2502 57)⟩,⟨⟨(R Z522 u76 76),Z3652,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R Z1348 u59 59),Z4063,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1994 71),Z2766⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1525,(R Z4148 u53 53),Z1525,Z1525⟩,Z2185,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u52 52),Z3935,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1730,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1176,Z4007,Z1176,Z1176⟩,Z1879,Z2586⟩,⟨⟨Z586,Z3691,Z586,Z586⟩,⟨Z1385,Z4082,Z1385,Z1385⟩,Z2033,Z2791⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,(R u96 Z1566 96),Z2250,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3380,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1054 u69 69),Z3955,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1763,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z428,Z3574,Z428,Z428⟩,⟨Z1269,(R Z4026 u76 76),Z1269,Z1269⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,⟨Z1436,Z4111,Z1436,Z1436⟩,Z2061,(R u63 Z2814 63)⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,(R u96 Z1626 96),Z2289,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z3971,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1796,Z2472⟩,⟨⟨Z474,Z3609,Z474,Z474⟩,⟨(R Z1316 u89 89),(R Z4044 u84 84),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1952,Z2684⟩,⟨⟨(R u70 Z679 70),Z3774,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1491,Z4129,Z1491,Z1491⟩,(R (R Z2141 u44 44) u58 58),(R Z2858 u127 127)⟩,⟨⟨(R Z897 u84 84),Z3901,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u1 Z1649 1),Z2359,(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z3309 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u84 84),Z3923,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1707,(R u63 Z2385 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3495,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z3995,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1842,Z2547⟩,⟨⟨Z529,Z3658,Z529,Z529⟩,⟨Z1365,Z4068,Z1365,Z1365⟩,(R u71 Z2002 71),Z2771⟩,⟨⟨(R u71 Z730 71),Z3823,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1545,(R Z4153 u53 53),Z1545,Z1545⟩,(R (R Z2194 u44 44) u59 59),Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3941,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1741,Z2412⟩,⟨⟨(R u1 Z382 1),Z3531,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u96 Z1198 96),Z4011,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3710,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1395,Z4086,Z1395,Z1395⟩,Z2038,Z2796⟩,⟨⟨(R u1 Z802 1),Z3858,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1614 96),Z2255,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1063 6),Z3959,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z437,Z3579,Z437,Z437⟩,⟨Z1277,(R Z4030 u76 76),Z1277,Z1277⟩,(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3754,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1450 u61 61),Z4116,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2072 57),(R Z2829 u53 53)⟩,⟨⟨Z860,Z3880,Z860,Z860⟩,(R u96 Z1630 96),(R (R Z2301 u46 46) u61 61),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3434,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1097 70),Z3975,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,Z2476⟩,⟨⟨Z481,Z3620,Z481,Z481⟩,⟨(R (R Z1320 u89 89) u122 122),Z4049,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2694⟩,⟨⟨(R u7 Z694 7),Z3780,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1505 u32 32),Z4134,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2156,Z2869⟩,⟨⟨Z902,(R Z3905 u84 84),Z902,Z902⟩,(R u1 Z1656 1),Z2366,(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z3910,Z913,Z913⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1105,(R Z3982 u84 84),Z1105,Z1105⟩,(R Z1822 u52 52),Z2484⟩,⟨⟨Z496,Z3639,Z496,Z496⟩,⟨Z1334,Z4055,Z1334,Z1334⟩,(R u7 Z1976 7),(R Z2699 u84 84)⟩,⟨⟨(R u7 Z703 7),Z3787,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1512,Z4140,Z1512,Z1512⟩,(R (R Z2166 u105 105) u122 122),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z3928,Z963,Z963⟩,Z1718,(R u63 Z2392 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3506,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4000,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z548,Z3666,Z548,Z548⟩,⟨(R (R Z1374 u89 89) u123 123),Z4073,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2016,Z2781⟩,⟨⟨Z752,Z3828,Z752,Z752⟩,⟨(R u63 Z1552 63),(R Z4159 u53 53),(R u63 Z1552 63),(R u63 Z1552 63)⟩,Z2205,Z2906⟩⟩,⟨⟨⟨Z162,Z3352,Z162,Z162⟩,⟨Z1035,(R Z3946 u84 84),Z1035,Z1035⟩,Z1746,(R Z2429 u127 127)⟩,⟨⟨(R u65 Z399 65),Z3563,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1225 57),(R Z4018 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,Z2610⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,⟨(R u96 Z1414 96),Z4104,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2045,Z2803⟩,⟨⟨Z814,Z3863,Z814,Z814⟩,(R u96 Z1619 96),Z2266,Z3095⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3410,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z3964,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1780,Z2465⟩,⟨⟨Z453,Z3595,Z453,Z453⟩,⟨(R Z1291 u58 58),(R Z4037 u84 84),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1941 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3760,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u125 Z1470 125),Z4121,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R u57 Z2081 57),Z2839⟩,⟨⟨Z876,Z3885,Z876,Z876⟩,(R u96 Z1636 96),(R u125 Z2312 125),(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3916,Z924,Z924⟩,Z1694,Z2378⟩,⟨⟨(R u71 Z303 71),Z3470,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z3986,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1826,(R u57 Z2490 57)⟩,⟨⟨Z516,Z3645,Z516,Z516⟩,⟨(R Z1345 u59 59),Z4059,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨(R u71 Z717 71),Z3810,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 Z1520 96),Z4144,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2170,Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z974 u52 52),Z3932,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1724,(R u63 Z2396 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3512,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4004,Z1158,Z1158⟩,(R (R Z1876 u5 5) u53 53),Z2579⟩,⟨⟨(R Z552 u44 44),Z3680,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1379,Z4079,Z1379,Z1379⟩,Z2023,Z2785⟩,⟨⟨(R u96 Z775 96),Z3833,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1562 96),Z4165,(R u96 Z1562 96),(R u96 Z1562 96)⟩,(R (R Z2220 u105 105) u123 123),Z2910⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z3950,Z1045,Z1045⟩,Z1752,(R Z2434 u127 127)⟩,⟨⟨Z424,Z3569,Z424,Z424⟩,⟨(R u57 Z1232 57),(R Z4023 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1903 u69 69),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3724,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1430,(R Z4108 u53 53),Z1430,Z1430⟩,Z2054,(R u63 Z2811 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1623 96),(R Z2274 u76 76),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1079,Z3968,Z1079,Z1079⟩,Z1789,Z2469⟩,⟨⟨(R Z468 u76 76),Z3603,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1295 u58 58),(R Z4041 u84 84),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨(R u70 Z674 70),Z3767,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1487,Z4126,Z1487,Z1487⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2854 u127 127)⟩,⟨⟨(R Z892 u84 84),Z3898,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1640,Z2356,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3306 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3920,Z942,Z942⟩,Z1701,Z2382⟩,⟨⟨(R u71 Z311 71),Z3486,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z3992,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨(R Z524 u76 76),Z3653,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1353,Z4065,Z1353,Z1353⟩,(R u71 Z1997 71),Z2767⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,Z2188,Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,Z3936,Z1004,Z1004⟩,Z1731,Z2404⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1184 u32 32),Z4008,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,⟨Z1389,Z4083,Z1389,Z1389⟩,Z2034,Z2792⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1571,Z2251,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3382,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1055 u69 69),Z3956,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1768,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z431,Z3575,Z431,Z431⟩,⟨Z1271,(R (R Z4027 u53 53) u76 76),Z1271,Z1271⟩,(R u6 Z1915 6),Z2627⟩,⟨⟨(R u6 Z635 6),Z3739,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1440,Z4113,Z1440,Z1440⟩,Z2063,(R u63 Z2815 63)⟩,⟨⟨Z854,Z3877,Z854,Z854⟩,(R u96 Z1627 96),(R (R Z2297 u46 46) u61 61),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3427,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z3972,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,Z2473⟩,⟨⟨Z477,Z3610,Z477,Z477⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4045 u84 84),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1958,Z2685⟩,⟨⟨Z682,Z3775,Z682,Z682⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,(R (R Z2142 u46 46) u58 58),Z2859⟩,⟨⟨Z898,Z3902,Z898,Z898⟩,(R u1 Z1650 1),Z2360,(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u96 Z3310 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z3924,Z950,Z950⟩,Z1710,Z2387⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨(R u71 Z1144 71),Z3996,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,Z2548⟩,⟨⟨Z532,Z3660,Z532,Z532⟩,⟨(R (R Z1370 u89 89) u123 123),Z4069,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2003 71),(R Z2775 u53 53)⟩,⟨⟨(R u71 Z732 71),Z3824,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1546,Z4154,Z1546,Z1546⟩,(R (R Z2195 u44 44) u59 59),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3942,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1742,Z2413⟩,⟨⟨(R u1 Z383 1),Z3545,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u96 Z1204 96),Z4012,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1886,(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3712,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1400 u32 32),Z4087,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2039,Z2797⟩,⟨⟨(R u1 Z804 1),Z3859,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1615 96),Z2257,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1065 6),Z3960,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1774,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z440,Z3581,Z440,Z440⟩,⟨Z1280,(R Z4032 u84 84),Z1280,Z1280⟩,(R Z1926 u46 46),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1451 u61 61),Z4117,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2074 57),Z2833⟩,⟨⟨Z863,Z3881,Z863,Z863⟩,(R u96 Z1631 96),(R Z2302 u61 61),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3436,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1099 70),Z3976,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1806,Z2478⟩,⟨⟨Z484,Z3627,Z484,Z484⟩,⟨(R Z1321 u122 122),Z4051,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),(R Z2695 u84 84)⟩,⟨⟨(R u7 Z695 7),Z3782,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1508 96),(R Z4135 u53 53),(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2158,Z2875⟩,⟨⟨Z903,(R Z3906 u84 84),Z903,Z903⟩,(R u1 Z1658 1),Z2367,(R u63 Z3231 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
