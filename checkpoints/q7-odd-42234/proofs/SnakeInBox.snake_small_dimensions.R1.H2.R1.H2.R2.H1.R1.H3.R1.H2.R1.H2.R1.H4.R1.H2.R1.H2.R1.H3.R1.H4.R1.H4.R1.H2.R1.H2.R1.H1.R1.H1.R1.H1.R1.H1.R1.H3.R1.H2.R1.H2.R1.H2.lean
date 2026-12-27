import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 119861129461846) (lf 11745435815) (lf 11745435815)) (lf 112713432342723) (lf 1876131)) (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 120410416439491) (lf 139104127639781)) (node (node (lf 18143619768341) (lf 12080701492) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 46734814781461) (lf 69827243532351)) (node (node (lf 6375596059) (lf 109962437656616) (lf 6375596059) (lf 6375596059)) (lf 139101174472861) (lf 120960977551514) (lf 3473689))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 15705342052) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 130307766132933)) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 14027432133) (lf 13503521126143398363182)) (node (node (lf 7969822190145161576584) (lf 1916935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 52232641372183) (lf 2089153)) (node (node (lf 10625612834976808796176) (lf 125356405981236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 11732696719070832476190) (lf 121510733455565) (lf 3227943))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 139654083887216) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 46732801155093) (lf 12080685108) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 14027448519) (lf 13577312605488510795824)) (node (node (lf 120409073868947) (lf 14227767313) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 119311441764505) (lf 3260675)) (node (node (lf 1368227) (lf 16644522042) (lf 1368227) (lf 1368227)) (lf 35738356162593) (lf 69825364451407) (lf 3309873))) (node (node (node (lf 9887797121271134814212) (lf 3457383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 128107132035269) (lf 9150634525732254580904)) (node (node (lf 47830433718291) (lf 15436128358) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 14027432137) (lf 8389615707)) (node (node (lf 10805813403) (lf 17046839422) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 136903761928345) (lf 3326221)) (node (node (lf 125906229436579) (lf 125357748158536) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 122610245099679) (lf 3309887)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 131955757547606) (lf 15503581351) (lf 15503581351)) (lf 125908377182403) (lf 1925315)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 1053955576194228418) (lf 139104127590573)) (node (node (lf 10330428896601853558792) (lf 13422362631) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1405154423310975000) (lf 1531270608053633044) (lf 1720444884831944766)) (node (node (lf 10805829787) (lf 125355600674856) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697964) (lf 68725718605909) (lf 3195163))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 128105521160357) (lf 139653278580836) (lf 128105521160357) (lf 128105521160357)) (lf 56630151012419) (lf 61029808136231)) (node (node (lf 3422773267) (lf 1105925) (lf 3422773267) (lf 3422773267)) (lf 91880723694654925561987088) (lf 1695823) (lf 132507192058063)) (node (node (lf 50031738724379) (lf 2031623) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 1540278906820018198) (lf 2072769)) (node (node (lf 7084274890716363292816) (lf 16644472884) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953575583) (lf 139103053766813) (lf 3408169))) (node (node (node (lf 110512261243017) (lf 3277151) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 1646665) (lf 136905372803301)) (node (node (lf 117108257235091) (lf 12885991488) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 16040714443) (lf 16175177961)) (node (node (lf 1286173) (lf 15302008932) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 136903762043081) (lf 3416479)) (node (node (lf 55528088969251) (lf 116561118134336) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238779502624) (lf 12913148743045081579550) (lf 3391797))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 7969930299079227113608) (lf 1071986469458493610)) (node (node (lf 10256777027746147745798) (lf 16107217008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101167217803412) (lf 8855378520966094717072) (lf 8255135803)) (node (node (lf 10805813397) (lf 109961363914776) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 51133398278171) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 16644636744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1663171) (lf 9371950412022486253726) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 125358956118106) (lf 31338833174565) (lf 31338833174565)) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 270353) (lf 3441021) (lf 270353) (lf 270353)) (lf 12819226795) (lf 5436448837) (lf 1957999)) (node (node (lf 101715094462613) (lf 14362001415) (lf 101715094462613) (lf 101715094462613)) (lf 12416622745) (lf 121510330671253) (lf 140203773386943)) (node (node (lf 14966579355) (lf 16644374568) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 68725718556749) (lf 3522847))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 138553901154406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217785703672605851654) (lf 1612349146650951718)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 7449747535) (lf 9372026984762366017742)) (node (node (lf 10404224882845128286226) (lf 17046683655) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550665754) (lf 122060287959238) (lf 1974465)) (node (node (lf 3422855203) (lf 109963645616186) (lf 3422855203) (lf 3422855203)) (lf 140200551866543) (lf 16980353229) (lf 3522857))) (node (node (node (lf 237585) (lf 3375461) (lf 237585) (lf 237585)) (lf 3288703013) (lf 12101424440460528091144) (lf 128108474212521)) (node (node (lf 99516339658901) (lf 14228168788) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 8781650092566125297862) (lf 1007699)) (node (node (lf 6241361947) (lf 1917073) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 16711885013) (lf 3547567)) (node (node (lf 55528894308389) (lf 126456722931776) (lf 55528894308389) (lf 55528894308389)) (lf 12953559201) (lf 14967070879) (lf 3522869))) (node (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 1663051) (lf 62129722662957)) (node (node (lf 10671562903) (lf 16912523388) (lf 10671562903) (lf 10671562903)) (lf 12819161239) (lf 5704933395) (lf 1711436586065690684)) (node (node (lf 14832607389) (lf 126454038577176) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 104576584825607806998102042) (lf 3227925)) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 1826977) (lf 3359043)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 10920688686960707141640) (lf 16644784218) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670172895966150788) (lf 1603340847750348836)) (node (node (lf 1319057) (lf 3359103) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 7315497029) (lf 69826572574799)) (node (node (lf 119307280490633) (lf 15301640199) (lf 119307280490633) (lf 119307280490633)) (lf 12416524441) (lf 120960574849172) (lf 17114800369)) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 14832853205) (lf 3178789))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 16913350780) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 15503777959)) (node (node (lf 46730922074131) (lf 10201636888) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497287824) (lf 6375989319) (lf 1974385)) (node (node (lf 120409073885339) (lf 12080021521) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 122060220711062) (lf 3195139)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751483038) (lf 1826911) (lf 3309867))) (node (node (node (lf 368645) (lf 3539301) (lf 368645) (lf 368645)) (lf 7315234853) (lf 114912455614661) (lf 136904835670185)) (node (node (lf 6641530511650192507012) (lf 14630821978) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608782356) (lf 12396576851988690042896) (lf 16712016089)) (node (node (lf 4093878293) (lf 2031761) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 136903762026649) (lf 3195149)) (node (node (lf 88255274414894044026257412) (lf 138551351017536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5033746499) (lf 17114587343) (lf 3391803))) (node (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (lf 7449485359) (lf 1486237360290627659) (lf 68726792429613)) (node (node (lf 14429642899) (lf 10201653272) (lf 14429642899) (lf 14429642899)) (lf 104465954029718) (lf 6107586627) (lf 16980484285)) (node (node (lf 4228128799) (lf 138548666662936) (lf 4228128799) (lf 4228128799)) (lf 106115557138605) (lf 122610245001371) (lf 3277079)) (node (node (lf 10846892702916925472774) (lf 131955623329876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55531042054213) (lf 999920078052524192) (lf 3490115))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 125358687682646) (lf 15503532199) (lf 15503532199)) (lf 117111478853827) (lf 1925351)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 13745439023113) (lf 12483354682) (lf 13745439023113) (lf 13745439023113)) (lf 31339638497305) (lf 51132995510293) (lf 69826438225983)) (node (node (lf 4228112407) (lf 116559507521576) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 122060489179290) (lf 3490073))) (node (node (node (lf 73733) (lf 3244369) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 131956697071716) (lf 128105521160359) (lf 128105521160359)) (lf 47834058006599) (lf 128108474179749)) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (lf 62125695672361) (lf 14832738501) (lf 132507192090855)) (node (node (lf 7969822190145161560200) (lf 1917063) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 1540282755446358086) (lf 2072825)) (node (node (lf 10805829785) (lf 126455917625396) (lf 10805829785) (lf 10805829785)) (lf 12953575611) (lf 139103053766869) (lf 3260711))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 16913465468) (lf 129205167055019) (lf 129205167055019)) (lf 7896134315035445444742) (lf 136904835915977)) (node (node (lf 46732801187861) (lf 12482723845) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 14966989007) (lf 1657386792661942320)) (node (node (lf 837756402579759250) (lf 14362001425) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 14564384969) (lf 3285391)) (node (node (lf 1400995) (lf 138550948364346) (lf 1400995) (lf 1400995)) (lf 35738221944865) (lf 69825364451359) (lf 3227955))) (node (node (node (lf 1286277) (lf 3506535) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 128107668906181) (lf 130307900137643)) (node (node (lf 47830836387863) (lf 1916933) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 132505178579145) (lf 8389615675)) (node (node (lf 10537361557) (lf 92369177608216) (lf 10537361557) (lf 10537361557)) (lf 68723839311901) (lf 9150562459341049888920) (lf 3162383)) (node (node (lf 99517413531813) (lf 126457259802696) (lf 99517413531813) (lf 99517413531813)) (lf 1614019) (lf 140202699612367) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375433) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 16644751446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747322053) (lf 1925283)) (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 5167996997) (lf 9298240007368016167116)) (node (node (lf 10330428900450345598984) (lf 13422878792) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1405158271937216536) (lf 12544200348022960848916) (lf 14093884496544365527102)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697948) (lf 51133398294557) (lf 3277083))) (node (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (node (lf 128105521225897) (lf 15705358438) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 196819964190790)) (node (node (lf 5570256915) (lf 1089543) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 5436465227) (lf 132507192058031)) (node (node (lf 50029859659795) (lf 2031751) (lf 50029859659795) (lf 50029859659795)) (lf 9150449853405299277976) (lf 1540282755446259734) (lf 2040049)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 12819325103) (lf 14832804045) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 99516339626131) (lf 13422362629) (lf 99516339626131) (lf 99516339626131)) (lf 33538930286643) (lf 14966972615) (lf 16175145169)) (node (node (lf 2214830107) (lf 15435874321) (lf 2214830107) (lf 2214830107)) (lf 35738222026797) (lf 119311441666201) (lf 3449251)) (node (node (lf 55528894275619) (lf 117660629778496) (lf 55528894275619) (lf 55528894275619)) (lf 11806208975238511067168) (lf 14967070935) (lf 3424565))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 10256777031044682629126) (lf 2031621) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103366241058964) (lf 5839167571) (lf 2072701)) (node (node (lf 12684894365) (lf 116558433779736) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 104576584825608357357961290) (lf 3293455)) (node (node (lf 8412490009117514285188) (lf 138551887888456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1613893) (lf 1827037) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 126458467762266) (lf 31339370061861) (lf 31339370061861)) (lf 7822338331541218279556) (lf 195720318328900)) (node (node (lf 401425) (lf 3473789) (lf 401425) (lf 401425)) (lf 16040452267) (lf 6241787981) (lf 69826572574823)) (node (node (lf 101715094462601) (lf 14362402902) (lf 101715094462601) (lf 101715094462601)) (lf 16711622837) (lf 120960776315076) (lf 140203706269886)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 68725718556701) (lf 3178785))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113812943986883) (lf 15638257863)) (node (node (lf 84672462880915) (lf 1089553) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 5302214727) (lf 9372026984762366017710)) (node (node (lf 10404368998033204142098) (lf 17046757502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550600218) (lf 122060287959190) (lf 1144052860462170304)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 16980353181) (lf 3162411))) (node (node (node (lf 368657) (lf 3391845) (lf 368657) (lf 368657)) (lf 4094042157) (lf 1477220814650114056) (lf 136905372803273)) (node (node (lf 117108525703317) (lf 14362001413) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 1712209) (lf 1007667)) (node (node (lf 2214830101) (lf 16107044881) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 14564368537) (lf 3383707)) (node (node (lf 55528894341157) (lf 15705047104) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 14967038159) (lf 3178809))) (node (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (lf 1433647) (lf 50032947060803) (lf 68727060930637)) (node (node (lf 14429659287) (lf 17046683653) (lf 14429659287) (lf 14429659287)) (lf 12752191654) (lf 6107619411) (lf 1711436586065559612)) (node (node (lf 1302559) (lf 15704719384) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 122610379350219) (lf 3277077)) (node (node (lf 56627600613411) (lf 125358553464916) (lf 56627600613411) (lf 56627600613411)) (lf 55531042021443) (lf 1810649) (lf 3391811)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 138553095848026) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670172896167501956) (lf 15638241477)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 7315628109) (lf 69826572574767)) (node (node (lf 119309428007061) (lf 15301927012) (lf 119309428007061) (lf 119309428007061)) (lf 16711622825) (lf 990910679573102740) (lf 2089209)) (node (node (lf 35736342749209) (lf 109963242962996) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705583) (lf 14832853197) (lf 3227941))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 17047568510) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 46732801122323) (lf 11274616837) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827363070096) (lf 7449731143) (lf 62129856946225)) (node (node (lf 102815008776339) (lf 12080783412) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 14564384981) (lf 3219847)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 52232909938767) (lf 3457327))) (node (node (node (lf 368669) (lf 3359079) (lf 368669) (lf 368669)) (lf 7315365933) (lf 128106595147973) (lf 9150666052579048063176)) (node (node (lf 7822122132367603810436) (lf 15301640197) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363446580124630417428) (lf 12396716465226540220432) (lf 16712016057)) (node (node (lf 6241361941) (lf 16912449553) (lf 6241361941) (lf 6241361941)) (lf 35738221977645) (lf 16711885001) (lf 3244301)) (node (node (lf 95119098552483) (lf 139650862661696) (lf 95119098552483) (lf 95119098552483)) (lf 5570617411) (lf 17114587295) (lf 3440955))) (node (node (node (lf 647199) (lf 3391859) (lf 647199) (lf 647199)) (lf 3154468903) (lf 120410416455883) (lf 13429734148748914294828)) (node (node (lf 14429708439) (lf 11274616839) (lf 14429708439) (lf 14429708439)) (lf 12752044182) (lf 6107586579) (lf 16980353213)) (node (node (lf 6375612447) (lf 139648178307096) (lf 6375612447) (lf 6375612447)) (lf 106115557138589) (lf 122060556427466) (lf 3375385)) (node (node (lf 10847144907794593103878) (lf 16644735060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042086981) (lf 1892581) (lf 3178821))))) (node (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 126458199326806) (lf 11745419427) (lf 11745419427)) (lf 117111747289283) (lf 1892547)) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 129207314768067) (lf 139104127639725)) (node (node (lf 31337759301653) (lf 12885426183) (lf 31337759301653) (lf 31337759301653)) (lf 35737953443865) (lf 1531274456545771588) (lf 1720444884832075870)) (node (node (lf 6375858207) (lf 117659019165736) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 1810525) (lf 3522841))) (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 16644866148) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 15906480325) (lf 132507192090831)) (node (node (lf 1269787) (lf 16107044871) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 12617996332616565440534) (lf 16980582593)) (node (node (lf 10805813401) (lf 15704948788) (lf 10805813401) (lf 10805813401)) (lf 106115691405487) (lf 121510733455517) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 17047683198) (lf 129205167022243) (lf 129205167022243)) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 83418980732527781374738436) (lf 12483338298) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840787) (lf 13893198023) (lf 1657386792527724592)) (node (node (lf 981871590655615122) (lf 14630469649) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 16711885015) (lf 3293443)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 11806208975238779568176) (lf 69825364418639) (lf 3277107))) (node (node (node (lf 1417349) (lf 3539303) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 128106595131529) (lf 16040943819)) (node (node (lf 47830836371475) (lf 1917061) (lf 47830836371475) (lf 47830836371475)) (lf 103366442524836) (lf 16174948557) (lf 8523833435)) (node (node (lf 12684861595) (lf 98966247473176) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 1794139) (lf 3211535)) (node (node (lf 125906229469349) (lf 15705112648) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 140202699612319) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 138552827412566) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 1053968771944300706)) (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 6241755211) (lf 9298240007368016167084)) (node (node (lf 10330428900450345582600) (lf 14227767303) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12953526453) (lf 1531274456545656852) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 15704850472) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 68725718605901) (lf 3522845))) (node (node (node (lf 1220741) (lf 3473749) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 196819964190758)) (node (node (lf 10134659219) (lf 1106053) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 5436465223) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 16912449543) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 12617996332616565440534) (lf 16712081601)) (node (node (lf 2617548835) (lf 139650057355316) (lf 2617548835) (lf 2617548835)) (lf 12819325087) (lf 16980353237) (lf 3457321))) (node (node (node (lf 7379382255801213173892) (lf 3342687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020251173) (lf 1477224663142154308) (lf 136904835899593)) (node (node (lf 117108525670547) (lf 13422862408) (lf 117108525670547) (lf 117108525670547)) (lf 31339638579237) (lf 16040714439) (lf 16175145137)) (node (node (lf 1946378261) (lf 15436226662) (lf 1946378261) (lf 1946378261)) (lf 35738222026781) (lf 136903762043033) (lf 3482023)) (node (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (lf 11806208974138999439392) (lf 14967070927) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 3375473) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 10268893331) (lf 2031749) (lf 10268893331) (lf 10268893331)) (lf 846777897163456660) (lf 6107603027) (lf 68726792364093)) (node (node (lf 12684861589) (lf 117657945423896) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 104576584825608357357961242) (lf 3326223)) (node (node (lf 8412526037914533249156) (lf 139651399532616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 42336097181763) (lf 1827033) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 15705260122) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412634141899923931268) (lf 195720318328868)) (node (node (lf 663569) (lf 3506557) (lf 663569) (lf 663569)) (lf 12819226791) (lf 7315529805) (lf 62129856897103)) (node (node (lf 88520954912905) (lf 14630469639) (lf 88520954912905) (lf 88520954912905)) (lf 12953526425) (lf 120960776315028) (lf 17114833145)) (node (node (lf 14966579351) (lf 139649252048936) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 12839352759550854397980) (lf 3211553))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 16108044400) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118210990497987) (lf 15638257831)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 6375989323) (lf 9372026984762365821102)) (node (node (lf 120407194837147) (lf 10200743953) (lf 120407194837147) (lf 120407194837147)) (lf 94905178115550791936065562) (lf 118761685827734) (lf 3162371)) (node (node (lf 3422871587) (lf 117660227125306) (lf 3422871587) (lf 3422871587)) (lf 17114325167) (lf 139103053717709) (lf 3195179))) (node (node (node (lf 630801) (lf 3424613) (lf 630801) (lf 630801)) (lf 7315267629) (lf 1477224663142154248) (lf 136905372803241)) (node (node (lf 117110136316053) (lf 14362386518) (lf 117110136316053) (lf 117110136316053)) (lf 31339638464533) (lf 62127843434569) (lf 679987)) (node (node (lf 4093911069) (lf 16107315312) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 136903762026697) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 131954281152576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 17114587351) (lf 3211577))) (node (node (node (lf 385031) (lf 3482023) (lf 385031) (lf 385031)) (lf 3288719399) (lf 50033081278531) (lf 68727060930605)) (node (node (lf 10671546515) (lf 17046741118) (lf 10671546515) (lf 10671546515)) (lf 12752191638) (lf 5839151171) (lf 1711436585126035516)) (node (node (lf 2214846491) (lf 131951596797976) (lf 2214846491) (lf 2214846491)) (lf 139100906021037) (lf 122610379350171) (lf 3162391)) (node (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 1810641) (lf 3424579)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 139652607492186) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1630279) (lf 15638241445)) (node (node (lf 1712273) (lf 3408255) (lf 1712273) (lf 1712273)) (lf 35737416622121) (lf 13758980293) (lf 69826438291535)) (node (node (lf 7969822190145161576596) (lf 15435874311) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622809) (lf 1761367) (lf 17114800321)) (node (node (lf 35736342732825) (lf 116560312827956) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705567) (lf 16980353243) (lf 3309861))) (node (node (node (lf 1237127) (lf 3539287) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 16644964464) (lf 129204227498147) (lf 129204227498147)) (lf 118211393151171) (lf 136904835916005)) (node (node (lf 29139004497941) (lf 11275378728) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 7449862223) (lf 1657386792662171728)) (node (node (lf 120407194820755) (lf 12885426193) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 119311441764553) (lf 3227907)) (node (node (lf 1351843) (lf 15704997946) (lf 1351843) (lf 1351843)) (lf 35738356260913) (lf 69825364451415) (lf 3178801))) (node (node (node (lf 630813) (lf 3408231) (lf 630813) (lf 630813)) (lf 11879686315) (lf 114912455614601) (lf 9150666052579048063144)) (node (node (lf 7822230220957885309060) (lf 15301910628) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464594523139899412) (lf 114912858317001) (lf 136904768684216)) (node (node (lf 6241624093) (lf 16912621692) (lf 6241624093) (lf 6241624093)) (lf 35738221977629) (lf 14564270233) (lf 3260685)) (node (node (lf 99517145063587) (lf 116561655005256) (lf 99517145063587) (lf 99517145063587)) (lf 11880072519325024026691) (lf 122610245099727) (lf 3522875))) (node (node (node (lf 647215) (lf 3424627) (lf 647215) (lf 647215)) (lf 4228243499) (lf 120410282221763) (lf 132507057873101)) (node (node (lf 7895918115861830975622) (lf 11275395112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 1744981) (lf 139104060407996)) (node (node (lf 2080595991) (lf 98967321215016) (lf 2080595991) (lf 2080595991)) (lf 139101174472885) (lf 122060556427418) (lf 3408153)) (node (node (lf 96218610196643) (lf 138552693194836) (lf 96218610196643) (lf 96218610196643)) (lf 97926090784102505085681668) (lf 1925349) (lf 3195205))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 15705227350) (lf 15503515811) (lf 15503515811)) (lf 125907840311491) (lf 1892515)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 91277957943850287122169894) (lf 981897982156300482) (lf 139104127590605)) (node (node (lf 18143619768329) (lf 12886007872) (lf 18143619768329) (lf 18143619768329)) (lf 1405158271937314840) (lf 1531274456545771540) (lf 1720444884832075838)) (node (node (lf 86441664369572614550798358) (lf 119858042454056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 51133398294605) (lf 3162395))) (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 138553766936676) (lf 128104984289445) (lf 128104984289445)) (lf 56630687899719) (lf 1892455)) (node (node (lf 3422740499) (lf 57349) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 8707854109071898132676) (lf 132507192090799)) (node (node (lf 50029859676187) (lf 16107233392) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184537) (lf 1540282755446358038) (lf 2072817)) (node (node (lf 12953329817) (lf 131953475846196) (lf 12953329817) (lf 12953329817)) (lf 12953575599) (lf 139103053766861) (lf 3375401))) (node (node (node (lf 79791760533807327459983364) (lf 3342685) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 99516071190675) (lf 12885426181) (lf 99516071190675) (lf 99516071190675)) (lf 11289668610479358230546) (lf 14966972619) (lf 16175194345)) (node (node (lf 981886983952629915) (lf 15301640209) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 14564384921) (lf 3350935)) (node (node (lf 29139809902627) (lf 109964048269376) (lf 29139809902627) (lf 29139809902627)) (lf 11806208975238779568160) (lf 69825364418591) (lf 3375413))) (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 8560262142083443769540) (lf 15772246187)) (node (node (lf 10256524826167014998022) (lf 16107044869) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103366442524820) (lf 16174948553) (lf 8523833403)) (node (node (lf 14832345243) (lf 105563317338136) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 52233044189211) (lf 3244303)) (node (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (lf 1630403) (lf 140202699579599) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 139652339056726) (lf 26940786663461) (lf 26940786663461)) (lf 125908377215173) (lf 1876069)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (lf 11745452199) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 88520954929301) (lf 14228185172) (lf 88520954929301) (lf 88520954929301)) (lf 12416622761) (lf 119311307415701) (lf 14093884496544365527102)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 68725718605853) (lf 3490079))) (node (node (node (lf 1351813) (lf 3490133) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 16644882534) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98530627489893313900199942) (lf 196819494158374)) (node (node (lf 10403094675) (lf 139269) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 6376005711) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550665770) (lf 122609976533143) (lf 2040001)) (node (node (lf 2885984291) (lf 105565599039546) (lf 2885984291) (lf 2885984291)) (lf 17114325179) (lf 14832803997) (lf 3506473))) (node (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234859) (lf 12101424440460528091144) (lf 136904835899561)) (node (node (lf 117110136283283) (lf 14227767301) (lf 117110136283283) (lf 117110136283283)) (lf 31339638579221) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 4093878299) (lf 1916945) (lf 4093878299) (lf 4093878299)) (lf 68723839311931) (lf 14564368585) (lf 3514795)) (node (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (lf 12953575585) (lf 17114587355) (lf 3506485))) (node (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (lf 15906349229) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 118207768879251) (lf 16912449541) (lf 118207768879251) (lf 118207768879251)) (lf 12819308711) (lf 5704933443) (lf 1711436586065690716)) (node (node (lf 14832345237) (lf 125354526933016) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 104576584816600607743361050) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 117661971955796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734143692867) (lf 1827025) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 131956025983066) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412670170696942895236) (lf 195719848296484)) (node (node (lf 1187977) (lf 3539325) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 6241755205) (lf 62129856897071)) (node (node (lf 101715631349909) (lf 14630838362) (lf 101715631349909) (lf 101715631349909)) (lf 16711688377) (lf 118761551593620) (lf 2089213)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 69823350956079) (lf 12839492372788972978204) (lf 3277089))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 1342097980676988962) (lf 2031850) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 118211393167559) (lf 16040911047)) (node (node (lf 29138736029715) (lf 10200743941) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 7449731147) (lf 9372026984762097385646)) (node (node (lf 120407060603027) (lf 11274616849) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124557991190806554) (lf 999917878962077846) (lf 3187075)) (node (node (lf 3422904355) (lf 119859250413626) (lf 3422904355) (lf 3422904355)) (lf 17114325151) (lf 139103053717661) (lf 3244331))) (node (node (node (lf 237573) (lf 3457381) (lf 237573) (lf 237573)) (lf 4094009381) (lf 1477224663142137864) (lf 132506789159081)) (node (node (lf 117110136348821) (lf 14630469637) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 62127843418185) (lf 203417839091762)) (node (node (lf 6241394717) (lf 2031633) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 119311307448473) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 16644571200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 14967038111) (lf 3359035))) (node (node (node (lf 647175) (lf 3539313) (lf 647175) (lf 647175)) (lf 4228259887) (lf 1486230763086635074) (lf 68726792429645)) (node (node (lf 118208171532435) (lf 10200743943) (lf 118208171532435) (lf 118208171532435)) (lf 12349390998) (lf 5839151123) (lf 16980484317)) (node (node (lf 2214846487) (lf 16644243480) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 121510733373595) (lf 3227927)) (node (node (lf 56628003266595) (lf 15705210964) (lf 56628003266595) (lf 56628003266595)) (lf 55530505183301) (lf 1810593) (lf 3457347)))) (node (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218129416) (lf 126459138850916) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47833655337027) (lf 15906676933)) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 14832738507) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 15436144742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703145) (lf 52232641470535) (lf 2089201)) (node (node (lf 10625473221738958618640) (lf 117659824472116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11732417495893935505438) (lf 14832853149) (lf 3211559))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 138554572243056) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 132506789404873)) (node (node (lf 46731190542357) (lf 12080021509) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 14027448523) (lf 1657386792662171696)) (node (node (lf 120409073901723) (lf 13422362641) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 136903762043093) (lf 3252619)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 35738356228145) (lf 52232909938719) (lf 3211569))) (node (node (node (lf 630829) (lf 3424615) (lf 630829) (lf 630829)) (lf 11611234469) (lf 128107668906183) (lf 8855486620552901755048)) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 14027448521) (lf 8523849851)) (node (node (lf 85837127663781805736280084) (lf 17046683665) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 16711884953) (lf 3293453)) (node (node (lf 99517413499043) (lf 117661166649416) (lf 99517413499043) (lf 99517413499043)) (lf 13356277955) (lf 140202699612375) (lf 3277119))) (node (node (node (lf 9961593105864873607174) (lf 3473779) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 1253401) (lf 12080021511) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 51132995624981) (lf 2089087)) (node (node (lf 4228112411) (lf 105564391079976) (lf 4228112411) (lf 4228112411)) (lf 139101174472877) (lf 999920078253801626) (lf 3424537)) (node (node (lf 11342766243) (lf 139652204838996) (lf 11342766243) (lf 11342766243)) (lf 97926681115943859833552900) (lf 1876163) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe44288368783226c4194057962a2b4402b87ad01be009c011873f0e561db447388bb054e087c3d383c10ea6232c44c86431596237a3d6c003116e0c943d5c55f0db91e8e0f88a888ef7009c011821a80af2c5402b8ad084370a9c10f405791a6000c45b83250a9a1b7406f8001114e03a456d8a890eea0e440f887370f26015a0bbca8310a1015e0018057115e009c011876d1176086c3d487ab0e921d2c42987e90ef6239c15383cb02ee067a3bdc6490c711db6327864511b6237c5958b351595000e00188ea873f01fc1cf876910d21f7a3a7c4270c5512c625784b08e8f213410ac07f0e8e1db2001ca9b0006037c3a782148eef0d54198474f8eee1d3c56d8a89162a0e4418288bb0406237c38d855111e6233c5658a6915c51d3e3a78777962e22fa3a7c2fd0dba2a243a688bb060a2c523a6c02900462c0432288cb1522237a1e1c85b1136202a10ac0df042a000a1e0c02900461e9c3d787530e9e226440987090a42114a10ac02700461cbc391872b0e36231c47788e711e61ddc1e088bf15b62a24189877b072207c42a888cf15c22b8c1a383c3105220b417287490e9a1ea442b821515fa22ea1e0c027004a008c1af82df15be1f241c883c10e921ea417a82fb063607c4575477b8e3623cc39588e70e4623bc014802700462b6c54483130dba0e440f88ae51176086c53c87a911be1d2431e885316411dde39188ef0e5e231c0128023021a1df43bf87810e921d2c3a688290fd21eb43bd88bf163e1dda3bdc35f16251dde013802315b62a24189839103e21b741e3834704360b9411088ba80072a6c00146399656236a001c8d301be000c2a286388e7f0e4456d4639962a22c44548301060a22fc45d8adb1512080429a85330996065c04640eb87be1112001c8d30a8a2c54568800303060e4446980df115e0004453839701d62b6c17a877705f622fc18d873f03e222ec3b38b3100fe1d4c59988991672237c31c853480072c54469854515a2234c06f8003119e235c413875311322ccc384474386261b72001c8d301be22c445480250046000c00088a714fe14d42dc84cb167e1dec08681770bd6175c289808d07be09cc222862701d62b24563877911762a5c3a188c30f4607ec543477b95e21dea59fc5b90052009c38488990ea62144391872b0bd623bc4738513081e2c8259ec3730df92cee0a083448f631d443d84b398d3a1c12563c8b1115208245634b37910a1eaa59acaa110a12b1e563808c966716e42994b31804e009401187a70f8e08541de82de965f2c943794b2d95622a02595c029004e185a592ca4d0f952a4659284271522218a594ca4d10552c9e349862a964b07c4101865911be232c591c4270c5d2c8646d866d0c312c7e2a88b1d95c6233a58dc6930c592c661d182f4962f0c0458ac72f118d2c4e01380250046043416f8b1195161df2587c295011929a65348898961b10743154b0b95161f9a258c4b10e092a2e44787c891af2a2c46b8b098b9614ca583c88f10a51e0e4278782960b1a4c3834b038816144a3c3c8870f0d2c0632c8aa495ff1c2425e87068f1322243c44afd804e079446d8afb8cda185257ccaf10f8d2bde463872f11d52bd629184bb0e092bce34c870495e31d4c44c870895df1c8c4774aed8b9a120c2bf4aeb842a22ea574c37306812b7e013802506be0b7c3e387c915be1f2a570c71b11e61cac473802700462b8457188cf0aa21b7457288bb04360a9c573c7ad078a1d343f54ae58e3623cc101865911be232c5658427114221843174ae38052009456e4ae1904e20a44158adf8ea61d243a588990fce224438383c50d761bc256ec4eb0a112b6e18982f495b30d3c3794ad78e9a1eb256ac5dd0906160a569c4050a251a26344806c95a31c6c4794acf911e2232564c31b15992a1e1968027004a008c1dd871b159222fc15e82db0f921d243d48a8704292b262a28a8906260bd41048ac894f3009c0118acb043629e444c4acd84060bda545c029004a2a2a565c72b0e0e1a4c4734ac987722b1e2eb8532958b14ec2ea853295870c6c17b4ac18b6601b255fc5990af91f463a887d0957b1d4c44c870686ff0dfc0364abb861e0bda55cc509156f1d3c4174ab58e92214c30b4ab38c2e2ac62848aaf90ae21d44164aad905e2aae42787ce9553223c4144aa79542202a552c3230db92a8e53987cc9543226c44c4a9f8bbe14e254ec4250c552a6e38d872311e61b7c47747a191061e8254cc32f0faf1d4c3eb4a9785f622c445483ad0756023254ac027004a0b6a549ca8f0f5d2a462298a8f8e9e204a546c42d0a4612f43154807906e221444f47659106201a39dc07f0eca1cec3da8236951713b42844a8986260bda543c2a70e56239a542c2bd06aa0b5a541c89b10b52a061fc861686f30de40364a7f8a7e14ca53ec4cd052e023253dc85b14f3226c3d3486190ea218253bc1410af929d61d7834094e71d3442b4a7187f21412537ca69106529b61d7871294d702ec2834a698ea6209a530c00b03a629822d3c5a700d9299e3b2875980c21cec3ac47358e6a002a532c0c314c7002c530c0610e6a221c3ab4a5f8d0a1a0c0364a5d8906296e2f1857a94b30da41a04a578cda29561af86f094a710ec2984a51801601fc39c88890ec9293e3b2807e949b1d2c4484a4b81e614d2524c0d50a2d) (q (ReplayFast.packedGroup 6 0x22143c747f7911e21ea3c8c88f0f211fd644788408fb3223c3ec47c391361f0a3b5c89b0ed51fbe44d883e830f1fbc0c3415f8fde057a3eec7ef0fb91e163f787848f1b213c3c64761909e1d823f9c84f10851fc6427883a87bb21d41ee428790ea0a1a36bc8810dad1f1643e86d68f8721e436b47bb90fe1b5a1eec7f707b91e463f983dc8f1f1fd41ee478d8ff20f723b5c7f107b90b1e3e282c68ed31f0c16342878f760a1a0c3c791030d1d863c7818682bf1e340af407f8ed601fa3aec76900fd01863b080608eb71d6c03047458eba0182005c74500151d063a0800a8e7b1cf4005470b8dce1c2a156c09305590aae04982aa834302440d0419f8122067a062c02501890aa604982a883b3009c0ec41d5804e07520ebc02703ad039e01a80e683f300dc0fc41fb806e07ea217c039085d10c601c843087fb00a41fe44d9812a1362023c023008d136e04a84da8f5b1b7c52a476d8c9a2b2212ec25f1729026e04d825c81d7010407544e980621eb2223c0310ed9111602084468887010422144178082111215dc031082d013e01d804e813b027427440d9805a036206dc02d01b50ae604d82b88353026c15d4099813206a2025c03b0095013601d804c94fb010453e40fd807a03f2209c0310825037601680dc856f026c15b420b807e082a20cc031083110560188414883700c420d41ef805e07ba0f5c02f03d507b601781ec83d300bc0f44b63893a2d8a1c5c03107152ec632786dc84bb097415b4baf80d60e3a5d6c8990e0d2eae22586bc975301242364ba78a8614c2331c6630b012e9616b87cb910a1f2a5d1c4f30ea527c62de89f0974306441a04b9f8cfa19fc0364b9d847e0cfa3b1c76300fd0ffe22a845707aa0ffa05ec0bd06ce0b625cdc15b05b11d7e030884b0ebd2e662de84f30a452e5e36f86f08e731ce400547ff91061ffa3fec8890ff920de44288370a4d2e560dd81ee9727226435f488d868e223c44686f09723097c19f4b8f8d221c4a5c6c28f06892e2e122833e97130fac30b4b878bbe1c4a5c2c41d09a611a25c1c72f13f52bc6336868c90b72bc442d4b818cb21b725bfc4f313e12df6269846c8d1b1afc3788acf10dd1a2e345806b0d19200e443880296f7080c1794b79840e0bea5bbc06900ce1a3a5bac5c70e112b063698b490e0d16de1538395078916d62db85b500d916c62d88ac096e701a4035838696e30ba4172816d01b52dbe4de834f13a521ee43d86d6961f00fc5874b6d875e0bea5b5c02d0062145a5b4c4ed14e12d9e29f851496cb07445b28ade8ec7221c3b14b6595460b5a5b1c3e109112d8631581770c252a4636b8a910a452d7e01680310a312d7615e82d696b714145accaaf0c2d2d5e36f86ee96ab0a9c3624b5387220be25a8c66d07f21bbc5948504905722144154b4f89d61f22290c52108a9215644288548eff22143bf4b49969222825a6c30110222244442882b0f960b6436a850695fb1b7c3368b2715fa1bba5a5c891101f22144074a538a7a294a5a4c8610c552d1e3338344968b19b44144b4387f214325a0c427167f148c3158b3590c220e2599cac70e092cc61c882f295572284361887390ea21ca417c82f15560b62590c3950e0d2c7e3498427163b1d4c38247678ece01fa58bc07f0ed221a43bc80e68fdb006c0a087ec96271b8c1aa86f295b31b8c56c4afd9506222a44cc89915e3226c4364aef81aa048a575c0e90de52b96074870495c31ec410f4adf83a2185256ec20f0d7d2b463358612959710ec321854908d92b262a486dc958f227c42fc88510bd25464518ab70a0925364a6860312a12a6e2fe8950952f006400d860c952320d4447887a94df13ac21383f90a4629bc2824a8783a20b7a53cc2a7043929a615386be94cf1a443674a4d89d6141246bc31b0701232e27585068fdb12242c147518ea21fb2461ca4d10a922ee18982e491630fdc30948af89ea1cd2454c4ef09e2298a453c00b0f3e1ce64448738912b299c03f486b817a0b6242bc0c115b9214e0f8862c8eaf1d5c030484d89d620ce060850690530fe430947379562184a39ac7370e69205e21385229027225455b850690230d7c37947df81820b623e4c3f90c262abc28246a180fe1a843b5884b10d51c2e1ca870a8f5f221c40b438b87c2127420c43898716019c1c44381840608ca1bfc38106fd1eb625184128f57151450147758ab615144ef476d894610622d4c303008a04322d3c5a90b4d1d361be82e68e971ebc3e4474990ea204231cc1e305d1015e2e984370a6d00064758a9b0001000e349874e8003015c475800100062c5417f88bb0c9e195446d88e7165621543a5889114ae2bba183c0e90ddd000e17e80030f5622da074caa11115000645f805711d6000458a82fd0f5a1b6400188b701be22c445480270046008454481f10e56239c07488bb054e08643d487491052214c31c804f023e035458e40e98db21d32000c05700060004453876d01d20c1c3ba88870fa51db646988eb00ae0bf445f87ad0db2000c45b80df116222a401380230042000445380e915121dd40f887370fa60c24106872b11ce0a9c10c87a90e92214c31c804f024217c429946398c9a18e202bc8eb00ae22fc06f876d0e5e1c8c395871b118e23bc47388f315be0e4417a47af911e1ea23b6c003063a22da3a9c8070a45) (ReplayFast.packedGroup 6 0x1a6c3ae8a4f0f2e31340d084d70a42042a645c703176e135c35e849917c1322617f89d6990b3214494895713ae2f2c1a48c878fd21f9c3f287cb0fb22a843c08b5d18270cc4609832e97930d245e44c85872a275a641c54f1903166460c4bcb93ae0d245e54c7f8e52290a555c69b053e2aaa63ec3570cea1bc256ecb1b0cda2b7430a4aab95561c1a073c0e70a4d31ee0f9862c98f3144c63bc3e1093a1052440c8810eb131d620f852298e7109c2264c7189da141227ac41f09e931be2d18514987b30f40cf41cd857a16142b38b67066202d40e64c6d8f960b62635c0c307ea2eda634c5910b260a8c5db4c678ac2220a5cdc75f0f720d5415e8b9a98cb0d5437387c70fa22a8444b870516261bc434c85910b2619d45db4c6387360e743738c2c98272bfc38381c7030209fc39d4c0d893a1602601c2bd11161f5c197827f066222443e58c5d0eba293c3c58c1309e2300c09981c71819318618187de98bf2c9416c4c2d97c630ca5cdca85185a2e6a5a4c69d084a2d2459c44f589ea148a151c2a30cea1afa62ec025004e0b7262dc0930d8531661e0880a98af18f436e4c5581be2fb2629c4eb0a4522262b0888898a315843218c4f863a1b72626c30310d61e043ac4c4b872a2eee1a48bba98930e543844c4792361602610c617144d0d4615e8351184131162aa8c18988713142444c3f987e15ea246c56d091a15c2620c04508a530fe0c88580987b1d743cb4c3b840a0bca60ec163015e03621a9c2bd06a52e6e60e83348d031a0437e435386a62e6a61cc49b0eb121ae15e835310d530de5e78976800b001411b4c3586ae1bc4127832e98670e741cd8a4e986319e4440493b9276004c00b8015108511ce239856a98571f646154c2f81d21c22052c17d014a04ca616c17f182d30ae050833504fb09f411b4c29857a0d5458986f109362a643a5815102b60cc40e6c2d90f961f6a05ec2bd06aa2c4c378849b039a1d2c0ab815b017a2c44086474b8b2a1d1442241cd839a1e0412a874b043d309e00a8818984b005443a4a99857a2a62126c1af049a08da611c8c30de130860e682dc983f17f45124c1d838e08da60dc51513f5115e22b893e8f071f3c3c181089833103c28944098812144a60bc2bd0f020b643a280a1182b1e2c0994c13857a30463e2889098170af41aa8c0f15fe227c44e87cb159e1f645f4878116260cc42c88c0b0f0e1d5a607c2bd06aa1d743b1878b181e2c4c37885910b261d5c54cc781049e2a643e34c0f857a224444587cb0fae302c1984c0d81860b72605c2bd17d20b6405d813294d713c45354c0990c21eea57ac5c515e9301e2e28753167130164d386931345300e27784f10e7130060df8246972b0e745ca4bff8a9a2f3a5fec4eb141d2fee103844117c92fe62a58bce97ef09e4141821697eb02ec2844bf387f218625f8c69313a12fbe4e78bd70c921a4c4ea48e58bfa23925f6c4eb0a4d2fae27587c497d30af41a98be781860b625f2c017002600fa5f1c7890f6a08dc19a80a102652f86022845697bf074430c4bdd898e2d8a5edc331178b1f744524781857a2f12280c2db0a02185a3a4c7490f012a8e55182da97b313bc278873497af273c31e89d097ab03cc08e44fb89f61cf25e9c94b123a22525e8c541179f03cc2994bcd83ea07cc5284bcb93222eec51e4bc9854e0f125e3c0f305e92f161a88bc3839a0b5a0fdc21f043a06b40fd4bc189f613e40968a50977f201c3824bbd8ea222925ddc2a705fe0f125dcc7f7113a1c125dbc39d073622525dac12f14c52ece15e87f6926724cc0984b9587362c5a564c7f7113926de1fd8504903711dc39e881a92671e24527492f8ff211da443c349110d08e611c86689257130c265846c86f7035c1bd82e6924f1b8c4de4923808200f429a491f8dc2285248dc1910285242e4858a34922f00bc01682e892271b8c36f89c4921f100c2344097837a0b92027c097009d242e3368a20920f26444e089a911e22892481c6090c16007a480c51702de144a47ec0f905e923e637086e3136d22b600c88ac91e30d54371866d116a2c9437848d980d2050a45ac1d1150922b6067889b85d20b9c13581ea8ae7121423f8573082a144a447c5551113190c36e4887857a0bfc0e882d6910b1554441c64d0db922060e78614803f23a400f487f91aa220243ec8d110fd21ee464887c90f323c443d487591da21e2434c8f510e9213e47288689097233442748439182212a420c8b9108520fe47088409077237441f4819917a20ea3f1c8c510310a2646c87e2811b22d4046403b805600ea12ec02f04b9026e144809a809f00ac027404b8056012a026c02b0099011e0478033008d0236456808c802f005c0464015802a0232009c0130119007e493801e9103244c00f487f921e007a43ec907003d21ee497801e90f324ac00f48759266007a434c923003d213e485801e9097240400f484391f2007a420c91f003d20fe48d801e907723f400f48199206007a3f1c917003d020e041801e8103020400f40418082007a01fc03f003d00ee01d801e810b021400f403d807a007a030c7e300c101fe425807e8017212c005475d90d21d723a2c8690e891d0643487408ed3220c3b4473d91061cf23cdc8830f351dc644187708ff3222440c47b591121ed23d9c8870f651f1644287c48f1f))) (q (q (ReplayFast.packedGroup 6 0xaf42de87dd141622442a3853b0f9625dc63089fa87db0c544ab892911d60d5437382bd0e92224444587cb0fae2a844228a8505b20cc43448aff13f6071c0c083ed149d1d2618a8957125223ac1aa86e7057a2c4c61485930b2221143e38c6110d625dc2e3854714150c564ab892911d61c0c3a48315060625dc2ae85470aa627a450589fb0b8a32ec4488893105621cc1518c69149a31ac4654749872a0e6c1ce8957125223ac2e085bd18661d8c50587930a86151c29d89e912ee27ec3a48b2519750c564ab892906aa0af418a889111161f2c3eb8a8505b21e040e3890713f631845f489770a8e282c2e28c62920f14ec55587798b8a282a18ac395073a255c49488eb06aa1b9c15e8b130de231f433983151976164c2e2874514161e5c2a18547034227a44bb85958182318458885a8862b255c47589fb0a9e154c4f48977008a02f2097c5b9025e0c5418189770b2a16f43bc4595947a0c0c4bb8957125216e41aa86e7057a28645e78a0b0b8e17142ca888b0fae2a841988707024a300c55f89fa8b2b2864644830312ee069c4ab892911d60d543738b130de231f42c286730cda17e45128a3709a616542c9875919490c560978a3d12ae24a447583550dce0af418a85c10b861f74448888b0f961f5c5508a850f020cbc34481c70e751f762e185c106aa1b9c15e8b1318fa159c2c6858f06621d643ee8a4f114a1a2218aca3d12ae24a44758355057a286418a889111161f2c42282d913f602d46514315947a255c49488eb06aa1b9c15e8b130de230a43398593108a1f943e38bcb05b2318405a8977034e21ac2e38315141521ae1aa86e7057a302c60b8bdb0d1121161aa86e7057a1f5c55083310d122bfc0c08c0e825f16e4097830312ee2f3c50585bd147a0c0c4bb88451116224c439839513ae069c38185b90dce0af450c8bcf141621ac27587c290d727ec2cc85f909a621ac512866d0d7921ae2ca8a36908b255c49488eb06aa1b9c58986f118fa19b451b8845144a16141ca89d712ae24a447585b90b2a32dc2e28779979e282a097ca3d12ae24a447583550dce0af41968907025e1f1c3e887d7112e2c4c3788c7d0ce61de4422ca190b8232e23bcca370b0a0e544eb839b12ae24a447688eb0b721b9c2ca8593196e1d5c2e287b314162c24298857b0afa03e41f28125007a0cd40d582368b2b27ec60d857d190230740d3886a825f0e544eb870312ae24a42dc8355057a2a1416c81c7016a04bc449888b10e616542e085bd1866282c42289fb18c21de2422c95711d62f444bb8517189a103c33989e909ae1af22cac7d7057a0b6405a8781072a275c1cd839d12ae24a43738a19194627ec6308be912ee069c18a8a0b0b8a30b2097c78112ae24a447585b906aa1b9c15e8b130de20d4c3398745176e21142e085c50b2a282c6308c3681cf31fc1aa86e7057a32340738a3d11d6255c5a58709113e227459b87cb0e7e2b3c3ec8b130de231f419783310ce605443ab8787025e0c0c4bb85470aa6282c4fd8c1f014b02945f64b4b92ae24a44758caf060625dc2ae85470aa627a450589fb106f13ac1a8889f113a1cfc5678523084632ea1a8cc6509d61b9c382869906a232ec05d8891172a20da555c39b073a255c49486e718660fb63b38957125223ac1aa854f0aa627a44bb80b7189a1cf433984d707da1bc45a58be08ef32f544bb40e798fe0d543738a3d01ce32fc3bc412f82a20af41aa8c5d0dce2a1416c81c712ae1d643ab874510421ecc3b9823700f201f414f8aab04f6305c26c821d0b1201140974cbf872232bc17e830314162f1c4bb4cbd8f4200cc0fd40e798fe28f41aa86e7195e0c0c4bb81a701ce1de6384889d159e1de260fc4f30f89039e1aa86e701ce1f4444b87798de2047651b866d183d039e1cd839d195e0c0c4ab892911d60d5437382bd023a27ec2758cbd113e2274450873f159e1f644398b1318fa32ec2c985910d321d143af878b0ef21ee40738589197e0b72073c4eb0176039a65fc2bd038e084c11b86c3066a12b4052852c997b13ac37382bd0e0a1a646088cbb8dce2c4c63e8cb686a31b9c15e8351197632de2c98591176d0476657830312ee255c49488eb05fa0d5437382bd196e28642798ac909e61b9c3828699197a02d408e80df0a4e20d45678b1318fa32e265ec6e7057a0d4465c8cbb98222c4a65cc58d0b1e2eda65bcca3016a0b740e88cb5944a32ce2fe8a369963222c3f7856a995f0cb451b85fd120d321e3e287da825f04bc09480c497ab069c18ac31517a931fe63f8c870e46264a656c509193f2adc36b47df86021f7a643cc7f0dce0af464f872f0e4624b44ad8a3f13b20e541a482ff190d32ae1ca8bc89953116c653c3df082932963738a4f18662aaa651c5990a291d26060830317d231340d084d707ea16a43a48be08e8f1d1c2e44c9f98fe327c3918a3f13b2322e17f8c8a9943217c3a74c9f8e5e31fa64ec7050d2628aa63fcc7f1321326e40f84d89933175c2e98be4990f321c5e44c9794e61eea62dc09518b51a26373839b0d361c1a343c6870d11325654787ce992716b428a4c9189b2323e0308824990b0fec3378bde98ff1b9c15e8c7f19123214646cc89147a275c645c6e7072a2f245de870890d7154c2cc857b0bf2120c23f809c8a4321ac02287810dce171c2e28c8b0e0e) (ReplayFast.packedGroup 6 0xd461bd837884ff1944024846a839b005400b803c834f069c09141c78b822ce2097c73113ad042e01680310a3503ae29a84cb01d5039e2298908817b0254047845680f716f4501407789da15b203ac0ad01b1008e63f8001131e008c373807506aa227456786f10cda26242fe898c80eb1c1c349898d0c06262a011c39512fe1cbc4c840058d32108c58e400198fe0af4073802300ea09fc03b855f0aa215142ad8005116e0c0c0004005857a0d5408586e7000a0c0c47b896b12da0fb42e385bd1555001615e835502161b9c03d83ed000a224444587cb0fae2a8463083310e0e23dc4b681810b7a300a002c355057a2c4c00285890b22164c3e38c6111ee25b42e3886a80f70af41aa810b121a02f40e384ae80ef01dc17f8b15169601dc17e82ff00f60d5437382bd162204bc448888b0fae2a84198870715fe060460184ed0f8904be03b82ff16220bf4181807b0b721b9c15e8b1318fa16442c98759025e171c2e284eb120d01ee58a8b4b16220d5437381c7113a1c1c1a8807a838f0d5437382bd159e1f6458986f118fa1f74198867300fb05443a5407b8e5e2fbc36e407788e6073429083550dce0af403b81c7039a148400287c700f5001658985930dce31f42c8875f0f720d542c482bd0fae2a84422832f0d12001203dc1cd1626164c3738c7d0a4216443a2884906aa162403b82bd05b213fc03d8c1710d617241988039006a1f6c39f852880f71b9c0c08c87066101de373807b00ee01f42e08c0a839b148423981cc8a430af454a8a8b162a12be3f38caa88e723c4373894708e617ec4a544738d262eb462d41cd86aa1b9c15e8473039a071e448888b112e1f2c3eb8aa10ea22a143c0832f06621a2465581c7030208dc3dc8b1100fd07361aa86e7162630a42de87dd121a073448844738dce170457f80e918510fb62e284b9095e1dd44b6804518c2325422a40bd857a0d5408586e712d624344f789dd0b7a011405e88911126222c3bf87cb101e21cc5508520825f04bc3978bcf139509fe03a83550dce09fc1a8c1d10cda1bc4448831590aa185213fc72f072a273c109c5fd13a5084639789cc825f1cbc4b340a596ce29fc0568bd101b101d6011831512a6239c4928075025e0d5437382bd014a0d5437382bd16261bc42c8859315321d7c3ac88670cf622d43e387d715420cbc198870715fe060413f8a4e80eb04bc4a9892506aa1b9c15e8075014b224444587cb0fae2a845428781182501d64fc895311ce0d543738b13185216f40e68a0880470d5437382bd0422157c2a885450ab6084c08580230e12227c44e87cb0e7e2b3c3ec8c5d16261bc463e832f066219cc0a887450f1601d4181896b12da16240524075857a0d5462e81510ebe1ee43ad8a8505b2071c050823700f201d460b873d0b1215a44f78c7513b9008e15e83550216008c18188f7116e25ac4b6883712d1008e15e83550216322c00080231122222c3e58aa10342318447b835112d9068639789c88217024449a89410b2a24fa011c6e706aa1bc43398c7d162623c43a4810b07d90006012802300022a543c188b682172c4c2c483550dce1bc463e87490ce60e7464587450f9a1e5c01a803311ee24440d08bed02160ffe3c2883c87db1b9c4b5890d119e27743ad8bb7008a1ffc34c84d50e0a2a9c1ff421386aa1b9c15e897513f2282463084eb0f861f1a108c3550dce0af41f68c8b04221c2444f889d0f962b3c3ec8c5d16261bc463e83310ce605445a587571622084c2398bd90f8911ce3e581c705ba13fc3e24213991605445a586e7057a084c3a5421187da0844373888b15421c14349847319162c945cac66d0e7722441cdc85515bd0846239839b19160d5437382bd16261bc463e86730cda2c4458a8b4b0422163c65c875f0d321ee43828b25113e227442f87d918f608dc19a82138ad21f12108cc8b0dce0d54378866d16962c54588867318fa2c4c239839b073a1cec2c98cb718ca1d143af878b0f721b9c34c8705114221cc44e87d9113e217c64582bd164a31ec11b8335026602ec16e8211042618c425686c28e77322c5a58b1516221b9c15e874b02b6054459286930e0a227c44e87cb10be1f6416e8c7b066a2e5439d4b2585fa2c925cac21304220bf464586e70d321c1444f88a110be21cc36184ad0c622c9636e872f17ad11ce1cd839d19160d5437382bd16222c545a58b251122222c3e587d70fde2a8454282d90f021c140e38699149e1ed411b8335029a02843ac8be30e7216345e0847296971cbc49e4b258dce0d543788673162631f46458b1516220e6c15e8749176e1d6c3af86990f721c1444f889d0f961f6454282d91736071c615873d09f21f12588c72f12091f361aa8b130dce1bc463e87490ce60e6c65b8c650d322e6c5e287048e930e6c1ce86e7057a0d4c0a887cd0f8e2b5c3eb8aa1066a1c1434986990d761d2411b87b90f6e32f403f4749838e06cc10b43ed86aa1b9c15e88e712a60c54384889f113a2b3c3ec8b130de230d419883ed025f0bfc09743ed82a2126c3af88670f9622d433d4315872a04be39789d481cf31fc1aa86e701ce28f4475892912ae04bc18a874907da0c0c4bb85470aa6282c4fd85c70b8a2aae555888b18062af2555c4eb0dce0af45898c7d0b2616443ac8907949e2b243444749862a255c49488eb06aa)) (q (ReplayFast.packedGroup 6 0x149a0d3c4b109b5042e008800f001a21d4008800f001a2b74007800d0022245c42188c90e3623d4395801f0dbe239446e8011001e00340c2866d14ae23844488c5d15290236008800d001e21d2032c399112900be37285bd0e1100b6008800f001a00bc43e887505fa0044007800d122e210c016884106060c0445e887b18ba0ad441f801f11ca2374008800f001a1c9438e8879030a23d2016c02d0056156409185f7021500be03288910e7e217c476808d005e0bf4008800f001a0bc463288f5117a30ac62e8659107e1c64466408d801e003400882fd00ca224447689171086222c550885f10820c0c18088bd10f6317415a871d107e007c15488f480cb0bf4008800f001a23b448b8843011a217444e806511ea069c4208303060222f443d8c5d056a20fc00f82a996361a4c0f882a905e61b9c1d187e2834f019447a808d10ba20d447682f1005f069c007800d00220bf448b8843005a00ac46482ff005e22f2178c00f001a004417e891710860bd417980df01e607c446a81a711920bfc45e8c5d107e31a458d865511d10196007800d00220bf4476891710860ea446482ff060222f445c8c5d107e019461587190cb2212a032c02d005600be1788065005600bc11682310caa30da38cc2f505e6037c07981f111aa13ac213884487531c74476408d801e003400888ed011a23d454c800f001a004417e891710860bfc45e8c610e310236007800d00220bf44768917108600b4015802f1556023446482ff060222f445c8c6104620bc6178855f023d0236555800f001a004417e88ed122e210c03183a3074e0ea44628143011a1c9443c8b130b0a16244278aed05112aae007800d00220bf4476891710862aac6318818955723b417e88e511ba0044007800d16f6318441f872b003e2aac0c2872510f131a6275803100560044007800d0a521074213884b0ab611aa615c2fd0e331c646154c6585fa003c0068011122e210c631c2ff060621ec0d388b898c3239446e8011001a003c58386550cb2007c4668b4515b93176015802f06f319141bc4c4d89d614a20bdc17902f61c2261bc28d056d30ce0798547161130be14a820a911b18b419f888d10b930b6153835f0d1930ae38e8aaa98530f143788c1b959e1f9a60bc6e30de1304e10582fa981f0bcc17d80f30655302e3cf81f897df0a045f74c03836a06b416b4bef84ea0f125f4c3ef14c52f9e1f9850497c7162437086f297c313b42c4850697870d6c5e14bdb868e0d025ebc5410a2d2f561218344897312e43154bcb8fce2b3c4084bc184860ec41a24bad8dbe16242de8c2f15f92eae1af83c4973709241a14b6b86ba2f9a211c5c50846148a5a5c6450db92cd6008800f001a0d7c56e4b2b8ca62caa0d3c55f034d2cc662f86f0856b195415a4b2b806200ac273854308dd2c9643e83278a7e2daa0d3c327034d2c862c886ee834f00b401581a6963b09ec3b14b158a7214f420b4155879605541e2415d8922124c526415382b20f1c0ab8153119505660ae8159119500162e2800496231b9c5904afd8dbe204215ac02b005e0ad411a4af797b21e640ea4add8e4621e2555c065005600bc118823505160ada553c1d1150120be417850c95331c7443d4a9587362062530c6df0d261a32483c72b11d10ffe1ff810891e31b642fc48b78aa22daa45ac66d003d22061fd83f314c521ae26385808deb19e41b086f490cf14ec28a485b864a212606a82e6908b14a441ecb350c5d20de329846e8fff10ac2168a508ffb0e0c1c2806c8fbb04e42c047cd89d6030441785088f070f7c222478184c60d0a130c34104c20d123a4c1890bf119ee5348651960e21ba2e4c4d9110220822cac363033a0f322b9cca30b3230742be85730b01147e1898a8905e602b41d680fc895f0fe42768497992e184a1fbc2bf0f890dee0e58a6085532c6c38381f11661095e1b286790de1094e15f87f6830b1b7c336869305521c1c3828185095e094c3158b6115fa217442f8029092e2c1c56788710c2a1bc462d86bd0d7e057412b875709620ef43b18b111251094e34986df05521c1c25783910e0a19b401c825309720fdc438886f10aa217c56786150c262cac58d86ef0de20f540f8849702ba095c1bd85c9100a10bc28f85948b93125c0f881ad07221ff439c83fd09e216563e2895705a224e4290c31305e50dee01c837a87ef1b7c34982a90e0a12e412980390e0e12bc0c2866d18b61af43b1881f07ee184c53988930dde124c26c43f78972124426c42a98d261b7c336889f113a228442a885f159e21cc30a861316562c6c56e86ef0de2316c35f8257035a125c13a815d0eb21d7c3df879d05521eb40ea42538d261b7c33682530e0a227c450885510e62eac3094253884e1a4c36f85210d261b7c33683f70d7e094c595885114e62a8444987070de20ef457b43f780721a4c36f866d10e221bc4368855159e2a8430a861316561bbc378870704ae0fdc0ae84af06f71d641bd45218cda316c4a1887110de21545678613168a1bbc1f589410b0a135e29d851284a700e434986df0cda1af435f84d70896184c4288a731542224c38386ef0de212bc1bd815d04a61d62257c6930cda0a0413b8b1b10b61afa239c3550b12115e16c8aad0a0d0fb63028607109d0dee25c8185149d0de6101831b046102de05b82c105b1) (ReplayFast.packedGroup 6 0x18a647a862898fb00fc01e82fa87370e6c4c54001841a0002239c4ed08e51ace47a816300d91ac6358808b0d65172604a85c88063009c01847ff80721ffa239c2bd08e5008e1648022986b1b8c61a4bd391be2f4a624c6e71891023617f808c97870bfc5e14c758dc631f25f2c6e317c9071e37281c6980314ec6494aed851e300246ac4c515d9187e30f88d487db180c1f64c7388d613042374c6b91ea00540098017107d21ee47a80150026005c43d401181620042587c8f5161d18a600a862898d30c746334c6585e60e443834c63803207841bf4c619552293262ecb630af530de079831105ed30ce00c80d898570dfc4aa80191191304e37183551661303e0ff822c97f70354190c32105d12fde18782e497cb0d543784bdb8ab22f3619486dc837706ec0f54b0d961a11a25cfc5570a292e360ff82f284ef0f1c1e6827705552dc600c81b906fd2d7e0d68614914f229c0fc4b3580360362595caeb0e0d2c960dc81ea95eb19c43ab4aed87ca105a56ec4f30b7a205a0c1c7090306149a564c363156f164c37943f58b220fd42824ab18c7a313a1a8c2a106a12aae33a82a50d7d2a9e06082de9537038c2e3852695330f045508af484370114182821a952b2ca45f04a5f8b1231c24b0c6e3069e1bc24aec4850af5256615383cc91eb23d44ac495585d202b41bf494d87ce105a4a4c3e70889088e17d822305e924ce0cd83c6924705041a148e18cda2384309491789d62d02483cc1b078d23d647a872b12a923d654d8949129a1c8c38d895d030a2582476c3e3083123a60a0858091cb2b1c38348e194e6224c37748dd87c6105246ac3e305e11d062798ac9005d0b1e3a082c691a3035428a478388da1e0c23748cd86e60cfa464c2f7185e0bd2462c2e511830dbc1b8806c917b1abc38948b98c8a2a9245bc6ef0de619cc1ac875691670c8c192804a8fe71fcc45144fb8a7e144a27cc4f909f522ae2b8856b02fe0544499486b90aa185a421c677116121063838aff02f609e452748378052009c30c481990d615f23fec16d01b11f8e1fc873686a30a9444a400d801a0d423e7c00d0ff91df60068c98839b00340e64687801a1a1a392c00d17f518a60068be4810700340414081801a020201ec00d007902160068084807f003401f45b5801a248a020c00d008116c600685b48b4f00342d843a9801a2e7a1bfc00d16e10dee006837e864f00342d3406d801a01b2186c00d14bd0bc6252841485131b942de870484b7099c15b421790ea003401f803d1511042e006803f007a0c3417b40638b8e0e64386403187f60fcc1bd402d83ea2fdc316400f8182003a010c0fb05e900460c680fc801f0fe45588aa6801b00844708011001e0034301884e8043042c008800f001a008418d887480570d6c0e982de80430044007800d00620a24010887d116e21d2010c8e511ba0044007800d10320ea4464810b005a00ac01088590fa223b4189831d108621040e882f080570ea4464810b005a0044007800d0f5223b4189831d10862104060825a8043239446e8011001e003440c810b0042074439240218022003400783271082239446e806311aa13cc40c83a91192042c01688b31156008430b8a8107e6212c47683130ab6210c01580c109a6139c12d801f106a217443782a7151a123c10b86c3179a18a40708528891f038c2474187825a0e4c0c3448f8b7e2fb2193c011001e0034247810a80630044007800d02160c9c4688031091f0c7443a40318022003c006810b117a00c215ac613091e11e2018c011001a003c420806311aa20641d488c9021600b447288dd10860cac060825b101a0ad4425855b00610ad621383f9188100c601683a911920044007800d1032210c42080c104b621bc406810b0656018c46a88e511ba0ad400f82a70056134c36186c50d2619b447a871510f100ae018802b0db611ba15ac03100560ad441b43278b322d7a031c011001e0034085802d0752018c3e788f50b9630cc45e8011001a003c42088191192210c19583270a8a234429985310182037c20e825b0efa21740848b27008a23a4595884a84b7239446e81d1160e2a2c56f861705be0b6c12d835d11711f3e008800f001a1c6c43a46e98be615f2031c011001e003440c828900c623141d488c90dd2233446046e98dd2239446e8011001e003444382bd0f8e1f0c47684ed164902361a482bd16c9018e0068011001e0a2447288dd10320ea4464810b005a018c1c883af11ea233442181d1011a185442c88ed0fa20c74193884111a20bc60608b3505bd0236007800d0022210c372881907522324085802d011a0c74193884111a20304178889d0e0e1a4c48342f189da239446e81d1116600845838aa915161fdc30b850705be12641f9858b06b60bc2392c8bd1181018e00680630c4e1c940a28011001e0a2408588cd10861f8c3e78ab711da0c74193884111a203045f08adc919b0034008800f021622f618988748fc70044007800d1032042c01688e511ba0b240e887e3063a0c9c42088d101822f6c16f48b991ca2374459802109320fcc178c2f10ead1f8e1d48627001e303c5c6820a8e4b003c04380fb18251c6607d82fa8963061400f43a98e5e23b2154c4f30551042e476872f02150bc6455802105820afc39a42b591ca237426984e7119a0fe463942a98b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x10f40204c5d9ace14522f1cd7119ba178c1dc8c5d0bda34bc6b38ca298bb022c62e4d6d816203f26a0c89312c2275a2f1c2b91a5e063c6a085e3076a35b26a0cd711a5e063c6b3857b093a0f846a04d738b9a35b26b8c2b9146e0f8c15d86430c1935be1f1808291b3005c00988d9083135b600b8d6b8026213a6b4c1651931359e0578d58924f249c51c4d6592161bc26a7c8c312c1311e0c28a3c88b71184250841a876301a4035838c874b116c1ef82ba857318043058c470572337400a83b11a5e0ce437e8b630af616e41d2839107d628dc6b08d491a9e195451c890b14761c2444f889d10aa2b3c30986f11ac7273c1af89a09ac31b6c04b4c478572337400a8601188d357615389ce988f182c0438c47003a006469781431ab201a46a0cd550829311e3008c47057200741c582bb1aba35026afc90b147135760cb8d029a83182c6a0857f027e00541d88607146e194c51d8a21147228ac6a6c185146935266a48d4c988f007400c861b08320e2c0348c470af5356e48986e7138535366a68a469aaf2a8464e8a3a94b7065c0c7857e85730ae452d8d5708c6022400c88190a2a35660b181429aaf180404482b9003a006420a806902862062591ca0f14662c8c4f64d5588c614526a8c2bd0eed296e3008a5a879f0f3c2fc4d4793f213ac5044d3f89d6281a1bdc37b0df9296e15c80890716006400e841900d2050c2e6857e8573180440c83390dfa0ae400e839107d6351c3298415093a182c52d857b0b7235440e28a3b1a9a354c42a8d3e9aa315ec2dc860b10320ce437e8d509aa7227c3844d518caa0e4436d82e51a9f28ec6a68709113e21545108617134a07444c64d4d8dbe28e269fc61714410ae6300860710320ce437e83af07d60ae42dc860b1a7e28e2682c3231a0934fe4858d49146a28ec69f8c9c88f70c8c17242b99a8e206419c8139067a00742bd847b082a01b432c81bd011609c41d182b89a9728b421389e69a7f227c42a8d3e9a931b7c51d4d478c1628da6a2c5cd0af5350e4b98a0710ae27da6a0c57f06721bf269fc613144134f61bb806c907f1a4c1f6883e9a77021461244b1896220ea66cc8c119b134e60c9818d068934de5188589142534d621384eb089a2a3c36b4d3382462ec40274d318a6a14cc265894c9a3b005468e4c8d950229ac2868c8d0a0934be40c8b630b0134b6526850509da28023f0c2c50f8515062a088d087431f841d04bd781aa2f5a5dac129176934ae1db85db0e2534a601f82fa9a4f14f466b4901876a0edc00b40d98a2e240406c4d2584020be2691c5ed0bd6144a670c3b504023382239c0c1135e11cc4ec443f887e0102690c017109d1c661db87189a3f0d7c1e34d1b9a36065c26782971a3b004c00b88689a37133c0cb829700291aae07c85388d531aa43558c948f371e6c3ad4d19854e1a3268bc43f0882004c0204d15802e004c00a887e856f08cc1188265056d05be1878c8a82d305a40b78ceb01b505a60b480db00da1044289416980d205a468a416b871a01a40b581711a2b02742fc4d138c0e181401e437f86fe036c03381ea99c713042214c398aa633ac28a48418ba2338a366c6cd0d9209c212ac57d0af604e423f806c82af0d7c36f87e91122227c5d583c70f5a204412a884102ae30e2585c3c516160b5a688c31d0636012a687c53f0a6134361ba8b9c9a1719642aa8d0986361b72683c33706660b0c162835906ae298a682c1dd05c9340e1d5801486db0db41b5806c9a031bf467fc37719fb0dd40364cfb87d6146a67cc3a305e533de2de8b40973f08ec19f4a7d8d4a1a9c00948f581922e7a459c8f51165231647a88c48f9f23d43e7477d91ea1df20e6c8f503991a1e47a86868e4b23d4392401591ea0052009c8f50025005e47a80168b6323d42d845a791ea169a1d4c8f507510dee47a837a864f23d4193404b91ea012a026c8f5009918fe47a8a7c80db23d4036430d91ea0c3221cc63f0d5210e431d4cf5943600bc5234cf391ea18a40098017002a010431d45a591ea16942d0806c99df05ac424400d8622035400644cd958a175429d80f901f61c4c29884cd192a33bc149834502ca0512678c319178d02de18080b6984b23d400b8c2497871ce43ac82bf1785230647a88c0801b23d442482e9001a0bb61358171071909be137826d05d9309e47a8017184d059e0b38c9899df0ec419f82930e252e860cb8ba099db145428c854f082933ae47a85ab0b5e01b2674c01915120c4c056889a99cf339c52386e11439339e36f86e51435339651f86df1481085e47a8013002e085a123c6690c160a441234ce391ea11fc036859f026a15f2670c0f905f532660c68c9899bf05a404c4cdd832e335266dc58916ad336609c834299af10dc2984cd5831e15f2669c361054a0f12668c1d500161e72667c89110562932666c4eb16a1332e0c289a6999302a40984cc7962203a44b04cc58a8a14c2661c3f916c133063fb889d0e1d32fe0db8236997b258465dc0e918911a8655087ef0e121c142b58285096e1a8265cc3f9196f109c5b04caf893e1222655cc110ddd32964df866d137132660588142992f269c4ce8b451335325647a80130399323627781cb14c9322e10082f2979305b41c74887910e2c2c5e44c8791ea005400b801310f13206235846d0942106263fc0fb0a65) (ReplayFast.packedGroup 6 0xcfc1a086b318bb08fc69d44bf893a0e2c4608623067e0d0412381410d6608fc11d84be83db07b43918c5c8aff15fc07e4dcf95da14526e4c083010a02042584d6b830a26e262ec1ed1b92186c6b58551194631743218dc29b9b08241794c5d83da37242a88ca30c3635ac62e86531b8531760f68dc90aa2328c30d8d6b18ba370e63b8aec98bb186c0f68dc90aa2328c6b58c5d1b86186c0f686591b9215446518d6b045231bc63584b10db630ec6e5c8d9119102364ca89ad011a276a6e4c1ed0c361064034838b088e08a436d82f5193216026abca39146a35946ab888a98bb2bb46978b630112359a261c09d0112130c62e4dc79186184a6e2c31305d206f444d4dc38e3607b2046c66d011937061538af09b7f0bac172832501b532ee65d8ad89b7b244c3794dbb95b203a45884db98d262c424d7c9130de60f3c4e2899715fa26ba48dc3cf1236265a667cccf15b136de5de8b109b6b1b9c6248bf10e0936ce0118b1113310446179811105f536c62a988d09b5f18a464a82f89b5b132c20b4dab8b9615ea6d4c9bf0046269a058c0b1007935de4dd839513a115fe0ca818d0afd2ff65fe89fe9adf17442bf4d6981a614525f8cbf113a935762e5857d1ad214da6a2c32b0bc215f2637c5d1065615f2635c4831a8907b630d81ec84fb0cd413e83309787261450489591395246e1af89ae8f372f0c52747498f3607521c3cd5d131107b66358d7703da30fc63b846308c217443a4857c83db31ac6bb81ed04520e1c63782390bda328c6d3891b0cb931be1c38c6b1aee07b4114838b0c0615ec2c0865d0b9a172c0e6491b8c16088c46cc0ad00790e1e6358d7703da08a46b785cd16c61604637841911b2246c034806b0cba326437e8729070e0c3c6924c6f8bda31ba48dc91b083131ae0f68c6b188e369e3018a3698d735ac2e78d8b0af615f42318461071617e40c482388963004c6438c6b002a12c468e4da5827a02021bdc9c1144a290c1bd8a3c9b4719b45f241cd839a366e10082f305f60c646b6491b80d2246a6ccc1e305c936462e5853094fb06144ea491b993236420f6c72703d9192e00a887483db1cc40f645b58a6a02b42da41ed9ad607b43258657093a0aec6c58aed0d9b17b428a432b827a36620f6ca3714fa118c114891b0a2a0cac0f64389958e2c42195c5d11b3507b651b8a7d08c608a448d851515da120c2058da30712182c333832b03da1b340364da3819e368630588749b3f14d46cec0f90c1600f2576c57b1b2a160253ec6030cc1246e20c838b00d201ac2bd85810322246c64c8a7d0cd22bb417d4c25802630926cdc57d047202bc6ccc60b01010cae03484190a2a034c06b80cd0656365e17a82f3007a081464a4c6f9a5e31bc6cac1911acd364e6c88661061e212c11082f89b2318d417d470f958e1c3a0e6c013039a18a417d4d6f8af635bc1c54d8f8afe17e40c48c5c9b1b26e41ca89ce9b1731dc20a84a30af535fe0e889aa9aef168c2234d6f8af608e40448b6289a317342684d6b8946166420c4d558c92194c20a4b9b87562e6a325c64b0cae105269dc23b109d346e19e85828453186c1144d159aee283a589c9c1162626a2606c59f00d9296e4fe84eb141921e63798a4290970c3c1744711936627fc011899c8d6f0c4417442298452166425188ec8bc7064c0c780b301010f3e1aa834f13310dee37188e086ef26e456c89ce867332642c142b9802e00546b542298c3608a2123c8c105d508a611482470dfa0dd41bb8339181a01b2123c7110d6e33741148a5b1aaa361c1e782b9048e100c41d808510d221e469d86530c86007c0c28c6a848f33746c385b9072231dc1bd8691099e346c00b8c870dbe212c123860318d61c3c44f885f0e9e178c68a4d55875608a252dccdd04520f3c15c895d14ee15f42bd80831076021419c8c770dfa321c38888690c0631ac0c2801f0ca63092388c3af04511ade11483cf05720e2c52d88e90af635bc1bd8711099e005c15d808510ea194c32186b686f719a419e8580848f004c43a42298c3608a41e78d8b19ba08e41bd801b002620642678d671aaa091a1bdc22905720f3c6c58cdd06f60ee46bf8403010a1cbc6124d7f98ee16040a188f580d223721bdc3cf1b1633742e78238848f31dc1238414847315ec2be8c771ace3552114c2b9079e362c66e8291051a08e41f18c7708fe020c23188f50a2a359c067857d0b720ed4114865903da1cbc3918d7e8453145405680cf016a0a5411486fd06f60d1c17b82fd138229144eb89a918920af4636889e988f28945228a43188e28ba114c0ad019e0a341488295074e0bdc6bf82290655362e1c58a5b0472362c2bd84cf11da091e03582469b170e2c46c858084730a5c11c82469b1329dc25f857a9b0f004c26388e89b0b23a44274d7b94561a4c51a44139af6270a1f0c49d07c2104a21ec533087a14c26c1c9c1148a008c4d44d81938226a415e83309aff033c066838904e201b26bec9c3148e35ee01189aa9aef26d4011899e9ae728246a5852c9ae3255417b43cf8c360f3a690c2bd06920cc21e7c3cf057234bc0a084bf0af633741d585cd1a41178e29f85b4897f2d8c1f08084879f35c415c85e319ba0e9c6b98d7719ba31745b184bf079d35e629d8d7498bb31742bf4d7788c631dc2bd4d758a6614c464a843d81f2)) (q (ReplayFast.packedGroup 6 0x28dc65986610bc2116a3cdc79b168e21e6305860910e91e6e1d683ab184a120c3528d1b0cd117860d4884e89c705045a38ad5068a1784121801288b7138c6598661145e1e6c3988cb3132228944d481d1148628bc33089d70af232246fc845b13f6290c36f8957125223ac50584eb10f21b7c532889f16723792532c7cb10d60fdc3e282df07e60b04532479b9322289439889fb1352290c36f8957125223ac4eb85791912116c50585c50b8e13ac3cd88798b22375c46188788f3737e40e886df1bca1f2c42f886b0f8a0b7c0fa83f30582030c3cd4de58dbe22440ab878f872e0192271ccb30352198442784e28ef31a74216862a89c732cc5128a2f0cc21cc44fd8a430dbe26444ab892911d615944eb8df909c61de44e08cbd189232ec33b889f113a164c42f80610eb6207422d8a0b0f1e11e4259869d0c55116e2e5845a8f1f13ac3fb82c505861cf41f9842b0f1d2bfe1d683ab18491de62738de5118237c42e885cd184a090c6f744e389c6290c4fd85b91bf21b7c4ab892911d637c44e08395069e37cc2c985910eb22bfc44f889d10be07d46fb845b0ef12bfe1ca85b90dbe255c4948aff0e0e1a7c52785c708b6282a6fccc311186378a6fbcb070fb230c43af87590f72293c0c08df5866632fc1984df393820d3c2dc86df12ae24a447585651b7a36ec448888b097a1a7c42a8dd708b6282c2e384eb149e1f0c3fc82c5058611e439c87ff07e61e3a6f8c8c11be229dc4ae8da09be3256411f8def8c12248c6d04de18b4a09521b6c36d074637826f6c2c50ffd35662be895d1ba214641958d5889c7138c6f24c278026309a6f5c4ad0c5534f66f08d0d1a7937a63e786fc9bcf23046f0c341067e04e46f04de58cfa06a46ef4de38cf20d845cb445b8a8614c4299843501f2182c22d41f583ea1a7c3164de1847e01b26efc67d08fe37762cd84a69bb700e401b862e9bb30c9c12a4ad188fe129a55bc367156d213e2a7884e84bf0fac56881a88377097c0dd4065959201926ebc3fb0cee184a6eac18902c202626e9c0f9086a01026e8c0cf0a31372e2e8857c9b5f164c2c887569a330d3c68c4d9381da00f26c4c2e90bfe18046e5445f8a72117c2994b9181ae2e426c3c1370af935fe1aa82bd065d35be22984550922136a6abc19d1129188631081a89aab26f41aa89a49a77198c1a14d299476340e6bd870699fb16942be4c7d82720e3a62ecd8714ed30364f5842714192f7e1d68d02973f167437e4b9d868a0a6409f80149737256412a4307860e1c1a5c8c5a50a312d1e0a08a7704c2256252cc57f1a5125662cd8c0c91db235429c484f8b32144a3fec2610b491cb624080168d9717fc300884e8d8f2e6c1a046238282296230dcb0911aa160c0a0857f8bfe180401e4419802e04fc2c141a9883206a4251861b11d915e64eb835f135114465218a45138236ec4eb44e99af628ea25fcacf08c728ec4d28afd13a5116e020803d0a6d10662cc81a987c606a2208c4cf0d690e964d28bdf13190da636585f8857727ec2758a0a84531bf42028cfc83db13ac40b41a983da06a411482bb074a0da453b857b1b12186c6c5838b08c6145420887fc86d3116c39181ed074a0aec5ee8581027223a422d81a904520da425f861b0382144427484188a231444231851502221ff2288c41509d301ac38e838e897f07b41d282bb068e0da430385b9097e186c6a48d56897f0aec0f681a908b60e945ee858102723554035872d071d0e9615d81ed045212fc6c48b9f074912fe5ee8d8503860cfa15dc45b03da08a425f8a770af60aec27486650e2513a6305849d1aaa186c2bc44bf88b61c8c25f845b0e3607b4305861b0afe08a428781ec897f12fc22d81ed0c92194c63b858106761b1c33444bf83da08a437e84bf173a095225fc22903da2e2c27484bf18f913a6288822903da2e2c30d84e90aff23a42bcc6031b91144611481ed1716116c32481ed0ca631dc474803d007e08a417d445b845207b451b845b0c16143c4748c7c8a1f15e45a344e98af20d0225fc5e502822f046c3445b946e07b4223ca771b4110460e08110881b35ec38243a58af615f424e813900d90da65ee8d84857707b412a83750df9091e6bf8992848328d44e98959131907f61228344835307b411481a903fa128c28885a511822e4412341fd835207f42a88ca3019e0fb40d481fd0aa2328c06780d704521c6c6d881ed0c362cf415d8c771b1630fc2e682410e563722120c04d167a182c00a8d4904820cfc1a382e305c21cac32f8a391abe07041168a35053628ec6bd868c8577102c32988c100da2e7c6e441fd835207f423181ed0a1e0aec63b88e9045236c429d857f1b250aee3118411048d07f611481ed03522cf40fe8515019e181c43a41fd8a2a0da406788d1074a0aec63b8661009a362c61f85cd03fa020c1878dae83fb077400a824103fa0ac419f82e104590aee28a80cf01ae102c15d43a586d2033c06b865b08162304036833f047e08ec6e485cf1b110da606780d708220aee460806d18ba0cfa0d4c1ed045206a4251844709d223041a08141081906a60f68229097e186c20c82bb08b60e940358d6f0ca6196432188e9167a1c6c69d8dc90c161ac426884b104820cfc1b481a9040a0a626b7c1ed045212fc4748da1146d34ee09f8d6e881b188c20688c1048e) (ReplayFast.packedGroup 6 0x20a13ac3cf182d08e611c82558afa359c28c421780ce2e42077c0ef007906ce43088730d2e18b413a86be806302ec0184065948a32d40328a3681971854018861280cb28bc0328a3d0d26032c4d4825506ae32cc32e820d0cb60dac335830d0d0a06cc1be854f1946213c3948c1d019a119420189d7157e21d410b85b916221c344e0839103f90df6505830d029219ac4bb8957125223ac375856513f60df439489d686fb0304275873707f61a4c1be883510ba21bc54d8b1b0d7e09d415287570ef21d8a1bec30101822aa4545884d00560cf20d9c9a90b96376439489c113ae0d240d9436b86ae16745178065147a032c659865d041a196c0d4836b0dfa1ca41a38cff0366275a18fc141010909561ab872904a909ee3738bb284ab28dc06583571966019432e865b145e28f44d489d7063e09520d9c693135224a447589c10dce0e5415e8b11113e227442f87c50fb22c6c59383db1b020cbc05581b304f6229a18fc0490aba0df418f830c86fb167434981a906d6213c67f89fb13821b9c15e8b11113e217c3e28b2709d610746ae8a0a84ab275c0328a3d145e1a4c659865b0cba01241ab859d0aba0df4335830d0d0a09544e08b11042f227c450885510be21cc10b4255827209542e685d1184a090c1a1437d973e0d5a193c26b04ce08b218fc1a502da0c6409142178d7a134c349825f1619042e18686fc81970d5c65980650cba042c1938a37063e0df4172831f03ba032c3a6410b946e275c5178065147a1a4c1ab8cb30cb619742ce845500d2085c6f489c10cd62c4444f88550c2a071422d40cb86fa1bf4341830d0d0a12d40658aed090a042a25ac1390cc61392193c31f06fa3664193445b870a2fda10bc59d00d2019c69e84e504aa0a4412285cd0ba2085a22ac59d061a06a437e859d0f9e1be41b5c4e115a109be13785a486af01946598c4686a70b4c30b433d80c2211c2cb4277947e27646dc89c2847b27e40c289fc845728240c28a0c829f2f643f0873480cb0194522413785220d02097cb07151614043fb41078032036a081c8e910f901963938a3708b6195c4f4813714861b7c5178cb3144a255c475806509fa159419e8a0b084e040c4e0812f113e227442a87cb0e7e217c56787d904be210c31781f106ae0dac40b852b13522c4c36a80df0e960d4c0a882fd16a61dda081c45b0cae27a45178cb300ca0cf450584270b3231ac0a78137144a08f41158103113e1cfc29580df15fe088a081c9a9084e166452186df1692255c494820d0d721c14384869f0a26154c398897713ae15e41808399042a01fc41287c108aa1f9c40688351ade205c295810702061b5413b8679166111565218acf0f5a19ac2f6879a888f265c624899886d7166428985ed1ab10cf62cc8dab18ee166426b4271812a023c4a1842708a908f60d48c770fba0ea2115c6610b4a379c272806d067a2e442f081a880cb04dc659845b0cae1594475892912ae28bc51289e9148627ec36f8b4900ca26a411e8835113a1c24115812f138108ae1c889fb045627a211ec3f9160e2b3c5408dd704ae2adc0e587570eb61ebc5ec84790fee0b0439e84210f21019652189fb00ca270411e889d025d08f64fd89c10cae27a41fc8b07159e184c335812f113e1cfc0f68a0b0b9608f41b5412f989204ba032ca430dbe195c4f48065106a22743848391045721e40f684e314150196330865713d21b7c5a483f9160e2b3c5408dd70c260964032889f0e7e07b450585cb1735019636f8957125223ac38287090d3e0e4403288790c46275a113c2d30a11053e33e81a9045504de51b85b9029e089c13885a519fa25742bd847f00da04dc6d04271996616e413842278b72378433f879a829f290c36f8cb3144a28bc22d865713d227ec1fc8227029e26a422382570cf2371a223c8eb1252255c4e082bd0dbe111c448885510561f144218a8109e213bc0e5873d0eb6164c0618b42888f270415e835507f236f42c884470c2e214442c87c30fa213fc16e444792ae2adc47587570f661e1c15e835507f224a42b284b50396209c5ec87c50fb609f40c08bf50265053e36485b9029e0dae30481a912b21daa0a7c2271486092c16489c108b6195c4f48cb3144a27ec1fc86df145e255c49488eb0b7208342b2823d1122222c42a882b10be1f5c4218a81029e14143e2859305861d220a7c6df15ee13bc0d681af0c5a1c0c25e8d070302053a11ec9c115aa25745328da0844f27ec52185b9044e1b2411e8b9a850318b41408706847b18244d4845b0cae27a46598a2507f21b7c4ab892911d6092c159823d06d6275c2238811112221544158843191922a62868505018622a2223c6090b0a111a113c6c9044e116a330c67f0cc108f611f8923047a21d23b5c22b00da182c6c38874896b0fe455b81cb0eae2f643d787c305821cd4210876b096a11e256ac58515b204ba55dc36f1b310d5e33c8357172d0cde4b089d2829f1b542788af7035a06bc31687030d3e0cdc197875d029e3052138c06b0b322afc4ae8c6f1ace33b211ec1db047a09c2532c1e30afa02bc42542278b72089a272ccd900d9089e0d48227045713946ef422794ca089c11588c48cc30dbc159866094cb2304330806d12b204e44ae8a770686091401e803f1575198611f81e304e1116e364845a8bc3230469d445b8e4e))) (q (q (ReplayFast.packedGroup 6 0x1664427846111e22afc0c4823888ab0374032859903c208e463b8c3e81bb211c06e42af855e061427489ff198627b2157ca4113f2279c6bd8cc281bb019415786590286188c2b280dd1abe1154662841d0e5e178451389fd13d6089466145e18fba09d444888551442198c30989f907f2279a22ac4551abe28ec6bd8a21083708ac0c2823d13ce352c66140dd80ca0abc32c85e10ffa106c06e45e180ca19640a186230aca17843978455034f244c3ee81a70cc627cc4f08a29140613ac2138217963e00142e387da834f1f744898a091482239c4a989f91a8e288c4f389d5134e0fe41ca82bd04f6125c10b8d35113a19e424a8593191e069a2f0c95d0af623542bbc60b0a721aac01e42af8c46050c41d808d81ea35f43ee82af011a28a2222c6931b6503d66d48a4081bb037407a4413941227e45118b4f13cd03d62c286231abe249c0a180650aca104c32c845b0e5e27dc1bd87dd134a0af407a437b91de256c51f8a2713d62834112837a81eb1f7465580f50df1104e51d8da908261f74157c1850533008c4d04225947e1a4c523416b94461a4c51440f58cc6351c65540dd80ca05ac32c85850286188c2b2831b1076256422d859f0c12182c6e4822501ba111424185770cca199c05980f50962080415782990722085c22ac8ef12b628fc51389fd13d6291c506869306f5085e48987dd135e224444588551542085c15e87c51a8e2c145fe444582ce160c17a82f7027a08041dc4225863603b42af82f70bee08940904217992e26820b5c0650db6188c32f80650ab617d4304860b1192372407681670096120c23480f90889050e03283130286193c0b4c61d1b11050e032831302d2188c0b584550bc21a2c54b81a9042e050c30681c1037a2a2429082e9076e035407e414382860fa4480816715b5178630587370c1219646c586d90a2e033c46c803f151105ae0b5845f8d1610f60d481e18b321544289416b8626182c39b86090cb2362c6e48dd1019e18e42d24169908e01940f0845f0c9e1934311831317fe178463181e7119203e45ff83130e5e151421e816b02d20b9a0f0c5e300ca117c327864d0c4628ec4f2831303c119f639789d283c335ec6c489f7140e078469f84271192037c294883910c21d3a2f1c5fd08bf178c22f871d0cfa28e238ec45f144e188c51f85e308aa291c34980650cbe1f842a48d5f0a621074315885d160e18540e285e18626178222fc5e308aa2104510845f0cfb1154421445f8fc2288222ac06508be196436c845488bf0194311865f0a92117c2988167086e10d438e86db10fa182c33e8d6090fb236444d48418c4601943ee88410cb221f439786631a9a290243ec8411086178a43cc3f913d9210e032860b0cb2188c3048dc90d5603e446a84171512160c04482211ace212a420c6230fc221022f1c0650bc627f4506871b144e188c51f895b11de01942b28a470d260dec4f586590fc228e21bdc4eb07f21d3c65b885d0ce219bc1bd45e38bc6211c4218a20908f1c6c03248438bc6188c420cd4d1475178e03285e313e61c6c50184eb13721b8c3118a2300ca28a43f0865913c2109c58f80050b8e1cbc3edc69313721b8c4a3891911b6273c6c6834f198e2c446dd8ac10cea19cc44f889d0b26217c3ec87570c622c7419745e380ca1c6c03287e10cb2188c3ee883b0bc6198e336818513fe27b43ed89da8bc7188c41d80650fc20c8c32c8a0913f2351c4f38d4b0f3621042f18903064603b40638a8904420ba22f1c913009a182c30486630bc6335405a858511962ca42cb466386460ee41008a89064e35b4331484195b612d606f84b490771cbc03247fd88fe166c2bd47e18e6e01923eec7b713891e8e06f87a28fb7353c5a247c1838a02d417447b79ad626fa3cdc3f905ce0b9405a81c516591dde0dc803e8e6f0c4c3058dc51192182446c46238e5601922f0cbff18550dee554837b149914064488b96896b21140f882f286f70dec284445b8a8a1156584853111aa059a1bdc15b067901960328a36867336ac31181678af6059c2c140658bfa019207bc2c31bd9019651b80f708b6197403286af0d5a30941db85e100ce0ce207bc0f7146d00c6061803081ef03dc38b806481ef019407b8a5d06d734ac22a871281ef289422d8a3d148619b44e086e30b0a1bbc1bd889106d60b245218a25147a215457d83eb13821b8c32e820d0cb624a447580650c1618243898875096a027c4ac89fb04960fcc07b876b0586334207bc87500ca140467080f686d7290c512845b147a1b8c33685850dde224442a8afb11161f5c1f5865b00ca26a415e81cb109e27ec1f9876b0a020dac61282730e6d1dae5f58a0a8e9b0a8434b8af08e6f24a4475860b0c121c4c43a8391013e135c39e87b704991be62758a028d930ed4389436b86d62e1a0a1c089003612040a185828d0709ac0b2806c81ef117c34180f719291a0e304803d08bd0ce63328339044519f61d88488896b166425a466392b215f2311c5f3161117864ac88410af5177e0d285f886ef0ddc2cbc6ef0de63294336834f13a915d60098015116a20ea280c437174d13961d98b470101138e0b2838c893f127c2c144d78dc635fa25ac57d0a32063c6b3445b8e3e019222ac3b518490f6e4a58271127d0df62ba87fc86d7177c0c9818f0b06117c47643578c16) (ReplayFast.packedGroup 6 0x23b404685b90e5636d444f873f10be0c4c45f8003120207b42fe8a06920317f44f2400393de27e400189dc91db02342e78454917f156c4414447888e274445f8723146122fe50f808d0b9e28cc2dc8cbd0cda198e3958a2c888f03dc391808d0b9e111c5078a030e5608aa223c08d0b9e111c291c6e30dce291a223c44709d602342e785cd0ba216e439585231b6a227c450873f0f8a21cc0f682c50586198c477892d13b2289c4f58a3f044a085c2ad842d08562c0439c899310420a9c53488b78d8619bc26c46639b6a2274567889f0e7e198c45aca7d139d198e18984b1069e359445a829518aa2a22291c08d0b9e291c5148a410cc6156c58087371475111e391808d0b9e27fc395868281ef02342e789ad0ba2173449d8273133e268c2dc8523133a13ac49c88bf088e227c39f81ed133631a407b89648a4702342e789ad1346268445b8723135503de373873f0f8a148c54d80f6916f061439589a6916b05bc17a8c3b0c1221f2457c82b0a0d20de0f885208f6f0c646924639900e07b203ec8370b9e16e403e89f5140a26ec51984eb04f622743978c4913a101f641b85cf00fa271439189c30e5617843db407d8e4601f2197c1ed13c901f641b85cf0b721cbc15e856500fa18e44a18a0f11a624444e58a0d0dce32ec1ca83490b22164c624889f113a1f2c3e28acf0fb213c427784ff186a0cbc16e875b035e1cf2332c9db0fbe25ea31cc4eb057a0b2433283550dc61b5c3e187f70fe2222c3e3889d03da09d4457872b0c7229044ed866d0fbe28a4634897a915f271c62489ec80fb0af44e48941119e27fc4fe83490dce32ec1ca8cbd1892126c44e8acf0fb201f2423c89d1891210e426897a8c7318e46da466593b228343328a46906f023465a8837011a1ca430787310e42311a41bc837011a275c4e08a0b13f613ac5178727147a1c5c522827b0d262274588484186d61abc612483b8aba139c5d44837811a275c04689fb1382290c37182bd141613ac3e1888b106e295c65a4837811a27041a486e313f6282c27582bd0f86222c3788ad909362b243e2889f145e28f465a86e31252255c47586790eb21c7c5228b1118921a7c2e38725149d20a633887fd83a618523f0cc750fc11d0637287408987006426144e98d7213a2350c6e50d411e3e36f878e8b9320dc2e447e18dc622da3edc6e31a311c962168c0688b71b9c22d41698bf605a238ec0871b3512c600b84b08e23319c699400185920002266c3af09991be615e8c1289d3189c27446e98dc6354236cc2090e491a5e37f8d5a8ccf1d643ab8a4f03ee1cd2310c09101260f320fbc69703ee18b22f1c69717de18b22bac3970d3e1c32046c7230119116e1ca8b11178a348211cc5490a66374c298408d847202342a283898a6603e42bf427789ee22ba11cc72f00ca0e2411c8a3113b227f44e1806513560af41a4872b09c625e43ef87c715421c6c13b8a468473019411c83898626138c36e86230dd108e604685e10e36019427183890e56244c22d89d1139226644ed8bf109d60af4011831b0dba156c11c89c688b71c6c032808d0e5617f422d44e38abe313a22dc3cf13ee269415e8a3b004635ec18d8b110dba227c2af87cb0fbe25ca1c4c9ef136a234c4a189111396267c507896d047b0e5433341a78bfa28e2046c08d034e1cbc38d8cc5083a28c44e1872b042f27645238a3f044a0e2459341a78e5e02344fe8a0d09d628c44e180650aca1c6c523872b04ee22741bd827b0ab61d0c4d5408d8e5e023438d872b034e1b8c10b88db143e288c4a389f3139e0d3c514816b1b1a36ec6638b110b0a164c2c8890b0cea22744ae8c6b0ebe1f646a285750afa1ee413981251be9085e046862108b50236397872b047a023450f8a231372280c37184eb09c6156c4f084270e36085c51444e38db2287a046c72b011a069e4dd871b0fb9023611e872b0c42023451689d113c619b42f1408d8c421cac032871b011a069c36e85f30abe138a310c6f90ab6188237cc55b0dc608f439580650df2237c48e894b145a27444b8866d069e1bc44458aa10e3628cc6bb8b111af6199c4d18aa50e6d199e1a782bd0ccd1be62ad86d98e56019438d808d0db908f639589f513e608f438d89fe8d57062c04c46118c220b7203ecc3500fa0cc2046c31306360232341c23d13e5199e18080c118da055a332c4eb189218e613d889c8c47036c17382e907621a0a271c57d01b60ba41738dc503c6138a06dc0af02c6036a310c065189d03d61fc80f48bef25f45348998898703e446440f5993e141206ec3f916b50196032872300ca037407a81898c42078207ac62301ba01942cc855103c2062463b81a9094a130c6c740dd908e03744fa80f51346188c06e8a33137601942fb8a1f0c9e008a2fbc0dd146226ec3118a2d00ca19b45f2889110aa008c32c882913c503d606e8a2b0c46037451889f5137628b403285fd143e19b407a86590e5e278c4e885e387f211166e389608287215430940f580ca17f439b40dd80ca1c6c07a806501ba193422d40f580ca037431081e100ca037432781430c4635f4311814300ca037441d864d0c9e1c4407a8d15088a11842f0c5fd13791186327802308ab17f451d444589d6244c4cb89ad180a26644cd8445072a109c44f8ac10f8908e6604874e81bb019406e84550313)) (q (ReplayFast.packedGroup 6 0x224442a83a503860fe40e8898086f727fc4218a0e838727dc0e18a20865f33344f242e388b217e214bc141052e29da15cc069175d0abe11d8342852f127c3f64267852e1ad2105c3f913bd00f600b80150079070e5f989e480071c6c001408d992a0dea03ec31b1245000e39780030b9602342a28cc50e5601f41f381c316020b8a0e1c5cb011a33142a288c511aa166c2cf89590b0623040a08dbf03be0102087c3a90cd101f600185cb011a1c8c2a28533198a01f40878437086a1a0c3588a970082070c0e08d39192a0eac5ce833f068a099c63e410f8006172c046872300fa331420e8545118a16140878d491abe082c1c88a3905720cba105c0030b9602343918cc5083a01f42a288c50b0a043c6af8d4911aa160c0a08a65041628ec6bd8a21071e1bbc44882af07350cbe51982af1451082e18d8b8d07ce00fa087c0030b960234391868300fb172c30082390b9633142a2861a8007000c397807c811707344bc407d8e56104c045807d0ab61c8c1898ac111060cbc1c883ab1202173426f87370d62357c6a4820b147228ec1898d03113a2b3c6b28b57068e161417282e718ba17e43bb851f021e2a22197c07d0ab60c4c36e88830e460bcc17a832f11820dbc2cd84e1164a255417480ed021e23c42e684b11b2e15fc200847d0d16377215cc4bf1a05022e045839100fa156c1d683ab13621c8c219807d088e1c8c2ad89b101160eac1d683910c9a17f46a48a3b0096340c44f882b134a0ae426f846f07d6350a223c07d0ab626c404583ab075a0e446348723086712c42e686831abe35242198a331482276c52389ad132a13a461644339abe35ec1c786df0e0e22744508acf10e62e5c6b1841906be17dc4d3441994fa27421c7ca27147e27644d584191325082e26f84330e5a1342045c08b00fa156c4d8820b010e111c391857f1a9228ec6bd838f152e03f21c7c57f1abe156c4d882fb03e20a3c1c7457f848618241a2814106ad111e18e872305e60bd461d81f1051e03b46e486091abe352451d8d7b071f28e444689d1145a268c616898a8417156c4d8838f0e462b0425885cd168e03f410582fa871f156c4d8831d05e6082e0e0820a811701f42ad864d071e104c0258447011617f43c185f50bde29dc3654447958229645a385cd0025106e26f85f8882701f41f4c55b13610f8659d8082871f31a403e433b92b2122419d407d8e5601f219dc33b0b010cbe1a0833f027205040dd8dbe83d31b7c38480e9172d040e36f8b2a812f09b40f7407d812e000e03e8002812f1cbc08185eb012d040e08180970b720cbc51d87231a92079c206889f0e7e07a21bdc31b15862c3c17a432f8206025c2e686090e462404287860b11d237220f4c9f7065e28aa081c09707d20dec2f68103062630ac30e86dc8207025c39185fd1a9216e41f48a3b081a28e44e9889d159e0dec2e885cd134a25cc3d6866b071e1b6c3918d49012e16e41f48a3b081a227c4d2882b0b9a18042ff810309123612081c06b03d218941f583e1020623a442b887e871f180446485ff002232542c083ab026e1224130838e87d30c6c2f68bb086f7025c2af8ad1009e157c18e85f1024203b42bf40978e5e025a183c6df060d079e2238a04839b25c44ba818512dd025e45a872303ce28ec6bd8d5f1a9215940f6837b158207341c883ab15ee1c1c189889d159e359437783470b0a025c2bd872d0c19073645a81e7152e1c8c51d86b11a9215940f6837b158207346e481c303820d1417d8aed05e507366bd8d5f07ce0fa42c1857b0b0a104c377889310e6274c0e68a691442106c4c541cd839a17d426848b58e46079c3414811916a2742341c6090c1637240a08b470b06120c48041e795fe0e4456a859b0b0a1c8c2fe8d490c02079c694889d159e274c51c88111349079e189868303cd2bfe5a38a5895ef35ec383889d159e274c51c87ad13492bb618e801095ab29dc2fe86ca94b318042ff8a5882f705ec1e3437b86f628c2568c32917612b0609f83ad04c225646e5438f80d20e3a532c9a3135a26ac66589a0912b238c490894f112926ee46d8919128e225201ec041007a14e2434c0f3063a21a45e345dd8562080411944c39502289a09bc13706850b8e2ee8313098630ac0de803f0bfe37140dd80db05c512fe25f889c9373030408649b595122c3c56d49b186362e024d7c583195e15f2493c46b07c63202491c3ab191524061d583ad0961231629888d50af517765ff80f3063a2f1c2ee8bdf119121a658782f6807f00f401f82f69003317c379440783ca11ea171c2e3068507b60f689f483cf230446282e703ce036c3634103893a101c25181028ff723a44344683864a230446282e703ce0344036467b8c5232545b6424984c209222f2c31b17610ff6215862a87ab1d441e5402d8d261064338866f054e0bfc42a8b3710be185c0168b270ef231ec1ea83fd0ff620043b1873500c20e64160835d1615106633d8ade87670ecc20c44e58d0605045e04419827e07f404385e50832139245fc5610d2f19645e64419890a1062341c60906ad111e1158a0283db1a0c4ff40038e5e02342e785b9000626d44dd89971366271422387230d2e1cac4df86930e0a227c39f81ed13621f7618988be888f02342e780f78e4626ec4e1872b0fb9000e07b8447000623b62fe8a2a8007) (ReplayFast.packedGroup 6 0x278e65886ee938b1a546f586bc802f1fa44488cd31592005a4d9c6030e6d26be1af8aa6932f0eac5ea481b87e60fec014885f09da1b9458d8693164e1f146ed8705036a22743fa80770ad602a4259881a8bc706d42c3858b04a21d6c44087a10c2e1d2416885e284a320a433882508bc706d43a482cd0bc607e24aec9e713d627840c289e292b31a4c14440cd819a020249dc95d14ee020201fc72b007e10366a4840c807f00fc0018ce70e12182c1c882f5031303b43048080807f18240c48ce70e12182c1c8803f01da0bd20c4c60909c6157c0f08189194606a425284150c16236434b88c8924f1adc173889b03be0e32480ca9519b51df62768be10a0a0fd405f80b917d1091612283428317062c2fc475381ae16bc28a4085948a282c43f8a18810713cc3a94081810202140418014826b04d42c045398efa14e2474c5bd1435124e2498b5491a3290c1778a44918b0c445e348c18aa6324a45ac4ed195522ce017880705511d4e2de8753005d22b63f7888a911b16f45d142858e0a0a14384488989da33da443c64d110a103c459846f0bea311243dc31b131920fe35d83cc8d670edc00a46298e1a1c243728693142d023618982e6803f144c28a84a50d65005e30d8758802b3094009cc95110e023438d8d1d0e46321c397887b002a004c00b872b003e32543148c27054e0bfc36f82fb107e0e443838bbd1755221e4da893a90ff0aa42de8bbe90f313cc37285bd163d09762a785ad1831026e12e809b04591fee30487fa90eb251401e895e909f128c28a4501862a1402421c55119450a4e6308834815b226c05682928fc3162450a46258fc218944f7484197c214243f6c9eb07f2289a3f0c62516fd1f064ec858913911dde2eb85450a651cb632a8aa48d9709845e483408d93161427d46b58dca2852075c53f01d629fa06cc51701b202b400d8a7f1b5a14d21f0c55907c11ac650e8ce7183d1a0e3378af48cf70744336831486f71f2c415830101fe27fc3ef80c10daa0af416f89c5007628742ad83e9132a012c0e88a290c9a1c8c523858906f6142c1f5846f0bde180411c464b8842109452842518c2a1afc5af8251041e1d22323ca8b0fee094c16f82c10e6a0d743ab46378f82142231ac3c5078e0a746ab462589da13ac50045cf83ce283a2c1c1dd03fe08c2272c0d7064a1564677812286d70ca45a5433986362d2c001432b86be0a9c5e583c4863f27fc43c8a2882eb13144fd403d8e3600f209ec7db131900f62e7813d146e23ac49489fb007a1ab424181750e2e1c4c4e08a4307221b8c38f8721067228f44eb8a0b069e0c7c2758891111621543eb8da7145e17f4512866d0e9a2bec30987c5036231ac2c183f3058a2564092800b04960ccc3dc8cbe807b1c5c19589c1148604f4390871f13f628dc2e7836b0c0612c401e8691184a05cc2fe8a0b145e275c1a786e3147a255c4758a250cda1d346a086f114e621844488afb0c561dac0d88dec865728dc272832a8673173c19c431f95b2161452e41758906173c30585830c120c7a01ec5cf0962180c0ba80fb007905d62e78b09153e150c2f9895d082d052e0ba814b187918762698b548c3719cc59045f1879e265a2bfc7f10a51149609f89ae807b004c01e451f98ea36bc3f044d18c0e226a0aecc5b15c61afc35e815d06a1119e0788466899300e401a8c4d122113164f483f9144912fe01a8b1686af25844d9416181be149209ec71f0b9e04f455f854f02c202bc651416182c2173c2cc8a5d12ba0d5c38d864b0102182c0b044b18d5e1b2224fc0490f050ece3158a3082c304f42cc85cf0a9e2afc64187170af61a2c1d98b630352022426f84c50bf211b439081610132045465143b3909e04f212ac647045d04f62cc85cf088e1c6c1d9813d04a90ece22385cf0b32297438d8840827b25742be813d0c0221d2195c3b31849095622385990b9e257455f832b0b9e166424f8255088d127e223859914ba127a12ac95d1b16095213bc2770fed127e272867a88fb31d460d8cd288cf0c4417a4459856608d413686ce888f1c6c51b416782ce12244d780691931110e45683ec8867080c15b441393b2264c51389c3110e26aa208c2ff12c510061c88b8e87c3032428b426f8ab2234406a832504de15641928a4903521b721d1c55516010dfe1918aba8677187c0d4432f865e281a149c37f1135099e192888883870e1c1e241138e3600ee00181c30c0e180c01d813f032e0ea201dc72b007501062fd843b0a92249c29a86dd0226012a01dc0030c06181c302803b07460c5c6e6803f0282092201dc003007618d432285fb0c0618140e185cd07da050400981370282004c674872307560ae459d8261067500ee00186030c0e18140e185cb0b9a00ec2218041161e099c31d4041808233cc31d8083051e2cea020c41105260f8201dc003038617bc2f585cd0bf6180c30386050ab61b74391803b0c6e0104679814111d204dc5ee848908de22cc15c403b88da119c01d838b11d10ea6043824885df1b7c5758704852f1bcc3368d62849309241a241c38e56000c30181c3052e0fb20e1c7230006180c2fd86070c0a02140a08b4714ee160c2c284c9098a0bbc32286430c6a33a40e189a485df18ec17785f30db90e965118975131e003c4f3439b888233120e1ca2113ee357c6a48a390dde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c2ae883b08de0f7c0638d93023d2b0e2e98d269563175c63f42838c5e0a0c315417b873205ea424c3111091241e48386f2954f032408f46418ba6175c00a42038c82080a485c90b0e5628da0c1c5c703050636553818d00312a9e058818d00352a7e4fb8cdb1429128e251841489732ce434e84b8952f151c5254a7d8d3a2a724dec5c307321c22272cb07159e1fdc57d82d10de10f461af8be2876333ac28d404f8626223c311855908b2216c027826b09ca2bbc03683d10e460ec2103c313040e26f2531c30514f127363038605010126f61798a8901fb064c07e40f781ee180c4de49bf8db20bea4d7c60b010125365708858924f190c2ad87428bc31714579443b8876364207bc5e101ed03661f580d89227328c0f085991b8503de38d80f68e771cec52a412f839604bc12948f99226270c14e803d11f1244e39189c0897b12f413c876292070e645ba46d18d360e5c383412f8da21b5409748fd8c0a181c46c46338c66253204ec09d0982174c29847fb8a8e2f3a333cddb0ccd0dae012836a8c6b0c1431a425180be0942206c6ff0819133601e87fa86570bfc19543a9860226ba0a2c13b0751033e01e84cc8103033c040413b8276020207cc0f9010103260648080818f031c040414182820202057c0af0101027e04f80808037006c0a240198032051207ec01901f9213e51f899313b2086c4f5454b8f82273229bc4370a9614da3cac5450bc91a862a885e48b2f00ec4ba4523947e291c5068a31143621e44f5448d91fa2e34040429f8d120a7c5c9429d8a46244c4e140ed932e005201fc571091a11da01dc55f0e461c6c397803b145a0a744f380ed13f2000c50b8a41007e1adc5048597134e275451f86a1007628b414e89e701da27e40018a1714821adc50488c50b1232ec4df83ad10d2174c5e746b78b7a18e4017403f8b2e269c1928a4101da27e401d8003142e13b414e89e7145a0e4456d80df01e6282421385bd0a5a201c01f459793aa290401d80ed0006285c4fc8a3f0b1213b414e8afd11221cfc18e859707220bd45e380df141216f46b94597947e275452080ed13f200ec0018a170b122bf44458aa10b2e2eb43848a090d4316e45e74597947e1b84672803d142d0f86272806c81db03b41f08a3488b3035435b40ed8076156418e86dd08b2193c076890314691166391871b144600ec14e859714120fac4f38a2d148211646af8d7b196d116614e855908b1165e07980ea88b3240c46e80c9109d0f861f089028887156436e429d8e5e15844d8898f14fa00ec18e8c6901da0a744d3871b144607444ea835f14821404481890a86d715b42b5814d07ae298a14ec03b18d21cdc51a41a585ee07044644057863a158407988c51192015c5ef412387222a8431440ed803203b4464403b824620ac4138aa10e36290421f8a090c4e03fc4a989250e5e157c39189d5147e33940d289f91a8e2a641b584591172263c14e803b142e16f42c4802f07321a8214ec82b112227545118de3159220c43a888271542254c49288e7137e165c1ca834f189216442e387570eb21d8c3ca829d033e0f221b5c9f913aa22444d38a5506be2f8c50b8ab1152d06963918a3f0abe1cbc0d289a7153e2a9c51141a58c46048c41383c10e36290421f8a0904ce0c9413780d5009e285c561811e82470dac4d383250abe11645a5844306d6269c13383250abe2d2c027845914461c8c51f872f13ce1c6c21f8a0913f2351c1fc8a4d0a12162405a8a17024600ec0d289269587037c154436b8e5e0dac5118ac18c7a138a558c71b148200ec6d483290abe2ec2553c55915610dae1b589f914fa2a7e4ea8623131e074438d8a4106be183c2808a978c06242a1b5c36b07f231444f3436b887e2824275850506d629f63918a3e86d713f4164871b1482162450b855f00760dac6d4452f965e0b5a220c15706be2e9221fc31d0a9a2f3c5258441087e065c434443f91fa10fc2978b788083190c0204a778e5629761bc87230d1610f418d83790aa21b7230ccc230c312966311863b0aaa01340f7c64503dd188e2ac836a87030ca41c0437986f20ca400183818abe2d2a1bcc6230006191452c804d03df0c6c1bc83810c0e09940f74a598ab60ce2311c323000622e401e803b0e4617b42f9872f0c4615f238ac55b009918ee18d8b4a8407080c31d43ed81920fb235ac6b5007a1c8c6a446b58d6a1c5448fc91f14711ad635a8a3a94932e5452b48ad915a15b2007c97913fa003c4f54a0190222762209c413147d17c64d385f112fa37044d0408b811625ea4b2c67506c22982208c6af12ce10444b246af8d5e0c0c180897e8d5f2664182897c801f26ac4c9800f144d11ce4e48967133211cc4e646ad8d5a1abc00a46d7857a1b5a41ec427107a205a354ca1309da27d2353ca1109da27ca352ca0f09e62872059c0b30101176e19182e68bb328142de8a1280f701ec508457f8f8621444138a8105aa142222ec4ab19210346068831105cd0ac62ec82b088b30c942af8c5688730c14153834f072a2b9c10d42b18bb6005212ac57f0dad025e101864116f62b340c986a91a26181c31d80f901da025c671804d08b207bc11840978406190431d8439002a0ac42ee825508ba025c36746478d4a1a9c00a42db85fe07445838a8b15be185c01582db09320fcc36986d50c8d) (ReplayFast.packedGroup 6 0x19bc33884ad09b2207c41087630eb2162c093807684572b2430d86d9128e284450f88db070e1a9c2c489650d8611742b5421783da175c34986a91a6e284c4a5891d143e19b424586d8837b26cc51a40578dae07b429a872f1402000c14e85b9037a24944738953131e288c2cb8a17147e28b46fc83050b7a170c2e0858904560c1c2d287630eae085c38180568b4b07d434f839711c90c1e33b85a51bad085e0ce8363120d06f62dc86d703da14d43978a0100060a7422486db037a085c69b898b1426252c48e8a1f0b86170433686d9112621cc5348b550d361d8c40f84d907f6238210bc6d703da14d439780030d260614508858900af28046dd80f7062608e402b8b710a420e4418389b31abd06f62ad872f14620c4c11c821701ee015c0de8c2a842f085c20e85308db7173c03d85d90b7a061450d46d9830a19b469b8b568917278c44587ef0ada19b45ab888b15421c1438482850d3205fc52787f911c2122c1f98476853b339c089829c8daf1cbc148c5fd0e461f742fd8003134a28e451a89d3052228aa074c0e919b51aee2c485bd19751ad64f889ee8d5f27b45078a33084e2a0c1e08b230f4614a22ddcbe30b762f8229ac4550e561c8c3978535135a26cc51d4535932a276c17f8a411452291c29a866d06be1b4c5b246ab8e8626b2345c603147519f638d872319cd19d62c485bd05dd18fe41d86c28c6f0cfc319c3ad0756005228fc3231761038e07180e114a110f600b863285270a4c629432f952629e200bca35002e073c27140178e4628e46bd86b50a3e27dc21e8017131a22e42ad85450bf6288452e87e1065d005e0e78d7b087a1cbc4e9851f13ee25cc3918a39129e238c49086990d36189c35a82a7060a1d0c2ad854513ca281c02284eb0c3201fc00b87a507221c0c0fd8adb0f4e037c1e08bec8c33240c4038a9a802f0a9c03f8a4f0f4a005c59b81fa887b147c4fb89730e4628e434c869b134a18642c48a15022603dc6aa867d057a030418087df0df22a2c3f3843c8c33269428f89f712e61c8c51c867d01821ad41af8b4c8a3f073c2a886dd10f61c8c51c8d7b0e5e274c28f89a50d6a29242fd8a208a3f073c2a8874288970e640cd8d1e887b1aec3398675107e16540cd889487ab0c742214337960e2aa431b8616839f1c8c0e7418781c6061a0e7c63f0c7a0f5401e8a211abe1a2c35586450d6a28d451c89e5131a28ec34d8699087a27dc08983f901ee0cdc4b985f1140e0cbc2c885930e5e274c5b78cbd0c32171c0e78894866f044c07b89e507f200f451d898d129e238c49086b5008a050c50385cb198a1074229880d0e5e0cda0a1c3f9199a16442c98dc70a3e31d43b18143176e171c6a943d58e5e18fc31e86450d561c6c5108d5f0d6a28d451c898d142a274c51d8a49054e1a6434d89a508962d5c5cb8de3153e163c2c6834701d62254503839910b6240c4b988a5060a066c1ea444b946a224444988550e7e21cc5aa86130e3628ec4f283f9089627dc5cc80eb140d1aae321863f9af618ce38d8a3a8b4b230c5ab45a18aa210f436e44e9939a37121b6c03d0c1618cc28786030c12168c2d285a1028228fc11f836d068613a41b78a648c671664319450f8c12143a319c1e110861544305803d1482373c2428c770102342c6d445d7844a28c2287c60b127605044cb85811032005466e850e8b7702d41a3808c89d327541af82c90076044c27487cb0aa207842cc88430b7630744c78d2f1a1617942b945bb8226165c18082c9007607842cc8843016a307416f8d2f03a217f451144e9822600f452089d50b2e0c04164895311ce249401d86eb02ae0e44223c8430827307436543898b7616fc3b342f192b22b1c58d42918d720d7c1dd86eb123e27dc50a898d0fc22f8c17f8a49054e224c44b8a2110e61d4451b82410332111c2748a3b0d860bbc2de84d30b72281c2a285f90a8a17ac1c440eb8be2151419380eb0bd616ac2d78a7f1a1e01d4653851681d70c9c2f8854509f6219c2eb83df082a01a461988d901d618ec27d85d707be219c2f88327082a01a461988d901d61ddc68b82f118ee0a4430189a485231cbc208877710ce02d439787230db20bec1c883ab0c7e0a4420980f70cd2242c37c45d78be20c9c43384fb0a8a23d420245b7830a29244c54535948e276c5148a4114922652202cb35186616d2193c5450ea617c40268327198a14d42e985d70bd6348c00a886706261d0c20288fd0cbd1016100816f051a08b40f181dd00da101407c43278a8a1d0c2a285f1009a1b6c2db8d230a2e144c6758ab1064e273432f43279b320c9c10081ff1af116de2f88ca90b5612842db85450ea61cbc53f86ab11e10c7e6738a4714520c7c50e858911c117c62718a970ff616de2e98632887f19b44b043c987f22ae436b4337959e0cda14cc5890ef909d64d3832d053209d44d442999352225c3a8832d134e1bfc532897d087e1cbc48d8999082216da13ac9a10cda09d407b414b9b5203dc37f8d7d053219b40a582758e5e09d20a5c0f71b52008c4cf897d127223fc373888b112e2a843eb87510d121cbc566891b0be20e5415389030d320f141e48763149e1abc0a587930f6a0cc4199819f00b632fa566c02313312266534883b91320a22364cb07159e184c37783eb0d91149e27985bf01c6149a08fc0490b06)) (q (ReplayFast.packedGroup 6 0x246460c80e6812b16f438d811c81271474264409187ae24ba047c0890c6d01ce4748a0c80e301bc2a58a57098d01be14b8b5680ab16444db4053823a29941d1895c80a3014c028805500de01c4039895706f62f4c19c895b043a251443a8003011e24fc641848b04e1023e10e894512ae0dec00181e107d6210c05a855101b20cd44a1806f00e2014c039805100aa2f4c0498937011e024404a8427089e203440a8b070f0a043417e85e50dba097c4dd421d80de01c4029807300a201541bd8bd3066a250c4ab871b12be08742ad893f10f21cac4a9421d92ae1c6c4af833912b601bc038805300e6014402a837b17a6024c49b85e513761cac10e40d98672256c037807100a601cc028805506f62f4c4ab8093126e24d419480d912be157c3958953030a2ec44a3433592ae024c49b831b12ae01bc038805300e6014402a837b17a6024c49b871b0e461cac2a2895f12b6254c5d88185137509c64dd821d830a254a06cc71b12ad007e131801e817b03545fd81e31871024e4ab833500de01c4029807300a201541bd8bd3041a1bac3958953017a24e4049871b0ab6257c02b8185110e251a049c0d912861cac4a9837b127e01bc038805300e6014402a8bd3084e024c04780950e36257c3498c5b0c7e21c44a2880f000607841f5845081b302f449c872b12a601bc038805300e6014402a837b17a6024c04780d9166e09c438d872f12be24f436f8693030a316c4a3886d0eda2a842f88707126a0e441828837043909c605e831312710366395895300de01c4029807300a201541bd8bd30126025406c40bd8e56254c037807100a601cc028805506f62f4c0498095017a036643886c30d2612b205ec06f00e2014c039805100aa0dec5e9839d101e24fc13880bd073a17c205ec37b073a10ec407877f127e0b24048893508aa250405e80d907b5115606085a88877203c3bf837b011e02441ed854d0a7e24d44a0830313710e762ad872b12a60e744a3843b10ee1d4444182fd062e24f41af86208877254c04980950d8617f421e439d812602540e8866d15f61944362437b80e601c4037805500a2014c301889486ab100c28943398e46255a19ac72312b50c7e50d8b9914190aee08e8a44849f31ec0f9862f097610ba126c24d0b1e16343af424d8de61bbc1b186770ebd04ce0368ceb1605047608e855b049a14d439789db0e46291c099835f13fe0ce450e8be311220dec34b897a849b14d4685811c826714d408e86590ab61aaa08ec4550d161cac520811d000627fc391831e823b14d42a88d090e46291c08e872b0cfa29044f685350c9e191451480eb146619b450786a5026626b4126872b148219b451d85350de20d1c68286090102176a126c72b0a6a193c0758a0f13da04745208723148e28a4336867d0d4a19145198133135a1abc44541af90a2222c30a86f1038a0d1c23d4133884e14d410688f312621c8c3978a4713b6139452a835f10ba22443a6862f10aa1ac41fb861305820fc4453411d823a1154514411d83c216642a885350c1e29dc63b8dcf0c161332051c04d086502162a1843a80f305c42b38a45159e05c405186e306aa1bcc04287d9057a275c1ca84d70dd206bc0a887f70ad201e2055c5530a8e0aea03cc085159e2f9412c86e306aa1bcc24d845d004e1d7c3dc87450f161f6415e827d015604cc03c817f0499028e08e81710e6228f2042c08502e232ca042ca8b057a0d5416e8acf0dc61bcc0ad858517ca126c05a802516ba159c0b8845d0fb2242c30d84ff0146093c06281051252291451289fb04ae180c517833506622edc34e874b0aca219c04243358ad21d2a127cacf0dc60d543798be50936159c22e87d9057a1dbc3b987870e8a095c1278c3514520cd41ce85690265186e15e86e30fed04765678171023a2f92126c24d09ad159e567871f02e22f9408e8a3c898f27cc2c48a1084ef24a44758a5082e31c6c0b841d783ae000456783550e3628745f189fe8423131c33441d7807a05c60b8800114522b3c3958da3148105c60eb803d000205c45458355057a15444ff855f0e5e19920ebc17100022b3c1aa871b143a2f8c2a889fe82e300042f2871b0a690006397872b02e215440008acf13aa2f9433689cf0bca008a0b8c72f02e2000456781d71b461cac4ea41d7800617ec4e741718002084400081a1159e0d545f140018e562b3c57e87d9072a1ba40a887ad0936135c15e8c3508ba2a2c371835502e20094050875f0eb61d5c3ce87b90ee21e1c000856714ae075c5ae8301018a13fc3fb41d7835e09dc0eb456793f21f7c2cb427795fa05441ca82c9065a08346d48bbb049a1f9403c869b154204cc2b3870a80032b3c3d68afd09361f641ca86e902a20af461a845d06aa1b8c54584d702e200943ad87710ebe1e743ab80a1016a161427e8b67018a0c0454281af0002075c336892504ee28220b8c2d905ba0bfc1808027035e165c3af8a5702e1117656786e308ba24f4245895314ae251c2fe894e895b1c6c4af448b8e56255a22ec72f12ad08ae61b8c2f178d085e3048080837b0b0c3e141718f3a075a09ac17102da04d424280b2824f032428b4057924e1cbc14e86d7089214d40018a0103da015c0de82170e0a227c44e88a110be2b3c3fa8873045623bc496895b1326289c50d8a3107660a9c53485a50d86) (ReplayFast.packedGroup 6 0x4d652985ef159500b6190872f026a069c38d802d089206a2016c1b913261c6c0d38a27148e28c409a8ce713b216940f285d7005a25e447783230c5631ec1378a0d0ef20ff4071887e8647291c5188ce70b4a28fc15385d710c2217c4508871038e26f453486c304e219bc64d426f8e36291c0d3895d0aaa00b40dc899313b228fc153804b026a339c2eb841d0a6216e438288a110e629a43618d5f09a6243c6cf424d82aa077e26c8061104906e66858135034e1c6c0d4c0eb0a4504d651c871b148e069c09a895d1a1607842018599108626bc2878d7c826b069c5138a310e36175c0168979089203ac0f08c0d07d604d44c98b6103c215443358d5f03522a942b9402d8e3600b43118bdb0caa0ca445f8a470be20934093c5a10c3e0782016c1a70e360c743978321037200b409385d7071e19ac2d04127805a0f542ac8653067628e4304860b024d00b60d38a270372091c4d583210e5e276418e83d50ab213f40168bcf149603cc5e384cb05ee065e0cb8b0e805b1c6c0f28a311326069c506802d0e56197a016c1a7144e1c6c52388ef0892194c51f8959005a227a0dcc32114621c6c18e8559034e291c13780d508b2079444d81df037230dc5448521141a01cc06f839109e633d444f873f0a5a303415883b08643180c51c4085810a000a12dcd1104b50b860b2818c84cb02ec06184f884670c646c982f68463012418c82e100da31cc201823103fe364c55342318462099411942e188161374237411f8cae047a14fc4e90cbd0a4638d81e485171a6c14f42358cda0a9c61441e5850e28545088723143604743958a17030a180c509411983ca147c11a804d02320c8212dc72b052219342aa840f05c211bc2fa84fa846b07943278323046208d4145825b11750a1e2fe8a14836f06d40db828687870a5c3d081f886fb213c4bc42178c16085a1a0c0f911910b86207846b08de13044a442b1864a110c205846507c10926158871283fb020428a41bf8dee35a41864145876a1aca09ac9eb141a30343a783c3188102262ab851a810f10f451b401d803a1824044401d8112007409f8087075a092208dc90b0ddd022609f808919fa0eb413040898112065c0ca837d026a30fa044c0890a4a065c1be8c3f091201a409f8345028a06fc5d0813f1a5e14640ca819702360b8417c411b827e34bc2898519032a065c619811b05f104d609f834104c211fc0fe813500d914ae2fe8d2e87670bdc17a81f107220eca27fcccd143d13e6193809484b30fe4540861304b2122a1ffc3ff0551135e4c289871316263c43c8980899f262c0c2898887671c3c31643898b9e16f436d8a16849b339c51880730bae303459983b280a30144126427780a209da019c03300a20e22071c03300a2038a0a1c0510066050a25ec051006612f21cfc03300a20e7a1b5c03300a20daa220c05100661102128c05104a1133601980510bc51326028868285b700cc02882da897f00cc028864a853300cc0288298897700cc0288880895b00cc0288634891701443a4415d8066057223dc051097d11760288666805b0144019802c86a300cc0288350847b00cc028823c829f00cc0a7403180a200cc018433d80a20cf2065c0510066032a22ac03300a23792229c05100661d1a228c03300a21e3a227c051006622a221dc03300a22ed20abc0510066055a1edc03300a222aa1ebc03309f10e7602887fe86f700cc5ec433980a21d2a005c03300150cd60198738865f00cc39e432780661cd2163c03300a2293a14bc03300a21d9a138c05100661d8a10ac03300a2085212fc03300a21d7203fc03300a201fa10ec0510e890436028875e80c3014403040fd80a21d6a073c0510eb1025602887568127133c2f4403980660b1a01ac2f701fa0bca019c929012a247401989090c861c6c2ad8723126224b436f872b0e5e2494482810d123209c410e88fa8067025448e803311ee2b0438d89310e4624b436f80e7006623dc0498095123a1cbc482862311f61ae412f8911006a246452488ff04de245443f80378c0610f2019c71b1262024c12f8911006600e407f82970b7216f448a81e10b32210c1f58453102a1ec401b8c1d0af90a5e12f8911006a00e4295883915ae0a5c47f803781ce024c04a891d006e00cc3978551120a22e453188fa852f00e412f8911006a14ac41c8ad701ce024c04a891d006e00cc3978551120a18ec1808a7911f5024e04a891d012617ec48c409384be2444486803300720fe4229880b0782024a12fc10d1232025448e8037006600e438d872b0e461cbc2a28931124a24b448286df04e223ec524825f11fe190c19385f11212243447b83f9060a0cbc2294271812a18ec48e425f8dbe043448c821d94921d0c47f410d812a17ec48e40d98ba61fea04ac929012a246438d89310e5624940c2821c812b043404a80d90e5e23fc47d890505fe039c01b803300721a4c3188a7b14f1025604a821d8e4624b204ac095021b1c6c498409581b223ec04a8911006e00cc01c86df0e561cbc49289050d2618c443288610f62228453c8707060a0e4446288f681b302543ca8910812b036448a84f3006e00d401c8929012a14b441c88610c621c6c498869301cf1cac49240d9925200f44988627006e00cc01c80030aa207842cc83eb0e562494349863110c62a3c391892d030a))) (q (q (ReplayFast.packedGroup 6 0x73453284ed0b120304420882b11222bf43978a008287015c02086eb09fa1c6c14e811d0abe1cac01d85f102860de431d829112ba079c2c4887909fd050e020872b0be200ec39784e300ae1c6c08e86eb0cbe08940a54109800a050a02bc0570522010438d811d047a18f432481cf0212266c4cf89a710f2268a084c71b047a18f40e7864f0c92015c148858900821bac27e829d023a118407b81090b2e05fc2af831d0e5e06e41af83d11122222c44b882b15421d444de84ed0a0e29ac05a80c30e2206dc0cc898505fe2f0a0bfc96d12d221e44b841098522162427680410e36047407f80c109ae0c0c0bf83171632037c283882710620f043c282a9021201144ef41cf847a193c02b829100821cbc2f88411048e084c324858909da0f44448882b039e20cc4ba41cf87a2225c3a8889310e60d7c32786490b12010437584fd0e360a7408e85fd039e2aac0eb832b054e30b41cb83990d860f3433989e512e613540ce889483af075c4b1423d80ae0a4411e82478bfa269211ec72f09c617f44b981d78182274c54a83d08373271c4e5887913a106de2de8aa10fde2a64083856d0f1204c20bfc2910b1213b402086eb09fa1c6c14e811d036e06e44b389cb0b7a21340bf88268373162427683d11122222c415873f154226f4419858909da25b44b48bad08460aa4535839708f506de148871b023a13f4375832d079e075c239889d072a06dc017896c80af13f4080404189fa156c020872b13621b5a020c72b0e36010407b811d00ae0fa4011405789fa06e4375871b0ab6015c020811d01ee09bc13a41b98dd613f438d855b00ae010407b829d023a1cbc48d81b914ca26844d38999133e190c33683950dba32f417e85bd046a0a441bc897c83731bac27e871b0ab6015c020872f123603dc03786970e3604740dc863b039906e638d811d036e1c6c08e86eb04cd06de15e823d060200a43e688d280df03dc011811c80831cbc37584fd0e36156c020872b00ae044c1488589053a04740db81b900de224441582850d2e091c14842858e361bac137c63b14c9099e31d8a00848f1c6c37582470c76173a123c5890dd613f438d829d023a16f442680850c0607320dcc71b023a28244d3803b12ea27544268b2915f906de38d811d0dd613f4020872b0ab6015c08982910b12112414e824714ca28040db803b0371091e38d86eb09fa0104395855b00ae044c148858918a208940dcc9a703722752112c71b023a13f408982910b121bac14e81e50b7a180c04241e5933e280c4c28a491395015e580805683731c6c08e8afd112220ac3e581b9109a0ea450181d1130906e62cb89630cf625ba020c72b0ab626c427e80410dd613f40d4811305221624224871b053a0474532872f14022bf444887cb036e00ec4ba8a23131e07441d441b795fa222c550889310e6133c15385b70656287c0b58399072e29a40e382710d8619cc64d41a98ab61c6c580872b00ad069e01480250a1505fe55087ef0e121c14142856b0ada05fc25b839e829b266c0608968820317ec00140a1814205340984085887a2b9408d403798f60a8c14c402d8e46003e395800f006e15244d88037001e00b4020802d001e1c6c02b89ab034e289c1238a3f132627f401b808503ca13b4224829d148e23bc51885d7004601cc5838253184220a464283f304ca0b6c39789d880e72174437889d097207d438287070b860e7c1388a69054e207c45b4037805a00dc38d8a47001e069c089837900ae052a01bc72f141a01cc38d81e5148e0a2401b85d680e7283438d8a47113e1cfc18f8073085a0c845184073834e289c01689fd141a1c6c0f2889f105606a414e8a5b148e01cc082873f063e2284439885513b228fc007844911de04040738671054a06dc51881b90862200c40f803709b21b020dcc855005a27f40d381b9144d04060d38a27005a27f4506871b03ca227c41581a9053a296c5238073020a1cfc18f88a110e6215451f800f089220140808671036e10c40dcc3f30c2506de51f8a4711de089412882f083530fec2c38a4c820b22743fa889f1056162c283814d0ad904064028a0d0e360794523889f0e7e0aa406f831f114a1d4445089d900e600b452d8a3f053a27f40d38a2711de04040d48978820320ac30c80e106a20b1c34d83970f8a06dc25d8509020a04041e541a990aa1c6c016800f08920a744fe81a7144e0c742b081a9146210c431d826707e6091c30b41a9948e08941d94107937a0a14163400f801e28e438d81b903ca27ac01689fd148e180c518872b0bae22242f88a0c801f28e401689fd0e3606e40f284ed034e1fb44f5829d144e291c4bc804d020e26ac00780c10a12209c4168831150629cc3a88603146206a426183c9038a0b4416689c304de07c458d872b147d09be18d82f3045a33e41c8829b078a2762083ca390c060c4c4f5802d13fa1c6c0dc81e509da069c3f68a27148e28c43cd8337106a217456e8a0d04de0c8c4258d7112aa05b408381f1040218bc20e8538864709bc38d81b903ca291c4f5802d13fa28c40d38a2706261fb42768337106a2b74506889d053a15143a1872d0442175c632426f8e3606e40f2802d13fa069c51383130fda13b419b87a918560714397872b06f906e60168321000506a638d802d053a27f400181e509da32b2016c72b0059) (ReplayFast.packedGroup 6 0x9f423b86ed09561af2020c04100590236375871b023a01043958213140101ee2a885e504b62212020c017011a287c02085510e36047436f807b1362024a03dc08d002e01ec38d811d00820214148809901ee35dc0b8889d005e281439580ea8133010400b807b010a0a4404688df143e0d7c38d811d0dbe1bac196860901321cac18d8a2d01d619b452b86db03ce224444581e909e61cfc1fb8aa10fde0e441cb860b0e0a0bd404f869901be0f6c083852d07b20cd204cc017011a287c38d811d0dbe024e2db8662811b1cac020807b0e360474046802301ee18243758017016e079c2a882c90c1602bc04c85b90126031c4ae80850a2a109c14886cb0722223431440998e3601042a88017023a023401180f700f602dc304860b015e1bac0f38099157e257432f82910712109c27180c7039a135c28983eb1732316462040af823a1bac0f38141071202ba04cc2c90dd62afc4cb8389018e145406480cd0d960eb400a80990835024e30586090e3604741af855105921bac2dc80af132e031c28a85130a1e0334365840b07220eb403681e9002a024c11f866b0421031e2c28ceb0b322bf41308123111502be36f8125028202bc148851509e616144568afc816f1c6c08e802301ee154416480eb1586182c5588239002a21a44cb8c1d014b17ac433408d808215444d880410aa21cac38d811d00f6005c375895d01d6079c213831b0dba021414884f3011a00bc1c884b504450236148889f0e7e2b72042c59903c2210c2878dc280f7005c38d811d00821bac48587ad11162a84042872b14ee1c6c08e840d00f60e22042c71b023a005c48587ad112221545108adf131901ee68580ea802f01042a885e500821cac1af871b023a1b7c16488ed004603dc03d82870bfa005c04280c711c6263417f82a7011a298433980a5113a22844528acf0fea21cc3a884630d8609045d5858f07320e5c10e80fd112a1e2c3cb85c10956067c44f87cb10be31ec1eb8571016e04c2052c9bd038e0a243688705112a281c2dc81490149031e39585fd1469021638d811d0e56005c01180f700f60a1c1af86df0b0a33ac57e810305de092c44888931116225c1cb85b90b7a2cdc4398aa10ea2015c51a898d06be0bfc3bd82a714d20f34503867317a202540ce897280f715442cc81e10a561024300814080e31cac4fc4057937a071c13840418e3600dc37580410c1e1cac0f64041806e27cc2fe89f6806f010402b872b006e157c19286dd00f601c430586090c06031c32f82e9044208ca03dc0370abe015c19286dd0e5601040d2816880e31c6c08e872b002e015c01b832509fa01c403d800314ee181c30280c709a101ee01b80410e5617c438d811d036e0a42038c90b0e3604743958017008200dc2f8872f0dd613f414e89cf198e03dc08984c700f6021201bc0370236180c51080710a8a010408d8121052213f408980f70c0600dc53b871b023a1cac00b890b0dd60a74397810880e3010408d8121052213f408980f70c0600dc53b871b023a1cac00b890b0dd60a7439781a300e2042608488550c260fe44f3813d138d0426448889f12c2271c46389d513961a24275810880e3181430180711612172c0b341218e360474395811b0c06005c01b890b19b6222c5508289112621cc4488b371056162427686070c0a027c02b80410a0a04844f0896f0e5e1eac1f788b90331048627685890e36047401b811b0c06242c66d889110561414395801711162a8414488970ea2224c43983f90eea1cbc0bf411b8e360474395803700821bac4ae81cd09fa000c1488121113a21742c484ed053a046c448882b034e21040a683f50a0a02fc05c8a230e5e287c4e783ef011a071c4de845c823713f400182910242217402b83130b1213b438d811d0e560104375895d053a2f8c08d83470c161824173879b11b2287c544816b10a502361528964806f13f42fd8003052200dc4488be3068e023201bc4fd0082015c39581a5028617ec00182910bfe180438d811d1056217c046834717c6224c4398313006d06963978118806f162427681a7068200dc26b408d8bfe18042fd8057080e0c4c0d288d90119050e27e85fb00060a4438d811d0e5617f400b8143051100de5048a0513be25b43498036836f162427e8625036e336c33689e714120fe44a88288836f2244445882b154234b4144820a8347242c4e7813d1445066651189cf13c2162427681a713120e1c1828045043629e40d68299066a2594555879f0d3607ea0bfc58909da1cac02086eb09fa1c6c14e817f138e2d444ea417f80821cac02b871b023a13b42c4814d1172069c0bf896913ce260433682a7060a29a45aa85950d361a6452f83fb09b2207c410827101ce0e64669417f8b122da20a6c6eb14e225720a1c89d0243015c5548acf0b7503c60d180f1024101c62e9839a80af1cac0a180570e36047427e86eb033205fc038811301ee052c6d4872f04ea1044301890b002e1be409e80c112cd01c602b804102861c6c08e829100e2279c0a689e10cda2402038c2910b1213b40cc814300ae010437584fd0e360a7408e81b70e5e01c20dbc58909da26845a889a680e313f437583a500e22d44448896f105620ca0bfc14300ae010438d811d09fa1bac001817e833301040a1804d00ae1c6c08e84fd0dd60de40f7817f8522)) (q (ReplayFast.packedGroup 6 0x15142ad89ef00262772011c02d006e1bac38d872b0a3e07b2000c01d005a00dc00289c9008200041c0896a800300b400780f70e36047400087e70c8a0d3c1ca80ff06020f1414d863b0e2a235a00ec02d006e001400780f71392260c00e899d0e36047400087e7189601c200ec005005a00dc4c1800f01ee27241a7871b023a0e5446786e30dd60b2400e81a913ba17c44b58305008a1cac4fc8235054e11f421c89f3078a1fa43f387eb166e2b3c4398a7915b202640d681d902021e740b8858f02190076002802d006e260c46789c9001e03dc371871b023a27bc39589f913ee180c00189f502e21ad4312803a800b1cac0024013884e020a002c551000a17940028013003a154401686eb0e3622e41d1851f01d6173a009c0050aa2003c00983a30a3e244c00780f7005a1bac38d811d0aa20014009851f117228041d18171072a00bc44e8acf113e1cfc375895d01062b746a5843f143d004e0028013003b296400e40138d42001638d811d001e03dc00280230026091a01dc693012636ea009c0050aa200ea002c0130e360474016800f01ee03ac028806500de272c46389c712fe273c408866d159a0a2c0278967008a01ec1898005040e0e4444d8adb016a037c1ff4005801e03dc01686e30e36047427980050b7a020c459841f01c6014c1618cc080f71544007891302e101be0328051002603ac00780f7005a1b8c38d811d072a0d3c037817100f6261411a8a0280f70d3c1ca85bd005e32f4452866d0ea2070a037c00f0026154448940658026154438d811d001e36a414f874280a3014403289d480a3004c2a882fd0dba197c00780f70e36047402884e91599014e016800f01ee1b8c38d811d010e1a640428171116613cc01780e3113e0b0c3e240518026154417e86dd0cbe1c6c08e800f01ee0144274811280a3003c07b802d069e1c6c08e83950aa20bf436e865f01d61b8c3758305054e052c027896f12da19b457881e9010e16f404281708027154401686eb0e360474007801300a6014417e888f1402019426783050116116442480d505da09ac158851a80cb165c182898e80a3014c0098551001e03dc01686e30dd61c6c08e806f111e1b74500839500a2340c38485b900ca0e246628a7f086a182c43e4051805a1bac38d811d002601bc4478a01001e03dc03d898f144628b46fc86e30b4a239c2cb834f072a1544029889f113a229442f8acf0fb21d446b2896106ee0f1c1b68171093616140cd805102ce12b43dc81ab0d3a08dc3158333085210ea03dc34f072a1b8c2678235054e287c1e2816b1b6d01be1898053802600b438d811d001e03dc48d8da9003a223c17e806f0dc625f44cc89a1072a08d200ec02d0dd61c6c0468a64802717ec03d400f801e004c00e85990a1d00760098723001e014c18b831d0626111c029831300260c74007801d075600540518c1d1085028e2cc881880a7004c391800f00a622142aa86dd0ca6117a029c00f024e004e38d80130059005e3048d9c8027004c00b85fb0c06288200bc72f011a005c123800f0aa2179401dc31302d21d0a00bc00f0e5e023400986eb02e2268400b87371441005e3958a23143e0474685805301d621e40f340138c1e003c3758171023a1b9400b80130076028c395898f09d2269c39d86031215028e37580170c1e1cbc02080a30e562992051c6eb002e004c01d872b146a183c39b403b8c1e003c39785510c761cac0208a6506fe28d467580a28027004c08e80170c1e003c39785510dd605c437286b9030a19b401d863b00821764532837f19d6028c64e8aa1035d028e304860b03f900ee336811d030a1ae400980170c1e1cbc37581710076281426780410146226201dc66d0c1e003c39784e90d7205c437281e5007602b6301808680770a2444e88a1159e21cc3d685f68027005c307800f0dd605c408e86e50e5602b4007855115621cbc01d80eb1a162b0c0258013026a0eac0208a650a4226d4147814c815b1544558811d0c1e1cbc37586b90cda03ac3648d0b158621bc434804b026a133c0208a690147299439b8086802f1cbc08e872b08321cbc30189d2801f028c0078037033e046400b81a11339005e08c8189020e182c00b8313031a17f405641a1801e0eec0464189820e180c18e81070c16005c0c488c8833f028c00780370341046630181078146003c01b89f6802f005c051c6eb0059005e395801680fb071c0834017802e003c01b8b8300fa0c6c38d81ed0c76191421984e30e29005e0078037170601f42f2800f006e27242ad872b002e04644ce40178c9e179418d84e30ab61cac0518016833303dc4e041958b6203320c6c2f716e223220a1c39d0582050a0c5c8c5028a03cc2f3853682ff0c441d780d114ea063417a417985820cba0b8c291143103361aa80cc82cf0d540fe414d8c6e0b841a2414389ee1fda09ec67701cd048e56981fc82430ff431681ad066a302a08dc7bd0555044e011897c821306540c540cd8a26145420580cd00d9040e03f83a0818f18bc14183c280871a4c44f88a110aa2cdc42f88730c2e087c59386c307d6010c5c240b787f60fcc58382db10520992057c4090a2a1804064409f878a05e41e640998ce6124a049c58f0b1a2564349889f113a228442f8acf0fb21fd443983fd18f631d404a843b0f661ebc1938571058a) (ReplayFast.packedGroup 6 0x3cc06b80ea803f003c60085ad0a76144c5588cdf003e0974204809d0bf2174c2fd84170441007e0078c010a762ac466f80d7047616b428980b5003e01ac03482e30a6101ae06b800f180214ec5588cdf003e08ec2d68513016a02742fc80698b72028c15d8085010606643728301057a0d241ca8af905b1007e6008c1d0b5a14ec2898ab1003e02741f188dd0bf201a43208c3300ea10141d58997137e1832033c1c51711003e2d6800f0a9e035c64985130806007c0cc80eb01460aec042808d057a1b9c1a4839500ce034c0648049063204cc0ed819280cf021405a8083183a0c0416c87c7154200bc0c88708803f16b42a785130806102c649825d19fe1bf403381bf01a603241f6816d03ae007c00c826d04d2137c0e6814d0bf206ec08b811508da303c03240678a26102c0338c1d02d9003e06b82bb014601ac0478199011a026404980af113e17ec007807a815f026458886930bf601ea047c0a303320e5406b8085057a02342d6808f0aa623042898c770e82086a047c0d7014606641ca8085057a02343a080d702c6023c0f5406b811a026415d80930b5a01ac2fd807b015e21e4109406b811a026415d80930b5a01bc03585531182144c06983ed07d601ec3498cb7084e19ac01180b70dfa08a40ca8cfe80d7023404c82bb012601ac43c820900f501ae2d68261028e1bf45bb806a815f154c05742138b5a098434086fd04ca04e4343401f8dfa007c31b41638b5a035c0b18b7311ba1464691823682c716b41098c7702c609da109c21b0d9a05320a3c5ad04c208c4085408f8b5a035c2f6825104c901ae047806b094a146460e8c330d8d023e0368263068618dc0478c1d19da006c0a341bf842606fc680425b838631e40a6419584b6182c064416d99fe075c3c086fc80cf3074033816d06ea30cc0ca406782160914033819483d716b42898c93183a07aa128c14d183a0942118c231027231dc13bcd2303c909960f281eb1a4509862d6826119fd08ee2d68c01038608de60e81e4842f0f141e3819b04c907ae0b88bdd03c9006611d82af011e00620ecc6d30daa15ba04ec4a10139051e0ec823681af008c06b83730f9e1bec0a38385070604ca044c0d50111051e38b82bb0e4e051c04680990126180c03d8879034a086c12d4147842e300200ec53d0c1226bc6cf80f9086e007405981470a65035e01185ad0dfa042c340868501ae0bac173830f0c1607aa13ac12300d909be30489af05d502262058088806b07fc01a419383fe2e3417b822d03260a341dc42678d2a2a72132c19d06a1098612d8c1d02e2079424e8d2284b7145428c85ed093a05320ebc68f00da16c428a816d0df9058e0eb810b0d02058c128cc770a3106a60d4814c845f08b411786570099093e2c488b4849718243058140848f19e43fe42418bfa008a11ec693177108e60d48237839a0532118c13902e108ae2158326844b0cbc411422383720532110c6010b6907060a081e482b7056c19e414f837a053a0dbc1b7038201b210fc1b9167906ee1f28c42832316e40f240db86e6233457480db05ce0bac18781ba828f06440a3421b829a36540b842138aae2c0a04bc08505fa038c04b80ac842310ac1f982928417182c0b542098c06008a103c271099107de217880510120cd40fb8214840713b46088be283fb1afc24a86c283f7150c3208cd7002907be61b82951189001e31782830786001c23d41ed8c821fea05bcb27158e256204dc55d009211a413f84e109be026c67f8636805300a405b405980b60162029c6d500a5061e0cd81868033159400c401b8aca006a0f3c565090d051e2b2814682e316040b841e58afa05c20f0cda502e105060a0817083b312040b84139827205c209fc13f02e1075e2d18170839f17440b841cd8b9a05c20e1c5cb02e107062cf8170837316740b841b78b3605c20d7c59902e106a62418170834f12140b841a588fe05c20d1c6eb006e295a0d0c6eb006e1bca02cc05904a1067e004824e80a71b4c02941978dc2278a03ec6e500f90416276810480af1b9402b418d8aae08c20c3c5bf030d05fe180844a8267153c099403d807a05fa012c02504c9024624c809083130c4411541818dca26f208fc311023d05d601484ba804f009c245416b8c8235e20b4c30f0b0503ce678819701e505362bd8170829707fc17c41358ff6190410080f2812f080c2fd83e7012d03ce079831905ed049e37387088003000413b40ab800202aa08ec0010a21046600088d0822700040ba410d80021312083c0010ed50406000857881ef000462340eb8002360a071c001191102b60008990814b000447540a38002275a04cc0011479024e00089e8811b0004505408b8002158a043c00113f5021600089a8810700044bb407b800228ba038c0010cb501be0008a2480cb000432e40538ad615bc0c08cc880a31bd44618c30809f02040fe84a30a2d010632b849e8077195c024855d0f0500de000803702e21b845214037807a00b436f82ba805b00045214023800228da00ec01d016604ec00a83ab05f608240528b150a6500760e08bdf05f5004e39980018e5e0002007c6931941001603c8846800700f40b84001805a00dc38d811d001e03dc00289c9072a0074000899d00061cac2fd89f913e619b40568cc6800700b401b871b023a000c4fa81710046)))) (q (q (q (ReplayFast.packedGroup 6 0xb1427686931622227c42f8b1b164e22943a888a110e622743fa8855099a01fa014c06f0c0601ec0438099014a112419680af0dca13b402f808500521f1411e87c310e2227c2e085c310a21f1c3688b6b00b900a63728693057e00ac039802903a22ad2015c2c1057e13b437280a5015a04d404180c100562c6c42e886110be2c1c55488a110e206040e386d100ba00042c5806280570b0415f84ed0d26026c44f889d1142229442a882b10be1fd4439875110522c9c266808f0a1600ac1e185c31035026e3728181038e1b441e1407f811e01fc2e1812d00ed023e37285c1096615aa03fc2c505860f0c0fb82a107b2035c09481d880d7070c29840678386027429981a71b39018e1f9850a80bf023c1d683ab03f5002e00582ba80bb09c4068805f003d00ae1508bef06ba035a005c02300321124007802b01a602940518099010e02340cc84eb01d62c4444f889d1142217c439800b015a0a9c36181fd0c0601ec1fe8c7b0ef21fdc26c82c50449002e04c8b11114221cc44f885f10aa227403780a508920834301807b16360ff402c87790fee09ec16182c5064e002c3cc881f0f4a07540fc8615054222da021c305010500ae01180190892003c05280a30132021c037808d09d603ac053808500ba227c44e88a1114a217c4398751041201ec58d83fd0ef207c4035806300ce1b94129810700560b042ae83350f3e07e415381d1008501ae04280a30602038c04180ad0c1618241194067814a023442f807b014602143bc8099163607c4315841d10aa20a439f87cb001e021c224806300d61b4c5b580d101ae0a6c15380ad00ea0c64024809b00ce08b203ac087011a13ac03a406b814a217c046807b0ef2018c1fe8b1b10aa20a42758253016a041c1cc82c1066a1e7c0fc82a701b500ae04685bd0dca227c39f87cb1056021c04182a9020a030442b80e1005605d2031c3970542055435f867101ad0176042800f010e13ac03780990146029401180190c0601ec03582fd0602038c04180ad0aba0124078805d095217143bc842d0c66005443187b70fe2058202ec01900460a2417e855d009203c403f80e30372018c224800f00ba21743158b1b083a07c41e1809b03560e2c0b88609028101760318289160e2a2c05886d300b901fe0dc827301b215d202ec82905fa01fc13880d10f4a207c02e835d0186136416e81c5039607e458d885f10e21b0c14d83bf045a1c3410080d98b7206a400a40b18da202d2035c60300f613ac03585c5085a2cfa035c0a50c0601ec03586d308921bac07987e710ba21bc58d80b1072e0a845f7815506b6035a058c6d300c60a24224827101b21c341c88d0d021621643e88b6b099229a435f80b10785042e138881f0372112441480d100ba052426c830d00da1b0c27081a5094e0a9c1f583c3035a185a06cc2710da61c04085801f01b2017c4168a7301a1042e5b58aad02a503ce0318289160e2aa4545882916d6034415080d710e2217c1fe80f307f619bc30940f3867a29ac22e40d783fa035a068c2c704e2039c26483fb0c2501ae031828909d61b442f08271052e02d442e886f07fa01ac3e188270f8e2dac06c40b5858e1fe414b84eb160e094c3fb814300d60fcc15a8790814f03ac0078087011a13ac04c80a5065a008c16480b501a21b942de889f0e7e217c301807b16360ff411e81b50072029c154403f873a0b1c05487f9007d03ae04c80230d26180c03d40d1816a1b9438383911a1a169c06840db8d8607f412640b586e606e410f810b0d0a04e405a81371742073400a40b7857e0f0a058c3bd1805007e40f80b68033008c2fe800f010e026415d809301460294011810d00de03cc00c839107320e541cb81991a1a169c06d80d10dca0214301807b0d26007c34984ed0dca02c411e80f50b82162c10340b1857e0b0425f862b10ba2c1c5548110803f2d84257842508420afc1608000803303cc037800f010e043404c82bb0126028c0528023041201ec3498019010a007c0dc81c303ca049422d80af0331007e34986e509da1c1c44f88a1114a2154415885f0f8a21cc3a88a810c5a0b0416981d1099a142a00cc06f041201ec04c82bb0d2603cc0078087021a024c05180a50046006406981990e0e227c452885510be1d443098a81003e18b459382670cd619c40e281ad03e2108407584ed0f8a0b1461b8d71065e020c17e80fd069a085a00cc373028e087c59e80190b4e17cc11f83430c1202c469841478d2619ac342861301b621443728abc822f02b409a808281e701bc0078087021a026415d80930146008c04684eb01e60e441ca81991a1a169c06880850c0601ec349874f122e21743808115960e2aa43fb8111844e2a02079c00f010e024c04684eb00de043404c82bb014a1bac104807b0d261adc3a78cb910ba19c43378aa9149a056c28440eb837202740d28de881b7169c0e1809d03ca069409c806c81a30dcc06d80d102150366264815c81af077c36140d38dce23e205bc4c909b20d4436240b58372088c0d281a719fe01b40e08139048902be0e181b9013a07940d2813919fe042a04ec1c30445006637e85a70b660062047c8c501b501d654d808280d70afc0bc4069885211d43c6401f8cde22c2007c7170e4e003c00f85ad0a76144c52583df1562036400a8c010192081408883ab179e) (ReplayFast.packedGroup 6 0x29c00580ad03a2045c09b8df90cee03b42c7807f01fa01f43b8889f114a1f2c42f80cb0ea22a1c3bc82c1018a05fc163400b811a0094052802d00de021405181010d72010c0cc8023008e13cc2de807b041a02dc00540a783320aec016858519d60684087867f047e224444586910d3a1a7c33480cb15421fbc23882c101e6029a005c20d011a0094052802d00de021405181010d72010c0cc8023008e13cc2de807b0236020c00580b30126109c06b8b41018220f409780b48017036c0f48891072221540058cfb0c2502ce27380cd075a0424005851b0806182c09d80b2819b195c273866b0c8e182c36782b30199046e0118067804a182c30480668083139c32b80490082063449585de81db0684096889111160afc16087cb10d61fbc08e82de816f154c2a780d90106024c0978427168220f406080b58d3e02da023c1af001f003c125823901d9005e052802d00de021415d80370146040435c80430332009429d8023008e005c6984043857a01e41ca87e7113a049c5d580b50882010c25e827903a2074c08d403780461cc430180f6805300dc0144019806e00620a4c037049d051e01b814e807f00dc01f4143806e080a005c00b0825050601b8234827f00dc0de413d806e241a09cc03709c904de01b85a4825f00dc30c412d806e14ba094c0371205047601b836a823300dc5244117806e1cea08ac00b0239044601b8254821f002c08c410d80161f0207ac03701e9042e01b874c820f00dc083400d8016003207bc00b01ed041601b827c81f300dc65540f3806e0f6a075c0371591038601b88e080ef00dc03b40db806e295206cc0370e49035e01b8b4881a700dc3dd40cb806e1f12064c0370f85030e01b868c818300dc54840bb806e1c1205ac0370e0d004e0058012816300dc2b640af806e15aa055c0370661029e01b8708805b002c016409f80160e3204ec0370ddd026e01b86f080ff19e409e4073835e0532033c0c90a29017e1d7871d1781011e005853b15622b0c3238015132e0eac121833f002e182415c816500b2079c08740318192146a012c00b004a01bc10480f70132002c01b802d010e000c2c4866d010a2384377889110aa20ac57d8031001600b40018be1010d010e01b817a804b01bc104807b010e021401280930226011c38f804300be13ac276808d03861fec02ac0830602015202fc0370afd010e005807b005a029435c82bb008613c4277805f00ce072c197807303a601fc2c880fc80e70d9c2c9882e80cf2a8c540405f80161ae4052802d0576010c27684eb011a070c060808301562f3a021c03700be03d404d87c3092e010c406885d0b22214433c80bb14fa2a040e58066808f021c03980470e3e0aea039c6d5059a0b3c55940478016021c36a805f10ba29f4406802d014a1ae402387e30a1219e433b882b08aa015639880a2808f002c01b82c1057e1b54043802d014a030c16980dd10d61644448825700cd009638f820900f6021c042806f0576009417e8073008e13ac276808d0a86070c558806b00b22f3c21a8437010603e400a830118760e9c0514047801600dc042802d0f862144123800b006e00b404387c3104e01543e3888b10a21fdc42e87a90892021435c804700861cc408086110de1011e005802d014a030c06080bb05aa039c30b87550f7e1f542818175008e2bf418581f503e60ab410c4073801600dc16582cf059a0b0415f86d5010e00b4559807302ea19e461180ca80e7002c01b86d5059e027401640258412021c15d807b00de0094039407f89e20dec0ba80950a1a2abc6eb4073801602140168073001600dc01680a1010a01fc05287310146040404f84f109de03f4197812f0396217444e82d709721f2c22a40a18b220c1a04fc0370fee1f0c3e2885d113a214444581570972375c228407f806e0d9c2c980c31001009600582bb010a01bc016802500e719e41b281d30a010096005803700de01ec01680850daa01cc44e82bb10ba12e416082bf00fe029439880a3013e0fcc1fd8175004a11542c988ae813f002c03780850e62028c15f802d014a027c1838afd1652113a04fc5850b12070c5fc8062813b2adc2c9881281370d9c2c980c308ad01fe0058037011a13ac15d807b005a02943928073106a217444e818300fe09c404d81070f8622444288257156e375c04a409b89d6029415f82c1073a000429480c707e611ec0e88b5910ad01fe01b869f050101ce01b8b0715522b3c09787f704ae2adc160817506a61422033c061012a209419384db07e2108422640638386150c27385f903ca1cc46ea405f806e045202cc1c30a65010e6568037806e002e3948717001500ce4a68614803f0fcc0ba8327054a0d2c04f801e805313b455480288057080417b40298fea141c050807680171c9c005401987e605d4197843b0b1600cc03b400f827e073c0f2400b84820064224800f0046002c28e8543014a028c15d8099010e01bc014860300f61a4c02e808500ce017c37284ed03322c4444f88a110aa217c3e28873163607c402c8c37008600aa02ec0a30602038c08b402980de003c04380990576028c05280190046002c2a1851d0892180c03d86930052034c0cc8b11113e2274450885510be21cc5938b1b083a07c402c806b09da09ec3e28085186e00ac10682a700ca012c5be86c28057)) (q (ReplayFast.packedGroup 6 0x33ac289860b0079004609a81050c16008a007c00f000f00b40528731014601ec03782bb03320e5400380ad1bf204dc01580830022023400985bd005e32f465d889f114a19dc2c7885f030e039c3bc82c680270044003802b015a1cc40518199004601bc15d807b0026021c0d7805f00d5004601680a50056020c03782bb00f61cc40518007015a37e40cc8395069e00c404380a1002216245f181151976225c34e85c30ea212b2008c02d00f61cc405181990046001c056802b0a3a020c18282bb026e0e541a78047002e161408a8011197500de222802c806300b405280a301060c1403782bb026e06641ca834f0a76013c018811519762b6409e869d0b72170c4488897033a14c4163885510be1d4403f841d078a1854107862e806302940168305026e37e41ca834f0b0a163c2c68513012a03f41f58057113e227445188a510aa1f643a8861700e6072425683d700d200c2015c02d000e02b40cc8731014601bc15d80a7011a02cc04386bb002700b4052808d09d601ec15d80a1014604dc0cc8013022a32ec56c869d0b8e2244449888b042a041c09f881d058a0e74000847907e60f72009c02d014a01ec15d80a1011a04dc6fc859301ce01642e385c5058d004609e869d0336114a003c02d00f601bc3988089000e004c04380a30332008c01b808d00b216e40158113009a022c0088585199d004605e8239029a07940d38dd500220da404f85dd002900ae2738657005616140db81150cfe0acc533402b817a08e40a681e5034e004404f802b0029027e05e818f0296078202cc02d014a023403d82bb189232f465d889f0cf219dc2c9873f020e025462982c5058608aa01bc0bd000e022403d806f0e62004c01182bb0a3a011c026803700b216140db811501820acc34e869f045a18242298201091a05cc1dc4059808e005a01bc02d00f601bc39880890026028c0cc8023008e0aec01b8cba802700b404382bb014606641a781430b1213b45f182c50586045465d88910d3a1a7c2e1882b17ce0002003c089010e0aec39880a3033201ec09a808d005a13ac07f820d00de02dc04984270142036404f85c7000e0b0c063801300b22172003c0d3000e0442009c0a500de004c0bb80c6813f18e46244089814a00b439880a303320aec1ca834f00de02ac044808d0b7a1d040178cbd19760b0c44f889d0cf2161405e873f0fb2027c01884f501250226398808881eb067409e4089817a0222055c7310146066401180b5057601ec0d7806b017a027a035c04f011a13f40378093015616e403540ab805a02941ca834f189232f465d889f113a126c33c83390e7e1f640a888170daa02aa027c1af0a76013a05dc0bb010d03b604380f5012502ee3e48092801f003c0114063833a05641e6404f80c6096a007c24b001e06dc062823f0685001630580050c12013a01ec10d0212237200dc0bb00460ebc17a80ed0d5a182c1248d93132e00f40b2801a803b03140804005803a0012087c26f0009013e0278004807b00f4002410d82460012084c1670009004e00982588073004c01c410583120012080c849000903ee0b480048103020400240f388b20012077c7530009009e009802681db119c002400d801a0012074c6610009038e55d800481b7366400240d79096001206ac16f0009033600987688193004c18440c586de0012060c1e3000902f6187800481770c44002406d800a1164424826b06e201b205bc11f000902d605e80048167001406a884908b209ac61c40a7800a07bc0f6400790c2001a04fc005017a153c0b3875303fe077409982b3045d022600280bd0a762ac43a9804105ca027c159822f03fe08040b540678112027202ccacf00b100c62c7858d012a019c0184089821a16241ab406d800a33ac044806c812f00142a385d5158a2f5c2a0853107be16ac0778601082902166d88004806b0014187803480f3062c0024073872624ca035c005035e01cc0d381a5135e33b2033c2c5064d017e305805d800a153c0b340598b260d640d040478a8601ac02c84351b39010600281e303ba33ac13a40138592001610480230026000c023808d09e601ec0028099005a010408080a3014a021402e83af048201bc33681190346042c09c80ad1122217402f80cb062a092416086910241017601680410146001404c80470026000c04684f30332021415e80550bfa01ba018c58d0b1e025421d803080ab10fc064888a808f008c00985d5008200b404280a30006011c04383d11122217c03d8055033229b434886ad10a61c6202ac041005a004c0428003008e021c08082bd0285011e00980230baa2b1407d84b10415004e00280130083082412080050e4203da01dc5d50a762ac46ba40318f660412012c08d0a4e020a005c5fd01ed001600580050e62025c3518022800b1c7c005808500aa0904011807b00ba023400580850e62038c05680250076024c2138553005a040405182bb000a066402384f30b7a029c03340058aa60e5415e8079000a1d0442e85b90b8e17140d78073018e31dc0d381ab006100ee2a9803b0cae06342d7804080bb002c042873100b9010e07480ba8077139c01d40378b0a005e0e1814d11aa069c2bb400b84821c7c01b801304120aec01b80a5005a01bc04280a302021ae40218023002e023403d8199004a13f402385bd09e6) (ReplayFast.packedGroup 5 0x3bc02e81330082161406d80e301ae027407c8347033202044488893112e0b14161810b030e0f4c42f8873138a0002008c005005a001c05280f70006003c04684f3001602f4106844900f601bc3368009014603fc00d80b5009215740cc8067010e03c41a7803700aa224c4458897002a042c1f983fb058a0b0c43987ef028e1d4425480190fa6016c064801e801f002c05e81fb076e0082005c3b501a900263908023000a002a003c099000b082438f80230bfa00b405282bb00f601bc39880a3000e0cb4002808d001e13cc2de8011010e162400980ad1bf204dc05080270012227c44e873f159e1fd466d80eb00ee02bc03f8061058e20740be8477085614b2004c02d014a162404685bd09e601ec094802f00fa0a5c22887f91122222c08387ef00ee00240574013805a029439880a3002201bc002808d0576003c2de80870b1201ec5378093000e0cb400986750512010c1b08363113e227433b821d0e7e041c3fa878b00ee02a409880b700e9004e016806f0e62001404682bb001e16f400880870b1213cc003832d014601ec34e869f0026020c097821104be08543c5881d0052028444e8477005e065c33c8016802700b4002808d0576003c2de807b00de0044043858914de02dc0494011800a003c003873100f6008c052808d057616f4279832d014601bc00980ad026e0044144889f113a228c42f80cb0fea1d3c63d83fd0c561de40498039007e01b409580e50732020c0cd8760802301bc04682bb0b7a13cc051801d0022161467580c5047e0d0c19f8125072202c43f9802e803b021400e8cea8027023405182bb01d202d467580110512227c42f874f00be024a008c02d0056378c04684f30d3a1a7c008809d03420d8c0094011805a02942c7858d01ce0042015c08d11221cfc305805d15ba024a008c083011a13cc0084013805a0294041808d00fe004609782c6800b001c1968731014601ec03782bb0a3a0044041800f002602b40028087014a00b42768589004e028418281371bf200c401580e7012a03f416387870f5e015c2e1889f113a032c3fa807700a6002605480cd001211da018c0a5005a37e41cc8451058e0a5c448889701ce1d94415885f01960d8c0ce80bf02be2d0c054819f0199009e0e3869d113e227442f87f5011e18aa00bc0a5005a0e642c484ed08a20b1c448888b00fe20ac3f780bf0a1602440574005801e14ec07780050045004e00780070e62005c01180e90025005e10680a3004e005a015c02d06c603d2013c543017a2ac449181fa802f00b4043858909da01bc0498113017603b463880dd0cf219dc41581b1112203ac01340138a76))) (q (q (ReplayFast.packedGroup 4 0x2f400780710126000c03d806f0cda002405180b5009a03ec15b81f1007602342798427108a18bc06f885d05ea2b3c1d789610331003e002802d014a001c07b800300f601bc33680090146003c05682a700220234279801501060c1400980870b12027402888911126225c42a882b0e7e217c0d9875100c6123c54680d080270014003802d001e02b400480a3002a020c182804b054e0194224807b00de19b407b854f0026066401183af002e2244449889710aa217c43987510c2627145aa85950922172200bc007005a01bc336809b013a0d1c2c28b8b00b9004e01680070cda028c21f8013006d0056002802d000e029407b800300220234279800f015a01ec037866d0012028c00d8199087e0d3c01b80551122224c445810b058a0b0c42a88730fde18546188b55038a12440798019010d0046002802d000e003c056806501ee000c037866d0012028c03c8543009600440438589013a0384009c89307d621cc30e846e8023001407b85d50a862b0c5588145002a22f4011400f800a00b400380f7000601ec037866d001e023427980110106004c043858902920274070889111260fcc42a882b0e7e217c0d986151196123c54681b101720002009c005005a001c07b800f002200d40418003011a13cc05e807b00de19b400480a30a9e) (ReplayFast.packedGroup 2 0x28c18282a70cda011401981c909e610fc1a780370fb6015444b810b07e21a54162818700010036001801b010a16ac0064013800a00b4003800900de03dc001800f0022002c056866d0146175406780970332020c1a787db060a10040a04011805a001c037808702261624070400b800a00b400380f70016)) (q (ReplayFast.packedGroup 1 0x3c0498011001602b41538013011a008c0068083060a011401981c50002043c1a3810b0136030c0a088910d2a040c39f8024800300b4003807b0012) (ReplayFast.packedGroup 0 0x230c060904002802d000e0024051807b00de03dc33681850006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h52 h53 h58 h59 h64 h91 h112 h113 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z929 91),Z4123,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1720,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u71 Z308 71),Z3840,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),Z1889,Z2784⟩,⟨⟨Z528,Z3948,Z528,Z528⟩,Z1387,Z2126,Z3227⟩,⟨⟨(R u7 Z701 7),Z4036,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1523,(R (R Z2327 u105 105) u125 125),Z3436⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z981,(R Z4148 u53 53),Z981,Z981⟩,Z1749,Z2579⟩,⟨⟨(R u1 Z373 1),Z3884,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1172,(R u70 Z1944 70),(R Z2829 u53 53)⟩,⟨⟨Z578,(R Z3969 u53 53),Z578,Z578⟩,Z1415,Z2188,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨(R Z763 u48 48),Z4056,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1560 u27 27),Z2360,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4164,Z1041,Z1041⟩,Z1789,Z2680⟩,⟨⟨Z437,Z3908,Z437,Z437⟩,(R u57 Z1226 57),(R u71 Z1991 71),(R Z2883 u64 64)⟩,⟨⟨Z625,Z3993,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),Z2253,Z3323⟩,⟨⟨(R u113 (R u65 Z834 65) 113),(R Z4087 u60 60),(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1595,Z2396,Z3550⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3789,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),Z1837,Z2697⟩,⟨⟨Z478,Z3928,Z478,Z478⟩,Z1307,(R u112 Z2048 112),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z661 70),Z4014,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,Z2269,Z3380⟩,⟨⟨Z880,Z4106,Z880,Z880⟩,(R u65 Z1673 65),Z2421,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z942 91),Z4128,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1727,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u71 Z312 71),Z3868,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R Z1901 u69 69),Z2797⟩,⟨⟨(R Z551 u44 44),Z3955,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1399 u27 27) u60 60),(R (R Z2141 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4041,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1529,Z2335,Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z992,Z4152,Z992,Z992⟩,Z1758,Z2613⟩,⟨⟨(R u1 Z385 1),Z3896,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1184,Z1958,Z2838⟩,⟨⟨Z590,(R Z3973 u60 60),Z590,Z590⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨Z786,(R Z4060 u60 60),Z786,Z786⟩,(R u91 Z1566 91),Z2365,Z3509⟩⟩,⟨⟨⟨Z187,Z3754,Z187,Z187⟩,(R Z1053 u69 69),Z1799,Z2684⟩,⟨⟨Z451,Z3914,Z451,Z451⟩,Z1269,(R u71 Z2000 71),(R u128 Z2896 128)⟩,⟨⟨Z633,Z4002,Z633,Z633⟩,Z1482,Z2257,Z3331⟩,⟨⟨Z849,Z4091,Z849,Z849⟩,(R Z1611 u64 64),(R Z2404 u48 48),Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),Z1847,(R Z2750 u125 125)⟩,⟨⟨(R Z498 u27 27),Z3932,(R Z498 u27 27),(R Z498 u27 27)⟩,(R (R Z1319 u89 89) u122 122),Z2060,(R u57 Z3124 57)⟩,⟨⟨(R u70 Z670 70),Z4020,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,Z2283,Z3386⟩,⟨⟨Z892,(R Z4110 u60 60),Z892,Z892⟩,(R u113 (R u65 Z1685 65) 113),Z2434,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,Z4133,Z953,Z953⟩,Z1736,Z2560⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3876,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),(R u6 Z1918 6),Z2806⟩,⟨⟨Z556,Z3959,Z556,Z556⟩,(R u91 Z1404 91),Z2161,Z3257⟩,⟨⟨(R u71 Z727 71),(R Z4045 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2346,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3715,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,Z1769,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,(R u7 Z1968 7),Z2853⟩,⟨⟨(R Z601 u5 5),Z3977,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1451,(R (R Z2217 u105 105) u123 123),(R u128 (R u112 Z3310 112) 128)⟩,⟨⟨(R u1 Z800 1),Z4078,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1575,(R u112 Z2369 112),Z3515⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3775,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1069 6),(R Z1822 u52 52),Z2689⟩,⟨⟨Z459,Z3918,Z459,Z459⟩,Z1274,Z2005,(R u57 Z2924 57)⟩,⟨⟨(R u6 Z642 6),(R Z4006 u53 53),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,(R u112 Z2261 112),Z3339⟩,⟨⟨Z860,Z4096,Z860,Z860⟩,(R u128 Z1629 128),(R u112 Z2412 112),Z3570⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3828,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,Z1852,Z2766⟩,⟨⟨(R u91 Z506 91),Z3936,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1365 91),(R u57 Z2074 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4026,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,Z2302,Z3415⟩,⟨⟨Z898,Z4114,Z898,Z898⟩,Z1696,(R u128 (R u112 Z2471 112) 128),Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z974 u52 52),(R Z4137 u60 60),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1744,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3880,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R u6 Z1924 6),Z2814⟩,⟨⟨Z568,Z3965,Z568,Z568⟩,(R u91 Z1409 91),(R (R Z2168 u105 105) u122 122),(R u128 Z3295 128)⟩,⟨⟨Z739,Z4050,Z739,Z739⟩,Z1544,(R u112 Z2356 112),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3721,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,(R Z4160 u53 53),Z1034,Z1034⟩,Z1778,(R u113 Z2636 113)⟩,⟨⟨Z425,Z3904,Z425,Z425⟩,Z1214,(R u7 Z1976 7),Z2859⟩,⟨⟨Z616,Z3983,Z616,Z616⟩,Z1457,(R (R Z2222 u105 105) u123 123),Z3319⟩,⟨⟨(R u65 Z821 65),Z4083,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1584,Z2382,Z3524⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3783,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1076 6),Z1826,Z2693⟩,⟨⟨Z468,Z3922,Z468,Z468⟩,(R Z1292 u58 58),(R Z2033 u48 48),(R u128 Z3095 128)⟩,⟨⟨(R u6 Z650 6),(R Z4010 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2265,Z3373⟩,⟨⟨Z870,Z4100,Z870,Z870⟩,(R u1 Z1653 1),(R u112 Z2416 112),Z3591⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3833,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R (R Z1876 u5 5) u53 53),Z2771⟩,⟨⟨(R u91 Z516 91),Z3944,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),(R u128 Z3199 128)⟩,⟨⟨(R u7 Z694 7),Z4030,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1518,Z2317,Z3427⟩,⟨⟨(R Z919 u27 27),Z4119,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1707,(R u112 Z2483 112),Z3629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z933 91),Z4125,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1721,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),Z1892,Z2787⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,Z1389,Z2135,Z3231⟩,⟨⟨(R u7 Z703 7),Z4037,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1525,(R (R Z2328 u105 105) u125 125),Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3691,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z4149,Z986,Z986⟩,Z1751,Z2583⟩,⟨⟨(R u1 Z377 1),Z3885,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1176,(R u70 Z1949 70),Z2833⟩,⟨⟨Z579,(R Z3970 u53 53),Z579,Z579⟩,Z1416,(R (R Z2191 u44 44) u59 59),(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u112 Z772 112),Z4057,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u91 Z1561 91),Z2361,Z3503⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z1045,(R Z4165 u60 60),Z1045,Z1045⟩,Z1794,Z2681⟩,⟨⟨Z440,Z3911,Z440,Z440⟩,(R u57 Z1234 57),(R u71 Z1993 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3995,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2254 112),Z3324⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4088,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1601,Z2398,Z3557⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3791,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),Z1839,Z2736⟩,⟨⟨Z481,(R Z3929 u53 53),Z481,Z481⟩,Z1312,Z2049,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z664 70),Z4015,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1497,Z2273,Z3382⟩,⟨⟨Z882,Z4107,Z882,Z882⟩,(R u113 (R u65 Z1676 65) 113),Z2422,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3652,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,(R Z4129 u60 60),Z947,Z947⟩,Z1730,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u71 Z313 71),Z3873,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2800⟩,⟨⟨(R Z552 u44 44),Z3956,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1400 u27 27) u60 60),(R Z2142 u58 58),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z717 71),Z4042,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1530,Z2336,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3710,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z995,(R Z4153 u53 53),Z995,Z995⟩,Z1760,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3897,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1186,(R u7 Z1962 7),Z2839⟩,⟨⟨Z593,(R Z3974 u60 60),Z593,Z593⟩,Z1427,(R (R Z2195 u44 44) u59 59),(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,(R u91 Z1571 91),(R u112 Z2366 112),Z3510⟩⟩,⟨⟨⟨Z188,Z3756,Z188,Z188⟩,Z1057,Z1800,Z2686⟩,⟨⟨Z453,Z3915,Z453,Z453⟩,Z1270,(R u71 Z2002 71),(R u128 Z2902 128)⟩,⟨⟨(R u6 Z635 6),Z4003,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1483,Z2258,Z3333⟩,⟨⟨Z854,Z4092,Z854,Z854⟩,(R Z1612 u64 64),(R u112 Z2409 112),Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1849,Z2753⟩,⟨⟨(R Z500 u27 27),(R Z3933 u60 60),(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2067 57),Z3158⟩,⟨⟨(R u70 Z673 70),Z4021,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,Z2297,Z3388⟩,⟨⟨Z894,Z4111,Z894,Z894⟩,Z1693,(R u128 (R u112 Z2464 112) 128),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z4134,Z962,Z962⟩,Z1741,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3877,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),(R u6 Z1920 6),Z2811⟩,⟨⟨Z561,Z3960,Z561,Z561⟩,(R u91 Z1405 91),(R (R Z2164 u105 105) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4046,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1537,Z2348,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,Z1773,(R u113 Z2623 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3901,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u7 Z1971 7),Z2854⟩,⟨⟨(R Z602 u5 5),Z3978,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1452,(R (R Z2219 u105 105) u123 123),(R u128 Z3312 128)⟩,⟨⟨(R u1 Z804 1),Z4079,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,(R u112 Z2371 112),Z3517⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3776,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1071 6),(R (R Z1823 u44 44) u52 52),Z2690⟩,⟨⟨Z460,Z3919,Z460,Z460⟩,Z1277,Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u6 Z644 6),Z4007,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,(R u112 Z2262 112),Z3341⟩,⟨⟨Z863,(R Z4097 u53 53),Z863,Z863⟩,Z1640,(R u112 Z2413 112),Z3581⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3829,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,Z1857,Z2767⟩,⟨⟨(R u91 Z510 91),Z3937,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 Z2076 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z686,(R Z4027 u53 53),Z686,Z686⟩,Z1514,Z2304,Z3417⟩,⟨⟨Z902,Z4116,Z902,Z902⟩,Z1701,(R u128 (R u112 Z2473 112) 128),Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z975 u52 52),Z4138,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1745,(R u113 Z2570 113)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3881,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R u6 Z1925 6),Z2815⟩,⟨⟨Z569,Z3966,Z569,Z569⟩,(R u91 Z1410 91),(R Z2169 u122 122),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z745,Z4051,Z745,Z745⟩,Z1549,(R u112 Z2357 112),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,(R Z4161 u53 53),Z1035,Z1035⟩,Z1780,(R Z2645 u123 123)⟩,⟨⟨Z431,Z3905,Z431,Z431⟩,Z1215,(R u7 Z1977 7),Z2863⟩,⟨⟨Z618,Z3984,Z618,Z618⟩,Z1462,(R u112 Z2250 112),Z3320⟩,⟨⟨(R u65 Z824 65),Z4084,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,Z2393,Z3540⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3784,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1077 6),Z1828,Z2694⟩,⟨⟨Z469,Z3925,Z469,Z469⟩,(R Z1293 u58 58),(R Z2035 u48 48),(R u128 Z3096 128)⟩,⟨⟨(R u6 Z651 6),Z4011,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1492,(R u112 Z2266 112),Z3375⟩,⟨⟨Z872,Z4101,Z872,Z872⟩,(R u1 Z1655 1),(R u112 Z2418 112),Z3593⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3835,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),Z1880,(R Z2776 u53 53)⟩,⟨⟨(R u91 Z519 91),Z3945,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u57 Z2083 57),(R u128 Z3200 128)⟩,⟨⟨(R u7 Z695 7),Z4031,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1519,(R (R Z2323 u105 105) u125 125),Z3432⟩,⟨⟨(R Z924 u27 27),(R Z4120 u60 60),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1710,(R u121 (R u113 Z2516 113) 121),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z935 91),Z4126,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1724,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u71 Z310 71),Z3861,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),Z1895,Z2788⟩,⟨⟨Z530,Z3953,Z530,Z530⟩,Z1392,(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4038,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2329,Z3439⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3696,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z987,(R Z4150 u60 60),Z987,Z987⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3886,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1178,(R u70 Z1950 70),Z2835⟩,⟨⟨Z580,Z3971,Z580,Z580⟩,Z1417,(R Z2192 u44 44),(R u128 Z3303 128)⟩,⟨⟨(R u112 Z778 112),(R Z4058 u53 53),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1562,Z2362,Z3505⟩⟩,⟨⟨⟨Z161,Z3746,Z161,Z161⟩,⟨Z1048,(R Z4166 u60 60),Z1048,Z1048⟩,Z1795,Z2682⟩,⟨⟨Z443,Z3912,Z443,Z443⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3997,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2255 112),Z3325⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,(R Z1609 u64 64),Z2399,Z3559⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3792,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),Z1841,(R u113 Z2738 113)⟩,⟨⟨Z487,(R Z3930 u53 53),Z487,Z487⟩,(R (R Z1317 u89 89) u122 122),(R u112 Z2051 112),(R u57 Z3117 57)⟩,⟨⟨(R u70 Z667 70),Z4016,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,Z2276,Z3384⟩,⟨⟨Z886,(R Z4108 u53 53),Z886,Z886⟩,(R u65 Z1679 65),Z2424,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z4130,Z951,Z951⟩,Z1731,(R u113 Z2537 113)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3874,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1144 71),(R u6 Z1914 6),Z2801⟩,⟨⟨(R Z553 u44 44),Z3957,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1402 91),(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z4043 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2337,Z3458⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3712,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z4154,Z998,Z998⟩,Z1763,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3898,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1187,(R u7 Z1965 7),Z2846⟩,⟨⟨Z596,Z3975,Z596,Z596⟩,Z1428,(R Z2196 u59 59),(R u128 Z3308 128)⟩,⟨⟨(R u1 Z795 1),Z4062,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1572 91),(R u112 Z2367 112),Z3512⟩⟩,⟨⟨⟨Z189,Z3757,Z189,Z189⟩,(R u6 Z1063 6),(R (R Z1820 u44 44) u52 52),Z2687⟩,⟨⟨Z454,Z3916,Z454,Z454⟩,Z1271,(R u71 Z2003 71),(R u128 Z2903 128)⟩,⟨⟨(R u6 Z638 6),Z4004,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1484,Z2259,Z3335⟩,⟨⟨Z856,Z4093,Z856,Z856⟩,(R Z1613 u64 64),(R u112 Z2410 112),Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3826,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),Z1850,Z2764⟩,⟨⟨(R u91 Z503 91),(R Z3934 u60 60),(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1321 u122 122),(R u57 Z2070 57),Z3178⟩,⟨⟨(R u70 Z676 70),Z4022,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,Z2299,Z3390⟩,⟨⟨Z895,Z4112,Z895,Z895⟩,Z1694,(R u128 (R u112 Z2467 112) 128),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R Z4135 u53 53),Z972,Z972⟩,Z1742,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3878,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R u6 Z1921 6),Z2812⟩,⟨⟨Z564,Z3961,Z564,Z564⟩,(R u91 Z1407 91),(R (R Z2166 u105 105) u122 122),(R u128 Z3291 128)⟩,⟨⟨(R u71 Z730 71),Z4047,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,(R Z2351 u48 48),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,(R Z4158 u53 53),Z1003,Z1003⟩,Z1774,(R u113 Z2624 113)⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,Z1207,(R u7 Z1973 7),Z2856⟩,⟨⟨Z610,Z3979,Z610,Z610⟩,Z1453,(R (R Z2220 u105 105) u123 123),Z3317⟩,⟨⟨(R u1 Z806 1),Z4080,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1578 91),Z2372,Z3519⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3778,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1073 6),(R (R Z1824 u44 44) u52 52),Z2691⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,Z1283,Z2017,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z647 6),Z4008,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,Z2263,Z3352⟩,⟨⟨Z866,Z4098,Z866,Z866⟩,(R u1 Z1644 1),(R u112 Z2414 112),Z3582⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3830,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1116 7),Z1863,Z2768⟩,⟨⟨(R u91 Z512 91),Z3938,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2078 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4028,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1516,Z2306,Z3422⟩,⟨⟨Z905,Z4117,Z905,Z905⟩,Z1704,(R u128 (R u112 Z2475 112) 128),Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z976 u52 52),Z4139,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1746,(R u113 Z2571 113)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3882,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1168,(R u70 Z1938 70),Z2823⟩,⟨⟨Z576,Z3967,Z576,Z576⟩,(R u91 Z1411 91),Z2170,(R u128 Z3297 128)⟩,⟨⟨Z751,Z4052,Z751,Z751⟩,Z1550,(R u112 Z2358 112),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,(R Z4162 u60 60),Z1037,Z1037⟩,Z1783,Z2675⟩,⟨⟨Z433,Z3906,Z433,Z433⟩,(R u57 Z1223 57),(R u7 Z1978 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z619,Z3989,Z619,Z619⟩,Z1468,Z2251,Z3321⟩,⟨⟨(R u113 (R u65 Z828 65) 113),(R Z4085 u53 53),(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1589,Z2394,Z3545⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3786,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),Z1832,Z2695⟩,⟨⟨Z473,Z3926,Z473,Z473⟩,(R Z1294 u58 58),Z2038,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4012,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1493,(R u112 Z2267 112),Z3376⟩,⟨⟨Z873,Z4102,Z873,Z873⟩,(R Z1661 u49 49),Z2419,Z3596⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3837,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1124 7),Z1883,Z2782⟩,⟨⟨Z522,Z3946,Z522,Z522⟩,Z1375,Z2117,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4032,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1520,(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨⟨Z925,Z4121,Z925,Z925⟩,Z1715,(R u121 (R u113 Z2519 113) 121),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z939 91),(R Z4127 u53 53),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1725,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u71 Z311 71),Z3866,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1132,(R Z1900 u69 69),Z2796⟩,⟨⟨Z532,Z3954,Z532,Z532⟩,(R (R Z1398 u27 27) u60 60),(R (R Z2140 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z709,Z4039,Z709,Z709⟩,Z1528,Z2334,Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z4151,Z990,Z990⟩,Z1754,Z2594⟩,⟨⟨(R u1 Z382 1),Z3895,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1181,Z1952,Z2836⟩,⟨⟨Z584,Z3972,Z584,Z584⟩,Z1420,(R (R Z2193 u44 44) u59 59),(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u112 Z784 112),Z4059,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u91 Z1565 91),Z2363,Z3508⟩⟩,⟨⟨⟨Z163,Z3749,Z163,Z163⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,Z2683⟩,⟨⟨Z450,Z3913,Z450,Z450⟩,(R Z1237 u27 27),(R u71 Z1999 71),(R u128 Z2890 128)⟩,⟨⟨(R Z630 u69 69),Z4001,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,(R u112 Z2256 112),Z3328⟩,⟨⟨Z847,Z4090,Z847,Z847⟩,(R Z1610 u64 64),Z2401,Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),Z1846,(R u113 Z2745 113)⟩,⟨⟨(R Z495 u27 27),Z3931,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R Z1318 u89 89) u122 122),(R u112 Z2054 112),(R u57 Z3118 57)⟩,⟨⟨(R u70 Z668 70),Z4019,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,Z2280,Z3385⟩,⟨⟨Z889,Z4109,Z889,Z889⟩,(R u113 (R u65 Z1682 65) 113),Z2425,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z4131,Z952,Z952⟩,Z1733,Z2541⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3875,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1915 6),Z2802⟩,⟨⟨Z554,Z3958,Z554,Z554⟩,(R u91 Z1403 91),Z2158,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z726 71),Z4044,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2339,Z3465⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3713,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,(R Z4155 u60 60),Z999,Z999⟩,Z1768,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3899,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,(R u7 Z1967 7),Z2847⟩,⟨⟨Z599,Z3976,Z599,Z599⟩,Z1450,Z2214,(R u128 (R u112 Z3309 112) 128)⟩,⟨⟨(R u1 Z798 1),Z4077,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1573 91),(R u112 Z2368 112),Z3514⟩⟩,⟨⟨⟨Z190,Z3763,Z190,Z190⟩,(R u6 Z1067 6),(R Z1821 u44 44),Z2688⟩,⟨⟨Z457,Z3917,Z457,Z457⟩,Z1272,(R u71 Z2004 71),Z2908⟩,⟨⟨(R u6 Z641 6),(R Z4005 u53 53),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1485,(R u112 Z2260 112),Z3337⟩,⟨⟨Z858,Z4095,Z858,Z858⟩,(R u128 Z1623 128),(R u112 Z2411 112),Z3569⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3827,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),Z1851,Z2765⟩,⟨⟨Z504,Z3935,Z504,Z504⟩,(R u91 Z1353 91),(R u57 Z2072 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4025,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,Z2301,Z3412⟩,⟨⟨Z896,Z4113,Z896,Z896⟩,Z1695,(R u128 (R u112 Z2469 112) 128),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z973 u52 52),Z4136,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1743,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3879,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R u6 Z1923 6),Z2813⟩,⟨⟨Z565,Z3962,Z565,Z565⟩,(R u91 Z1408 91),(R (R Z2167 u105 105) u122 122),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u71 Z732 71),Z4049,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1543,(R Z2353 u48 48),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z4159 u53 53) u60 60),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1777,(R u113 Z2632 113)⟩,⟨⟨Z424,Z3903,Z424,Z424⟩,Z1213,(R u7 Z1974 7),Z2857⟩,⟨⟨Z613,Z3981,Z613,Z613⟩,Z1454,(R Z2221 u123 123),Z3318⟩,⟨⟨(R u1 Z809 1),Z4081,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1579 91),Z2374,Z3521⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3780,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1074 6),(R (R Z1825 u44 44) u52 52),Z2692⟩,⟨⟨Z466,Z3921,Z466,Z466⟩,(R Z1291 u58 58),Z2023,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z648 6),(R Z4009 u60 60),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,Z2264,Z3372⟩,⟨⟨Z868,(R Z4099 u60 60),Z868,Z868⟩,(R u1 Z1647 1),(R u112 Z2415 112),Z3589⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3832,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1118 7),(R (R Z1875 u5 5) u53 53),Z2770⟩,⟨⟨Z513,Z3943,Z513,Z513⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2080 57),(R u128 Z3198 128)⟩,⟨⟨(R u7 Z691 7),(R Z4029 u60 60),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1517,Z2311,Z3425⟩,⟨⟨Z911,(R Z4118 u53 53),Z911,Z911⟩,Z1705,(R u128 (R u112 Z2477 112) 128),Z3627⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z977 u52 52),Z4147,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1748,(R u113 Z2573 113)⟩,⟨⟨Z368,Z3883,Z368,Z368⟩,Z1170,(R u70 Z1940 70),Z2824⟩,⟨⟨Z577,Z3968,Z577,Z577⟩,Z1412,Z2181,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R Z761 u48 48),Z4053,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1555 u27 27),(R u112 Z2359 112),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z4163,Z1039,Z1039⟩,Z1786,Z2679⟩,⟨⟨Z434,Z3907,Z434,Z434⟩,(R u57 Z1225 57),(R u71 Z1988 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z622,Z3991,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),Z2252,Z3322⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1592,Z2395,Z3546⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3787,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z1833,Z2696⟩,⟨⟨Z474,Z3927,Z474,Z474⟩,(R Z1295 u58 58),(R u112 Z2042 112),(R u57 Z3106 57)⟩,⟨⟨Z656,Z4013,Z656,Z656⟩,Z1494,(R u112 Z2268 112),Z3378⟩,⟨⟨Z876,Z4103,Z876,Z876⟩,(R u65 Z1670 65),Z2420,Z3610⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3839,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),Z1886,Z2783⟩,⟨⟨Z527,Z3947,Z527,Z527⟩,Z1386,Z2124,Z3211⟩,⟨⟨(R u7 Z700 7),Z4035,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1522,(R Z2326 u125 125),Z3434⟩,⟨⟨(R u91 Z926 91),Z4122,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1718,(R u121 (R u113 Z2522 113) 121),Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
