import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 1342097980676988962) (lf 119860995244116) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 119310502125705) (lf 56631493189671)) (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (lf 3825508373) (lf 14027448523) (lf 131407411765419)) (node (node (lf 119309428072601) (lf 3383707) (lf 119309428072601) (lf 119309428072601)) (lf 12953559197) (lf 122060287959190) (lf 15906513073)) (node (node (lf 864779649745649808) (lf 17046757502) (lf 864779649745649808) (lf 864779649745649808)) (lf 55531042021443) (lf 52232909938767) (lf 3350935))) (node (node (node (lf 1122437) (lf 3277119) (lf 1122437) (lf 1122437)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 1450129) (lf 3506533) (lf 1450129) (lf 1450129)) (lf 1515577) (lf 14027448525) (lf 15906726093)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 17114325167) (lf 1117012018962530456) (lf 206716307046456)) (node (node (lf 6778363941) (lf 15302008932) (lf 6778363941) (lf 6778363941)) (lf 125908377215173) (lf 1144036915261587614) (lf 3162383))) (node (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243499) (lf 6241755211) (lf 128108608659657)) (node (node (lf 85772108734596) (lf 3309933) (lf 85772108734596) (lf 85772108734596)) (lf 8120639513) (lf 51132995624981) (lf 13503516619794991923246)) (node (node (lf 2214846491) (lf 15704563818) (lf 2214846491) (lf 2214846491)) (lf 141300197728433) (lf 122060556427418) (lf 25502122044)) (node (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 98531217821735768159698950) (lf 6913024035) (lf 3490073))) (node (node (node (lf 1417349) (lf 3342673) (lf 1417349) (lf 1417349)) (lf 35737416622121) (lf 14832738501) (lf 15638012073)) (node (node (lf 13745439023113) (lf 3408249) (lf 13745439023113) (lf 13745439023113)) (lf 1548443) (lf 120960574849172) (lf 140203773452495)) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (lf 6644342851) (lf 6241820749) (lf 1153061708313116862)) (node (node (lf 128104984289447) (lf 117660629778496) (lf 128104984289447) (lf 128104984289447)) (lf 44535120453701) (lf 13134568226422339960868) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 15772016811) (lf 136353669906516) (lf 15772016811) (lf 15772016811)) (lf 128107668906181) (lf 108202919607636519910162470)) (node (node (lf 1695879) (lf 3440987) (lf 1695879) (lf 1695879)) (lf 169328817668116) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362592287) (lf 119311441764553) (lf 1153052362330144976)) (node (node (lf 6644080675) (lf 11275477032) (lf 6644080675) (lf 6644080675)) (lf 55531042086981) (lf 69825364418591) (lf 3514795))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 11879686309) (lf 139653278580836) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (lf 991289) (lf 5839167571) (lf 15906676941)) (node (node (lf 6241361941) (lf 13422862408) (lf 6241361941) (lf 6241361941)) (lf 35738356260921) (lf 52233044189259) (lf 141303956185273)) (node (node (lf 125355601207428) (lf 15704662122) (lf 125355601207428) (lf 125355601207428)) (lf 8412670172895966150788) (lf 6241787937) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 7315529805) (lf 15638257833)) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (lf 66524279021593) (lf 1531274456545771540) (lf 16040943823)) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (lf 141300197695649) (lf 6241869909) (lf 69826438225983)) (node (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (lf 118211393167559) (lf 59930430972003) (lf 3277083))) (node (node (node (lf 1679533) (lf 3277139) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 1695823) (lf 61030211084387)) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819194011) (lf 47834326425623) (lf 17248936173)) (node (node (lf 1318945) (lf 14362402902) (lf 1318945) (lf 1318945)) (lf 5570650179) (lf 121510666272924) (lf 17249067201)) (node (node (lf 128105521160357) (lf 128655746220096) (lf 128105521160357) (lf 128105521160357)) (lf 44535120453641) (lf 129757943210180) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 4094009387) (lf 126458199326806) (lf 4094009387) (lf 4094009387)) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 927837191354318982) (lf 3408225) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228325399) (lf 16040714439) (lf 7315742821)) (node (node (lf 10671595675) (lf 1089543) (lf 10671595675) (lf 10671595675)) (lf 8523341871) (lf 119311441666201) (lf 1153052362061512880)) (node (node (lf 24741763391523) (lf 13422960712) (lf 24741763391523) (lf 24741763391523)) (lf 112713432342723) (lf 140202699612367) (lf 3211529))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 15906218149) (lf 136355146301546) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 1677893651) (lf 3178857) (lf 1677893651) (lf 1677893651)) (lf 3825541145) (lf 6107619411) (lf 69826438324327)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 35738222010401) (lf 12765561280206010400794) (lf 140754200363192)) (node (node (lf 56627600613411) (lf 17046839422) (lf 56627600613411) (lf 56627600613411)) (lf 56629748359235) (lf 193520355377184) (lf 3227925))) (node (node (node (lf 630801) (lf 3162443) (lf 630801) (lf 630801)) (lf 11745452199) (lf 100344827939109294114947140) (lf 16712016101)) (node (node (lf 5838725143) (lf 3359091) (lf 5838725143) (lf 5838725143)) (lf 136901614182553) (lf 121510599237829) (lf 16040911023)) (node (node (lf 6375858207) (lf 1187975) (lf 6375858207) (lf 6375858207)) (lf 9445602264933595545760) (lf 6241869909) (lf 1720444884026638398)) (node (node (lf 89464347826474012186542088) (lf 119858042454056) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007486173379) (lf 55531981545509) (lf 3359011))) (node (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (lf 12953460911) (lf 7449747535) (lf 13355938164705535475786)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 4362575917) (lf 1540282755446358038) (lf 16040927409)) (node (node (lf 4362346525) (lf 15301927012) (lf 4362346525) (lf 4362346525)) (lf 13624713411) (lf 6376087631) (lf 3187075)) (node (node (lf 8560118009301034123428) (lf 117661166649416) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532526851584983048) (lf 129757741613220) (lf 3506473)))) (node (node (node (node (lf 73733) (lf 3506487) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 401425) (lf 3375461) (lf 401425) (lf 401425)) (lf 170428463513638) (lf 5436465229) (lf 7315693645)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 12953575583) (lf 136903762026649) (lf 2039929)) (node (node (lf 6778298403) (lf 14362484822) (lf 6778298403) (lf 6778298403)) (lf 125907840311491) (lf 1144036915530088654) (lf 3244301))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 1053962173398221003) (lf 13282196222757367775272)) (node (node (lf 5704458261) (lf 3391851) (lf 5704458261) (lf 5704458261)) (lf 4362543129) (lf 6107586579) (lf 69826438324271)) (node (node (lf 14832345237) (lf 15301910628) (lf 14832345237) (lf 14832345237)) (lf 11806208974138999439392) (lf 121510733373595) (lf 1153058409375531192)) (node (node (lf 3154436131) (lf 116558433779736) (lf 3154436131) (lf 3154436131)) (lf 56630687883331) (lf 6778806339) (lf 3277079))) (node (node (node (lf 1286289) (lf 3490125) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 15906480331) (lf 136904835899561)) (node (node (lf 117657945956486) (lf 3506547) (lf 117657945956486) (lf 117657945956486)) (lf 136351858360472) (lf 120960776315076) (lf 131407411994831)) (node (node (lf 14966595743) (lf 11275395112) (lf 14966595743) (lf 14966595743)) (lf 1597507) (lf 761941) (lf 140754603065566)) (node (node (lf 101716168335525) (lf 136350717116456) (lf 101716168335525) (lf 101716168335525)) (lf 8486430125394151096454) (lf 13134568226422340206660) (lf 3522851))) (node (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (lf 12953460905) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 119307817394325) (lf 3473789) (lf 119307817394325) (lf 119307817394325)) (lf 4362575901) (lf 122610110881943) (lf 15906709713)) (node (node (lf 106113677910173) (lf 15704580202) (lf 106113677910173) (lf 106113677910173)) (lf 46734143692867) (lf 8523604055) (lf 3260675)) (node (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128106595147973) (lf 61029942616135) (lf 3309867))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 1342130966160048171) (lf 125358553464916) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 119311039013061) (lf 61029808136231)) (node (node (lf 1695889) (lf 3539287) (lf 1695889) (lf 1695889)) (lf 4093943829) (lf 14027448519) (lf 130857723322570)) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105565801250972) (lf 118761685827734) (lf 17248886993)) (node (node (lf 864779649611399312) (lf 10200743953) (lf 864779649611399312) (lf 864779649611399312)) (lf 46734412161093) (lf 69825364451415) (lf 3416479))) (node (node (node (lf 1220741) (lf 3309887) (lf 1220741) (lf 1220741)) (node (lf 11611234469) (lf 126459138850916) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 66527500755045)) (node (node (lf 1712273) (lf 3539301) (lf 1712273) (lf 1712273)) (lf 532537) (lf 14027448521) (lf 15906726061)) (node (node (lf 4093911069) (lf 12885426181) (lf 4093911069) (lf 4093911069)) (lf 17114325151) (lf 1117012018962432152) (lf 206716307046456)) (node (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377247941) (lf 6376104017) (lf 3211535))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 7315497035) (lf 128108608659625)) (node (node (lf 116558702747780) (lf 3342701) (lf 116558702747780) (lf 116558702747780)) (lf 35737953443865) (lf 46734814781461) (lf 13503584176538449985582)) (node (node (lf 2214846487) (lf 16643981317) (lf 2214846487) (lf 2214846487)) (lf 141300197728417) (lf 120960977551514) (lf 208914457788476)) (node (node (lf 95668787273862) (lf 128653061865496) (lf 95668787273862) (lf 95668787273862)) (lf 113812943986883) (lf 7181459523) (lf 3522841))) (node (node (node (lf 1679493) (lf 3162451) (lf 1679493) (lf 1679493)) (lf 11215841098488869093392) (lf 15906480325) (lf 136904835670185)) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (lf 12684976283) (lf 1761367) (lf 140203773452463)) (node (node (lf 14966579351) (lf 14227767303) (lf 14966579351) (lf 14966579351)) (lf 5033746499) (lf 6241820701) (lf 140203706269886)) (node (node (lf 101716168335497) (lf 119859653066816) (lf 101716168335497) (lf 101716168335497)) (lf 57729259987013) (lf 130307766132933) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 128654538801323) (lf 139652204838996) (lf 128654538801323) (lf 128654538801323)) (lf 119310502109321) (lf 13208337187768711561254)) (node (node (lf 1433759) (lf 3490139) (lf 1433759) (lf 1433759)) (lf 169328549068820) (lf 14966972619) (lf 129758144315562)) (node (node (lf 7969822190145161576584) (lf 3539327) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8523358271) (lf 136903762043093) (lf 1153052362330144944)) (node (node (lf 2886000675) (lf 12885426193) (lf 2886000675) (lf 2886000675)) (lf 97926090784102505085681668) (lf 122610245099727) (lf 3547567))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 12685025453) (lf 128658296356966) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 4362543145) (lf 6107603027) (lf 15906676909)) (node (node (lf 6241624093) (lf 14227767301) (lf 6241624093) (lf 6241624093)) (lf 35738356260897) (lf 12765570287955625001034) (lf 141303956054201)) (node (node (lf 125355869642884) (lf 16643981329) (lf 125355869642884) (lf 125355869642884)) (lf 8412670172896167501956) (lf 193520355475536) (lf 3326223))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 6241755205) (lf 136904835915977)) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (lf 106115288604825) (lf 1531270608053633044) (lf 16040943791)) (node (node (lf 6375596059) (lf 139271) (lf 6375596059) (lf 6375596059)) (lf 141300197630113) (lf 6241869901) (lf 210015244632158)) (node (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 127007486189767) (lf 57731139264549) (lf 3178785))) (node (node (node (lf 918828892453732484) (lf 3342675) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702701) (lf 5436465227) (lf 61030211084363)) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1400987) (lf 52232641372183) (lf 16040960209)) (node (node (lf 2214846489) (lf 14630469639) (lf 2214846489) (lf 2214846489)) (lf 6644392003) (lf 121510263619740) (lf 17249018049)) (node (node (lf 128104447385737) (lf 136352327729216) (lf 128104447385737) (lf 128104447385737)) (lf 57729796874309) (lf 129757943210148) (lf 3408169)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (lf 3825524759) (lf 16040845519) (lf 59930565189677)) (node (node (lf 120407194837147) (lf 1106053) (lf 120407194837147) (lf 120407194837147)) (lf 8523341855) (lf 136903762043033) (lf 1153051262549885104)) (node (node (lf 2751766563) (lf 14227767313) (lf 2751766563) (lf 2751766563)) (lf 117111478853827) (lf 140202699612319) (lf 3227913))) (node (node (node (lf 1122439) (lf 3490115) (lf 1122439) (lf 1122439)) (node (lf 15906349229) (lf 139653681234026) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 57731139051561)) (node (node (lf 46731190509587) (lf 3211625) (lf 46731190509587) (lf 46731190509587)) (lf 8120639529) (lf 5839151171) (lf 61030076833871)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 11806208975238779568176) (lf 12765570287405265141786) (lf 140754200232120)) (node (node (lf 3154452519) (lf 92369177608216) (lf 3154452519) (lf 3154452519)) (lf 47834058006599) (lf 193520221159456) (lf 3277077))) (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (lf 12819226795) (lf 14027432139) (lf 15638241481)) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105565532782744) (lf 121510599237781) (lf 17114718415)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 9445602264933595480224) (lf 6241869901) (lf 141304358887647)) (node (node (lf 89464347826477860678582280) (lf 125355600674856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023044291) (lf 59930430971941) (lf 3391779))) (node (node (node (lf 253959) (lf 3473749) (lf 253959) (lf 253959)) (lf 106114751766697) (lf 5302214727) (lf 13355938164705535475754)) (node (node (lf 119307817394327) (lf 3391869) (lf 119307817394327) (lf 119307817394327)) (lf 4362575901) (lf 1540278906820018198) (lf 17248936145)) (node (node (lf 4362346521) (lf 15435874311) (lf 4362346521) (lf 4362346521)) (lf 13624729795) (lf 8523604059) (lf 3195139)) (node (node (lf 8560081976655523119240) (lf 119860189937736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077023240) (lf 1062977070777794724) (lf 3522857)))) (node (node (node (node (lf 172037) (lf 3522871) (lf 172037) (lf 172037)) (node (lf 4094009381) (lf 126458467762266) (lf 4094009381) (lf 4094009381)) (lf 1663051) (lf 127558852591782)) (node (node (lf 663569) (lf 3391845) (lf 663569) (lf 663569)) (lf 170428463513622) (lf 5436465225) (lf 7315693613)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 17114341567) (lf 136903761928345) (lf 25233924200)) (node (node (lf 3020234789) (lf 14630469649) (lf 3020234789) (lf 3020234789)) (lf 125908377182403) (lf 1004422578034032798) (lf 3260685))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1679437) (lf 13282196222757233557544)) (node (node (lf 5704491029) (lf 3441003) (lf 5704491029) (lf 5704491029)) (lf 8120705081) (lf 102157552558725185994768402) (lf 69826438291535)) (node (node (lf 14832607389) (lf 15435874309) (lf 14832607389) (lf 14832607389)) (lf 141300197744825) (lf 122610245001371) (lf 7315628093)) (node (node (lf 6912532515) (lf 117657945423896) (lf 6912532515) (lf 6912532515)) (lf 56630687948871) (lf 6778806307) (lf 3375385))) (node (node (node (lf 1417361) (lf 3440975) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 14027432133) (lf 128108474212521)) (node (node (lf 117658348609670) (lf 3539315) (lf 117658348609670) (lf 117658348609670)) (lf 1564861) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 10671579287) (lf 12885426183) (lf 10671579287) (lf 10671579287)) (lf 4765294659) (lf 6241820701) (lf 140754603065534)) (node (node (lf 92919941079177) (lf 139649252048936) (lf 92919941079177) (lf 92919941079177)) (lf 8486466157489772093574) (lf 13134568226422340206628) (lf 3178789))) (node (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (lf 7084346957107568115856) (lf 7449731143) (lf 131407546245323)) (node (node (lf 119307280490633) (lf 3506557) (lf 119307280490633) (lf 119307280490633)) (lf 499757) (lf 119311441649815) (lf 15906709681)) (node (node (lf 106113677910169) (lf 16643981319) (lf 106113677910169) (lf 106113677910169)) (lf 55530236715075) (lf 6376054815) (lf 3293443)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 119311039013063) (lf 61029942616103) (lf 3326251))))) (node (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 11745468587) (lf 126458065109076) (lf 11745468587) (lf 11745468587)) (lf 128107132035269) (lf 13208364209916567371846)) (node (node (lf 1302663) (lf 3359067) (lf 1302663) (lf 1302663)) (lf 1387141674337337364) (lf 14966989007) (lf 130857723322538)) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 999917878962077846) (lf 17248886961)) (node (node (lf 2617548835) (lf 10201735192) (lf 2617548835) (lf 2617548835)) (lf 55530505183301) (lf 69825364451407) (lf 3449251))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 12684992683) (lf 128658162139236) (lf 12684992683) (lf 12684992683)) (lf 12175328519692063703115) (lf 57731273498697)) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 466985) (lf 14027432137) (lf 130307900350669)) (node (node (lf 6241394717) (lf 12885991488) (lf 6241394717) (lf 6241394717)) (lf 1144019871287591070) (lf 1117012018828214424) (lf 206716307046456)) (node (node (lf 125905692598437) (lf 15436226662) (lf 125905692598437) (lf 125905692598437)) (lf 7822338331541218279556) (lf 6376103969) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3375433) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 5436448837) (lf 16712016103)) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (lf 66524816023593) (lf 51132995510293) (lf 16040943847)) (node (node (lf 4228128799) (lf 16644087928) (lf 4228128799) (lf 4228128799)) (lf 106115288670369) (lf 122060489179290) (lf 208914457788476)) (node (node (lf 126455112851590) (lf 136349643374616) (lf 126455112851590) (lf 126455112851590)) (lf 118210990497987) (lf 7181459491) (lf 3162395))) (node (node (node (lf 1417373) (lf 3195219) (lf 1417373) (lf 1417373)) (lf 11215908654132681342992) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (lf 1564843) (lf 52232641470535) (lf 9372022478413690945710)) (node (node (lf 14966841503) (lf 14228185172) (lf 14966841503) (lf 14966841503)) (lf 5570617411) (lf 121510733455565) (lf 17249067257)) (node (node (lf 128105521160359) (lf 125357211287616) (lf 128105521160359) (lf 128105521160359)) (lf 40136939708425) (lf 128108474179749) (lf 3211559)))) (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 128106595131529) (lf 13208364209916567142438)) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 169328817504276) (lf 16040714443) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 57349) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823350956079) (lf 119311441764505) (lf 1071986469257216176)) (node (node (lf 10699552938607316860963) (lf 12886089792) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 97926681079912863791333380) (lf 140202699612375) (lf 3383707))) (node (node (node (lf 188423) (lf 3506497) (lf 188423) (lf 188423)) (node (lf 15906250925) (lf 136354877866086) (lf 15906250925) (lf 15906250925)) (lf 120410416439491) (lf 57731273269289)) (node (node (lf 5570224147) (lf 3506535) (lf 5570224147) (lf 5570224147)) (lf 4362543129) (lf 5704933443) (lf 1067481769849749676)) (node (node (lf 10805813403) (lf 14228168788) (lf 10805813403) (lf 10805813403)) (lf 35738356228129) (lf 12765570287955625000986) (lf 136904835801273)) (node (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 193520355475488) (lf 3178773))) (node (node (node (lf 237585) (lf 3490121) (lf 237585) (lf 237585)) (lf 12819243183) (lf 7315497029) (lf 136904835915945)) (node (node (lf 5838675991) (lf 3342703) (lf 5838675991) (lf 5838675991)) (lf 136902151184553) (lf 12544200348022960848916) (lf 17114718439)) (node (node (lf 4228112407) (lf 1187847) (lf 4228112407) (lf 4228112407)) (lf 7121298999747529801888) (lf 761947) (lf 210015244632126)) (node (node (lf 89462576903014139050622984) (lf 116559507521576) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023060679) (lf 59930162520133) (lf 3211553))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (lf 106114751783081) (lf 5436465223) (lf 59930565173323)) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104466222497946) (lf 1540282755446358086) (lf 16040960177)) (node (node (lf 4362346527) (lf 14630838362) (lf 4362346527) (lf 4362346527)) (lf 97322144410151951708749891) (lf 1826911) (lf 141304291852480)) (node (node (lf 128105521225897) (lf 139650862661696) (lf 128105521225897) (lf 128105521225897)) (lf 12101532530700077023300) (lf 1062977070777794724) (lf 3424553)))) (node (node (node (node (lf 13020217476) (lf 3424567) (lf 13020217476) (lf 13020217476)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 8560262138234951729288) (lf 130857454854342)) (node (node (lf 139273) (lf 3490145) (lf 139273) (lf 139273)) (lf 4228177943) (lf 8781650092566125297862) (lf 7315742797)) (node (node (lf 14698127515) (lf 1187845) (lf 14698127515) (lf 14698127515)) (lf 11732696719620923834398) (lf 136903762026697) (lf 811091)) (node (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 125907571876035) (lf 140202699579599) (lf 3178765))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 139654620758136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 66527500509225)) (node (node (lf 5704425491) (lf 3228009) (lf 5704425491) (lf 5704425491)) (lf 8120639513) (lf 5839151123) (lf 61030076833839)) (node (node (lf 14832378013) (lf 14630821978) (lf 14832378013) (lf 14832378013)) (lf 11806208975238779568160) (lf 122610379350219) (lf 136904768684216)) (node (node (lf 56628003282983) (lf 105563317338136) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 6913040483) (lf 3211543))) (node (node (node (lf 630813) (lf 3260747) (lf 630813) (lf 630813)) (lf 16040452267) (lf 13758980293) (lf 15638241449)) (node (node (lf 118208171548823) (lf 3424627) (lf 118208171548823) (lf 118208171548823)) (lf 136352328261800) (lf 119311307415701) (lf 17114718383)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 9445602264933327044768) (lf 6241869853) (lf 141304358756543)) (node (node (lf 89464347826477860678565896) (lf 126455112319016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127008023109831) (lf 57731139018789) (lf 3424547))) (node (node (node (lf 647175) (lf 3490133) (lf 647175) (lf 647175)) (lf 11879686313) (lf 6375989323) (lf 13355938164705535279146)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (lf 532541) (lf 1540282755446259734) (lf 17248936113)) (node (node (lf 87045020344130017658339344) (lf 15436144742) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 111063963566275) (lf 6376087583) (lf 3219847)) (node (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532530700077006856) (lf 1892455) (lf 3162411)))) (node (node (node (node (lf 303109) (lf 3162431) (lf 303109) (lf 303109)) (node (lf 7315234853) (lf 128657491050586) (lf 7315234853) (lf 7315234853)) (lf 58829979623499) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 3424613) (lf 1187977) (lf 1187977)) (lf 170428060712982) (lf 5436448841) (lf 13429720636300764741676)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 140200686117039) (lf 1117012018962530504) (lf 206716307046456)) (node (node (lf 55528357437477) (lf 14630920282) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 1144036915530088606) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 5436448843) (lf 15638257893)) (node (node (lf 83418980732527781374738436) (lf 3457387) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825541145) (lf 1744981) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 15436128358) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197744817) (lf 122060556427466) (lf 25502253148)) (node (node (lf 6912598055) (lf 119856968712216) (lf 6912598055) (lf 6912598055)) (lf 98530627489893313900199942) (lf 7181492323) (lf 3408153))) (node (node (node (lf 1679505) (lf 3178833) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 14832771277) (lf 16712016073)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 12819341467) (lf 120960776315028) (lf 140203773485263)) (node (node (lf 12819095707) (lf 12886007872) (lf 12819095707) (lf 12819095707)) (lf 5033730115) (lf 761933) (lf 140754602934462)) (node (node (lf 128104447402149) (lf 109964048269376) (lf 128104447402149) (lf 128104447402149)) (lf 8486466157489704943750) (lf 13134550210374361710628) (lf 3195173))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094107685) (lf 7449862223) (lf 131407546245291)) (node (node (lf 119309428007061) (lf 3539325) (lf 119309428007061) (lf 119309428007061)) (lf 499741) (lf 122609976533143) (lf 17248919761)) (node (node (lf 106113677893785) (lf 16644104312) (lf 106113677893785) (lf 106113677893785)) (lf 46734412128323) (lf 8523604047) (lf 3318163)) (node (node (lf 58826892337187) (lf 139651399532616) (lf 58826892337187) (lf 58826892337187)) (lf 114912455614601) (lf 57731273252903) (lf 3178801))))) (node (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 15772000427) (lf 128657088397396) (lf 15772000427) (lf 15772000427)) (lf 114912455598217) (lf 13208364209916567371814)) (node (node (lf 1433735) (lf 3391835) (lf 1433735) (lf 1433735)) (lf 169328817668132) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 7969822190145161576596) (lf 3473791) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362592303) (lf 122060220711062) (lf 15638077617)) (node (node (lf 2885984291) (lf 11274616849) (lf 2885984291) (lf 2885984291)) (lf 55531042054213) (lf 69825364418639) (lf 3482023))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 466969) (lf 941365585509941392) (lf 130307900350637)) (node (node (lf 4093878293) (lf 13422362629) (lf 4093878293) (lf 4093878293)) (lf 1581121) (lf 1794139) (lf 141303956185305)) (node (node (lf 94569275629700) (lf 15704342545) (lf 94569275629700) (lf 94569275629700)) (lf 8412634141899923931268) (lf 6376005665) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 6241787981) (lf 15638257865)) (node (node (lf 1677910035) (lf 3211631) (lf 1677910035) (lf 1677910035)) (lf 66524816023577) (lf 1531274456545771588) (lf 17114718443)) (node (node (lf 6375612447) (lf 17046683653) (lf 6375612447) (lf 6375612447)) (lf 141300197695665) (lf 1810525) (lf 2089087)) (node (node (lf 126455515504774) (lf 139648178307096) (lf 126455515504774) (lf 126455515504774)) (lf 127007083520195) (lf 1876069) (lf 3195163))) (node (node (node (lf 1679517) (lf 3227987) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 10330428900450345598996) (lf 3473785) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1564827) (lf 52232641470487) (lf 16040960233)) (node (node (lf 8191210140627843104918) (lf 14362001415) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6644359235) (lf 121510733455517) (lf 141304358969537)) (node (node (lf 101716705222821) (lf 126456722931776) (lf 101716705222821) (lf 101716705222821)) (lf 57729796874311) (lf 130307497435301) (lf 3227943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 13208364209366475784230)) (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 4228325415) (lf 14966972615) (lf 1941613)) (node (node (lf 1270031589472165906) (lf 1105925) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 69823350956063) (lf 136903762043081) (lf 1153052362329948336)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 97926681115943859833552900) (lf 122610245099679) (lf 3178761))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (node (lf 12684992677) (lf 139653412798566) (lf 12684992677) (lf 12684992677)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (lf 8120705081) (lf 5704933395) (lf 1957999)) (node (node (lf 10537361557) (lf 14362001413) (lf 10537361557) (lf 10537361557)) (lf 35738356162593) (lf 12765570287955624935450) (lf 140754200363224)) (node (node (lf 2751782947) (lf 17046683665) (lf 2751782947) (lf 2751782947)) (lf 47833655337027) (lf 1585318752055590944) (lf 3195157))) (node (node (node (lf 368657) (lf 3539273) (lf 368657) (lf 368657)) (lf 16040468655) (lf 7315628109) (lf 128108608430249)) (node (node (lf 5838659603) (lf 3482023) (lf 5838659603) (lf 5838659603)) (lf 136902151184537) (lf 1531274456545656852) (lf 16040911055)) (node (node (lf 6375596055) (lf 1105937) (lf 6375596055) (lf 6375596055)) (lf 9445602264933595545776) (lf 6241869853) (lf 210015244501054)) (node (node (lf 89464347826477860678582308) (lf 117659019165736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118211393151171) (lf 59930162520101) (lf 3277089))) (node (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (lf 11879702697) (lf 6376005711) (lf 61030076801099)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (lf 1548349) (lf 12617996332616565440534) (lf 17248936169)) (node (node (lf 2214830105) (lf 15301640199) (lf 2214830105) (lf 2214830105)) (lf 13356277955) (lf 6376087639) (lf 3162371)) (node (node (lf 6789194545579406164104) (lf 116561655005256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101424440460528091144) (lf 127558718357668) (lf 3457321)))) (node (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 4094042157) (lf 139652339056726) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769480) (lf 130857454854310)) (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (lf 1396149973103722518) (lf 1712209) (lf 7315742765)) (node (node (lf 14698143899) (lf 1089553) (lf 14698143899) (lf 14698143899)) (lf 12953575599) (lf 119311307448473) (lf 24831082578)) (node (node (lf 3020202019) (lf 14362001425) (lf 3020202019) (lf 3020202019)) (lf 117111747289283) (lf 140202699579551) (lf 3195149))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 1053955576194228418) (lf 13282128667113555558440)) (node (node (lf 1946361877) (lf 3359083) (lf 1946361877) (lf 1946361877)) (lf 4362543145) (lf 6107586627) (lf 69826438324303)) (node (node (lf 12684861589) (lf 15301640197) (lf 12684861589) (lf 12684861589)) (lf 11806208975238511067168) (lf 122610379350171) (lf 1153058409375531192)) (node (node (lf 6912548903) (lf 109961363914776) (lf 6912548903) (lf 6912548903)) (lf 56630687899719) (lf 7181475939) (lf 3227927))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 14832738507) (lf 136904835899593)) (node (node (lf 86871620378758) (lf 3473779) (lf 86871620378758) (lf 86871620378758)) (lf 136352328261784) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 9445602263833815416992) (lf 6241820749) (lf 140203773386943)) (node (node (lf 97318121824421) (lf 128654135607336) (lf 97318121824421) (lf 97318121824421)) (lf 7896134315035445444742) (lf 59930162274341) (lf 3457315))) (node (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (lf 12953460909) (lf 7449731147) (lf 13355929156955920744490)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 4362575917) (lf 12617996332616565440534) (lf 17248919785)) (node (node (lf 88521357631641) (lf 15704342535) (lf 88521357631641) (lf 88521357631641)) (lf 1613893) (lf 6376054863) (lf 3227907)) (node (node (lf 8560118009301034123400) (lf 126457259802696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912455614661) (lf 57731273482279) (lf 3195179)))) (node (node (node (node (lf 565253) (lf 3211583) (lf 565253) (lf 565253)) (node (lf 7315365933) (lf 136354072559706) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 1319057) (lf 3457381) (lf 1319057) (lf 1319057)) (lf 1396149973103722518) (lf 12396576851988690042896) (lf 15906726117)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 140200686117023) (lf 977398781112287384) (lf 25233924152)) (node (node (lf 6778331173) (lf 15301640209) (lf 6778331173) (lf 6778331173)) (lf 125907840344261) (lf 1144036915530023070) (lf 3326221))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154468903) (lf 5167996997) (lf 136904835916005)) (node (node (lf 117108525703317) (lf 3195245) (lf 117108525703317) (lf 117108525703317)) (lf 8120639529) (lf 51132995625029) (lf 13503584176538450182190)) (node (node (lf 1302559) (lf 15704342533) (lf 1302559) (lf 1302559)) (lf 141300197728441) (lf 999920078253801626) (lf 25502253116)) (node (node (lf 88859811084653856798556166) (lf 125354526933016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217785703672605851654) (lf 6913024067) (lf 3424537))) (node (node (node (lf 1286277) (lf 3211601) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 15906513101) (lf 16712016041)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (lf 1548459) (lf 118761551593620) (lf 140203773485231)) (node (node (lf 14966579355) (lf 13422362631) (lf 14966579355) (lf 14966579355)) (lf 5570601027) (lf 761885) (lf 1153061708313116862)) (node (node (lf 101716705222823) (lf 116561118134336) (lf 101716705222823) (lf 101716705222823)) (lf 1646665) (lf 13134568224772871192612) (lf 3227941))) (node (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (lf 4094107669) (lf 100949364644900102929465414) (lf 130307900137643)) (node (node (lf 119307817394313) (lf 3359103) (lf 119307817394313) (lf 119307817394313)) (lf 12953559213) (lf 122060287959238) (lf 17248919729)) (node (node (lf 725166411895472272) (lf 17046683655) (lf 725166411895472272) (lf 725166411895472272)) (lf 55530505150531) (lf 8523603999) (lf 3326211)) (node (node (lf 58827026554915) (lf 117661971955796) (lf 58827026554915) (lf 58827026554915)) (lf 128107668906183) (lf 61029808365607) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f3e583871c979b0eb430f4bbf927e1a4449b4bb795ee23825d7c30b0e992e4e43a85df0f1222823f7c9430fde2ebc5a6891b177e2edc28c8513125624bc5c98b4097971e3443c84ec977f0a843984baf8fde250c1518bae96af144c39a4b438e7a211e57788f08fdf250c4238b4d12361fbc4978b430e621ccc5ab8b9390e61e1c44f8bbe9687007400d82d1123e0a2c403880d0f061e243f5887516861cbc5abc51917252d263638a968fdf2d3448d85130fdd2d0e00e80190c422d22423c943108e2ebc00e801b051620143c688ff160a1d944a34b058af22f22423c943169a246c062892f0a262f2c00f801d003600642818735075a18845a1892707e22c144234b4396ae2d0a5e5cb4d1236144c062801d00360b3c491828b100a20243c6878511fe23dc280856d1792251c2c6893315d30bd45744bc986161d3a5e3cad109d92f16472887c978729dc2764bc1920221e25a4cb4903a12ea655c88989687188432b864b17522d0a5dfc6210c8a19445decbbd12752ea649d8ba9126d2ef6572893690431e9c464882097770edc3024b4d969a250c160801d00360a2c403878311c22d3438f894296eb11bc5ba4bb9803e006c5d547ab80fa1e043d54b4d819a2d325aec8a5120221125a6cb4d16ba0a8439882bd0cbe247a5dbc2a10e652ece43788f511212d761568bae969b24bc5a6850b1256007c00d855917652d365a6892f0fdf03143f7878710162b623f7c72f0c42140c1d6801f00321fbc42583f1124e2d745a14bb586de0f625a6cb4d175d2ece26788750f12203456c4b4d925e031400f801b00322d344a3817301da1ef43df87830f0a21bc4498bb3155e2eac4954bb38ada16342d6854d12652d361858b4c97631aec3a54b4d969a2ebe3b58922975b15b42834bab8ab2133a5a6c01b003205cc5a680ec97532e3c5724ba78d5201aa487c90f002e00523f9c78b0fe52e9634f870c8fdb23943f64ba395de22625d0cb9b0e812e7e1e6850295cb007c00e8ae4973b0e842f44b9b947a20225ccca3d10e12e5e2da8604972b16d43054b93968224aa5c8c5790e9d2e3e5b887ea971b16545c5c6e10eb12e261e68614970f1d2c5c2caef111d2e0e12b809097031e144494b7f94de23fa5bec54d0b592dee322872e96f32dcc4144b0b8eba1d6c2cb859516152dde2be85b116eb11c43a54b43803a0064310866316852dce47a880696bb143c5ae4b7191ea226a5b7ca550fd12db64748b6b912e1f025b4cab9111d2d9e32e872e96cb0dbc26c4b638d62183a5b0c9050f0a205414c4b5f902224044134b5d8e5e2d5e0d68ac116ad2d6e3c288e28f8b23b43e24b5991c623944154b579276198c0db891e96ab0c1414c4b538e9e11f43a64b518b2a02425a7c30b05312d363df878510562d2e17a83348f8f23bc3e34b49836e191449d4b4789da11ec3a54b4584f20d525a1c1d1123d2d0600f801b167f12a42654b3d9016074459dc7870fdd2ce62c58b378862151259ac76716671934166873096631b343ad4b2f8e822cb64708b2b91ea23ca594caef10092c9e2858734964b142c3994ac9803e006c5644b238a161cba590ca5510092c7e3c188a6963b15cc3a74b1b8ada140258cc1d10e422b8657087ee962f163c2834b158d5e185a589c4330a89203e3c5880e96230b34587c27903ed2c36366875896171b540484b0995e21c7a583c8e1160b23d4403828a96071e2443a4b01875a140a57fc4cb15fb227c467887295f70a2c57cc875112e203257bc8f510dd2bd653f880a95e70e6c26c4af191be2bbe48088fe95db2ae446f4aeb95221c82574c54d0e812b9e1da860495cb16d42ee4ae390962b8646788e68fcf23743f34adf879a2b1a56ec3a108312b6e03e87a30eea1f1c0874ad9803a006c1454ad78c7e1cba426c78910992b5628a872e95a70eec276847d0c092b4643e88e512092b3e1e6861a959b23744204581896216041dd84ec95970eb430d4ac98956132a563c5090a052b1654788069587007c00c83f108da0fd2560c3cd0c96186a55fc2a5036e0a2c55ec60b1577201455cc90111492ade1c385dc956b16d42ed4ab3827615a422b84650d152ac62558716955f142c2804aad91fe24143c68785100a209c40a8289066a037c14d4aab90a223b441a4aa98bde17ac23186ab00d52a9e2f785eb08c60e9254cc49115312a96371849101212a8e367809095431b143464a9f8b6e1a443384a9d8b6e1a445248671153723c445bc901116d2a6612d8090952f1d943ac4a9585c21502549c32306420242548c89b151f23d44704a8d81a2033c5444a8b919e22aa544c1bb037a290e521800e950f0a1c542c18f0be12a0e19185970ec52a06057828a94ff1e1c44f4a7d819a0a6a53dc387098d29e60db829894ef29bc43c4a7588ca1a0a539c5930b220242538c773001d29be3c6886c94db17c42f48659034d296e00781a114b529ae219801494d31a14346823308b201aa533c7a314cb015c3ba879694c71dbc0074a6188661a2a52fc0bb14bb003c52dc0570ede23b43ca4a598532295e46f8a5592022042527ca4f0f41294e43c878d14a3237c38d4a4f91da2172526c4311497164429e4a4985ea1cfa523c3cd09fd29162168374948701f43b988ef0f4529063d1807c947f1cf451ec78511ed28ee4688a399202237a51bc3710d05) (q (ReplayFast.packedGroup 6 0x16dc2e3899118fa265465086210c4a18cc4d289890d2231044d88579191623fc3c6888f1132177c1bb83eb09c2151c2d54c8b99220b346454ca1932226a430485b70b8e028c050805d00b6327c4d88579192e176c44c878d114a23fc6398c3f8e961abc61f4c9f932218242e389a900ba016c3b286ad0b6e028c05087130e1e191435789a5076e1814452878d1132327634885da993715bc64cc0cd09e1325e34889a8992b176c649c89911a31e344684c918e62323e3b58c8b960a2632468c8d10e2d31f62db84a9070e132c4398787113e1a442ef4b938c1226a40578c7d1726261262bc62f17c22ada625c8e118452e4e2db86911726265428c8517135a26443178c8697272e4c4d685590e7a23dc3c28871113a320c62b89989727312c28d8999132215641c38b93190712a42644c4b8a16312c4ca85df0ab2320a636c9a90b6e182402e805b0b8e1ab405180a10bb6226444e878d0f0a229447f88f70e7a15644ca85150a1626444cc8c8b0e4e1c343b286af18d932360b585b09917017402d85c70d5a26a42db80a30142300c38786450d5e32265dd89a4990f2f842ed4c859522176a51dc71714761c82639c6210c8a31cc4d24c8395fa133a640c4370a7931fe050809d0c4218c40fc898898fb037463c4c7b921620be19a878b8f1620ba63cc0591232030263bc4370a8531d60db898898e70edc638c6b10c0931b64d88c638af21d2a537c31b06a918260c78c63135a31b4638898d18c626b43048783102629bc4d44ab182e6039a537c72d0e560a840c785b7014202740cf898905a207cc4c281ad053a0a640668305061626644d8850b189626543ae80b90b1a26742558ab1099629bc4684c7198c626b463882cd18a131c663189ad031e31b66368c5098df03344c24c6d8142027432f81f8947b28f444e4c638c121e0c4708c6298d7188c38d4c69876e182a633c2af0e413196358860698c7063c62880a1013a1c6c31081f905421c7a630c1cb0665317e1c285d898bb12cc3b84c5b8d221cfa62cc1b70c15315e288850d132230a44ca4c55895a12bc52e4c5394ae0a6a304c60918a3067c4c44c4f81d6313640889010f75312634787128efb05cc4c64609831e028404e8609134a1df44d6864d03e607e40d682a10e560b34624898c9897143c2858991070e2652624c5c701460284620871113621abc623c30b14e30a6440a87fb8f0a24143a6477d8c1226940c780a1013a1df432481f3035a07e44d485c70c9231044d882a10e3e237c3c68811188a1fec06282a10e3e237c3c688ff113619242db82cb130a03344cc86910bb218bc4c883cd0a0e15b43a586af0c291dce47787728eeb1dd41c08a7094cf299c03e4c4585420a723bec18f0c1226942ea80a1013a19240fc82a10e4a237c3c688ff0ef9310e06684f28efb171c620877d13611fee5a7898c8f0308041ae843f0afa15cc3fd84210f02215a3bec9a90bae23cc45c85b70b8e245405180a10126017402d86ad0e7a1cfc2af870d0896086c35780570ce61d343ce8187048208043be87f89883028c050805d00b61b3461fc6ad0e1930e610d8215067130de066829c967f0c24068829a8c1323cc437818f135216dc59f860918721cac4d6871b11be1e3445288ff0332068461b89b10d62234c45c894d122a028404e80930c0e18140d681f30cc226441d883b50e961d34121815100fa1e8c3ba87730fee214c0078717040212e461ec6790ce6110c2104c3b8d622eba61cc8f30b6e028404e81ef03f206b439389ad0e36237c3c688a50c0e1ac44d88c378ed2263461ac6911491182643789a9167e1a443044b3f8c4618942ea89ad13221454287851b132a26644c280b9167d18262fa889b031e26a42db80a1013a176430482a103de02044a881c68f1305cc2d84609935216dc0c78c3513220e1c4ca8609135a1c8447487890f82237c3c688a510220dec2e380a30142017402d8c370d5e1ab43874c378c0a181c1db83e5076a26642868985186e253448a8093018e03245444c37929a2454049829b01d603a40a280b11511182605180a1013a142c28c865f1332261438881f303f20edc35781ad0542182445580cd0f0e205c14e4c358bea028404e808112a219840e381f29867193c30a4c318f2a015a617ca3f11c530b62548c2b81721322614c62f070e1762531c3ad06ee104a3b8c77114c5309e1db84ec984b23a458184c898470aa43904c2186360d4a60fc2f50e81307605c8288983728fc44e4c19870e176457e84c6982f01f436087a9111a232a60ac0b9033e0af4145485191da2142609c37108aa0ea2608c5b50b6e28b43628a30981f117c22d85e897af0f545eb4c0d88c20e92605c3d30c2a186c36881c2981311841d44c078da21c42602c6cd1349300e02d805d01461ab43894c0193fa18cc5144bff8c42009401389290c6617bc49c4bfd857a2fee01e80ec97f3285c2858a0a97ef2fd44fb863313a92fd6312862713952fce28083fb0a0d2fc60aa816106a52fbe24684810e211d8618e86d50ec12fb636984a30e212fae1e5861497d314342814a8f951e1c82551c6d115452f9e323861697cb09e41a74be385761c7a5f0ca910e352f7e12c81f697bb24145ad871a97b7233c4254bd9878e00525ebc6cf0c292f5600e801b160f2c1c38f4bd38d1e17a25e8c3d30029) (ReplayFast.packedGroup 6 0x35ce3118629134226442848d729b3b0cec3668d339a661d626cdc30b131934f619d8d3c9b3302e42674d978dae1d626cac6af0d09364e165834c9b2305cc2d94d8f920a23944718c6698a331441454adb848e2b6a6c6c3b709da18146c5ca8b10fd3626051809d12a2020c20b841907260f72391c72311492bc6578874a947328e43a74d8797ba1d2a6c2c4ff1331360e44e8cd69b0332ec3a54d7f8146028434786910e1a1b144d44d7d80b201742b44d7b965a1c726b9c6210c5235ca6bcc91912a200526bbc63f0c2d35d632b8adc9a2723d43478d129ae7264456ec0a3013a2b726b8c10d130935be38d8d6d976e131a6b5c91912a234326b4c6531739359e32887129acb0eb427f4a8f86ee131a437ca8f10dd358e47087209ac316dc2ed4d5f8c8617a26aec2950c19356e14d8a8d053135663d2807c9a9f18846a74c898d5e1b3468b8c889aaf30bc38d4d55965a1c6a6a9c11d021d354631e85e89a9f1c443148c049a9b0ad44c24a3991fe1c8e51c87229a970c6c3ae4d49920221e464dc4b11935351e47288e31a7d351631a87249a8719544c44d41970a16b269fc2c10e3d34f6699875c9a77143406b4d398b66225644b88949a6f10444c84d338eca34ca69acd2b002934ce4d68769131a34c62a38d2f855234a617a8d2895372a6c3394d2d818a0a6a695c43314c20bac2a24d2999661d0268ec1730b5a33fe68d88908f1b05cc64c87879a4a16b219dccff0a8e0cec3b28769135a2634157871f11c21e0e3c188f3183e263219dc547195e0cec4cc8cff1a3a26342b680a301421e1c4d6878d0e22348c693c8e11a371e0c4798c1e8f1b1abc36686c71a2e26944d48d270c42348c46f88e10f1a1e0c45288f30c0a1cf41db8d1a9a4f0abc05180a10e261a3c5b4ccb30e791e1e3c386af0d9a1b1c68b89a513522da44c4865f0e5e146428a8985132203340b983b70b5a13d4692cbc1111d2da60db8d250e5e146428a8985132205cc1db862d0b5a2da43054d258c42194430389a1114a1a443c688f10e791e1e05180a10e22188432286510cbe19744d289a1131226440db85b505560edc3ad860b060a1e1a691c6210e35347618d80a1013e0d541a982a105de1d044788d1d0f1a26b440882cd059e1d6c4c489850d9a03344d28d21836e0a7268fc9a90d8e1c3a68ec2a1196732cc4794d1b8d22264468cc6531341345e36686c7134a16f44d44d158f06344e479873c94df028404f8a6e9a23229c687c78311a61c5a67fc33b19bb020c03f85a0867732bc19d8cff19ba2c944d64cdd867633744d8856d0a8e0aa46874cff867633744d88caf0ada151c1508cff135a343e05180a119e2188438e88df11c21e343c188ff11e61d2c39e86af0d1e1c3a678c0a3014233c2686c39b002933fe285872f19fe140c1d687851a0b19444d047859a0a188448287851152197c3228989134a31662da8c5899ff338c1678cfe9a172414684c785102a0a72683c07f12a203c406b4d058542028404f874f17920c144c68353059a0bbc4c48741033e340647e880f050d0cee66e856d0a8e0cec4d6876b1a01340e4d08cad0bd534064d88cff931a33f65e48cfb91fe1e344788c1e86773374041807f0b3e14dc29a89b10ada151c38c876d055233ec19d833f0e3e020402d88df11c21e343c188ff11e61d2c39e86af0d1e0bb4341820a99f70aa466e89b10ada151c38f80a1013e237c470878d0f0623fc479874f0e8233e61828cf785de0d3267ac0a1013e0d541ab830505de1d3c679c8470e8133c638987110d1e1abc677c73d19db211c3a54ceb8b5a1d04674cb2b1121339e2de860499cb0d4c4c64ce380fe254406b4b01818a2c02670c3050eb52c861d68b2099b302bc66c4cdf8d5e1d6a66ec05900ba16342b44cdb865616b266cc37709bd335e0cf8ab48f0f22ac3c388170531335618d875a99a7067c2ee4cd191fe1e3446f8be2999f0c2c3a84ccd8c8a1c42665c68f0bb12e065c0871a9993028c04e83cd0c96143c20b4cc78a1e1cd2662c1730b59330e0c78cc181720a2a65fc1b70c0d2c7e0db87170c0e2c7c4694cbd91ca205265dc905197323944544cb7833e0a1c57a8ab6996b13244378cb38f0632c6470871e984b02e46128720995f017402c856a995b016c48c81a69957220444b8818995321ec47a88d298e718846394a7789520edc1c384ed14ee131a653c2c702e61c7c2d68b819702238a5e1cbc31905329625480b91942320a651cbc111bd327e3c680c5193d328643680cd0f1a327e43c84f094c7298c1444c97935216dc3048c730d22176c44c878d114a30fc44f85c7014602843b28c410e2226943578605076e264428a851b130a02e44ca4c3f936226a463986090b6e171c2bc86910bb622643c688ff0146028402e805b187d3246357870c99171abc3a54c738c1226a42db8c8b1362197464b89910bb62ea46394c8b8cba327a63ec4a9098d31b62b785aa913f227c4d4869118d92c863578604913f31f428d89850c12188444f8c8b0ada1d94398875d05420c14066828b16420a6a645c621113e31f428a89950952146c4c286090eca1cc415080cd051613c4531cbc11009227e63e89b10af214544ca84a90c1226a42db80a3013a1a44645886d10e61e343c38879113e13b453185de991714544ca8559190531f65c986091352))) (q (q (ReplayFast.packedGroup 6 0x63c15485b50e3a2bb447083ad11ea105444d83770bb937de33187348d0f27fc06286870cb6331c5048df705521c7447088df11ea24044038811053a06b413c834f03e20bbc6fcc18f050d37de32d8cc7141203146fb89b9054e1c7447088df11d223d44808897100e20443e0829d035a0d0413c81f7069a00ec0b480ea9bef196c28880450e6a2824154871d11c2237c47a8901100e204414e81ad03ee07d41a5818f150204326fac015072a17a21a0c2ef068237d2343c995140616d46f78a090d0e37e44dc82b504f237dc1a781551bf70c040bf4df98d0e24b402288a584f219841a781f905fe06aa343ca031bde28242da89650d0e26e415a88a51bef198413c871d11ce233c45588e111ea201c4798ddf069a1abc1778607035a37d6143818f03e122960aa80d68d0f280c6fa8a0b0b6a17d44ff8965125a144402282790cc207e40fb818f035a00540e383c504a2096420a841706ee304c37e85dd0d0e226450389010d6222943034df593fe25944ca8769161537ce2c687629be306b40f74def93fe37b63318cc682a7054c096817e9bd7045c0b34de19bc218126f4c6590e61379e21783749bcb233c35788ab0c19378e2588a009bc31c542794ddf932a24b41a682ef06020bfc39f806b0d1e12943864ddd974e1c4a6edc9050e9537661cf85e8974f1aac5d34dd780fa34743fe483d91da20f26eac5db0bc216e41c548a991ca22a43034dd382c205945574dd18c520edc38d8ca309e9373e47b88930abe1d0409185ac9b9b0c4c2c4874e9b970f5c24184910e19372638f8dc7958a0a1a576c6230e3a2bb43054dc58b7a1c5a553caa71b87009c2f74dc188be129a60cc5b5183136fe1c389f2970700dc5c14dbd8daa36ee190875a9b73008c01384de94f712ac53d4db78a1e2d9a2f9c6510be536d628584dc9b6711743874a9381222a4c2cb875c9b5f067c67a8cd69b5725f40484d7d8b6a16dc5154d1d91da1e8267acaf5050d33c61b88436975318145d485d899531c5c65484ec92a3008c01384e08f0b26943c28d9d13611e1619d89ad134a268467184e30126016448a805d0a8e15e42b587850e36238447188f511ca23cc44989050e821cf42d585ad18c62e44091821f0d221a645ba824700ae1b043ca88c591da23123c2c9ad013e027403f89510c4218bc4c88d7f0e7a23dc47288e30e3e0a8415a89850a2e1e12657c19b05e20a1a64bc6af197d323e2638afd0bb931ce1738544947f362c276478581b6042a3bec0df19050cee6578ce318e6269419d85470f0a146428a898513220edc51f86210e5a1c9c32889a10b6a325c6478b49136215e467a877d0b59323e449889111ca23d445488f30c0a1abc6d54a3f947e26c42bc8cf10ed634744c64a3f814602843b2875d0e621c4c182868f147e0a8440a8a7c8f0b35f46578c7319c60cec2a387850ca2323a6d3c7650e5d1e1627189a11b4e26942da8db113220edc3c28daf0c0936c632e8d889b5f229c45488f511ca23cc4828c6313622a5c36389a91b5b1a4439e4dab814602843878d838d1e1cf23c2c4e31342369c4d280a301421abc6c18a97131a26c43b585790e2233d432e8991076e1e126d3c9a50c4218946d34d838d5e2a5c4d889a5014602846c1870d0d1e1cf44788da9920223fc5824d838d5e2a5c4d886b11352268448c89510cbe2624535868f0e7a23dc4728d829b4f36244c84d37814602741d683b71a6d367e362861498e731cc6be833b1232254400a84330a8a0bac5504ba5814602843628ba49aeb14546ba487191ca21c2639c64518e6323e67185470e5e1dac4c68cfb0eca323c4d84c7399c631cc671805900ba151c6cf856b0a3226143b2876b136226342bc8d1c913b239444e4d9f8146028438886cd1362338c2a38cf18af233c243ac4c710ea225c406828698e718fc63989a09b37366c3a647bf91ca1efa69ecd9f120d338e69e8ce3135a266402c805d0a1615aa69eccaf0a8e35f419d89990a02031427f80a1013e24644a8801506e60dbc2a284df05c20b9c6838d3d069a26c44c68da5861635ca6d0c76b16f535ce60f82a31b4934ce2da862719a52126472884899c7338c4cc4ce58a12291a671cd331362016402e854719c60aa46d089a519ca1c746b9856a99cb028c050809f11c2238c47a88e511e6241439e87410d1e0bbc38786af0e9a0c141858ce49b43151c6718d0d16d134d647288e30e3d343605180a10d1e1c3c38986c50c7a34d44d44ce380b201741548ce30ad61c7c2a388e111ea23cc686873c9a6b1a444d04d0d8d1e35f448c89511a1a26843488d7f13521bbc5354d2d860a34b2686c91912a218f468685e899c70aa469989b11afa0cec02c891912a201742a389a51b4e0c14185898d0ad635cc38e88e111ce23d446788f311561cf43a0868f05de368467185bd1a6a26a26d0c91912a23682671c0a1013e0d343038605036e0eb44c485070596338a6d3c9a51a6626c46be891912a2151c38f88e111c623d447288f3120a1cf43a6868f1b431abc3588da09b4b23dc65e829a98a7314c38f481b9062206a6d1c30b055e1c7c3fdc7fb11c536864d48a6b94d61a0a6cfca8b0c0934ee06285069a670cec03f805912a201742b58d9f1846239c46788ab1a661abc3668d17134a18141d684ff1a76141a699c33b1a65367e6b98d9d1349) (ReplayFast.packedGroup 6 0xe3e1f983f506b60e3a720c6990d36015a71fc55f1c7b0bf43a04e3b8e7e1cf417e82fb0aba015a71cc247048a0a6271bc3131c6b15fc3a74e33816e0bf41444e318622299a410ce310af615dc4104e318b6213d40b583b3104138be6fc85ec9c5b04a4144479d80ae22343ce4e2b8b0638a625884ec9c4f15345004e238e16117c3884e0d82b20d526ffc0cd054e0a7465584f49bef2cac43d4c49859a2f463b5865f0e612a4e28987329137031414e476f869a07dc0a981c704a20bb230ec6590e690d1e5998a0486832f4430a429586820b3450482cb13720d1c0e483df054218745058295019a1c8446f890110f2204414d829d035a15e46c3876f140a193c70f429583920f7c1a082a1059a282416589b9068e187450589ff11360a54502864f079a1c7446f890110222a4a5d6c1df0c352a4e30d81ad1bfd29ce69d829c852b27fc44d81c906820a841668a0905960d1c13c866107be1c8447088f511e6210439088e7119e22ac6f788e9112e1f0446f89011022238c4728905137218745058295175921064ca892d18910a564dc8965132624ac4b1892d06a605a400a835910820a543a6489b83920f7c1a082a1059a282416589b9068e187450586af0ede28141e68c328edf1abc1ef899312561ac450382790cc21c2c347869f14061c6c2da88e111ea226c47988d31c4e1c5a30eccdf0c3a033439088e711be23a44678901112e22ac40888790f820a743b7829a908303ac073804301621e443b9c773001d1dbe0668965132624ac4b189950eb61d742b68c9909ea12cc25a84b1140229cc3718a051bde0eec0078a890ede051447680eb0f1e010a30ec965132a2c2c4ff434786820b3450482cb13720a8438e88df1202204443c83471406196c30e8341059a282416589b905421c7447088f511c6239448283471406196c4ff884111d2225c3e088df1202204447388cf1156234c1ef81c9132624ac4b18a93140a1da4505874b0e9a15fc2be831100fa2eb43d0829511da1e3c02180e901622a242df860506ca1c5a5d6c29d0c1a03141d68bad0e952a4e32d83cd0c3606b40e08df690831abc3b48a0b1c461e964b2892d0d62281c34f8df4868f0d0415082cd14121c7446f890110f2204416589b90cc20d1c30ec0cd053a0a6c30e87691526282a30ec1ad019a1abc3b48a0b0e9213d41d686030c390d1e330834105420b34504871d11be240440888e311ca241447088f511a623cc44d834707be264c4b189ff0ed2282c714874d0e960c44189856d0afa01f43d288dd108238ac50283cd0a0e03147064e2b91ce233c45588e111ea234c2da86050e2e0d941de4e298d5e388c35783df12ca264c4958963132a24b42da86bb0d7a1ac438b8a071c4e1a3c34c869b0e1a129425186850412081c048806b027e04645334e278e7e1cf42ec82fd05f615741af8e2580ae0e2c3cc883991ba20e2711cb891409385e11d82390531384605782889be3217c4778836868309e41a0434b9c16185a1a0c34b1c2226e40668341069e0d541778169054e3884504872111c2237c47488f51202225c40388110f820a1c14e8e17031e37c2710c6630e61384613c804506820d3c1778e1114120aa438d88e111ea201c143818f0cc207e2708c6631c21387e357874909ea0eb430c4e1d808a040a1a0c2790681386e1d686149c07153439e461d8c3a28121a0c34b0cc2380c177876b14120aa438d88e111be23d4480880710220a1c1a0818f035a07e414e80451c3303344dc4e0386960f7c4c98963069a05a43b58a090e36238c4728893120a1da45058c630af22ddc6e68b91048e16c470185ac9c2f00ec02289b9019a0ad40754e15802a384e1e386149c23146c39a4e018dae1d8a549ca090af2361a1a5c965132a27fc1a58a05079a193c663861b0c2a28240d681c10d5e0aa46fb8a9314161c7446f8901102237fe14e80c51bfd37de4b289950e3a237c4808811053a03142838e011bee282a707c34f06aa0c040ac817e9c031d4c7004e0d8c36382e0d6829c9c0b082c1764bdf8c9e0f341a6861b17ae141c0e0815901211a1e32783cd0a2201140fb84170382140c27f80d5090a02421a5c9ff0d0e0d2c32d8cc714120aa4702871d11c223d4479880717be2f926f7c1bb0b82181a5efc995125a0bbc18082ff050e01ac0c7839f1bdd2a4e3ad875d1bf616540228a9304da2f7a702c2790cb6331c50482a90e3a238447a880711c62394482889312ca264c4b18995125a1da45058e0505de0c0417f8287174e01ac0c7839f0bd937be39f868f0bd9208603e882106290d2e4ff8995125a0d2c4dc8def1c0e282415a871d11c209e433088f5069e23cc624c2ef06020bfc03584a518921cfa6fdc75b0eba124c2cb8a9304da0d3c6fd83549c0f198c28787369bdf0d2c501868713fe37bc50486610ed2282c13c8e069c131ac43a54e0793720ad438e88e311ca241444988e111ea23cc4b2899312c626544968e0505de0c041a182ff0e82316c0358ddf0a8e153450386af140237dc215853c9c0b0f7c1a6801502d20f145bb85070ada1d2c3a785b10b5a1af41898e03888e127c527ca4f00f938065418b510ec537fe6fb85069bfb15cc6c34df78ada361a576c223035522961e285028697280c34389ff125a01144528511008a042c1a58df7141219840fb81f9035a)) (q (ReplayFast.packedGroup 6 0x1ba43108965125a37d219fca050f420a5431082cd0ece282c66389ff0af2318c48288e5102a21f439a851b13720a9c06684f50bfa0a72096c7a1052a18844ca833f025a27bc70a8a050eb6282c5998a0904f21c2c154871114d62f5c6e04e15852a18844ca892d0c5218945048a0304f21c2c1668ba706020d3a096c279025a0bfc4ca892d060201ac19f82950c42388a535ca0913fe22ae5848c62825b09e40964407859a37a2096c33f0f420a543108965125a0d3c1668a091c2a0d3c15083530c422814311870b14061a7c50385bd02590cfe13c833e86832144210433f8f420a54310876b14120cfc4f78629140a1da450582a90e3e238c472890512ca24b4631834113fd0cfe3b58a09052a1884203833f06860aa445548b9850e20264728808915722ac5044407852a101c49689650c423852203c76914161dac50487a112ca264c4958963125a101c150871f11c2238c47a88e511e6201c4828e3f0e9a1d2c71b83110afa15cc03e8a010f4623bc3cb8e3b1c8e1a3c3a082fb00ae1a545358a06880f0a54502862314060aa41a687a10c4225944ca892d1c82281c2de812d0e1a1294203412d932a24b43478ba7025a0bb40fd871f0ce623843b7c8f51171101e1a6870d1c920694035817d0ede101c2f44e4983f2101c2f64e418d3e1a14341870d0412081c24084a5012205e40354ddf958a1c7a3d0c2790f421abc14a8621132a24b46ef830105fe388c0354e21859a38826efc7a10d5e0a543108995069e0b345048ddf13de18a45028e230e22129c717c4830c29377e4968965052a188435787a1069e0b34504875b141638545a8c6af0c42281435886230e16281c34f8a028f431abc14a8621132a24b413c876b14121e841778301067e0d0c17f82a900d62d444f7862f14061c7c5d388e10e1a23d422d88071c5d2d4650486af115732cc6ef47a18ed2282c3b58a0904f21abc14a8621132624ac4b189950f420f7c3178a0311560a8438f88e111c6237c47a88e5120223cc48288111c6e38e468e8b51140d347671f86b700fa1e8c47787970f4a38ea5a8c69f0d061c342408453094d22ae14a876b14121e843148769141609e44c9892b12c60d340b482a90e3e238447188df11ea239448088f3112624144088e3f1c6e2ddc71c807d0f461ea4477888d0f2e232c71d86c10f4b1a5c34a80568f431e944f746378392264c495896305421c7c47088e311ea239447989051c6e01f43d187a111de23b43cb88b11c761a4431b47a58d5e0a543108965125a1e9470a8a048f4b1da4505876b14120a5431086230f4a280a3e0c6a50d0611542f4434b896227fa14ac2791892282414a89ef11560b2c4dc82a106961f02585c6a10d4601aa455cc4914121f04720829513de264c4958963132a24b438d88e111c623d447288f3100e224c4828279069e0d54177830105fe05a403582a9106e0a1c39f843b043a38dc71f874d16ee38c243ccd1d00f92086113820a8f833124504829513de282c5a882cb137234fc47488970f82237c48088791022238c472889311ce233c45588e111ea201c1508e4119be25944ca892d00920c9c4c9896304f22c2c4ff80cd05360a7412181ad104239241778287031e07cc3248a051bc30edc6f04e4986a605a43ae80eb0ada0fa427a4b5198922824154871d11c6239444988e7119e22ac720829513de25944ca8e490d1e09e41aa816916a227fc72586af0d8e1b345038a0519cf0edc6734e4b8ebe1c3c2b68dfb892e16c25a8c27906aa37ec0bd875d1b7a2d42724cc4914120aa438e88e111ea23cc7208279069e0bbc39f4e438d8e1d6a720cc4914120a544f782790ed2282c72182a1059626e41a5c34b0e36238447a88f31c7e238c47289051c6e237c48088111126239c467884b100e07244c9892b12c639243a6874b062215f403e87a311de1e5c3ee8e411c8e1d0417d8057089211342d983f501c6039414e828b030a068a724c71b11c623944828e3711be2404408889311ce233c42588e111ea201c47988370f2a15f4238847b0b560fcc39d80e505111e5671c86af0d1e38fc4c9892b12c601f43d187a911de22343cb88cb1c82391c50187410caa0bec3868057092e113434a85ab07da1b043a4860305310d2e38d88e311ca241471b88e111ea23cc4c9892b12c638ec3ca88ed0f420d2c3a6874b062215f403e434b9256264c38d88e111ea23cc71d879511da1e8439e88e311ca241471b88df1202204447388cf1096258c35788371c7216a403e86bb08f628141f9864901c60d2a721cc4914121da4505871b11c623944828e371126238447a880711e609e44c9892b12c6390c3a6874b062215f403e87a311de1e5c1548e3f1c76391c3a082fb00ae0bbc224834d02d216ca723c55d0e76015c722c21d050d390e6248a090ed2282c14a89ef0e36238c47289051c6e237c480881111ce233c42588e111ea201c4798279064e264c4958963055238e471f883702d20d34177873f0e820a24143855d0b52087402b87950f3623b446487a10f9e01f40ba847b01ca0fca41bc71b11c223d44798e3f11be240440882a91c721abc47188e5120a38dc44988e7119e212c40381c9132624ac4b18b7700fa1e8c3d088ef11da1e5c41b878f1c761a3c7208a030caa1c3424b85b10b661d242ae873b071e0a6c14480e1007d) (ReplayFast.packedGroup 6 0x52044c089002900d601a801480af209402b400f904a003a03ec88d00f91dee446877a8f3723243cd477f91921dfa3bcc8c90ef1215646488548fa723743e9477791ba1dda435c8dd11691f7e46e87de8f6f23743db47b191ba1ec23c9c8dd0f251f6647787d890d323bc45f485391de214a3fbc8ef0fed1f7647787dc8f5f23bc3d747d791da1f5a40ec8ed10391fd647687f48fc723b43f1485991ca21623d4c8e50f511f4647a87d090cf23d4443479f92021e7a418c90111091e9e41887a68f8720c43e14451912e11421b6c89706d9219644b888a90c7225c440418d919e063238bc8db0e2d216e46c871690b3235438b483391ae1c5a25dc86909751f6643284ba8faf218c25d47d590d612ea3e9c867097511fe42d847e88a32164228436d90660db20c6c7d703191f463e9818c8f531f540c647a78fb206323cfc7d1031901f63d4807c8f371e9c03e40578f3e015a3ccc79900ad1dfe3cd8056801f1dfc007477b8ef6003a3bcc779001d1dde3bb800e90430ad44104aad854e2ab25eac633196d2ea62da8ba897a3189460c4bb58026302a546c02d15192a260178a88975b00e46e54ba5858230925b1c5151b612d460508c02959716f45b14aa58c4e335a3b0c7690ec12a8e1548bd4953300e455240d3805a034a132c09904c9098e04c826282eb025c0ba40bd803602f20d1c01d034506fe01781be877b00c41de43c180620f021dfc031077d0e3600f838c8717007c1c540418032010201fc019007d127e04d849e808700640214a6b8cae331a47fc0a31b8123ce31e8ba491c700e45da48d3804e303245ec02718110f7601c83dc87af00e41eb43db80720f6a1ecc03907b1012e019804a894f028c25340c180460302061c023018509ee050827a808f00cc0234183813e060a024c033009105fe04f817e909700e454c40d7806a035a06cc03501b1070e01b81c281b700d406d43a5804e0e920c0c09f0301071601b81c4838f00dc0e343a9804e0ea21d3c027074d0eae01383aa835700940d541a9804a06a20d3c025034d054e04f8152908311546784837804e304a410c0cd18a520460b982b9066917f609d856b00d20c0a19ec045021504b60968965132a0c5c18c8091067a17f413c8aa30c9238bc388480787aa187a3d2c8f511a637122fec33d025a0c6c50583050f4a0a841668a090e3e238c47289050bfa1d323d2c33d025a0c6c505830517a228242fe874d120a1e8e47288e30f430aa438f479782fa0d5a2feca0904f22814096831b141625944ca8317063202443578b510d62281c5ee830517221d3c2fe89fe8f2b124c24287108d0f1c2c2438712867b04b418d8a0b067a19243b58a0912ca265418b831901220c141548bd713fe2c245c8463794ae1c7a2fec5730c6d0cf6096833d0636282c4b28995062e0c640488469060a28143b58a09055217f44f786290e3a238447388e311be23d446788e5120223cc403884b11262414408874d0e9e38dc41b87950b4a1cf22feca0909462c242fe4637940210c459c82e90d1917f63a68b910e9e1abc35889ff0ada15cc50383c9140210c424a4347879213fa14ac2070d15078e1538a7c825b09e40f189ef0bfa281409682950c4225944ca892d0c6e0d1c504862f14061b3c55182a90e3e238447a88070d0e0bbc18082ff050e2e9c035818f0e26116c2f64687932a24b41a98179174e1c4c60784a6868f18dc0f189ef0bfa0d1a31bc1e313de17f4502812d0f4225944c9892b12c626543b58a0905521b343628aa31416281c09f871f11c2238c47a88e511e624143a6874b062215f403e87a311de1e5c71d8e3f0f4917f614a86290c4a2824501845f859a1dac6f441e384f2078a19fc8cf1179078e41085fd067e17d41ef812d0f420a543108e2114122b2c50581e314061b144208a0711f223c44678901117a23fc3438a9f0e9a1d2c23a83110c6d078e2fe833f1c422b2c505882105fe2654496830100d61e8414a86210d0e282415481e3079a29aa0f1c39f0c3607640f185ed08be104a343c5fd06aa0cfc7108acb1416208450482a906021e844b2899514d60f34343817f1c1e05542834acb867e1b340964821925a259414a8621067e20845658bd917592b2e096833f0bfa0d4c59987a110420a844b289950d9a2a8c5058bf102b229ac1e6850690432f942fec33f025a0a543108995125a2084177830105fe01ac2fe8a0905522b2c501839f0dd217a26eec1db08252f7e659873e959728243628a0710fb32cc62d4821867e17d41ef812d0f420a542fe8a090ed21b145058a0710420a8438f88e311ca24143a6874b062215f431b4821941226544b2833f025a2a8c13c87a1069a05ec0aa89b917be0ad45354815822a15022fec76714161e8414a8621067e0b3439a850f0a3627fc4dc857918c60334153890511ca205443e829d09ea06b4565433f825a1e8414a8621132a24b4502833f0bfa0bbc18082ff00d62084504862304f212946ee8a02904318844b28995059a381c4ff8279094a0d5438986a908b211943508a03140e316c47b88f111ca240446a88ff1b8a12c4500853d0ada124c0ac874b01221b5450545fd867e281409682950c4225944ca892d0bfa2824311827914060d3c165835302a60bb412a8df50cfa20822fec2cd17c90cfe14a833f141228143118a03025a)))) (q (q (ReplayFast.packedGroup 6 0x143c5234f599062223a7abc5151e293d5624484369e973d2c29e4f538d3e17a27a8c7b101793d3e476868a9e9b28c42db8a269e97057c2a14f4982ea1e6c3e74f478b62111c2d64f458c6a00f479a4f43825e03027a0c12f09c13cfe2848500878300f41f983c107e93cf63208b889e77113c5324f3983260a2a79bc49b07660fca79acb7508f60fca799c69b11b53a465c08e909e63114c2534e919d6621e478d87cb08923a42713c5591c4d385643c81211c293cbe1d084de9297108c42b80571296003a796c14d028a03aa1f7c49b07660fba795c1510aee2902794c5b50c4e177272dce5b01793a0e2ae8e829e4f029425a84f09e37299478d8a409e4b1ac45164f238f9a29040ba8f21893616c278fc0af1b693c76285851913753c6e2be8eb316ea157472385b0969b006c00c8b4d01d13c661d085ec9e2f20345b580e89e2b0e8426c4f1383262972055c4b5015613c2788c009001a12ea787c1450b593c3625780b509913c2e2da8bd4968f161c5a34f0988f613b25e3c587178e2ec2771c69914b93ace2be8ee286fb21e41be8a40816721e45208eb31dfa32d42638389070230c405987729e0f0e1c1f84f058c8e2e221becc3106fa1dca781c85314813c062dd85b90ee53bfe2bc8eca9dfb12b425787729df720345b58b0310162f6c53f80b9007a0e1c7768bfd1df316a41fa4ef79cce0f4c5534ef590f229046ac877718623acc1be4b1b9026240c14d874f018a2c6a779c51b1db13bc62548a16973f14445cf4eef812a02640ea4eed870e18cc2638715156d3bae11e8245039d0d861b08d0e9dd31c7c4708af7196a133c753838918613b9e43c8a4118623acc1c484ce9dcb12bc05a8cb486fb12b41be84c69c970a6c71c8e4b01a53b8e5ba85aa9dc30f842d84c9f993e040a76fc3870bc13b762878e589db70e1c2674ed98cae1cba76bc931123a2a4e1678a929dab146c72c4ed39cae391c2d64ed18a1e1062767c6510e613b3625685c310b13b2e25484f09d9312a442c4ec781760a22762c15906a53b0e00980369d83232c3604ebf8d3e3aea75ec03d07e93aee31e85ea9d3b067c2da8aa50d7a3a7275cc19f0bc13ade24588409d6b16fc2e08a429d67156c2ab8a649d630a2c757c71509861772756c19303363152755caf505153aa657c84ce95f702e457d8c2a9d4f12b425787709d4b155c7414ea38c662ada750c56d018a2aba74fc4b90eed3a762ee8a41089a29921e0c35b07813a6e4d1897314cd3a6631a89f49d2f0f842d54cd996e22dcc2ee8cd905153a562e18e93896e343a748c1750b653a3e0da81b114853a3624b85aa9d17125c387483582d621e441a4e898a1a1362743caf10e393a162a58e83893a16aa740c16906a539fe0c785ea9cfb0afc38f4e7b8bde17a411881a6981f303c2534e79836e306273bc8511861394e2548905121221c45e28e5310b12f2e5e588de9ceb23a444a85aa9ce70ddc0c785ee9ce32b443a54e6f8ca217aa39cc2cf0e7139b62de86b11cd7343c481874a9cd312441eb4e678c7e1852732c39b06e9398e24184a69cc302f43bc87b29cbf19143984e5d8c42176a728c5191ca1396e3d887989cb3192c3974e578136025c2d84e55941e15bc50c499d933a004c4404e53912a13b41b385aa9c9b0e34007883a86cf0d9c23684c9098e02d41f084451c99394616787329c9f050c055811b021d39361c68835107a1dc42e083be9c971edc6ac4e499a1e240a723c1750efe1f3a720c03108e60efc00788429c77155c1c484c69c4328042b789fe9c2b1f2c0ba4e0f85760afc4e44df59bea15cc2bc8a0c9beb285c2b78a209b97137c1b785029b8b153450f4dc38b2a165c0094dc19192233c44388b517c62cb462d4db1819a13d26d7c2c9007a0752678c54d1441335e514863113b5331e0ac817e996f2e9c03583a30be13196585868298b3191c30a4c5380c6017c2b48950984b00e401a8502983316f46324c138a9a2872605cc0b181b28cc3488a28981728cc5f28a2897272e4c4d04c099afa300e34885d897cb16dc2ec4bd9804a370a2ceca2913b6316451745998b3a02342cc4aed811202142d049818dde1bdc341497d99560a724bcc39d082125d60b180da80970274025497185560ab44d9496d819a26f24b4c9650ad213624b2c4df027213624b0c2210d0925762a6888092b300e401b861e92ab06dc687894f8c1613a6274829c928b1a1449ac8ed0be1246628a89138c961cd2480c19f050d23d632b873491df1a0c113868c91db088c0d348e596be0cca46eca37074610d434148db833a2ad246cc6271b5d0056498801491ab24b446a48cf924a233a464c945119122fe4a488be916b250445a48979252225a446c91d1119222e49e888a910f24e4443488592422212440c9351101024648c8090904b245c4124033804200ca014c9110051235e0128aec8097008402540478042011a024c0210091010604a8040807f025401f4043812a010a020c02b008100fe015803e808700ac021409192260242009c013012100564b4801491ab259400a48cf92ba0052464c97d002922fe4c08014916b25e400a489792c20052446c9550029222e4ba8014910f25c400a488592b20052440c96d002920964a78014810f021c00a4085810a005201cc039002900de01b8014806700cc00a40298052) (q (ReplayFast.packedGroup 6 0x21d4805892d00be008c0108c7712723aac3948559207602e448e810d021205543b581809d5721d4805892d18ee24e41c3903d17562af431084e300221ccc80b82f5119e3b5c16680b9110a40ec0cf873b1d56178280bc875201624b463b89391756405c55e4cf599ea3ae281ecbab157a21d4805892d0022143c2898929111a02e42ac903b0ca224e281dc387099e21dc407828b033e197c4904bab97560a84008873305461dac4674bab90ea00445d54abd90ea004455e82a10e6a2eae28982a711192af65ec893910ea402c4968027004200445d5850f082a1cd41d683cd111616d481d80b9123a0b441678885124a067c31382f5036e2af4143503b8b6a004481d8885033e189c55f503b90ea402c49682cd124a0bd481cc289101240c647b8bff8ab2307a5d5cbd9127221d4805892d12520e1c818880d16062ffc5d550378d8a1a1430b903584a2070a5ffc9292062202447b880b14fe2f6449c8875201624b41c389171222004400b80b9016a02ec48e85130e6a0b3c1688925110a0bd460f8bff1d722f542b0869b206716e42dd8a5ca0632f6449c8875201624b40089031017224742898735059e0b44492888512030bd4480503197b224e40108011004a0a2414582f5033e233c49082cd205f09e40fc4a63895202e45318c98a05b04340848155030140ae0d68dfea0532ecc2d650278cba225a811c387033e323a80dc6d70eb54036369809090eb21d4498805f00c615a480d856d0af225243b2900ca03f0c6c3b3875ca03724c443a854700be018c2b4856b1b7214540088519111a406c4948c771272407c44583b70c4a408c812c8f7178a36c2811c5b5004200946d8887f1516182c0d681b7124207d41669021983e249280fc9391262004480f894920421abc631890316561cf434886c51169408649886170c2a06b41d68dfea03f0044366861507ae16442448c730ec5406e63b87270c8a197c49c8011111616d449483b70c42221480d89490af232a425984b50af216d41db89171222005c69e901f112623dc4828dcf0b5a3a0c39e874b0e9e05ac34d824714cd407e48b8911002e2f1465c84f5203b182c0658e8ea03740342c88593202736f4048500d8022018c54b8b490eba1b543698437012205742a24c77804e009480d487592a224b42ac89310952009c0128c77124a404c806891d05460bd443a8939203719442f748758022405c398872f05a2146c4428929033e0e1c43a501995f2131a80bc0110c8a197c32e888b110a3c2c494501587120e0452e500d8ab212a40668173201a21dc615501398ee24944988951125a156460f88f115de2c143b2894898ef1dac63b501191a223c263bc951125a004480982ef0ab224c417082db202225243ae8c770ada0b3c652888ca02315642bc8741194a23dc48e8bc51eba404263bc951125a24c401180210022018c3ae875b0ada25d42498ca5123a040c0bd80910b361b7c63b50138ab224c401180212026252418d875d0eb615b44ba8493194a24741678103069e05ec1278090a02724c42bc8559194a2474167901101b6055418c8350a02315e42ac84a9122e24440118021002e0b3c39981030a3605a449485ad112622444478871178a2cac57784c709da1d0439e8e3f172238dc1c183b3043e38c2807c48b0a85403615687c30172039a805c50b1b7140260ab875c9ac305640c046a783423582352c6a70d4a01aa803c1b70b7e0a7406787769b17362c3054b5d96ba0fca197c1b7019a0edc316803d188621fc4418b3b0f86206c0e980eb065e0a7a802c3b90776290a801c1150a85400605784dc9fff1a7c3844ffd86de0f727fdc5771b613fe606689c69fef229c303423f847e062c1004ff585ea0adc7f9c19f11713fc621f838a9fdf16ec42c4a5b8332296a7f6c2fb0d361cfa7f5c5bb1a1d3f9e0188fe69fd3142c27f4fe794ca3f827f2ca5511a20a6c14c85bf018e03245444fe382b6035a7f0c4791fbf05445204fdd8536090c14e4fdb89660ebc2794fd981620a227ebc2f5057222e27eac04508293f4e318871c9fa3004c01a4fcf8b0a2ec27e6c6c50c2d3f2e281848f11c53f261bb84d89aa30e8c6a84fc7813602541fa898e9f8b0ddc7b94fc38b06283a7e0c4ab0a593efe13b870e9f7b09940e74fbb817234fc562cac505113c5e00d80190fde2b6478b891a9f7316fc42c4fb791e220c42954fb59606216a60ec2b918393ece1fc836f074d3ec61b9848907ad3ebe2e287769f5b2be42654fab805600bc4b78fa9833e07427d3ceef033e267a7d2c031005a13ca7d1c78f00813e860ea8f9f83a208e41324f9d80ae21827cdc2ef06a13e6615f82b713d53e5e1db8f958c0a1c542764f938c8a1cd27c8c8931b9e3a0c618477d978a21c43be8eca9f1f0ddc63e4ce999d21cf27c6c21d0e7d3e2e34b873e9f1317040d886069f0f0dc422a83a69f0b3d0c2704f8399d216ba7c0c169112a16ba7bfc657074217ba7bec7930f313dee0b980bc9ef30ebc7b04f7782e204a42d64f7587423dc27b9c0af09c13dc628484d89edf02940694a81831e2a027b6c50d09b93dae11d81d29ed3202414448f58a3623d27b3cb2b10253d962f585f10cae0e927b1c2bd18392e6e5cd82889a7b1aec1da8d3d17613d8625984ec9ebf12c46874f5d818a3b2a7adc4a909d9244e28d8912948f) (ReplayFast.packedGroup 6 0x1844a4801110ea232402f88850c621c844738a8b11c22dcc48b8911002e0c6c0cf875b0eba0a2c35786cd0daa1b4c36380b5111635f404886070c0a3e2409f8597036a4014498405f80c2252401182a100be00441658279063622343ad875d1b7a1b4c2b68cc701220d4c2cb82ef14c624c2030c0230542004443a88c9122e24440138017004a01844a8892d0e3e238446f8af716562dcc77685f11272130c49082cb111a3fb405c8e3305163b8c0cc85611dd1130e49c801110ea2324150871f11be23845b98b710c62130c4689027098a0a8439d85cf050d409e59585cd0e79130e0088875119218c438f88e116e62cac57b8b7120761cf43a0869b0d32409c2eb84c30515409e38a89171222005c26785dd024e409a81dc715122e244400b85610ac612fc2ec85dd0d36409e0ca8c549ddb004443a88c905421c7c46f8aef11ce2a2c47089171222009c00b80251dda24e42f7869f0c42195431e8941110a222c60c85bd0d6218140da81b11a1e1d343a58efd1fc13bb6008887511920a843478bdf0e3e2384595873d0256158446f8b7315ee2dc477188850c621312771c2a1122e24440088017059622347f680b918620a2c0cc8ea711a2174426544c59d72067c262828a990b18c464240618a8e004401182a100c6238446f8b7115ee2cac5b98061125a327c49c873d0e821a4445a85cd095200547718eed0bae403614184ce9ddb008c1508eb09dc7004443a88c90c4618bc49e88971b731b1478245cd95ee343c2e684c69b2b0a2c2eb84ce9a63127c0b785b2993f009c0128d830be1018e00888750e3e2322030cab915de151c00888751192008c1508027004a1c7c47088e711d22d6c5958b3b16d6225439e87410d1e087c2f889390d221a6445a8063193e1d2c2b68027004a17c449c8db9002221d446480230542245c00b80610af21b1436480151116142428685b50c46181c1ec888d0c0a090c2838fe7018a048c09380e6993f2bbc2a389171222005c3a482470b5a3acc6e784f9828a299a031c74f0e9a1abc030c683004e00942f889391b72008c00888751192018c629857908620054284850d1252129c446862f0e1e1c2412f81ed110a067c6d74023802221d44648917004e008c00b802500c22354270854709f2252448e88cf202e1c6c47088e711be23a45958b3b15de225439e87410d1e087c17782fd0be224e43488699055222d45328c9f060a0b946ca874c993f151c48b891100220d3c12f8279110a067c7598e37039e06cc520491d802221d44648027004634c427044f989f20c8c80984f90636249401380230022018446a84e10a8e21d4464805f00421b4c3ac856d0b2a16446b08931110212c45f18ca711be327c48e44f9804e008c008806111aa13842a38875119200843ad875d0d9a1b5436986c70ada222c04889410b7a05642cb859302c624c444081030962223446882c1194e237c46790170e41018627c806112923b8c18d875b0eba1b5436986ed1c1a0242771ceed004e00942f8893909f2004443a88c90552405c00888751192245c4888021002e009439088e111ce2dc45b98a8b050e0a240cf8199034202d405d892104f2409c330864903de24a444581ad070e16d430585d907623b8a776c061129213e4177831b1b7a1d6c3ae83510da605640484c85857e067c2db8c8480c3004443a88c90552004427c900d11ce2a2c4708b71202e008401280611dda195413c86610c9224e40f78929111606b41c385b51832181c2ec88b50d5e1a3c342902f84a2071a776c011201a23845b98b2b004e00944428eed05de0a1c0cf89390be21a3c39f4eed802213e480b900d11c2239c59d8061110a3bb44748b6b16e60d5c0b4902f111a02e45fe828b112e067c3298938a05f13e4008901710ea403447088e7167601844428eed069e0d5c0ab830511be295425e802300420c5c0e18091053206dc14d893d018a191c36781090c3e0f5428e4eed96e62cac57b8b71122e24440138017004a097c37d85f11272067c14581d5017202d405d8eaf1fda343c7f585b91e021dc43c88c31008215847764061802213e480688df14aa239c59d88e116e6405c5ec8939204e22140cf828705160bbc05c891d205e097c13881cf035a00444428875119212f4030805f00c606dc49e900b0c2e1abc36284911bfa082c048843711023eec2b5853ca05f00448138885069e0d5c182817b062e02440e18299036e24f4816c6cf0c2d409e0108025205d405e008887511920084012862117b224e43189016a01b004443a88c90e3e004443a82a9119113e649282f509f14026318819f190b321438e4fbb82ca057c17644f98022249443a88c9057613e47dd888c89f300444929027129221d446482bb00be008c010902d2076005427c81031ac240240c044f989f203548068758a077249400888751192017c01180210e3e237c4758a5517821e2c81d8103018a3b2c2b6875d060a0a6a81dc169066a0c146b0875ca05b017c01180212059409e008887511920aec7dd891d002221d4464802300420c2c38f88df11d629543c5829b066a03140b48102a02f40bc490500d8daa4032805c6151f5b186c36881c29df716e42dd87709daf067c77d828a9d570e1c55b828b0e2a3eb263bc51317570b443994abd836e073a43ac011157a409c81e8bab157a))) (q (q (ReplayFast.packedGroup 6 0x1aa74fc4b71d3d2b6e433852b1f821d3c23b8149014e047456d50cd8c92432e0e0861698bf1a6462f50c98ed643241a8817900d543263b58277069d431e74185ab0b5a126c0918a66a18b165c861c31f0eb9430637190bf863a1d6a85ec16301ad42ee13c8712a17332cc3a08b598b4a2d6285bc74d16a6051c11e8a40a16b007c00e85e0a167015c461869ca01f403c2a050ab817642ac5d98c82a163108c42a87c8a15f2614009888ca15b0a8c14c50ab82e2156c2d650a98812234a853c0a1013a07cc39681eea0e7068483950a5886635e2851c37709c205cc38f88e916d602bc0734f6186b63d827e8c1ad035607ca008c0111fa11a9600886a49d8700447614cb7802232da043c011010d2bb60088aec98cb004463240858022021201ac011006902260088088806f004401b4c258022309201cc011007125660088958974f00445d34b0b80222c2a554c011155129b60088a6c80d700440354a69802229a2850c13b02620bb284fce51018142765958d0f0e7a38fc1af855d0ab2389284dc1370181426605f8522a12f160c3a55095873a424e26c84e10a2e0302848c0630e35423e28b8104a1130044844508d88aa10d2845c8e117c542262858c24a10f04cc1a9417f826a05fa7efc2a91b8f371c38e446f88de3f7a842c6d70c3d420e2bc85aaa1030bd43a24a5b87120e0452d507f802200dc01c86210c46222c46dc6c50c3106762da819d11b641f483f507b89e611e427848db956a236c83d507f9d1e29040e7821914c941f60da8eeb0c0d06760ce907b832a2972073c0cd01cd2ede5db84caa0f302e457f50778cbe1cda83ac6db004d41ce17d8dc895ff0e1c57f8940a0e312c42b784eca0df0f642835065807a4192836c2fd016e0a122c3c587176141ae1a887050699419e2589066a0d30dec2dc85dca0cf160c278506587620fc2831c30f14cd41862c1874ea0bf12c42b784f0a0bb156463e505b895213ca82cc53d20af124c3414147828a051c3a750558ec61bbc3ae50538e7e41465958828a09f151c39e504b8486412a826c185050d412e11c8332a09312bc687504782e6329c822c5b308de127a821c0a514b941062a88740a07f12ac2a884c885e30bc41438215066540f67be803e98c311e43024297854623dc47e8809197a1e2c1438c61052d40ee104868ca073096c192502185ea0c2c15189051216405e4048cbd0f160a1c14c81cb17b12cfe1518b3e9e27066c7894ec785e63b1a5acc71f16b20cd2809c587076613b2776c5b90eed3ba632687349daf2cb45f14eab85ea02e481c4ca191ee307a64fc5771e41314e32f82d2989b12ac61685831941298e05c8ed694af03a4626829c92a306dc1db8dfe92931dac32e87369283067c3198eaa927b2e6c39f49398386185a498c1c30c3d24b635b887892530c4c14d814f0e9d249634c8eb91243112c39e491d814e043a48bc31301920a6a488c5b5195121d61ae842089f3206c14e44eb8af63c3a261c0d109e1111e52a829c80c7234446f405f8a1a035a012c56d0ec5008e222844718f900860cc828a802f0684143401180460084008887511921db400b80630e360a8480b4017804625240128b5b11be2bbc474889511c22cac39e8741043e327c49c869900be15fc7598a55002221d446489171222005c1548e3f14ca07b65208091862238e43a6405f9d661d2c3a789171222005c3a482471b9e13e42d6402380be2384595802280bf004443a88c900421da449282af00c5008e0128022804f082434240258022151c2ac895111a9008e0108769204100862758021129223840128931004624e4048875b0eb2059401385912025009e008888118a62574258902712590096048875b0eb205942ca90128047008c048802112921d6c18282a10022009c01285ef0caa18f4442888b036e0a6452b84ea8043024402f892500460a840088917004e005c01284eb11c2239c46f8b2b0ede2a2c5778a55127a008449c85ef0be2195431e868f0d3e22144458941183216f435886710e7e1cf417b874b036a31c43a682f908823f9a010c0230542017c492809109d6237c52a893d11ce2f6c4708b7100420c2c14c809100be249401182a1002221d416a891d03da1984324892d1252222c1c385b50bb21a3c387849707da180c261402180220244011805f124a13ac46f8a5514c6185c44588eb0f160a84010802506160a640db892103e6097c5ecc2f50665298e1508a62927b004443a88c90c422f6449c8623127a3b8e30b8a63835a2d3a275c0230542018a048c0230542018c02f89250122252435788df098b2bbc5d744c3875a2954577801106160a6c3a880c50ada13ac283801481231abc01182a1002221d446489171222009c00b80250d9a1b5436986c7111602444a085bd027e130c2f889390c461c7447088e711be2a2c52a86070c0a0eb4262875d060a05842838def037a0a6c49880cf2009131600885970b2624c47af888089871b1c4a080110d9a222c2de887511921abc01080250d1e1b9c3768bd91272188c39088e111ce2dc45458ab50c0e06b40f98061833e221202fc01100c2252402f88d519aa1b543698091063e1d742c98c5280bf01844a480230542004443a88c9004e009402f8885098624e42f785f10c4218f4373872111161d6c46f830514aa29e2261c0230542) (ReplayFast.packedGroup 6 0x2d8a55dc77d132a1454454898d0ed639623bec8a9131a25340498abb134a44942ac873d11ee23c447d889d10e22bbc44a8af1132233244cc85791722318c64185ad1d6613ac123877d1c292bc6050809d070e131c38a85df0bb2063c310863313120b340fc4abba27622a44c685590ed644fc15082cd059e26244c2819f15e2189c6608abb225544fe050809f06aa0d5c18282ef227b33cc3a6513b8b6a22a44c680a301421abc3b5870f0e221a3c310865d19a6264289cc5590e7944de20b836f075144d628c8f92a26715e4254855909da44c66fb873ca14b020403f80830ae642944ce512f8432087c19c512d889e11242d94f218afa3c82895c5b50c0d44a615c8eaaa24f15cc3a551258c8a35fa891c54d1b5944861628fd2a22f0aac2da8627036e181c6d1c8af10362d3a454cda313120aac18583270e8e028c050808100fe020c88b91210d2226a4454870d0e1e1db4393833b0c8a19744d281b72246241488e8b05179226744cc856d0a7a446c27f5123997a2d3a890cda31dc6262288bcda313121a3c771c2ab033e0bd46808a4891531abc362874d134a24142da8627036e22a26d1c0a30142368c3578ee3135a197c386868f222d447e2a68b432239445e185911711ee292288cc1ab03f13b8e6d186af055e1c7c46f8aef14aa23845b8871906160c9c3a3894d0126245477189a50b6a188c35d86bd223219844c88c5f1c6e2f2443c90b905ee0be4618511d8ae62f2288dc37307b1446605180a10eda1c42771c6491dc5368e88c8da313594466185874d0cbe0c2c4829117997a202419d80a1013a0a8c8569117223206b44ca899903e62a046da51198142027415190ad14fa06b44c282d103ed445e65e88090142027415190ad035a07cc0fb818f05a233044c251158a1a1402889cbc522232414582510f8c9a071c0f7510d8af229f46558db0a217049419a510985ea0a22883cb2b1491353e05180a11a9d44163a7814d09e1440e2548d6ea2030be487fc5630e8143f62b08383098d43ee8108bc8a1f3027c04e80590186043287bc2af053d43d60d690aca1e714ac39e90e9883643a2666c0a301421b3466650f18c7e1cc2877c657132143b6188874c9e1311f47844b4797822bbc5a350eb8d7a1d32874c68f0d05439e482890310e22cac5e984c6a1cb2e6481f50e3861629f2870c4330a79437e34289a8a1b7086419950518e362a442ee43dd9ee20f727fec0a3013a0e842094fc9870e26427cec1b10eed392617e8dc89c3f35344cc4121824236367ce849e9ae3217c24f4d4d810201fc041858d0a9a267269bca8b120e318a68fc4a91b1933de828833499a7156460d4c6f8146028434786911a3d314636389a898370e1c60d85d896cb02bc0764af38142027c6104af1814202740d681b713120b3432f81f695bb12c472490608f0b34dc4d287850c7a1e143108af1018a027c04e89a10af21c6c47088df16e62bbc3a78291019a2f244c2898d0216041416580af18a11e1656e89911a6e269457880c519a61c7c46f8aef11c22bdc271808315e626843c2857918de26543a586af0c2a2d941eb4c6f818a027c04e84a9070e132c057810518dd2bce56e8d37134a2bc40628cd30e3e237c5778bc119ee15e43a586af1a9a2bcc271808307ae18526a6c9950952386c2764cf795e20314669871f11be2bbc4708b2b014602842a3873d0d1e15e4648874a99a7027c04e8d4c97a70ddc5e9873c95e3334c69b89a509c615e467b84f109ea3f2446f8af115de29543a78d711c3e06b42744fc989c635c438f4cf78146028404f887b178a218c595890511d21d2c3a786af060a1c343478be30e3e1cfc4c682a119ed334e69b89a50c7a188469b89a50af21c6c46f8bc109e23b2c38a899519a619244c44cd39a6e1c6c3c288e116e213644d0837719a52b7669b89a50c8e2b742bc89a109c6028c04e8417075a35c438f88e111be2dcc5778bc109ea03143a78fc91b6226127e4c09f013a041408580af0516067c1858989059626326b8c09f013a01fc15082b521b52b7669b89a50146027c04e864115ba105c20c8995075a0ddc2548fc910f6218c57b88e909961c7c05782a1056a35c27e4c4a90af213b26a6c2a10216353269bc4e3014602747e485791ffa239c46f8a8b178234dc6a1899121c2265425484ed075a194c20b4d4397822bbc4a680a30142024c48a83b7184e13d47ca8715096a12cc35786b10d761d3c30589a9029a1a7c7478d430e1934de4d08d370a8e437a870c5f509c6194c6c44ffd89c61c6c7e4c5f50146027404186210c523ff44c84d378af2268463588df1782239c54588e115ee2dc42718747010601fc2d086231a6e16d47e485dd0b6a17d42718199033e262487083b7132219846c450e197822bbc4a68093122a13b427a860b1f2a12d425982450d762e443bb814d1ab134de040807f0106265425484ed1a6e0ddc41b84c70a9214f44ce50df8af22534049891518d6238446f88e916b62cac57788951b9e1cf4631858717221a6c34c86bd09d6299a86ec3931af1436e4c290d981b6042a7fec4171ffa106286bc2790e15435612385791dfe12a40a684ed08f6305a1dfc5790e9613b423d83bea03b2ae45e08f9509da13d435d8715096612d480e4f9595722f047ca50d38602045409e50d18a161362867c4650276)) (q (ReplayFast.packedGroup 6 0x66415c82f5004a15742af8a650ffe227c41588090efa0d646bc402585ea1b1c84088fb11fa22543c58335060a00942d642c783da26c46378765135a174c38d88eb0f1623845b982c70d321a6c0b98093122a067c17a8e330c11227e19a83390476098a304c3350672299411d87ff04c51046363876919a90f764d4860907ba1a4429089a50a8e0cec4d686231aad0f764d48691115214844d285b50b8e028c04e80830822264463f889f16a218841ee85d8913f1a4429089a50b6a07b44d887650ed226b44c686230e361764470889f1a2910464d486910b8e22a429089a50b6a18942ec837717250f761bb83dd082122a64ca8521134a16d40f689b111521d946378b510c4219747e485d896a307b44d885c70146028438886c716a122a64ca85590a42269406e81ed1362024c48a8083135a31ac47088e915ee2cac44a8dad13521b1c454868f0d361a6463786830ed22634653856d2202299442f904707be0e1c88d852518fa3612454c521134a31ac4708b2b2271227e16383770a8e15644ca8f71214626623d7c2ef15e51df64a68093122a0ae417a8fd91c662972290c7af132a2f9c4c8877d03da26c444f86d70a4226b4664864b1332185425482a7019a0a7465588a88a4307b44d8889f0dae1ebc5f3899101ba171c38c86470146027402e861517120f1c29083a90831227e3d7899501722f9c4c881ed1362171c4d4889f135a34244c4864f1881227e2e380a3013a0174664864b1332227c89b84189a131ebc4ca8be7132218c468488a3101e3052684c19f0b6e07b44d880a30142176c34786cd0c8e1c3263fc39317251ebe63f89ad17ce26443be82a70f5e333631b829c98ff2f9c4c8864b0a2a028c04e90dd0831311668488f6972713645c984e0987f1abc66a4be797ce1df40f689b101ba028404e8abb135a30fc3b4898d058e1c9447088df16e22cac52a8c45131219246bf82f718fe063c16b81f898ff253404989150bc2176c834873f070a16ec17c829d1862031c3b842f785ee1cfa622cbe7187e07b44d88abb135a1da44c682c70e4a239c59d877d007a3ea261fc1ed13622aec4d686cd014602843888649131200f41648be70efa1c844738b3b1f512f9e0f689b10c5e26b455dc76519991df60f689b1035a1df431086cd0c2d1df6153877d132206b455d861f0c2e0eb43248645131226b40d781b3007a1c8447388e917b62dac1f983f109360dec61f8be701d530fe4a68093122a03240638a4297cf1c8446f8a5503da2534049891502e605ac520807d0ee6208c063831505352aee0f686cd13611df60f689b1035a1df2454c3ad079a13cc4cc47859b6226623bec6cd17cd07b62e380a1013a016c3be89ad187e238446f8b7314aa07b431086310c4618bc55d8989134a26444c282b50f0a33044ca87af1fa20a723d7c0c5019a2b7c4cc478583da2aec4c2877d135a18bc4c88623134a18c44c48621187e237c52a80a3014202740c78c7f03e606b462280cd13322e241e686c50c12105a0f6cc3f11ce2cec4708b730efa26b44548093122a1e144c282c103da26240cf87af0e2a402482882870516330410f844d06be02dc02b879d1076200c1c5803d1f3e36ba3d7c91501261df44d68785130a0b0461f88e1165641cc71f8b7103da262449287991fd6067c5b9894d0516343c0588eec83db1df44d68785130a0b0461f88e9112a237c5e08a5515de239c5ed88a9131a028404f81ed0afa2d4c5bb8bb10e960c144d286af08f619246bf8db117be26641778b89069a185c4c881ad1e6a038c62241ed8efa26b43c28985058230fc4708b2b20e638fc46f8a5515de024c48a87af0d3229940f64cf98d7a1f363a68243225507b6160894d012607b23d7ce3f0582253404989150e7a157453281ed922e07b23c2c8a9131a1e1467c899501ba30fc474889511be295457788e116e62dc43be89ad129a024c48a82a91c6e1ebc1658989033e0a2c05d80b51d5e343c78087b50f9a034c0ba8fdd16ee29023d7c77d135a0aa4454898d187e237c52a88e116e61eba67cc995095215e461f88df17822bbc470894d01262e443a58d0f0b6a16dc86a47858efa26b41548785187e237c52a88e116e61df44d688a9131a1ebe050809f013a1ebc0c7819f131207bc0d68299053a0c14062834d02060bbc70847af8142027c04e8fdf05160bbc057834d1a5a040a3c2c7850a1a26642bc877d135a30fc46f8bc10a2e26447bc84bd01ba23a444a8a5511c22dcc454898d129a024c48a82cb1312067c7ef828b024e3c9c05e87ad0f5e1dc40d7829906220c4c7914785987e237c52a88e116e61df44d688a9131a1e1467182a919f20b2c4c4819f20020a2a67cc0a1013e0274085810d018a384467c829a987f1df44d68d3f130a308c55dc77d135a22a44c685c700b618c44c482cb035631fa3bec77d132a0cec454898d00b22aec26e8b6f8ed6427a5b1c29d16de074255dc8a9131a1dac3be89950a1626645b18abb132222a44c68747166626243198c3f0146028432286c50e212d8e55d877d132a22a44c685c716c6449428c8e15134a26642bc8991076e261402d81ab134a02040e38dff214e31d2892c8a9131a1df44ca8b630676016484f84dc9c2b0cec02c8db5152603025b1c8a90ed62632578ca9301ad2aee3be89951152263455d876b1b6e) (ReplayFast.packedGroup 6 0x944d0894d0126245461584cf1d5a0ddc1c190ef0bdd00fe18189950ab200fc4c6908111ee21c44048058807f0b3c01f405986060164061833b195a26244ca855900ba15ac01289a1013e0274152803f059e263417a9081195e3b1c1438289032602d414b81050a261cb44cc8f8f0bdd0a5e47d8895129a024c03f8915018a03dc06d8297060e0c246bc83590ee61dc45208c31093216ac040807f010615b42b884ff133a0dcc29e403f80b2030c04f809d00fe00fa19dc303132a156401289a10142027432c8c6f131a0b340fc818f0e7a23dc4048c790676261263cc2a7198131be01289a10cb20c0c4ca82f5149223dc4048c6f05420b44755898498df028404e81f91577063c49cc2a3050d0cee02c80c3013e027403f82d1007f43e401f8102860700944d08939135a0cec55d8939135a0c0c63c80251342314632c878498830bd45c9c30b155a2f22583c57d176124e66bc8025134201641cd893909c6338c6204939804a26841cd8b0709c202bc26c8939134a0c0c02c80c10a2e2644314871b11c22dcc32a8025134217bc0c782a905152c1e01289a112720c0c583865b1b12145c4c2904f1a8e23da583c547127226944c886291aad24e6181802513422e4c6bc839b127236744d680251342190c2f7818f09c202bc1548b0698831364270850d01812f9e17a8d00972700944d083031af20e6c5f382e105ce2e4c18180a1013e0164524873d131a151c1a684e1059603025f3c0251342020c040807f060635e41cd805917261cf42a3854d09b213844ce80c10a82143466e4b9391ee2d6c49c87a1135924e601289a1067624e455dcd6b09c124e602c893914df14640604939804a268402c87af05a203023c2c5190e730b4439a4303804a26844c483030c4229bc4d28739135a18d44c88ffd078e35e239cc989060629bc4d28abb136218845f38939035a185c30d86af075a1d2c4828bc50e7214642858785130924e61818621131229bc4d28abb13622f9c040893917252f9e19d856d0af226646da850b0e6a341c5574b9393120c0c53789a5157626c43a58905197a2f145c985190a1626144cc82b1108a36c25c9c989060629bc4d2802513422aec4d88ad70ed626345a8c30b215929be01289a10c5618b44d68d751321085e10d8217039d0c0e18189ad14de26944c482b30e3a237c52a88e71516238459581b70e7a0a641828b51135216f460c87a50c0e182c4d884e90d5e387c3b14b51804a268402d8d79034e0e6c34f85f094df29bc4d886cd010200944d081c315e718f430b4a6f860626b44c482b30e3a2384595873d00fe0204041854d133a151c4d6898905661c7446f8aef1c6e23845958025134223cc4d48a6f004a2684479863d01060174631874b133215b45da8c8094df2534049891511531ae468e484589d23262181c0251342262439c88a9134a18fc18183ad0c3602040e1430393121ce445489a5004a268431f850b133235d44c88303130a00f455d89b10af221141f883770bde063c1588db110fe2f1459d890503a2318c0d68b14908b15e44228bc11b6124e63578938915300944d08d751322142c4cc83b70606261405180a10ca222a44c6876b0e621c4415086af036e033430684f989f222ba454c025134219446ba8991076e0c0c4c2833b0146028445489b10eca1c443578d170c0a441c45348a9858605cc1db803d129a024c48a8579203a1eec42280ed1f8a0fc239cc02513421ce432887348f5f18fc39a4739804a26843288989060600944d080a3014202040418da70e7226343b58ad70e261c4434f86e48e730c9c1694303867600944d085190ca218244c68a4905ea0adc18188f68c131dac39c45218ece3942181c809058f384426e41ed8b6a334a01fc51301b5009601f81ed13621d9401f8025130a07b44d88303058e26341678a6e858f00fc0f689b10b8e016c15182f503560b1c4c488d915762692163c03f004a2614050809d01020b4488781f8807f1ebc29081ed13620b1c3b4898d135a0aec17a88a9033e262433089910bae182439288eb0f16239c5ed88e116561a6434d8025012624543a08e3f0f3a29944018791113e00fc77c48a98c12371c4d647af8a4207b44d880a301421a3c3488c510e1914864d6860903da26c41638769131a319c4708b2b0e7e07b44d882c70ed21482304c9ad03da26c42e386210c4618bc4d289911882367c1e3907e858f18244d68303058e263417a8c6711c22cac39f477d91ee1cfa163c2a91ac62cac18181ed13621ebc39f4025858e0094304c62116a1148617a898c804b0a9c012430383da31bc4d84025860607b44d88521134a009453f88e718d626b419d82c711461e2c4078899129a024c48a8af3131a05cc17a8eab10220ce47ec828705122654182823b061206640578db50eb61d744cc86af0ada40147ca430383da26c40128a7f058e23e402d805905de0c0c62d831b1c8626a2163c02514fe239c29089a503da26c463587651359009629089a50b6a07b44d88025058e1d943b489ad0c4626341eec2f51fbd0b1e0f689b118de39745a840258a4226942da81ed136225340498915004a26343b48c6f16a218842ec819f034206644c4865f0cc226b44c8871b0582317c1bd88e116e638cc618877115e60bbc7ec402583da26c41ee817301262454163819f0342))))) (q (q (q (ReplayFast.packedGroup 6 0x12047984d8f8e7a36264238bc89b0b088413d4d7f8a1e2632676cced1b5935e661887f5040135d61db86b1175135ae35891169acf2bbc418874f0e9614ac1238477182d300e2db8c029ac712a45e84d5188ae10da6a7c4a91a9b404439e4d4780ca15aa008c0250021350e6648a0494bf12b40cc8a5e9a5b20dc2a2853d026211842b54d1982e640a46154ab181720ae45584d178b2a1b743ac4d158dbe1d6a686c415082e116c1d44d09833e2bea683d1291365341602281f89a0701140fb4ce384b233760128ec299a7389c39e4cc9938244a44f343678e2a0d9a60dc625183507b631281ec94c70af45314c6f855a438a604c63f18dd1a9e3338c088d271a4c3534caf804a04bc0354c1b8b6a306a531c63314c5296e00e8a5a865f0aac1974cad80624012644c01d1d5931fe0178e8e98eb0afc8044c71812e3d22637cf3d1ded301649d8e9a97d70adc6574b838d5235424d8c3631c8126b631a8dae935316f463849a58c4e3cca4d0c6b10e99266636890cc88df026c237499580623f824c8c35d1fe12636244911a93130094009888a930b009400988ce8f072fac051c0250026256204ec025170501762ac803f965e1c92012c05d132200944d08653007d020e0d385f081033dcc145405b8f8621da01fc05b004a268401f82f50d1e020c2f58995031e15645d0893880b7016c04082a71309020602d82a1004a268402e8991010223d44d6405b813a02044d68025134201744c8865700b600fc34780a1834e17aa04ec025134201744c88081135a35d44ca898d059a29ac4cc84a90142195c04e81f9031e23d44c2809f8ab22bea040c05d132200944d080811312196c04f899518de020a04fc98d0102262401289a100ba264432d80a1013e027401f85590d1e1e8447088df15ee2dcc52a82a90146261416581f903ee063c0d6828b015e226c70e40a3804a268405c8cc1099e063c1bb85ec8127071c0fb4081810200fc34781c9004a340a041c05d132200945ce89a0810301744c880251a3101fe17a893880bb31bc01289a100ba26b432885eb031e00fc049898d01022414404807f0e7624e203fc08100fe240a040c05d135a31bc63f87651362028405180251342194438686af0126366a03fc0930f05017663780930146028438c805d0c4230143b6871280bb26a44cc8093131a319c4708b2b1912237c52a8c6f004a268405180a100ba1c3432a863d1312269416281b705320c143b18d4d183d01764d48c890126263402e8c6711c2239c5458ce3004a2684040807f01061abc3668d170d8e269430388411a1e31d43a9853d133a35e4255839b132931d663780251342028c05087130caa31d2644c093131a319c46f8aef0e3231bc05180a113621db438786af175d26a638c8093131a31bc05180a1135226c43b6870f0e261abc3108d8f18c526a6049898d18de00944d080a30142301463388e715163224386863d134a0edc65689a90c1532b66028093131a319c4738a8b004a26840508c6f014632243868655131218f40db89a4935300944d080a118de028c386863d134a01742de89a8980b31bc05180a10c4218a4602870c995706dc8564b85970a420a049c09318de1dac0498c7f804a268405180a11acd2da63a085ad043e25360a390c6922b15cc2a685aa812726b401289a10146028401f868f01261da46a782a90e1e1c4c68687250caa26944738989151606dc5b448f381620a2a049c9ad13621e844708b2b1c7e237c5778093122a23cc4d689b113120afc01f868f00ba00944d080a301421c3431e89a518fe338c4a686b1135326a451b8d78929b020403f80830e9637f42b6899d0a7a429442048f380ba020403f808311e524564d887a111be2bbc01f868f00ba00944d080a30142020403f80830caa1c34479c6af18c61d2c6fe8ce30ada267429e83711af1024e01f868f004a26844a680a30142024c48a86210c521c344d286af11e61d343a589a9062215f42bf869719031a545334a8185760bd46e4405d80ba00944d08c6f0bd10176540805d13592a0654080250c7a2682540ca81133226941db8621004a268432a8989056631fc4d88989056606dc637802513421c844738a8b0be2182c5b488ed0b7a437a63fc025134215e439288e711be2a2c6a14b3d89ea2b445c84a81804a26843288655135a26241598025134219444d686210e4223845b98c6f09c6338c59e89950be22a042704b3d804a268432889ad0c7a2694310872111be295432a8989036e0a7414c814d060a2bbc4738a8b11c22cac59e898d0ab231fc3b48b690eb531fe4d6803f131a0c14310894d013e024c48a89b1062238fc3a082ef043e41ac74880dd05b131be347803e967b00944d08651135a188431e89a50e42237c52a8655131206dc14c830511ce2a2c4708b4f13622cf45b4c6af1a2e181a59ec4bd0ec616347138d1a867700f459e8cc0860715645b4403f860626542ac803f135a0a5e1548b6880b302e41538288807f0cec18189950ab200944d08cad007e261405c805d0bde0ddc754833b195a00944d08989007e26141818995010201742f782bd1d5602e42ac894d122a3d8c63c8e3305f6064c6bc81c306b20164436887310ee295459d87c3072a0dbc4c8861b007a2694074862d036e031c14c81d30ef608ec401826480bb009468240598172) (q (ReplayFast.packedGroup 6 0x20dc8ecc68b05d2150a8b2cdab002623542c6916500290186009862120a2198403051d7856a26fa8eaca270bba2dc48ae5161917e15b48b088c8a3a732ec4d05165895245920e5d04d039547466118a34a39f141c27f85131fc5473622a83710749472e51a8a3113f6285451689a1076e32ec4d451c9969a246a8e3c9e91342279a8e2d1c10a79470e173914ca30315b41bb9180a38321041b88088a37f289c51889fb142a28b46bac6911ae946068be874f120a22745ad871b23010fe61fc91bd86de0f5a8ddc40508b6129a8dcc1a9046946de577874ea36b28a451985b7174946ce54886a6a3630aa415189eaa32b4654605874f120a2d6c38e918086630edc19851af8ada45f43a7890512062d6c595871b1412289c7918a30a35b28a450589fd145e30340f651ab880a116c1d551a988b61c3a8d3c89d0bb1469639f91a385ea27928d0ca2913b628bc4f68c0d054a0bd446c517b85ea2f7a5d1ca27146a28c43a78ba319394486514917b2241467e4e98a23144a46764d0919b997639e2890c9db224227b2129c25b04a61a128ccc9db146a0afc4ed8a2f1fa228d28cbd17f1469465644c8a7f15de239c3a7871d146931a650b8a2f18d227f25dbcbb70e35464e084810b0266030a8c8c5bd0c0d463e50385bd140946362ac8a02a317276c5198a29142e28bc4e386a7036e033415884471131462644e8cb9230a461e8b49182a30b28945078a2313ea0edc4d451838bba1a9c0cf89d6a30328c46018a26a2ff28c45138a2d13422e8c353517d946a1c6c8bdca9118153c967928a30a2f328943588a22a2ef383c3925175946a459450551738e3628b25d2ca3513b628a40cf9050865325cc5168a0514220ca45d25171946a276c5148c0d18e945be0db90a2a2db15e4507516b8af228428b4cd7d144a16f45115167942e417450551658ab235ba8b1c579142945865ee874ea2bf16dc828515d9026238438d89c503c628528adca490e7a3f962ac89de9d6b3f9446883111d6945660db8c36a2af2a2414c515580d610ac632415b82b6036a8a9c19f056e0742391c6230e4644aa8a8c1b50d6a181a7dec1b11f79453e13c864903ed297e55b8f0d099e297c263484590f6204c422514da01e21042a1514b89c202bc6ef8288a2931b243658010a28f1c3c38482490442195413d514598fa131c2558a0ca2870f54283805f80be13fa27dc3d309f630928a0c61f0c2a190c0e1503d82e205cc81e513f8c86185a821c3cd208544ee12b81c2a26f165c2ca8cdca24b152461543478a120d1a88dc17305ea227a887c4df12ca0302880c4330d0543e6671861aa1df0f4c30f4cc784ee331c1a950e3849a1c3a86fc41b0a55437600988bea1b71b3c3688010845b1c44384822d04f5435636687690ebd433e1e98038a16f004c00a478f8f1e010a5b6c2c9007a1c945b680e896330b2401e8b18a087193c30c4cdb809614740844b87970e16ba496c55919490cc62548ca8865b1ae449643298af21564196874106521c7c46f88e915de225466d8b90865315e419483311a822e42196c5590af223dc47888fb16b62bbc44a871f17220cb42d64f3b8e0a1bdc11a45319b6a434409b846300d50cce2a0853d022a10ac03541cb85ea412c199828705e2072c0df85310345086618585ff0b7e410a092c2f5105623dc4828bd9066a292460f8219216e049479d50cd96f20a1a864c76b1b6d429e15a82af1369429628a865d1b4d410e17a82a30e9a2414481890b101232f4595878b05320a6c60f8a4905e20a248268129089e410a851c6b11b023062734c6171cd2186a84fc6e30eb541de18082ff00d5413e20e8a66953716dc62d86911535411e1db8ca8a0531d345a98c16a03b087c86d50098d061a2c12a86c91069401680289d30c56288a802c6230c622752012c02521913ff601290ce8d4b00943524cb7804a32da632c02518c9004e01280129b8700946e14ba7804a2e9a585c02516152a660128a98955300945544047804a011a024c0250091212e012884a80d700940354a69804a29a27f8c4a900c7018c38f4fe1895a12bc5444fd18c5606dc52cca590e393f262268798956b188c0d08ab5043e0a1a7e2c02519ba004c01c86189f3f16d431185d89f1f00942b3856500d53dce258856f184d3d8e28684de993b16dc64e4f49845e06aa79ac2b91fb136ae0128daa9e6700942c885931b552e9638d88e9112a237c57788e1165615e4254855918c638fc2d68ba51d661d3c0a3824718e13c8e2ac8dac9e0300943258413081e146c0234ef989fe141c28880d6906b00940098884871f0e3c41a85b09def0ed424d83f29ddb1d44761ccbb22553ab62b285429d572414449857918c6156471b85870d7a16ac6e787410e7a2904011821f14c93aa601283a11e2a17a42f7896508ca08c40354e9b836e18b43054e8f859a1dac83b4e5d89120dcc21a4e41885e082a70fc64d0c2d2b3e3278ace9c3b1b8c3b14d0382ca340a70ac5510e793726317838707d9371e2db8c5b0d2236b435c85db18be04ac10d8a650afe2902681c15d0a81247610386848fc7198468145318fc61f6a0a5c5310a56052c48e4daf8da61d626c6c5590af229dc2548905120624244388bc51656225463e8c8309da1cf43a090830712049c1dd869b1b193676388870b092e1a3c67485aa9b37) (ReplayFast.packedGroup 6 0x18848e2856d1192222c45a82a91f3a32dc8e2808706ee188445e52558ada162c8b9d17322e9017602e8e86a4a704540355251861627a28b2ce0f1d0d32de2f281eb06ee18848e2856d1d6e150c7a588c9111622d408a82a90caa194c4428897196e3e7645f86b11d0d32de46485bd104a243c014856d0b1a005438f83b722ca239c4748b5b195232dc54588951b9e12d4259820d0c163a0c7ce879883d707ac31e91cb8c8e19248e5524f85d61a2a926c2bf1d0d07ae310863d0c9207aa925c71b055223844738e8716e22cac5ed8fc718060c4c924c6b9126e25bc68e5247946228944eb819f1fbd07ae1bb81eaa48b123c249861e83d72324443888503d622d2921c1dd04b9490618589e6a47f27dc61d89dca47b1dbc339519f93ca0c2c8cf523b97be48e6185923793ca48d634889e8a4671abc74352318ab2281a917c8e115ee0b6a916c6a7147a316a912ca2713a627948bc9224a45720dc2ee90510eae15645044837941e463441b522999f2299a6b5ca11139e27846b58a12a44f28144e689df1ad6281a8bfc9eb061645fa890d121146948961628e86a4471b1c8aa4bafa0422eba910c5591409487e27590c6a43b277c88189e0a43731fc3055219946a28cc51789db13fa285c2de921785660edc9018720a2e7484c8b9871b146248564fd8a09142a347e35885bd1a3d484e47088df15ee2bbc3a582db0d62284482e8a0485b7284c82e8a0680bb0b6c358805d140948465718ebca2eb3bc48ba5163a2c628d2778cef11415483e3e98d58a0b310c482c426984d208d282bc43120ad483615d89eca417277c82e89e0a413284464c89c0a40f284c64c89c2a40b0edc7ca88de83c307841a6520391ce48065458e9aa3ff0b540815087826e421a8fec55913fd45962c89164a3f70d3c1a982cb02a547e60678cac958b2b1438e51f78d06095434551f185520a228eed08f02120b2c0c051d9891a21028eaca911e51472e7c386650d8a1a0a8d7c1bb23571dc47c8519d945228cc6058a3d1b59457e7c383a708c214f2871c2710e1d22f62c8859323b1121e0a98352864b22745ad86a705d31c6c51842db80ba281a0f5c19f22bd01860f5865103d6197c0d4806123563e3c0f590e305d2340c1b8836f090e22f4192827705b522f632f824d1179121e190919d0e0e2a5c2438012a35707ac03084610cba0eaa871c06108c20b740f54f659fd23d9428148bd83520b6a16ec6510cba0e9a0f5c1eb0c7a018423088bd06e20dbc1748d030736438c32a8395060a18842b581150a8a15b416e9199062e1d3c00989050b162d6c61191caa1c70c848ce8013090a2e2e2a281310ad50ba61b8868b04a628dc174854502ca4772383c3210b22004a0f5c8bd06e201848d58f8f052a22f48d5839300c23e3c26884d70ace0dbc1b8830506ee188468181eb230231ca16ec76d21c60c920f5c3050c420c8418d91e5233a004c0c080db0e0e1c0c2428b8b0a8a19948b482e905ba08d40c781eb020a47548288a8113c946ae45e837118e622f41b8836f235646741bb8165235e094c51b86c9002546be1828621235d46761908323002616443698494917b018423088bd232f195433083a69fa315e45094f658b160042681c1651ec922f603088bd1fa23e3c1068547060a18848cb85e50c7a340c17f8277046a081c8cc915d146227648ce8a2ca2bb0aa461188e111be2cac577874d0e9e2d4c39e874105fa47842bf915ca3c34784515515d93421a5435c8c049a07018445e91970bca3f447c7876d21c60c94046811702ca457468150e3811e46ec871519780c222f47e88f8f08c20c141bb8621074e191c8f882ff04ee465c8fac2072371465e8b4919722e2308c8cf88e123e72dc48c351f180c211841d384051fa222f47c7876d21c60c940b28f650352457610386850de20b6a7e8cfd10caa45728f6c58d23ca212c3ac515d80c242a445e83231fa20e84025831b0ace060426b82d5021a47b42a383050c4247c44f58d1b22b947c63108c2311c22cac18d80610a8e47be60f88cea3db163406b85009fa3018445e831b0ace0c8c0c08f8f09ae42a4230854706ee3ecc1d3840d23ca0c6c18286210c8e198416a810d1fa247ae10391e98d8e1a127e8d1db1fa2479e50a89eb138a03346b94fd18e3623845b8918714463f444e951e58b1a13fa45ec061117a194c46951e382c2004216dc2e505b608d28f0cfd113ad42a626890a8a3bf0acc7e85165810e4592437c86f18f947762498012a3b7383c4b889eaa1c7096c87151d99e662f8600988b5110e1a445f08be4a387187c8b44f65811a0574681c8410a8920de5019103144d1d5e4508a7f1606239c1fcc71b141231f450a4061860a18848e1806107f20e6c3ab8d0323b51d5e3ab91da87f30184182862107f220dc7b28657072a45827b2c83702ca470c030825307f20c1431091cd0d06124c0098d038ca2458241bc0610a7a194c8e643f9a3860fe43abc75705ca1a121fcc3230636470c03082530bca0c14870853d011200dc01c88cf085647348428f650cb626246d58885055e3f42030c061106e340c8ed91c307f210241c98089184a16821fccf8723b1018668191db23ba470c1bb87570b1a164451b868307f202747c390851312221c2da80610cba2322030c061110d477612991c2a3b70b9c2a04837a386))) (q (q (ReplayFast.packedGroup 6 0x23dc482874b22f20c948c188a116063c8c16d4b6f83d601741b88f4b2366150c08a8ba90c8a197c32883770c420e5c0358b6f0a32142c393918b0b42499c13b917e96df07ac1b88543022a0e5c035805d1e9646cc5d486450cbe19441b7837709ba46545b7917f234146ce2c88455002546567b2826b040a0b848dc517f8c8a197c32e86510ada188482cd19f231224143a591a924ca48b2192c325140d0cc64fa8a03141e0cc451150098e961ac48d4405d83d60dc402e853c9f7f27e44eb8b1913853cee5189215145930de1b7858b0b1e46ec8bf801297ab30dc4dc45e586a609c40094391833e2732134d26113f1077638e88df15de3a1c3a786b1248101760f583710a8604545d4805d0b1a3d2c2c88013237609a41b7806106ee188487186d51ac2077432386490c3e06b4128815b0722147441b804b018604148ed85e5146227ec50489d913d616dc17a8bd48bcb1c6c22d922e8723192459883710a8604541cb806b05c20e4222dc71b11c2237c5b88a551806283c61b89be872306a479d41dd84d215b41bb862122d20774915818f08b60e4441b85e5146228b44fd92431411179638d91b324c5116e82c806a83bb09a436a8393072e19940ee806a84d30e6403582050bca4022133c20504d1077613382e1247501760f5837117523d2c2a181dd05c2017432486470c7a1c1408a862108b535d618589ea97472f244f2445b8bea15b41bb834108760e5c8da8fbf046e116c4a1897b135628c451389fb141227640cf85b7054a32745d18bd511320c4c17d82fd15de30c4196874a88b746d461188e9112a237c57788e116e62cac5b8856d0552465456c845b1806269c4bb89f9140e491c7f685591c6e431a22dd24b14490d060d4856d06b20ddc293806b041a08d40fd8205002611a42c5918122fa116c4a189ab1462289c4fd89d90d2216dc75c88991142227445b88951f2219dc741834088b71c6c47088e711be2d6c5b88bdb15de3f1c3a5824708b6300c49f89f90d8223147c8445b8e36237c577874b11c22cac5128a0f1b9a492202ec11505c20172192c9ff13de35d4502405d88b61c14377806106ee18841928661244a004c91d806b072e45f402e876ca4cb1ac417a89e6a4c727e45299261940e28ac50992598952309a02ec56d025a017451889fb145a289c921c69103d9017602e82a9248549562ac8ceea48745a438e8e8711c245e45b88af70bba1764141873b099d0176154805ca47708149218234a44b45a42b683770c42162c8be91bf23021c6c47088e7243e2dc45459259230a44860cc85dc864b116c8b4856d06ee188433281a922e20e441c9806b1e760814009858b0649116e1bb86210bca0e541cd839924aa01ac00982051e7507a68908e0f247646520eec1dd03d60dc47a58543022a2ea4930864905c206a41b781e900d6116c7df917f8da21c3c125861e83d33efc13581e904693efe0098405838649120eec1eb06e2150c7a58ba924c204542b683770c42077420283910cc201ac8da926503523efc009820504d608d27dfc56d09263efc912917e83bb07ac1b885431e962ea493081150ada0ddc310866522fa07741778f9d24c6004c8dd826f0e1e1abc6c3526386ee4954933839704ea01aa0eec62106ee49848be8665022a15b403081dd00d6116c1cb9255002609bc38786af23f6498a0eec56d04ea499c009820503ba08d2933c48509261c3a932c2ef20ee48947ce5257a4ae3e748d8871d232a3a1c46f92410d622bbc8d4cbc913d107a61028255235201aa0eec62103ba07a412e834f0d5e498e8bf91b11d0d498608a83770c4217941ca839b0c7a0e64035925500264166102900984d60b8411a4cb7920a16f465c8bba97533d2c82c91f7002511563b28dbc83d711540f58061238a0ddc65b858d116a005431086510cba19143b28887112e222c3ad8691076e1abc5d44cb78ada191432f8621116a22fc445916f11091bc63b28e4288ab07ac328865d1f0e221c32f88850c8a222c1bb819f1e5222645778089010e457c2b68f4b05ba01a4033900883d71bc42b68cb70c4207ac8cb806700d211547a588c9010e0224154871d11be2bbc804525f8b6a209448780291a7a33e4494925d90f238fc6185009a446455464590dc83d707ac804866508121bc465b80610c420ddc8b086c723aa1da43ad5161984a2bb2804c6550de232dc0f586210ca6416492e83d90ada40248e688c9006a00a448788251116221445f88970552308c8b081b706260c445ad8e870d7621e45768be9111a3e440cd8b18a0133d2c3419009119222fc357924ca4bb15b42c680151192222c4428897076e1c6c47388df15162f0474d8715184d48ce16f88c9117e0aa491986848de314f422a919724ba32dc1998207152a1a140d486f0a3ab2324443888b110a45dc0cf91d4a4bb32dc19982070d0a179454a86f18de208d292dc9d50d62275a90fd1690e36238447388df11d22dc45ed8a8b15de22547e391850e96176482886a7048e1a6c39d801d12ee284c90f89f8a4b3495c38d88e111ce237c5ad8b2b17b62a2c5e0873f1f8e4614348869b12ee28ac49f8a1313f237447bc8c271f2202b43b85257945248b45194325906e484c192871b11ee28c47918a08a44b45dc4708b7122d2460c91250e38daa1da48714f9d946248b45134cb783d6) (ReplayFast.packedGroup 6 0x24fc0924341945a276451889eb20422682192c88b1192477c4424109935249040844267845e0bb2084d2650e99018651689a9146101760ad864500c2042482a805c8353004c08b854480bb01742308d331f66042403086211eca13447c784ff03520dc429c8325068106a67b281090a8a045c0ad805d08c234cc7d984d109fe01847c7854706ee18848e586470c9245f48af81a9180641dc13b826700261b3c24a84970e060d4c0b48d3913b2289c518819f0b66327444e88929a731c6c69c88e89807300c4ec89eb142a40845824c038e36238446f8b7116562bbc7f98c0308193fce8b68ba29ecb3d94699c63d02b522f651689d91a66289a0adc15b117a3d960848d2c9d230bd44f54cc7809647fa61bc9cf1422284c4c0c1b7232108961128a12917b056c02e84610ca647340848b8a906f229c5458b2b11ce45dc60f89ea8eaf06dc4e642259462440c503415b8212056c030905482b70894084805d08c219447d98fe90cba197c7c38f8f09ae159c268806106ee18842a287570096045c0ad8837030204148c5919f1ad615e482c48378ed609dc83b8353069e0b3c0a94757844a194432e8f8700ba0a547c747298b6a2eea393c6c7146d089603082250212415216ec5bd0c15089602e84d10212118411282dd1f6613fa22dc1dd23510b76112805d1f1e134408483a10caa0e6c16e829523290fe601c80350a090b764c684fe844b017416e8f8f0a8e0ddc310822507f20e4c204919d237e1c6c47088e716562a2c39e91850d22103660f89e888130dc414a43f9844a017416e846106ee18848cb91d4868347042a24325840e0c92112c05d05ba3e3c084854700c20ddc310834106e20e4c2a28665044a46748df871b11c2239c46f8b2b15162bbc39e91850d22284c2bc91611721089613b8a61130208948fd434185ba01747c7856708c20ddc310919705d206a43938089010a2f8446442e9840e06a417442dd80ba134403086210caa0e6c16e9195064b1a2c29c82ed246600542bc88be85d309dc83b823485bb0e6c32a8f8f09a2081c8ca41eba0ee0bb20f4c20b214104361a9872906990426084805d0a6e14d4230854700c20ddc31086510cba197c32282dd1f660eac26885671f1e07a4086858f1eca47dc10281a905da1c9c8d082ef233e1d0491688f713ae0a947f941e98eca0c92086c05d02121944230865d07563e3c2b3865f0c8a01841bb8621021a15b42a3919d20b21dac83b8e51198d043602e81090ca2118432e83ab1f1e0b741038a608213017423081e90ad604d409c83f903d60dbc2b6854706ee1884084858d0b1e0ba41d5919d0812103432386610a8e140c06b810d05420d045188a2d144e1ac4676434198463a1c47091f322f10ba6084858b23760fe40f5918900ba11840f4856b027604d408c85370a8e01841bb8621072a195431e858d046e15b4176824904aa1c3c3b68327069a0a8416c80dd05d228c451a8a2d22de2762174c56d184623845b98ad91846238459587410e7a087c474889511be2bbc4738bdb1f8e0ba44bf89fd233216b40a290c685d33a1c17486950d621adc71b8c0485d325dc71b8e908213017423081e90ad604e41fc81eb0ada151c1bb862105d216442c991bb0026438c08483ab0c8e198441b8757230d04261bb8621072a1954025851d0ada25d416a81090682282450a8ca513890d0638d8d2724390ba61bb862122ea0d041d588370eae191c353921305d10d061bb8621072a18f48b9422b947a32720f4c06100ba14dc7c7846109a207ac1cd83f906de15b41bb862103d247948c4820505da0bbc83b92570eda30da0f4c06100ba14dc7c781eb0736135c2b384d107260fe42a383770c4225d40f48591117a46ec36a90e304d608146b0825d05da06b4177822b0c922cbc7ce422b8096491c08291db08b6289c4f589d918b63fd447b41e983d6018402e897508c2135c268839307360fe41b7856d0a8e0ddc310917d230208ac045815922c219240e190570c3e0bbc83b86af248e07a41a05161a2fa46fc90f8b2f965e1c6a82bc621009619940e181050c3e0b6435786ef06a24594518834199da289a115c05d1f1e11842d08341045641dc3b692668683017403085371f1e159c0f5839307360fe4230862105da088491285f50c920d021fcc1eb00ba14d41bb8621146e415c8fb86af2312004c8b085930ada151c8ba874b120a21c45ad83f8a2c307ac02e8a612153081c7c743a98e9628d20f5c05d03d6118485483a90ca60e92854c4612152465c1bb8621232a021c45e9160a32b18841d0863d111622d44648c25110a225c2de9217002921be901871a83d7017485485350a8e0ddc310868b119230941548207002a3e3c43788d480bb07ac1b8805d0a7946262c5858f002545fe2858f6496df2f9475c89d695e327e44eb8a13140e270c25490788e4f41dc133806a864b16442c9875b0daa004a02ec05d0c8a197c32e86510ada07ac1b8806106ee150c7a58ba923662dbc57882e10e5a1c9c31091ad064a144c0a9835122fd2bc602e86510cba2dbc0f583711e9646cc5d486450cbe15b41bb91ad15e218848bfd19f244e18848cf91692306226453f855915de23e46d691a895e30174322865d0ca207ac1b88ba916de3d2c8d9865f06de0ddc310876b22fe2bc4281517fa35a15b4192d1692312)) (q (ReplayFast.packedGroup 6 0x24d46d5811702ca32de2f8826791da099c0d349358652020c32a805d0c4224d453086850d5e15b492688848653020c32a805d065217c44768a6111912a161c78b6d1b56045c2a2843311910ca60418b6d071e194c32a805d0c422a1438d85f111ce2a2c4768a610d0a1a2c35787fb060a10ac4768cb7022e150419490a10ad532de4c490b7110a225c1db81b70c192db6365802696d30c4443c4a858ca6195402e86210e36237c5778a85071e17c447686850d5e1b2c5b483050e992da64768329022e1dea542c6530caa01742f8838f11da1a1434586af0d9610ac3a683050ef6045c2a082ed03d617f252ec98d0a0d1dee009801120dd0e3e21886c90d05020e1c7865313fa195451980830c4216a490c84bd145e16f44ed8a350a4e138c2c5858f21ba08dc38d88e111ce237c5458a55036e3a6c8c8847b0ef516a6517862113b616f45058a350e36239c545915111d222544708b2b12fe251c4d7856d0ab21d0439e85ad0d2e431c0a29198871f0e3c041856d0ca6195431085a9145a27ec5188a150d62360467345a980ba18842b685a90e36297447088df11d2268c4b9893b13ee28ac5958aef112a1d2c3a78247060a34743e9813f061e136427085a113ce148c07e8485091603e4233907720d5297638d88e711be2a2c5778bc10e961d3c5d886b1134e24fc4fc8a1313ae3de41db8dd1150a309a2d4cf3b0e36238446f8af716562bbc5e085a90e961d3c13489f7140a284412386b709523b2c87e814d14ba158c6028a9585f63e2a52ecc830e8202ec17d8c048b532bbc5e0874b0d6209a21c7c0830ada194c32a805d0c42162c2c7838f145a27648b78a30871f04241c789a312e624ec4ea89f71456262415f82370e423a1c47088df11d22cac57788951a3a1d3c3e9814d09b2138428680af16da27021c7c1090b8e12f438d88e111ce237c4748b5b16562f6c5778b6b112a1d2c3a78bb11cae091c3588977127e27e44eb8dcf1d061f4c26c84e10a1a02bc4e18b6d007a2ff40a6838f148216a4532894d85f61d023e9c74f0e96091c2a38f8f0e8216b4106894c821304244a1897b135628b450489d913f628c42ac86b121461d2c0d88905120624244388cb9165622547868061227238fc75283b10d2e2972084c71b11c2237c4748b2b15de22543a5874f1cae091c08486b112e624ec5028d1d0ab23c3a084c74f0e96091c72b8977127e27e4503855916d244e2041c6530caa18840418109243228bc4ed8a330b7a28d438d88e71516454446f8a5511c227f425e852709c63a6c1da877b876228bc4ed81b7146a0acc4bf89af23320a743d2814d015a483a084c0830ca6195402e81090c421dec51689fb146228543588cb718c51dee310871b11c2237c4748b2b15de22543bd89a312e624ec4ea8a2b22d6284415f91b70e960c1435c8d1d09d60c3c2a389e709b213848a5852301fa0bbc07c906a8ef71c6c46f8bc115de239c54587d30a7a106c3bd89a7127e27e450989d7172215e41db85871ba2309c7bc8a85829a1c5425a921a8ef71c6c470876f0b7a1ac433886970ef51f4e38d88e9112a237c57788e116562d6c2a38f8f0e7a08343bd89a712ee24fc4fc8a13172215e463184eb0b0e3e4435e88788ef71c6c46f8aef11ce2a2c4708b2b0d6226a460c89a10d2a318c3a58243132e24bc71f8fe68213194c04184e3097a19543108527021225ec4d58a2d13b227ec51885bd054a06dc73c90a3114e22b4457857d0afe343c426881b053a0a6405683111ab21edc3e980d306be4192084c6530106195402e86210552308c4708b73152a28ac3bd8541150a04223bdcc2311be2bbc71b88e1165638fc51588e9112a151c7c7873d1d66083434a877b22b92a167b180af150a0a2a084c6211846239c54588df15de2384595805d05b23d947a18153075a13842a38f8f0e820834177810922ba0c148354a958e362a5438d88e70552237c52a8aef17b62cec4eb91e1036e38dc1858311053a031488a89d713f225dc4d389c31f7e00f40cd8ef703a6349e43c87fd04c92a5646f8aef11ce2a2c4d489a1075a0c142f888ed06523d9422dc50d09fd0ca62a082ed045e3e3a041c6530caa188404192190652116c38d88df17822a54509857904d12a5638d88df15de239c54588e115ee1ac44d48c1918c61d2c23c91fd132e24bc4e789ff13e215fc78683b118fd084e0d8879e81e7250c4bd89ab145a28244ec8a31054a06dc73c90a3114e22bc2be857f1656206c71f913905321a5434b8e308107084c329865500ba020c29e8541131a0b9c54a84ff0a0e149407980f720d5347e2168088975f10b40094083810620de0348d468ef70c44602445b941227ec5188a1522c6347a109c6530caa188441b853d0836062c50589ed23a21564693418b831628b44ec8a3113d61ac45d7418b9c1e45dc69988e111ce237c9208af70ede2a2c577845b0e9249442de923f1352306433c867100620ec43ab82430316084c1008bb90ff241243bd48378caa01743108547106e28d44f690579a4e1c6a699ce0f22ee237c5ad8aef1a6520de2a39057145a276451888371cf1415e2a3917711c2239c46f8b2b15162bbc206874102120eb48f785f1034e0dd42138d469ecb3f8c283433b854a06dc19d4d39968e3012699d1c7180626844d1897312760492601c9a712ee) (ReplayFast.packedGroup 6 0x13728dfc0830cca35d409191bf073a46e28dfc0830cca35d4091839d20d618844ea919513ce0b145ad893b12e6268c9208124873b1a8421584a5073a1594233506b9aea048c2b6906b0d4646ee7c78332a0d7020c6ba81230c4241ac8dc898712ae247c4e4917711c2239c46f8b2b12422a2c57782f719f2462a835c621232a020c6ba812320d646e683b856d236e0ccc13b91f4a36f0ba47c7506b8c42239c54581b50b6a45744708b7115ca2cac835898b134a24848dac57d0afe49728cec09701320cda835c8e71676020c3109173058a18844738a8b036a16d48ae88e116e22b945ad88df010619941ef81250e92054430284791ab22b3483588d0907f24747c7412381061994091883f1446281449d897313460f7c310871b0ab2238446f88e916b62cac57788951b9e44e43a5874f1d661a6434d824722c14666920874e9ed711b43024b818b5a16ac0a3887910ba127c1c484490bb120fe09180830cca0f7c310883f126e267c4b78a03231a1c6c47088df11d22d6c6e78b2b15de225489c87410e962ec42d5821f0d7a11248b0483f8246020c33283df0c4220fc48f8957130e273438d88e111ce237c4748b5b1b9e2cac4908a8b15de225489c8cf917621a6c8b0483f8246188441f8b811cad20fe091883f057e18844b1892b1d0e1c744708b2b16e2269446f8aef0e9e38fc7b5483f857e20fa8cbc85d093d20fe31080830cca0f7c09185b50e3a239c545915d1d0e1aec7f8883e9f933fc44f04d3191d222544708b7102e644b42d984451f3d048e7e480830cca0f7c3108d31134625cc49d89d5140a465447088e711be23a457b8b2b16762bbc44a8559227215f42bf87410d321a6c0919197057e3bae775874d0476090c0e75197832a175c2678d6f024e3152091c973134621e40918c04a32b0afc38e4d319f92020c33283df0c42465448f8957130e27342be857f0e36156447088e711be23a4595892115162bbc44a913919f21a6c52088792316465c532885d1a610bde34d82f6a32b188438d8fc90106465433251978afa15fc2ac88791e361d04091c85d0246127c2d9519591d222548ca88e116e22694490862111ce2a2c0da85b522ba2b94474889516560f7c2be857f148221e4532885d0abe127c3a081230b65465604d8097132615642d9518b8afa15fc5208a65230f157c17c8740a30b1cf42a38332836b06d435e912aa303113c2ec510b91d61e2c4708b2b05f2442c3a0492196562dc434c89211f3d4576018802f0c1520fe2da88e116e244544d28ae511ce2a2c59590ff14ca30c441f915d22eb3a9c6875173857e3e9a7e4c0830cca288c4e98a0312de267c49b8621057e308c4708af7165645cc38a85bf0b8243fc8c691391dca1d04263877705f63f2287fc2fd21fd45ce5018c2311ce2a2c4708b2b15ee0afc4b7899f126e0f7c8c68e3f0af215f42bf8ee50e820bec8b986bd1ab20df4566915ca2e7239c54588e115ee3e2430381b506f9458602b8a6510c2290424f81470b61332e31083771996056a8aec00d03620ef4305511587121a642ec510788ea21d273bc74b12061dbc5958905113a33b464e86a718b62a7c225821b025611cc73b8874a2073564566906b1a1d41be47088e711be2dc45958a8b15de32743538dad18b626a467c89a10436112c0958fe6a0d711e427283650779416617983349fa3136427085171e853e2e11f86789aeb020c3108d751f153efe3488b710d2642748c14213857e156471f8ee50f3a1e643fc87770406084a7c5c9d7057e1c744738a8b11c22dc4512916918ea1a6c515893f12ee269c92391e105fa32fc7b5c3131d3b1aec74e4d75984623845b88d7513aa288c6f0c19f193935d661188e71516238415491690d623a1c2b683291abb32fc4e943298ede2cac6d68329153d30d64f38c35144530be06280ea8bc70cfc4834341801e1f52192c50707fe1402098c1310a8907761db8d5d1bc1062e0da8f6a8213178c0ad40f38a8619fc21981eb060a0c92041c0830d1e188434f86550ca61aac3548ba70dee1bec0c580f320ee04540ee8165062e04247c78543201e004c21b40f3a0ee0454699854103ba0c142a3813506ae0a848cc8c2f0e3a03ca0eec34f06a605f416c418b8c42062c2b6868f068216a4707871d03ba238488389ec8b5335d451a41098ada18840848a330b5227f2699cf8f0a810d068cc8d330681062e34781150c42150408a85670a8a106c0c58a3513da48348bd4f3b876e309c30584a90ead368e6fb8c1e8ea715644f743dd80ba17c46d18655034e1954476818f0ca6020c3108229038a347c7b2826720aa3cec0af87530ed209744c283dd1e653d96182832106463d9268fcd1f14953d964c48dab23be20d279dc62104ce41540af856d24ce16346de875b131236ac41a8013216e1abc1598721240a225a718c5911b5d368e041805d0be238c432a8da3060a1d541908323064a3c3e009842d85ce10b42a24e3180ba17c432a81a70caa020c11488371b460c141908323064a004c369842d0e1e120c7324da384ce14dc82a41dd9c1e077492891e09b0306dc6d18e789a8f2bbc8db916b13423f4268ecb430e9932de1e28374926b150429e8115084e01aa194c547083614f2041c05d0caa020c194838f16da437408b8cb7060a4662194c08316da0e3c32a805d0652)))) (q (q (q (ReplayFast.packedGroup 6 0x3e62171c6a108563ab4233868905c61c0c8fd4f999fda13841548f430a8610cc92f4dc79f1e1a8c41f4c29813602544cb83b707e5056e0ad8f8720062c2a091c0f30cc227dc03086211846238446f8b2b12422bbc7f68e3f124e263c618895f17621d2c3a786bd14bd02ce030808301e6198431080b3128625ec4d58a2d144e27ec504812312061d2c3578a0913f607b4347906a824716d45b88b2b156e44547f690ff033245d461840b38cce018404180f30cc2188405989a3127627dc5118a050e36238447388df16e22bdc5958bdb15de3fb487f874b0e9e091c0918c31118a1b0423d84711b91048e62f871521f902ce3308621016627d45018c2311c2237c5958aef17821d2c3579259141e221c21988ef0d061a341049189024502ce2da86610c421c6c47088e711be23a45ad8b71165624845458aef112a2b9467c915d17621d3c72b80b3185204b44ef8dcf1fda418a614c92116562dc42da8c57185208746e340b3816627ba6e3d0ff033230c475388d094bf0c4c43c40b38ea62e02030c08301e6198431080b3144e297c518906f145a1ac42da89fb135625ec4a18dc7114e240c0308c190e9a11e4121815100fa21e43fc8f98a0df1a4c51e8fec9f331a4411f8a9b0ce60bf445d8c31113a317a52fc0b314be15b48dd86a315093e2e2ae86990e79297e0598a0901e619844fd8083144e28b44d5897b128618843e6c3870b6a15f42bf839d0ab207b43e6869b11ee22744388a5e8f9b16d47f690ff186221e435e8eaf114e240c3e64eaf870e2dc457b8a5e98ab133c26380bb18a902ce04180f30cc2188429380b322d23abc4cf8a2322f227d4512871b11c2239c46f876f15162bbc60c89a91342090c23c899507621fdc4298c3d051e08fc34b821117bd3abe75780b301e6188438d86610c4223842b68dc71f163e3c49a88b49f1723847c58dc796562dc42b68691065242d435886b7134625cc6e389f69f17083446f8aef11ce2a2c4708b2b134e25dc49f8a2b124233e48da4eaf8166020c8b480f30cc218842938eaf133e288c8bc89f5144a280c38d88e111ce237c595876f15162bbc60c89a91342090c23c83b1132a1fdc42991390d2e1a542108f8a9d5f02cc041916901e619843108d2311c23e642ac8eae9f3328145038993125641ba757cb7115ee2cac6d6874113f2281c55b838720192c8621983751642319273bc43311dd02ce2b6862101661a8c38d88e11656048e34791848167020c059856d1a56221a059c56d1a561884059888b0ada46ec1068d2b0052243c412857d0afe1c6c47088e711be2cac4908a8b15de38fc91440b381e61984310871b11c22dc457b8b2b024618840798661016521862ac88d481671c6c4738a8b0b6a45744708b7115ca237c5778af70ada34ac46a8897104a0aa42be857f18ae33e4839819901650ba608a8544824727dc5028559070e131c3a084cf05063aba079c1230106276451386211cee048c174868f13b2020c5138a2d0d462c2c3508f991f1e03cc552886113d53e660418665145a289c4ec8f9902321a3c2da89ab12f6250c1ef8621141244e42ac839d066623dc47888fb14ca32e4577889510be06d45d89164a20305142d74f99822a046434785b5135625ec4a186210ada34cc504857d0afe44e41ce833311ee299465c81b51481169642f85a485d3048c4ec8083144e18841748e778a4e22f42b68a2d14621ac419488a71cf122f65168a310d6226ac4a18e770e9632ec0304861947a2922174cf990106199409189d9144e218489784bd00ba28b42da89ab12860f7c31082e9120a240c44e8b2b117a269471f892500ae20ec1c5835f10b141ae88088c890c3048c041805d144e28b42da89d9135625ec4a1866507be1884504912f0ab20e74199886110e22f1465c81b520d628542548d8d1dfe13b47868fef0e9e05346564861912623dc4828e3f17621d2c02b8a650d7a21848b2ca41093e45860a385ae9f33020c09189d91f32289a897c05d22c641ae65b88c89f33067c7488f9913d626ac4bd89430b5224e44048124991b015c5328861191935d635d83bb0c093236520849f19190cce4d2869b06651696520849f02da16ba1cec699222a0cce51e91388247020c33286211aea048c1ce833313a6169434786a316163e3c15f871d11c22cac52480f313c9169602e80830666274c511896f133e048c6ba86670cca188415f871d11c2237c5958b7315de169474382e917621d3c35e89e5061e29045248c1f10d215745f5869c8b4b020c6ba81230cca0e748dc80830c420ccc4e982bf0e3a23ac3c588e116562d6c4b7899f126e27940928a49183e0c342d2855d225e462a65bc433196d0cce04186651aea048c1ce906b06661a3c3518b0b1f1e45844ea8ee301e6279a8b0c0830cca3e3c310916101e704540794333a0d6020c3328d750246188402e833313aa0afc38e88df15de1d3c17492408667188404186651aea048c835805d1846458446f8aef05d31d2c357839d236e0ba47b883330d0610cc5765161a2c2247c4ab8987139245dc707916511c22d6c35d86bd024a2cac490830f05ee49728b0c5b507be45dc8b288e111ce237c47486bb0d7a2dc45958b3b15162bbc44a8ae522e6457471f89251fda4582835c0830cca35d4091839d0ada41ac8b58509237e1a8c7c78d33195e) (ReplayFast.packedGroup 6 0x24fc4fc8a13076e41cc7bc8c270c1612d48d74d79a372198403086ef107e18848ea91bf236a463441f91b90cc218846bc91d4a3c732747918390a37f47548bb88df14aa239c54588e11c1e45a48df8d7923c3288c4e98955141d35e68da85470a7a106c8bb88e10ede2cac5b891691af146d68bb88e1165646d483551d593d20bd492351bf9be60d1c7b251b9a37e20fc8b4862123621c744708b37235648c429e841b207a463259bc0610c4246c438e88df14aa239c54588e1165646fc41f91690a8214f408b841b131a017c59b903d126e267c4b78a2313ea27945078bbb167e307c5248e3f0d6a1acc43c855d0d2e30c281ec71d236e23843b78b2b16e235e63498c350d4e316c3488a9f193a2b9422582fd05ea19dc35a8199131635e259bc665039245a43a38621144a28ac4d3893f13d227e417a82bb0e36238447388eb16e22f6c545878b18be41cc8dc8a130abe1ca41db8c3114ca182c46287ff048a227c361903d1ded017e02f8b36a3a31ad443c51cb83760a628e3cd1b13c946fe2a3883f2372348a897d12f142546e647091ab965646aa8dbc8e1236b2cac6d651ab881a36b4835cc1f13c90c9683583251c62415436a91e2a30b288c5019259141d45f635786d51312004c85b88970e52221a8b9c58d20d638c482a86d522e61dea8bac58d20d638c482a86d522e647b4284877aa2e716340b0815d166e1512897c9e9138605cc0734b37864a297241fc061082220fa540c2cb06a920fe030883f0dee36f4363868f0c422a0438d88e116561d642c88593002626144309080950320fc585811500c21a8c34786210ace46ec52685430b2610cc043891d8e3623845958a49130920fe59b8061225e1b1c3108a810cc224742b6858d0e36238447388df11d22d6c5b98a8b1782225472b883f1752225c467888b0052221c4878015076e309c15d82f520e616d47bc860b096a4596143818523552476363891d23752ea62198ba8a25f018420891650cc20184363862122e61c6c46f8bc10eb61b1c190912ea2e71b1c310871b11c245d4342820920aa16442c9801322e545d63aa8d2b22e721848b8cd1b119d45965408b3788220182540d16500c2488c08a80610d8e2cdc2c885930d0a08240098985106a221c0cf8a80966f018482a8b371ec945968f58060a25f0c8c83587591c6215b43839103a16e262446a9259112d41ae2c68758a0c70c8c806c01311a93e6605a8a5a85c715fc1714f6b8b6a2162762c4dd09b23d0c8a64e258aae133a65bccb707f1361e65c8c18990f145c26c4c698866021a62bca8905390e0647791ba85c7090c8814213a0ee0d320f7c8d703dd020e154829a80c30e040418061145228bc2da8a350c42084c330871b11c22dc46658a35145228bc2da89fd0e36238457b8b2b18ae282c46f8bc111ce2a2c5ad856d12fe251c4d782e3142e31a46138f79096a3fb48d742e393fa28a42da8a350e3623845b88c5f11ce2a2c3b78b2b16b615b44a389af0a4e162c2c790dd046e0b8c6068a3322fa3fb4643837b1f2206643fa88511b0d315e2ac838718ae40343a04d57815202f25eec6b31519084e041806113b628a451785b5146a18841099171057e31d438e868f11ce017454582e385c622fa5d2ce491c49084e0418061145e28d45058559057e084a590cca702e615742af85b114ca217c24f84711ed50e060308083145228bc2da862107022f748b886610a7a106c4fe8a29146641bc60685b5146a251c4d7917d070a1c6c64388e103322cac3b783291c7e19dc35a8d78870301840418a350c42151c1c08a0b1f1e2c846068d568703151c0308083145e28d415482139452188451a871b11c22cac6d685b516e244544738a8b1676237c4bf8947135e41cc75789fd0cc2276c5d2819f070241f41094b218d462c82758cc0d1491361e10086730cee1acc2104bdda1c222fa590cd2b117d2bd6124870e94bf177457a8938932b059476248c9a0ee0c5c1a948bd96e22dcc7588d0e8fa71fd411f415b93ee38244fc40f984860ec44ca87f710a608fc61e40f38af227c2059c09b012e16ca030c0830c42149c03080b301e622f451340f38166018407986610106188407c91791b0d03e6310808322d2149c0ad89a3127627dc5158691190e1c6c47088df16b62dc4595876f15de317c35380f90e960dec7c886b90d6e06643fa88510402108433b415b8c42020c8b48bdd0e961d3c5d886b10d7a269c4bb893f13f21c6c4708b5b165603e452f8f9081f31a6c643821b0e7d02ce04180b301f2056c3108a2d144e16d44828cb9113a332c17188c882b703e405980610e961abc091d06b11921a8c58584331f1e400a07cc0830246018431080f30cc227d4059871b11be2bbc3a7830514461d2c35e86af11c22cac4b7899f126e23a444a87d317622dcc5ad815b164203e44f2912f05ea0aec7228a489643418c44341238c422f7409142e388662c8408a85670a85048e09180b300c2020c07986610c421d2c3a786af060a1c6c47088e711be23a45ad8a8b14aa22546e3815b1f3203e4920874b0e9e2cac72b8b71048e16d4572915d17623fb489740f98cc209e417184d90a460b2c83b834d01f21382897cf9110f20c3c0a68dd113c13e663a586af1b8e3e6444590638866438481d91889f331d2c3578b2b1b8e188449084d90a1a)) (q (ReplayFast.packedGroup 6 0x3da67b48124a30b46144f651af8c4e32728d5ccad09d9461689489c6a30727744da80b91db546062da9175870e426209dd175027615aa8bac46522e904ee09d813506ad45d622e8712a2e718b44e95165854a2bea881c9fd13b6298c4e350999f6a131a7fac9fd13b63bc48114fbf860a078a472c8e521590d060cc83409f33150429e898d239d3d9612b81c696bb2d743024f3b870e27f2764ccd9114d3abe431885a9c930ccc2da839d0f9a3abc55b8d3d1122229c481889d0b5a06d43a78dcf14c605146384e0f9e4628f45f24d4f942e1ac45094d2393f21ac44fe4d13a2f228a2688ca070d62282a665cd111d3532ae06682b10539321e05d8f9898970c7418f8daa987f15646a74bdd9d92285259bca1314fa270a590c17313852b4e50289631326356c4ff4a7588964602477c5bf0b821dcc6568f2b09d90f7621888ee86b7055c0b0810a84d310ac53a422584e60d3202fc06100be194c1128a2d13f62c842b6858d166e285450492590ab20f74689887a844b017c32a865300c21884590856d0b22164c2c68b370e36239c46f8a8b17820894569826907ba1b9c6dd8013216e26241ad8896844b194c112801322052cde030858d0ca604241ee86ab174e3e3c4b2909909c12c8602f806115a60f74373875895a71bdc1ee4a858d562e9c08a8d32949b1b1c34f894486b716f479d4121940a1d5c5ea405f8242018402f8f3318520484030805f1e6608942c6856d13d6289c5188691145a18847488a491f3a23dc5e28cb91fea0d6c4ec422596da1bdc6de41239e661b54091405f80c2089403090550242018419083231b56017c7184131886220fc0988a4c870310c41c0405f80c2048419083231b560c144f58a2d144e1bdc02f8a09071e28c43488f2303da23dc4fd8cbd0cc232ac4ec405f8dee01840908321064636ac1828a27145a2a14518805f142a0c841918dab0dee2a145188469060a347c34885b50a8e36b46a688f711fa12cc4048cbd0f162b4a02fc469145a18841a389fb00be151c6d688f711fa22744048cbd0f161a9c1bd8ad393d626ac4a18e91236235cc8568335051202940a18a8880bf14f44c6805e92ab12d42bd8a88907f2c2c1c7475f8ada16aa233c5470a850d6e50a89ab1286188433089fb076e339c1bd8b9517ba13d2090c0610c4220fc2338769064a0d6c0908a231406283c51284a90e360b6e3d288e0844b0c6c82a412188ce018418d835b0c421da438d88df11c22cac5b88325107e45a40908225193a1a9c6d68391097e2342112cf2302590486310871b11d2225446f8bc111ce2a2c5ed88e115ee2dc43b491691456269c49f8a07142648c416d8225222a12a426483870cc22b4c4eb89a5190e15b42d681210b550d6e03084670ed20c9441f916906b62c845118a0f0c421c6c47088e711be2a2c52a831b0ebe27d433089d3056625523afc71b11be2f044738a8b133e24dc3b48ce7076e1abc359860b0ebe15b459b4b218c42312c2338b21187e0d6a643cc970ebd30fe5b8806106361da43108c9d190e16442c98c3f033e20d2643c3290d5e1d7a61fc06118531da45d2c6d5217d2c861ad806108ce1da4192883f22d2188433082790e3623845b88b2b19960c6c5904b379ba23de45464b219b5a316c2a382ef069e13641658522923b0c6c3af435b907e01842338769064a284c51284bd22d21d1c310891d0cca0f7c515871b11c22dc44eb89a511be2f044738a8b167624fc4d39183057e067c63a8e4920fa1a645328057118e20ec1c5835f06b62b4c3618604923b01842338769107e2894310832514261c6c4738a8b145619844fc8c3f0e511c0e4d18c29131d119e41f8621123a119c3308d230e052b9600988868e072b9438d44678c420184233891d164215b4192883f0e052c868dc8661123a20fc3108d230c4245dc572c75311c108965128a2b140e27e45098269076e0e1c6e485a304490c962c6832522e52476310883f00c2119c48e866122ea12f48bb88e111be2f041ef8b370ada2e94474889511ce2a2c5959169186a2b9449b899f13ca307c52485470d1e1a5c02e8b21190e26fa572d17711d2225457288e0966f188448e866100c220fc8df86d31eca415248ec06108ce45d441f91690c422cdc2b68e0f0e3623a444a856d1cae237c5e088e7151623845b98b2b16b630d48ae891d126e27d44f28a0f1ef20edc61382f50576292430584b50d2e459248ec5930b221a446de891c9c1f1c6c4f482bb235d35e68c289f488cf01846bc858d0ada20fc31084670e36238438186610ea6348e38d88e116562dc48f1871b11c246348e3475393d248c468d47038e36237c5e088e11656498c8d58753230a1a448ad446780c235e43aa858d0b2616442b686f70e0a1bbc381883f22d2188425e8d2311c2239c46f88e9151629545e0889508ce0f7c3308e0f23c22e94572cb2b16e245a461a8ae51cae3efa5d2ce0f16e245a45128a2b134e24fc4f489d71426460c4d28ee3033e3d8434c8ba488cf23a444a88df1782239c54588e1165645a43108e57236246bc61a8467126e27d45078bbb076e3de46e8903d8d662a3430544678c4246c44708b2b00ba46dc81e85470836119c2a191b524a54796544860aa36b19943108c5b0d220bbc91d891ca35f23a444a8e5711be2f044738a8b16b645a45128a2b12ee) (ReplayFast.packedGroup 6 0x39ce4f39271145d053e2d2814f1ce649b435789ed0d6227a434f838f16da1a0c93289849ce744442d282f50ca2482c47b8871101241747398938a4e315e4818c55919f9053e0a789052062318c4f6926d88aa1d9471891b324da2612905c55924161a3c840520b85ea17ac2f48377031e417457c8938a0634444818814fa22212a42d28871029e482c1bb927b23c627a26adc1b7169d053e93b91110b4a053c6ad526986ee39ea0a7d2712222169493491c710e241742ac82f50e8223c45778c63135e27f41db8379029d49c693b91110b4a49c46adc87120ba0ddc3108e7a8b4f11543b28e3124ea42ba0a7cbc5095213b42bb84f3029e21c47868fa5168232e41518a891ab6169c307527b8ca23d4a93bc5a524ee4444438905d06ee49e63288e7aa4ef49dc2d2911124f649e210cc2a304322e0293dc659197221c42ac905d06ee471c7a98c1f11e22bbc63189fd19ce28ca93cd11124ee49a62ac912924d2271a93bd11124e2169293ac59324e70c8c3ae5271a4e21d9491252718cb221c4254912920ba0ddc7a991e3138544462d28a0513be49bc505911124de49c43578d110d3e0e3c5b6868324ca4032938d26f1416318c9389021139949c69378a0b18c6240c5958c1f0aba38fc52488090b8e49c493a82f524e549d60e48cb9178a15e44b1899312561c64532879d186222cc460863b0d3a0edc6138acb03763172938d26f1416318c4818b2b183e157471f8a490ede32e4404857905ea264c49585c70a4e49c4939c21d127149c63ce80570ff2230442b869d0b7a428c4d48d75047e0ee461e526f88aa1d94718883f201a49b62c9875ca4d7156c0b785aca4d3307c4238c62a4cf46dc68c8ae4a4c30c841918ae4a36f022c2c99063010946ce190832313091ce628d86630e71418e21981a89a331b7c104808711df10cc346483f8642418a2d3c30711dd16968d9883f0ada49842d291fd19fa27822d2cd19095216942d389e49a33281450185b513be0bd44b189931256498c582830b17022ab42af8905096612d44048e60907f46cc930883f1a3224bc4cb896723fa28444f08a0f183e16d447b88f1197a2bbc8948d8d86160a8c5c08e3705361d345a980ad1c95346641f91b324c212a42d289e522da169e8c68d19183e26fc47b88fb10e22f1444a905d1af213b42d583770cba146c8df45a58952169c4f39221183e23dc47888711fde2bbc5a3905d1e1a2e441c3830d0b492e0618582a3236d169e2ac85a71246256c4c585f99b1a318c5c8857914ee12a45e385b51222216446885f90622224c44c8b808b4f15e42ac84a9183e23dc47888fb10e22f147f78aef112a2ee478687510b56169c2d6483fa36649844ff8a05140620fc931854721c22182930ca2f13da28a42da8a0b0ab23bc4924d011183d46ce22a87651c6249842b685932366262480690b7110e218453b9249244648a241fc9df1a22281c17a8c63108e316a174c43105d220fa3baca0b1de230342ac8d4c8b4b15e42ac84a9183e23dc47d8871178a225471d905d16823e9472b87750b4949962198084a4c727fc4ef8a0b19f62c12930c76508aa1d745a4832322d2403400990b7110e22d443084a90d2235328fcc0d123f148be2ac8af716562f4c82e4c4b8ed249847188f33189648ba930c7690eba38c4625525f83f207d412581c6a4bb276c4e39243036e0ac4066897c843308645a75257859e1cc2929c76b059a09e43ca85a102ca3832926c6511de6492e38888ff91fe1c2a924c985225242ba68ac31d1a292526167851b1291490e64c89c6a4770c74919c765245f1b543ad522b89820a22914c013112d48961688de89cc30a8c49c828903323982911c65d0a36369a90fc4b3077232a2300c29d0c0213ca90ecc310f321dc43ef80b505120a3415b81a2a43302ec2ad84c895b712ac56d509d803a4272477c71511dd3a763138e9ca36b0bd48da50078b82401a0eec62903b9477602291dc963318d458c47298c4a1ca2298cffd0a61485e331851b23d9455e14d80d1019e455a0cec6270339323672b8c8c8b4f025c2d350c79cae431a88dc2b922353aae5dc8eaa95a724ac56951dd8a2e477210cc02f04310d9e01883669bab42d46ea48e5854623925e3c3bb178d349e04c8d269b030adc6c05215836e111a909c62319f142ae2ad90aaa0cb18b483241318b2204c20dac627036945462de915098db1524636470782ca1c1a298c2330a61483e25591249e730afc79c520d864e1dea883c43f220d39060478e4090eb10fc43a508d86e242327fec2331ff934161658d04a357025c04c83388b4f05b42d391aa884b15ec0b685ac86db218c1b684ed0aee10923a8c30d0d7a1d42902c6b5037a4642901c5791c110e3e34f838e9f933f244f54d7f8a0235fc2835103a20628a28ffc7130d0e129a70cce1913fd05763ac875d1c621b540ae51f599c607da62ec4b518b947ce23085e8a3df1d9c39844038ed63a3c13c84030e253d3e34f85e90bd647347a751ed85a21cda8f5ce7318f9356e4388cbd18fa0de46ad51e38b7a21628f0c13502cd471e16888f4a37f0eb424b840ea0f30af483c4a5d8b6a204c40b8cbd1a1e2a2c48284b3096a35d45ca8dcd15111dee15182a713690d061af834082bb143c3bd815d02c229742a251b994062a7c50351b790b204928dac2b90172))) (q (q (ReplayFast.packedGroup 6 0x2fd64ee89b51392298c4f2412192e229ac89482f50242270478589b68be7040446983ab0be615b45fa89df21f627325fac5592062279c491895b131627744e489e517ea067c72445f38202144c7cc84ff0a0220dc4c680d52292151408a91548757040432f85f30a1e39cc1d5858f114b309406b88a487570eac1fc45f38cbe17cc50581011ce646127f2c7410e7e48c4348918c8f9b473c2a245f38be61f32755cb2b1635363617a830b05462c6c5958b731a1e48ac3a04b69881a3c8c83547cd8cbe04047398eab0cbe040473987cd1256264c4b189df140626e44f78d510b6a0c2c3128fe5024a2d4c3a68fd7113a1af40d08c5f05f11f36080865f1ce6138c2ac87cd120a240c4388b2b183e460c4f247cd9b1a248c4ad898b13ba279471b86251836460c3e6869b10e21d3c5d88b691f213d9e0d5925e9b1b29ac2da91291236260c4a98c1f1ece3632535d129137d17ce32f81011ce617cc8c28a0a8be7040432f8e730be60f7c2878a6b1f5e30dc2b68ff521cf40248cc4ff58542171c484889512062cac48287bf10e2395c8e48ff513be26d44f485590e7a1d049358c2b01720bec34a84ad099e015c41d838c9feb240c595830b17fe3f964dc8fb585ea2ab261bc4ff0a020eac1e48c369f5f143c93d8395184917ce080865f1ce617cc755c93b12e6268c50289e7248246d44e045f38202197c73988d31d56341c48289031212242c4388809165622543c585f30ada2cac65c88711f5d17ce1508f990a8e307c4ef89b50e7a02e43478cc1099e063c1bb85f29a0f040468388d3a4f61a7c8e68b6d249e15142a1918911a53aae0808eab0cbe39cc683890512062424485887119722cac44a878b1f6a3e642b68faf9fca3fd47d74fe59fca0c2c2ac89b905ea20427dac5471f6a3fd6358840c9f6b151c7d7857f0afa307c4ef8923131627744da89e9185616f405c8fe10c0e183c1f184ce9f5f395c2d685ab183e277c49189dd136a27a424d8c2b02d616f405c8fe1099e0f843074d07a01215b40808f99106e17f468385071afe00e42a2836f022a3d3e5d385e89d5737a432f8e73009249ec34f91cd16da1a0c0e386f503ed39ce1688b569aa3277c15689b89a0f3f8c06b808b02c2381261bcfe3182f15146a8854095a7474c4d44abb85460a6a52ec0b914ad117e4f389c922de27a21d5c4ff0a020dcc7f18544866313fc4c6853c82b7118c1d5413b8cc61cba090cd071391040609084c50242285c08091fd1422056c50785b513fe259c4cb892f0276284c6a786911e4633b40f688f711f223c42bf857d13e221c4404833f15de2524339874d1376090405c82a7185629040108efc8277048450b81011422056c50785b513fe259c193813b139e067c3138333054a06dc45e81b58fd6229c48181cf225606d471b86bb1a4d04ee3b582790cbe0b34929813b21c200520adc121020227fc50883270ca2056c22f89cf066218b44f88e7b072a00522fccb9b0e81100e7da8c2a866328444e781b7054a284c2de8d4f142e259c4cb8c372146229c457857f0afa2cac68787f3103644e471f82990d2a1a5c64483111a4e073a0adc651071e49ec34f840316da17ac7a790b711da2aec18c811703d50486080876b02b6048418d926f247638c43ae9275131215b4572855914ee329491489490b4d04860ad833122d204845028a2314561a4461f433182b6199c0908973134628145118a2f244212a4813881310f622444818eff1d66318c71b8b91052238e460b412182b60404198892b1326258c0968a03139a282c2da8627054a15e42fc89490242204c40b8cbd16e22a2c4828dcf134a32fc71b8e9c8bf315e415286270b6a258c4c9892b13de487c1db8d3d14ba3a6c56988a7151632e41898b71120e373c4d28e9d18c50cc6254815b0202156462483310b6a17e42bc89db033e189c1528ff515f625244e345f98ab229dc2da8c49095217e44a4925d194a234442c898312a621b44788eaa8bf315644af89fd131e249c2fc43318ab212a449b896f133e28a44e98579054a2f1c7298ca518c637344df86bd1ab225246bc83311106206c8034deb8ab215e43a78b7f19052e2e218854282b70404328876b02b60c6c937923b23de38c43ae9275059e15b449690ae82b704045c5845f02b6281450389cd14161d5c90182a50af224147368cbd197213a4565415b8952171c2ac815b127625cc4d18a2f145645ac7298c631b9a1adc35c88a91ab223dc43888591d9a3c347d7415b8ca2056c4a48559095248bc873881310f637ac2bc89db138e0a948ac4deba40e480c9214dd9859e147a0adc559095248bc873887b114e056c2bc8a3313b627f42de814e82b7309c0ad89fc88bf117c0804b8b8ca20e3c93d869f06ee100c7a78949072a2354254869f0bd623b434286af031e156482e886d15de318c4ed9165138d100e3b5865104f2100c607871291eb2e2c29e482f859e23d217cc30b1c6e2f24520918b14ca23f40b882f9105d33264c885de978712a45e1426984d201aa55dc6a91bb1169625485590f19053e1db8e9a820304040a784c588aa1d947189275216d053e08089e11422169450b91fd183e0bd447b8809029e353c328869f157617aa0a7d1fd183e131447841018b4a44440a78e73199219446d384550eca1cc471880f7020226242c983231bd5) (ReplayFast.packedGroup 6 0x2624009883515ca0bd445a869111b10c961928b228b4f42946de916f24ea13142d3926d1312004c91480cd055a22d4487882502e60edc2de8b5f060a0c243ae856d09ea37fc90f8ca9178a12d44498c9f15112d7e14d8b5f1695466e02e910ea3330bd41435189a1360bb209dc51502752b5632b8ad4a307421c060517f89f20edc38a8c42a2df45bc29087671c62429491d8c49106a004c91490af007245fc00a917313120edc8c144f9876e06dc15880cd09f23a6a8c1c1b7203e15b46ff51738c8a43ea8b7c7670b26430a36dc6db219545961eb8f0a874b2a9c73d81a700d20e928aaced106e63c2a6c0cd8113bd452636d868c9c0b040422e91490b260c8c80f8e0111a7045c19185930116150446988371c09452622e81010c8a1d9422a8e3121f71b347e24e138dc6384c0434e1d86423872370c6e107a218527facffd0e191dd665e8aba8bc7178c33c445d820217f43ba808b08ba163c3229253010a1dac32281c30c360f1c5bd8f999bb21cc23bac1010c8a1dd2679ccf30e952d0e7788f988eeb455422e45fd8202117432291590ada17f43628d9f075a1dd42c7906b08663d2c34185470d1e2d0c50b8ef113da13b46fb90809687498c5a18bc9226627823bad1491f8917f6080864508ba4594045906b0eea0dcc7a588370bfa082c7dd4775820211748b2808b022e05942c7864522b215b430a861b1fea1abc0e1854308363adc87d87750e96240c595876f11ea46e28b2c64522ab45548acc48f092618528aac5a1219e3c2a8a4c6db04121a342198038849f093c125861684ab094412a8616a257283c0f189bea223285c0f189c6a0770e1c7ebc19f13952f565ea89fe9dbf081c35186849a5b327476f4d038c261c32469c5fd0a81117608086451a5a1174080864510960c640b0811720760c1468185450a82106c2a3808506e61854805861b162e1abc93190fb11a61dd65198a290b6e1dd2469c74d11a63f5c48184a9204d43ee32285ef0bd207643748730a077040432282e9020205fc4254913859e244a216c42d0111212e785809d1096185a787c6710bc61d3222ec1010c8a1174696c6cf1f5e185222ec45d0ed604043228f0f20d640ec41b8d2d1e16004c1e382710da2492a87cc0d90306059a22ec1010c8a3c3c835903b1fea0dcc0d485450da2045430b856b0496119422e870ca0d700dc01c861aa07714f42a081171e1640c61b980389e1f3c3c3628b0b12b204545894ff5906e0404322861b0c2a1b44671820b022e17f41764ff389fe141c28980d6948b0f445224fe5802600d2623d20d188d3f5e5018a0f22da24dc4b78e531fe53ebe1e880389dbf3b7c4fc4f99941627f44ed89c720f228a2787c17f20ea2bc6009803921f225624b8c9e912e22bc2785c61b19c61852768c48d09121852691cd2313ed3926244840e9b6716f43394d8193c226d46bfc4a9193134465fb8d1113e9354650789f51446053c4e94af195e22892688d1731445211e3a788470e7d32de11881aa96d303344da48d39426278454e8a0e91931a7c5b648bf840e1a9434547cd809207e2243c2e10bd2116403542e18bde08c42f441c5854617e20bfc08502bb022c046906282430b4430e4101820204842c68765064a057439741218202048486480f482a734445024121820203d46a887cd05c215b43b58a930b1e054c06b858b038a22fc8c4831704e2048412e924b090e05fc46484651b65121e18b82df05d60d3c2a1872d131a140a090c3170d5e095409082ef090e0bb2090d1ad02421d2a0a9c10101ea35443e682e10ada1dac549858b0ca222fc8c4831704e239ec607871107320954464815303d522fe45f8897110a22d4445862d22dd223649f8977134e299a2f2c93712de267c53342e181ea04047cc88370f9a1dac549803505c20c6418b8f0e85c300d43b58d2d02fe035c6bf85070a8a0f3c17085e4806b00e401a85068f9b03d408090c91aa203d408088d30ed61f3465b8a9311aa221444b888714c622323e6c10116d210ac35087cd1a5600e2469c8d302012da60808b691f31354662480f49a5b02340458117010a06a4105845703d52da62b581150a8a35fc21980348be7197c73943ab93d236b44f24121908e3f9207ac1210202143c32e873507560b4c2f98d51234203d42b690e712062cac47a9227140523d62ac8b6881eb143c32e87351a5a140427f80f507920f1476884a5086e23d26a8c65d0a1e30941ca8e7a8be70404090850f1f5e17cc683cc25196f10cc8c486cb207517ce6968cb688bf27d44fb8d23222e272a090c3ab0202048450589ed13b6156417a8a2f13fa18b415b89af12fe251c50581b71e1628a44698a330b7a1d042fc88f7016a02ec4388809197a32e449c8beb215a454465f819306121acc1be41218756048422f85f3140a36044ef45f3875617cc4f389dd139227a45fa862d0ca2466c68345f3a25227044db89b31aa2270a22fc12107560404289845f0be628146c0ca07139a27bc6a8c62d1b01117e4f389dd139227a435885bd0c5a0a940db8cbf08be22bc2b6881b113614022f9c1210ab217cc2b68cfb21cd17ce09081010a263e6427f8837131a151408a806b08ca11842f991691b1917ce32885e882430eac08088d30be60484495899312c6277c50189b9072235441858fd70249048608088d30242)) (q (ReplayFast.packedGroup 6 0x20944878629076e1c6c41a847111ce06dc1bb8a8b172a29345724755864a03ec09180fb0702164c2c8858d0ada34648dc8d192452262485b8985104a243c0148629076e2f8c15d82f511c2239c46f8b5b16e62a2c5e08287184e1c545ef860b043a06143aa44879a323cca238c6290e36237c5e088e715162f6c1db8dd11ef2309c1f68f95015a034438a847123c90d0651189f5141e18a45dd433186122a220e2cf8709b503ee1928487189638742718325090e0e045168a3113f603ec25e852700be0cc42a38f8f1aa2289c926862513d628b42de897b12863a4460f88f72362227440481c5050e353435380a906810cc61c0853d0a820cc44c68c729c3b0c942438c4b090e0c941c0805f142a28b44fd8e1d0a8e159c4f58a310b7a26ac4a18e91183e071447b88590152202465e8cb9096624e459f818f1ece2aa45134f67876e18943948b950d662a2270ec487064a03ec2a0811714a2347c6d54d51806a0e6c1704c91892e3242243c0fb0e0a121a61ac7690eb9121e2438c350a8e0aa41d5871f073645c44704c35890e3e3c2a38c34990b28ac6d68a22986b0e04192805f05c20eae154871f11c22cac69783aa890f03ec1c0853d0a82263464280fb238a121a382c7691a95121e07d853d0a8204541c0832500be121c07d853d186a150408b8baf07021c141738d509aab188c31489f48e0b1abc369870515ca229c19488b49aa303ec3b14c85866231ce283850d1fc530d607d8a518daa0c843b14a4586421d7207dc59101f60c941c0859300be29445228daa94a30e04192805f0b2203ec2b284a71f1e159c2c685930ada29443b48277112e492c38991b9131242dc91486af174e221c31483b71f2a237c6354a5187020c9402f80fb1f1e08342a38a450b2616442c6856d2372262485b9229130a18a41db88b5121e00a4412871b11be23a45ad8f95112a3e4435986b5084a21e2522c5910daa0c847fa48cf98d61c1e5488f9e81f7164c2c8858d0ada0e04192805f01f636ac44b888b0b260c942c880fb1b560e0402f858d0e0e0e6c043488b942a222c4fd48978daa1da4138924a911727ac5168a270c4a49341db8a310b7a26ac4a18e9114923e7447b88f106f62f1465c8f95207a13d207dc58d0b2616442b6838101f61da418d8dbd0eb6262485b92290d5e0edc3148f9514a103ee2c6856d070203ec8a68115148a0e6c1d1882500d622d400a8897121e00a444588cf041a18a41db8dd117c6034446f8b5b1f2a3e4435991d0948b04541bb8381064a017c2c685930b220aa438f88e111ce2dc45958a8b0e0a2914253806b074e46e4135870d0d1e2b8c7cf91a495c730d45154a4586ee0e5c44388b5112e18bc35340fb87020c9402f858d01f61c1e27084d90a4602fc7a747058daa45f45728623131103ee2c683250702017c2c9859109c213640578523017e03f407d8707094e01ac382900504ea47d449847058e0e129c154871f11ce2a2c8b4917d0e0a24c613a81f904621c32383c2a90e3e239c545916900d23d9c382cd51029e1a44642414f9456284c4fc814f13ad1b8e57183f487030e04366858d1c3a2a0c8a180a284e7429c38f423584e60d340ec82348a771b8c8654381870214ea370c5910b26028a29dc6cd0a761b8482a83231c3a19240518705091224c2382c53b0dc231cc82a4611948a004a29dc6e10c7a188419285910b2614ec2a38f8f0a6a18440438f3315ca22d46aa8dac8c231b3438391b91662081413586f704ba017430883748a77164c2c886cd0a76021c051453b8dc2192431e86cd064a1c1c8dc8b310ed21c1437b805d09c202bc831853b06e6187c1288c8505da493417782a92295418e1ba85430c220bac12e475598ba3e42370c6e120d61d5470e915f1f0e48823aad20b0dc31d5470e86cd0ec60c8c7e286e101123f126ddcdad23a9364e4fd8a31144e276492685b71b5a18cc83188f6953305ec6c94755864a16442c98a990d9a36ec7e287690eaa3fd427080af1332321492682a90e3e23845b991f1245648d2926ca310d22289a642d24d13d627944f48c851391493691382a90e3e23845b9922b23e3468c8f8522ba456490e3178631139548ae17a8ac4a44f0a8c748893c9feb3e3c2b28537040a09ac2538ff505d92a662c9859105c217bc9138f0b034e46e454c81c1227d37064c282f51b81418e44e819f0bb50e0636b8d19070225648dc9062a44f16442c99164a4431b840d4520b8b22164c8de8f0aa40f05c419a4dbb9b763f12835c39b20d5474e3b28e5e864b0c948e985910b2611548b94e1f8382387a8e9c325239f1b3454b50f98646045c87c48e585ea23928dcc5910b26004a8dac2f50389315e0668fdb019a3fec62b43258eca0c928b7c0af0a8e13721c0c5910dba0e02764c013006538c60c08133026a13725cdc5b51d36067c76448e59736420240bc8f716562f144228db08b4f3e1c2a144c58a320b4a192c5a722de38c485283250d8e2d243ad8593060a131432f8da70e62492c28c82a104de42bc85b898502e603345af44c58b4e1b1c3ad83051692164c2b68325214a38c48b78455098a49b49148989106a0edc0db862d05ea37fc85688e5215e205c12f8a8b249a2e5493051ad9f0e1a322d3ce310b4d468628c8baa8b4f36f48b783250b4e14645d58da70e661944150927524da) (ReplayFast.packedGroup 6 0x2f0444a905d24b216ac1bb9229092e017c20943fd82461b3437041239a32048a1dcc64d0db504be2ac84a911c2237c4748b5b15ee2f0444a8dcf19063d6c7658fa50b5616b4236812e875712a447088df1a1e2f042e08f5b23f23b2a091cc2902450db683b834e84af0bbc74041238b22036c36a8123020248cc3b2864504ae09345bd861924960fec603412f8286037c63841238b1a04bc06d812306cb28c44f58a2d141216f42ac8c1f17ba23da091c0db0b1a048c14b43478ab23212091c7a101b615b409783470952048c1ef823711c2237c4748af7178222547ad8ecb1f4a395c2ac905d0b5616b4798846d093e050c52743479256264c4b18a07231e277c17a82bb17c62f7c47088df11d62d6c34b869516e61e2c6e7877f0f3a30c43d9880311a212d462e82870512064c05e8173113d0cc66aa89f704d718bc5114123825e16342b680db024609ac50a8a2d13f63a4492c85591bee1d02135c0db0b1a09ac14bc9e1052e422a135c7a104d6036c2b6858d025e048c02f8325a45e238214bc9e123fa346a135c58d025e15b444580db025e15b42c681230ab20eaa091ca091256264c4ff8a07231e277c50289ef0c520edc5f188e711be2a2c52a8bc11f2a182c6138f790d66048a097c12f0c7a384c2c8858d0b2604bc31e8f0b237a266473d41819412281c43e8a02825f04bc1288e12825f036c2c6859304d604bc16a818112e20a5c5358bf4852f1a442ac82971b250606025851d21b20604099897519b509ae324853a825f282450389df14060aec348917a81f732f45e280fb0531048e25a82af0662455a07dc1ad09522f3427640e78ed2247206dc0db149a0c9407d825101b61b1c2b6858d0b22164c0918769025e3ccc8dc90b7121e209407385671f1e2c2c13b870a81cf04bc363832501f609447e289890ed20aa438f88e111be23a45b88a5517822dac073837707422b942da86231f3e1774347819f21ae20d2073c2a91f8a262407380fa825f1da468a412381f604bc1c983a106ee164c2c8858d0ada0c9412880db0d8e199c29381231a32499c7e290b7131226144878029104a31ac83f85b505520bd446f88e909d22b147ef8bc1112a1a6434d8f771e4e066461888510ee231741dc836c825f164c2c8856d064a03ec12880db024634648dc89851d9200e4154871f0826105447484970a2e22543c490ae820f03ac4c140db825e1c1407d810707260e84097832501b6476436a86d30a8a045c6e040db81f6041c1d08377064a04bc12884370a8e159c26b83fd01b609ac5558763060a0c841a3836523cd0d1e3c180fa81b703ec29b832100220d1c06d45379be6036a21bc12f1fe90d96154827311c2237c5b88b2b14aa44ac57186230d4e2cda16bd0550a89041e09782d70e0a041a16bc32501f609445428b9c820f14dc0978325020e0d942b38aab05ae1b4c87c897885af0c9407d812f06ca041c29b83fd05ae3e3c128897909462ebc21b910e975f011c20983c3007110de251827512621c342008231092a07c45d78036820f04bc19280fb04a2145c083811706460ff42a2875d20aa1bcc2074107825e03ec19282510a6e145c21b85670a8e041a1fec3230ec5041e28b818112f2128c20c840f008a0f2c1fe834705aa02bc06d810687fb0ff4154871f11c22cac5b991f1200a36ea4bcc0131b8110de29e8541022e2ebc5f0843700723b24252897897c3128c7244aab81f6142461b426b8302145c13548e58a2e3f5229bc12f14a10ff692689eb236223921b2c12f06c90946323805e840b1b343238618825f164c2c880fb064a04bc1bb83a1040a3ccc5f08ae50c42188c87d8988840b03ec7ce812f8b2616442b680fb064a04bc79991b9116a00e4764820515ca194c20a84130a2e125c25290af086e34fc47488950b56151c7e88542840b3b2401c85b70d2231d44428661082a104c28b8497215e34fc16088e917be225417782f50b6226140b4876904f23082097c0fb025e194c7548b9d0bde0b8428b868f1f1e138484d81a704de08143b4831d230508167c784e104de3d0c057832501f60c8417682d704a22aac81e412f8daa04bc3b490be825f04bc2b38d61040909ae8ee82d5020d08160978f8f04d614d429b85470daa163407d832506420814043897505da38741ba82ef1ffa017c38683fb07fa443c26f810b015e0a842fc47079f4e261a097c5910b1a03ec8498d5109c201940978543086e0dcc0d585430836138405780fb09b2145c36a832506423e1c3ad81fb049209443b48c5923860b5c02f81f123b61c1c926903da44e27aa383c27311c223a45b9876f16d647c489786910ced13a6383871a86cb40f407d40e789b2138428b80af215e32646d880e7096a0d9427483bb02d62a22831c64105c141562448373182d0cf6165833ca07b150408a90929feb150408a80fb238a424a7f1c173055a039a555c27311c22dcc154865b03e2063c145499193222aac43a4f9d8726021a7c3c4d909c2145c7b3cf4323113cc622584450b5538761e383749aa3019c84a4c73a36e36aa625d0e101090e062a28d331e621a8c13a870c81f703ec1c08a4d8d8e225e76f91ba8eab0eec7fd44879f0a15021c0c3250702121c07d44718b7e487a1c0c0fb0eaa0c942c683810b2616442b686c700be1da444b924b237248a44c490b704f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc60481d907493216253806904f5320e60680db163531ce64d89be96432c844f44c6f9b3e1b14635ce5d0d05234e25888d2926b153450640158a8e15345068935002930a66148b04986b2bbc88e4c29920a32f46374c1786de402a603c5831eb52fde77880db0ee92ce60e186188eeb1dd447989fe963728643488a1c91c725b4506482d8616278a3bac8f31bc51bd64dd8cc513c1173e1278c068b4f14ec36782da87b3016c07640d7975e238c04680d684ab09540e143a797920c2c3ba89048703142c1c084dd09be11841d3836f182e372a1c0c50b070215b47f48bf7221d0e061c0880911ee203444a880514aa2bbc5b9850b0e6a0a84166882d07b2251c4bf89af13da28a44fe89c705ea05cc4088e830b6216b418483070936157c43c82f718610f667a1850b0e6a0b341508bc916360c445d18fed12b6248c4ee89290b4e431c3a043818a161cd415082cd015e3d0c0248c211852262c4ad8923136a2794010828b051238cc0c7821b0b4e0f644498891111e2cac577873d0e9e1d2c91c86990b9e1abc3cc885907023a7c4f143819672341c1c043d98a161cd416689dd1246256c4c58e830b5a30c40b583d90622431a1ecc50b0e6a0b34491895b16460a843a78905197a0a6c14c80c5018e06b455785031df61dc40f9848f10b20d6437a826f096e0f647e2858f13c530a62858735054202bc884482d815e20ac4048c21105a22544138aef197a3d0c56c828b0512086c5e4895b136a277448b874f0622431c2d3c5470a9a43442d389e2984344244f64bf786de2fdc1d34c17a17a13fa5fbc06701812f862858be097eb151c8684b6796ce2ebe2858bae97c3443c5b38baf9f962aba5b3c0d7011a058c4718fe896ab28a45ad8b55145220245b38baf05460bd4143819f13b62f3632f8734975f2d9c571851914520f7c65c89ed226a3a3c3b58a2f17ee167454983b7142d2d9e514880905a20b3c4ed89ed033e01fa571ca2916b62b8c5aaca35166f18bc6114ae390e2282c1ef878315c612ac7028a2095c715642634aab9ee62882542cd21145d2a064048c1d1415294625e85191ff22fe2070c899114629543f9880f053a0744070828a949f1dac5b34a4d9df6170c34e4a4b9fd61a74209c5c51a1d09b617a8f68846b1934398422f878e00e2111c3c7072a104a01bc045059609b413c914f1a0a33740bd80370462088c1178319046900de02282790596453c6828a4b02f609b403581ab006e0f1c1ca8413149a03ec1ab8161026e040a526c6f32281292e0338069094a06ac1cf8ba71a06104a2d0c2cb008a024a2cdc59b01b616824bccca31d9523ce25584a9141909b60e0826d03ed0276047808b04da07dc04e834c85830b0447949758c8217a24b8c4ab144125860cf8c8f15fe02d405d9032923b0b4477441099416285c5fc90d10e6a1ebc08448d389c628846fa854d0f1922d688889c7197a20ac408488b85ea0c2c60f8125202e23f243ec2b9061631bc41fccbd0249051677883fd142d050e0a281430535208643a8789840219da3c1ca0b1e7628a23a9c51d14111c1635189610e151b860d28aa88db71a5434b87988b27004c45a40fb82f62a0206dc0db1c0a03ea2c8c37307ad13a643184f2885b045c60b41238d561c3207dc0fb09d2048c3698df28247048c216453b8c7a1852274c0fb09d2048c7f291b701f613a409180db0a761d743b488d31fc914ee1918fe4826306dc0e940fb81f613a409180db026231cc36e84311496151441b811504d104c607d81310a76036c41f831b0db646ca29dc12301f611b6363876286cb16d446840fb81f60c6c0918c34868f1e6461887770e0a14ea14bc31b21a903ee06d80fb052e0d9207dc0db052e28242ac89eb183e23dc4388f0d142a12a490c88091d22048c1a38891084a20a440989ab12f6250c366876323620c1485680fb05e2413482585771de90d1e06d86e114110a5e06d82970b26017c2c8834713ce27a42de82a91f910d1e23683468dc3156468d446d855e0c96192871e868f0d1c23689e913ca3c8c5968c6a88db45a4236459181b6277c37085911a5d1b8606d84e911a640322c9c0db052e048c36687630b261b843a98af3035a0aa438f88df14aa2d523a9c4e90d9a048c3b183230c423f14182878313d228945f188210c6218bc47089c313ae27e457b80450ea51e0e27486cd02461d8c19186211f8a0c1436d89e510423c8c318862f136a23dc4e489dd008a21c43a9c3cb0946104c1bb905c8e0b033c7ee46e181b61c6c47087530b261c6c47088df14aa2cac09186cd0ec60c143708f2313ca2bcc0d691b105311b862c986db8ab234ba2c9c1230d9a1d8c18280db13be20fc5f188e111be2cac52a85930d9a43d4579459381b6281c50185911b5914de1dd85368b23151c68f458d806200b482d89668a7721e43b880cf20f514de2bb8f5a8a3b27ec1c38a2689d3048c52844c3878a3be2236c2af1fe10d1e1a38ed713cd10de55481a500d50ff62bd84c28247036c702812285b718fc78541238b26164409191b90b1a42dc06d856d1e660ff4430898901b6403401c8033086e261402f876908da2b943d088e9112a16ac24b84e905b622d2274c6c71ffd0b6e25482da88db12a43118c6b14ee35bc474922906ee22547468412886f262401c803317c6238446f88e915ee) (q (ReplayFast.packedGroup 6 0x2bbc10289851792225c46f8aef0e9238c244bc205170a0fe46d5898519a2333c4c247fb87f236ac3fd8b0e840b0fe46d582a9112e236c10290dd07f236ac38f8d4991be2bbc3a58b858ada15e472448db840a4374009803919ba1abc46d85930d622624324861891b70fe46d5820521ba1c7c46f8a551c72004c6a488e11656220448b8b7316b600e44128033121e00a466e8e130e9209e446d898900c21aec0f98b851c7e21e40c788d5050e0bec6188f91124248a4572869f1739384e1fc8dab0e3e237c52a8a7d216e2bbc3a7856d1fc9225e0098d4911020fe46d5820521ba1c7c46f8a5515de23845958327104a243c0148e3f1c6224a41888e131fca42dc2bc8c63025e1abc45488d5112e164a724cfe5216d38c60098b910e9e42dc2b680349c2742bc474889511be2bbc0098039005200442b6859b0e961d3c5f4824710c2378a6a4c3f91b56081486e871f11be29545778327002600a42938573163a167c3a58247125235242b988e9112a237c57788e11656153471f8de39d66370663885ac9a930fe46d5871f11be2f040098c9b1b8108161fc8dab002600e40198cdd01b626746f1862104f208140fb81f313120a84165818f0c52188c857922915ca2bec46a83a1082a2c3c28488df1a9242da57dc54909562bea6f1c3f91b56308c66e80130072378c4c4820584f208143b486490d9a492a6f1cde3245238c48578de3245219847094e3191be2f044708af701b6267400980390022326c85b8ac7241e2352709c5f504f216826f1c8df178223845b98af701b62674009803900223dcc85b8de3215e2fa446a85490956131c1c38ae504f219545c24de391be2f0406d899d1ee642dc7f2856d11d222544738a8b11c22cac009890f005209e46f18593240a153470187410b5a087c6f9c16b218d378e3b488e9112a238459580db133a1b1c2a68e030b561a3c7454dc1806a42da686c01300723374842861b0b26190c2db888699b3190c30d48db8c92236a4acc6af12b12e16009803319ba07dc0f982a10596063c66090ae947f28fc3064af1a0ce160c7384ac1833e3362442c56d1a95105e438920e87f3004c1fc908915810fe6009803900662214914865d07f2261485b84170a2a429420a90dd1c622bc400980330022135c8478c29215d2bc60098825121e00a426e80af04d9254644a8914882f42dc009888524520fe44c288d50952105c28d90af12a2437406d899d0a921e3220bc01311aa00e40198885245219741fc89851a1a105c2d384970202369c4ce90dd0a922e1488e4ac1910a48a432e80130072004466e8ac10a1e04042828da70b3d254606691131dfd0cbe27c8715065d22160098951211242dc57890af110a43741fc898500262094487802910f92bc644290dd12a20fe44c280130a32309485b8b051a3e221486e83f9130a408441a488581b626740098951211242dc25883f9130a221457286511b4e14644ae90af0f1b15bc3c6488581b626748b989890026254484490b7076e12c43b285b515e222148d090af1d5e310a578d1731312004c4a89089216e0edc06d899d0962332a4a8c01311aa25444438af10c8a2624080899d095631362a891809623147c3974af19c0a26740098951110e23541c38af1131216d42558549213125461ef80130072169c080899d11aa154400988d50072169c080899d0956262432883f9130a0bd44a885bd154e164c0c7927b12720ddc80c495187f249244c243f9802600cc66e876b08ba0fe406d9173133a26244a88b11216e2c8c46a84ab0aa243249149181074a2b92588c3f901b626740098b11245242944a488d5215e15242b78ca496230fe44a8917313123374009803308ba20d43b5897d24ae42ba4a8ccdd002600cc22e883507f245cc4c481b701b62674310865d0ca248a44438951216e0edc5ca88ad10c63dca4a8c3f922e626240098651110e16d432e922901b6267484488d5095615448ba43f999ba004c01983f908bb197c58843f9a1ba004c4a8845d133a0fe46e090b70b06378c6268ae49bc742dc914801311aa12ac01c83870a92426453b85b71312164c6e5c6451b3d37061fc9229002643744a888d508ba26742558835006600446e0888720f242bc1678513232537060098c4d8ca20e921fcd0dd12a211744ce801311aa25242cf90af0a92313485b850f07f125f60db82a5019a25f48bf49519ac248a43b58e51215e004c84490b7106a00e42bc8951131236ee322900a9ac31454527426d86160a8c1364d5197d242ba587c71f161e0aec4c24b0f8e3618841508013006633746a889890c562c3c4424d518542004c0198cdd1cfa453c4424d378966170c6874d219d06373c7c88f1b1e8a21e268fc2d11799346626f84611b69341e2b78dfe9a071b1476f497992f21c7a66dc559141532169258c85045923fe9078b99183d093e2e7824f0da223fa27ec4fd02c63c2a56dcadb0e952e7e7d68e6697372e7c78280d521b52936318872115223272525c76b0a320b3c5498949226a1cdc7478a1713fa28bc310865113b60edc5cd8a289187266c06d89ae80172cac57b84ab20821cf4263821f024e113461880571076230c66d800b14962934687400b8016409c1c64cdb95ee12ac263837914972bdc263844d1e1a292c3b84c8f9a6e2eea3bec8b90ef9302673383d31e7a) (ReplayFast.packedGroup 6 0x288408a89ed05ea119c3a244538e4a23845958b0b0d421a3c22984310866045400990810a8e15042c78aec8e4b1c7c51a44539cba367a1ebc2e90c921b1438484530d8a1924174870b04de1c24341848100261b14341926518dd0ba63b688870d3e28a43518b0b0d1e19243628a35133218543fd89fd166e23845958e0314420f5c39282e887af28a44fe8b3711c22cac7018a2115ee004c86783d706e6225c7c7878322cd1fee32486c51f9a06b451a87fb11b9221e324827911aa1b1451a870d110e06b430a8483094e237601b8f05138e285c15a80cd1999235636286a10e1a114e229868291833ebc00948978226150a443c6491f99220683b831906a5218616785130e6d024e32f85190092024a41ac64524ad209636886cf00251fee1e58c588e4b023c92291590c92070a336ccf31469196e2b98e3703ba431a303c4ab1a9918068308ad120cd164e0cc800900420a1c0938e5a8b0f27b406d89e28b03153438a8b2b10ce1cf4272c66d0a5500a62cb8595005111e61cd910e88c7019406043ab805a00bc14e41dd8e96091c3a7419585962d120c8c65923dd054632d8b9c8147118c26c40a1870e26da031c4d909ba118c65740138026437401489890d9a028a030c6311bc100e62b080358d2a1cf2009c01300c620d41fc8dab1a9239f2009c013005225644c440339e62131a014c3f91b56018c41a8011130a0b1431581dd21ba1c9446f8a551ab500461fc8dab00c620d48ef81dd21ba0fe46d58063106a18ac38d88df15de00d43a586bd0026004446a8825121e0eac1fc8dab03ba437403188350c561c6c46f8aef006a2ec43a586bd002620940148313148206dc1598033159a1edc00888d514aa239c5458b3b11c20c9c48780390c1641240308efd095a0a741de80d3007a2c640e981911a4d01861fc8dab00c620d431590908073235448780290e2a17042df829d0eee02944308cb4806b00cc009801111aa0fe46d58063106a18ac0ee90dd0e36237c52a88e71516243c01487491f120acc0db8035197e16fc14e8777014a156465a403380260fe46d58063106a18ac0ee90dd0e36237c57788e715162094014803300c21d2c0a883111ab206dc01c406187f236ac03188350c56077486e871b11be2bbc0098033104a00a435d86bd06263562019c1dd21ba004c41280290ff61d3c5a986bd0ada35642c48e4880230fe46d58063106a18ac0ee90dd0e36239c54588df15de06dc01c82b3006629544708013104a243c0148d0f23be24a42e085bf062201846ac80110eed00e65d886bb08f21832008d0b700c620d41fc8dab0c561c6c00988df14aa06dc159829d007200440638d5080c324a480385871ab100d638a862b197e1d248ef40338e2a0fe46d58063106a18ac0ee90dd0e36237c57788e71516004c412890f006a42dc2c384b5096600cc2c484e5243500ce0ee83f91b56437403188350c561c6c46f8aef1c6e004c2fa81dd07f200d485b84b1110201846d590dd121e209403188350c561c6c4738a8b0e2a237c5778587096a12cc3a780a124521d2c35e8a5511c22dc40148d5918fe1ddc0198517215e0b244a74033807200cc20a8ea906ee221c0ca8f28814318ac1db8dd10c16053463f403587f236ac0ee90dd00c620d4315871b11ce2a2c46f8aef0b02164c474889516d62f6c4708b7116b60c9c2fa801300722094487802900222b1c5f48035245242bc2b6859f007a0b243a5874f00c21af47968d21041a2694572869f014116060ee90dd00c620d41fc8dab040b18ac73c41dd80c620d41fc8dab0c56004c06d899d03ba221c2c0872111c22cac10291230822164a2c0c063106a0fe41598daa83bb004c0ee88d501b626741fc8dab00c620d4315871b11c22cac8208af7207e049c2a8873d043e243c41284ab1ade11343ce88c10b8e1e9434e41dd83ba1da4102c98505ea018c41a83f91b560acc06d862b0409077630085808317237c52a81b70566239c545862b0c0e0a7414c814d0b7e18347c48bc11676077406680cf195a1dc47d1818a8c03036c031869f0d8e23744a2458180c620d40db83f91b562c3c4738a8b0c56164c8c886af0b02335417a89848b03018c41a83f91b560acc06d82058026257401f4063802600e466e860115ca33644c48b8507f236ac38f8897170a0fe46d5871f11d61e2c009858111aa018c10289850072004485b8be9215e05cc5a5489791be29541fc8dab00c608144c290ad037606f40418bc1112e437400980db133a20944878b3f019e32b48384b85840a26141fc82bb1b551806102898507f236ac157889721ba036c4ce83f91b562c3c4708b2b1c0608144c2806307f236ac587889721ba036c4ce910b002623ac3c588df14aa238401c8825121e00a466e8699203a1a443cc8593210a26248e585b51d3e343a2c0c89721ba036c4ce854907f236ac1028d2f1309018e44b90dd01b62674102898507f236ac009806311aa1544697406387f236ac44b90dd00c642dc06d8205130a004c01c801117d225747f290af0ada329a031c205130a0c1c184889721ba08144c283f91b560aec06d899d096216044c48d0d00c5160644b90dd002608144c283f91b560aec06d899d0962209448780290e3e238446f8d0f14aa2f042df85c10b0229043b980cf0c01236e15d8124912f0fe46d58b0f11be))) (q (q (ReplayFast.packedGroup 6 0x3ede15988e711be062c5458a551782485474d80d10e2a401c7848e391ab13ebe3578e1491372ebc65e889a9f5b02fc2b384dc9f53146439a494f8a9a253a560c5b5054a189c56041b58c4e06dc0da4fa7836e0a943138fa89f47200444f4dd78556375a41fc83f21593c7e1558f1e80ef01dc03c86c09f3318fc6564f1f833e2e126e0c57910da2bdc4388aef168e22446e78dcd03ba370275ccafd1d7132560cf8c949aa32b5c912863f0a32354239bc51b0c961cda734c5190e65375e0cf8be69a9f192c5234ba197420a1a5c2c12505ea22e22fec5fd170a30941e9888698d3307c13685471e3d2e7e1e98b9e97cf2f9c60f4b2182ca212a460c51518d1032e2fa81010d5e32dc06d8b210a2a142c6a78d131a46189406589ed0a32271c4a3852711860edc7d782a705ea23dc4608809197a2f141848fd918ad2c8606d85f502021abc65b81c91a26149c5e682a105a22c844618a3312fe30347d789c713da1ad435988fd02e60bd43c58d0110220ce40d08d0b8612375c1314b2185421ac44bb89a7127e270c590925113d209b46148b4b015e284c4148db51656151c2064c0381b607d468986910d621abc32f8e05196e279c6018a110a161cd41508a4924823aaa65bc65f059a3a3c3b582790a2a024c047924a980707d435880db1a2615e4348832705ea490442340cb81b607d46918d130cbe45a470286b10d761af406587851385032e1db8579180638fc7f68cb7120a22745e28c5f09ea032c4464cb7927e269c4bb8579172232dc7c88dcd10f132de44e8bc518be13d40a6888c980715e48124b898a1617cc88741f79c1226a42b683ad1fd107d66248e05123a103c28a80490a1619340fb81f50e562e246014c47904a1862601c04903e609d47c786171cd2186c41283731e952e260f38a51996e06ac03491fe83eb19340fa41f7881e381448e81ad01b6142c3bd8b890e323c5c0fb89ed12b6262c4f489b513c215e40668817053a22a465e89051b9907de28580db03ee204c65e8b2b120a0bd47d7873f17920c2c601869122d907de14e8b4f14a107d60fb81f504ea06aa5c4c50b01b62e247d78a5118892e2662389b513c203346858c62918327b417a88b4881f23043578e050c9a3ba416682a1123a1b3c412840f1f323e8c5c4861a9f47036c0d68fa30ada057c7d68fa70a8e3e727d7ceb113d93eb64788aef0e96271c40b8a169f4f1cf43a0840d181a33b48d14fa3822e3e7e2a291c1221d103e3268e0511821cbc379840f010a20927ced14d09b1230632688c11c3f08bc30a48c19c0a3e6470f88c09f33247432680db07012306702864d123a1854460808d171346f4887491d8a322472523ca471711340652482f5241a340259cc08f16713e561e986149f0f14f48e08486846b0b4411a4f778646004a692c5b11a4a32627b4c6511b4d222e15b888a9e77389c8728c1e95f7282c5108afb138d028661584c7014226fa629c72f18a61cca6d7c5951b5d3cce4ef8c2b13693c2e36e86df00250cee4de8a1b140227cc19d89d09db33b645034ef99a1e2344453886d197e26cc90789d0961f2c3c5054ef58a16443c1cd9088914b143c1e284ff0a06058c4524959941628844e38971146615244ac4ef18ae6382276cc9c3241e287276bc9c1224a286a765c41f209d3b263df80ea9b170edc6c58c269d2715cc5004e8d943212ac5014e8b937212ac4de4e819422428c5094e7da17a140a73cc715096227cc4e889bd09f2286a738ca1709622882531ca1913e627444de8a63140139be046808b0dc9396e8818a0a92e325c45054e4993d2447450e4e319f862862125c25904961c2a523c50f0c960f345238493110d38563b38cd49c27275c34889d2814302844dc4399873201aa6d5c1650b3535be13d870c9ab7070c62c4d519cf61cc41698ed5173e0e941e891bc9a9306b462c4d0d8a1e3b6266ec4930b35333e34f8e6e89d313a442d46a58a2a3aa223cca29195a28a425e8c51059a271c4f68087073611e42f48bf90d4a234c2b38433200532b673d8ca78736021a637d06b1cf531a632e873491a7234c5104c59a05a186c8de8e7a97df1b24365801297d316f47b983b7240221fa205c63f1f322b5a200c2d103e60124200840b06e9201e36c880688b31a14346845908692e363ac875b1b7a25b60b2801289e713b4279856f12d92e161ea91591fd12d165058b198a321822084c547021233c2587c54914412bb67028df495cb146c022919288d73dac4fb4425884a16ac087846b216126964f08ca5136926265c68979130b0c8c190801292f32e343ae909f12bb165c00949598b7a100a4a7c57319dd25168708086921f439470a48dd8a9a225e7db8e02863b16fc7494011863e0c74008440f878e0e4c20748878a0613f427f4405880a004a3fdd1591e150f5e22c8e5d07ad1d7e514857314311d1618c80128e4b141c28083cd0a49119e8eb871e88a7271c50b8a0b056a03344bc40898c9209e40f84087810a0224043801287af19ec30a42e987ae0ba451a845308ce0aa439244678c921b1413c8711092e1a8483b8b0b0d1e238446f88e91656295444a8e03144204542338bef0cfe366c01b82ed1e0a0c1488844679c0628842338e0314421d7c2a2445387ae2c2c3478a3513da0abc39288e11656380c51086490e8a31a422947459c06) (ReplayFast.packedGroup 6 0x42f460690d5163609c43868497122a1e8c44950bd8ed242f488250d581b62b0c4128f45864e38b4781cd2121b938b61548c0d225615e44558aa30e3e238446f88e916b62cac5778a551782416c44a8dcf03ba0eac72b90f5115211ec5128db10d363c6a6e4c8251a433e540434ac39586188432490db0e3a237c5778a551a42036c606809111c22dcc8958dc9027e38b42be90f49b93188432490db226a1c7446f8aef14aa348406d8c0d012223845b9912b002611a471b912e9587188432490db0e3a237c5778a551a42036c606809111c22dcc8958e870e9e0c4c56186970d221adc71685e49587348406d8c0d0c42192470990db0c8e432c38e88df15de1d3c1898a5501220c9c38c912b248e0bf456190f49a43450469091352286004c09f8b1b0c42192470990db0c8e432c38e88df15de239c5ed88e110ce2dcc38c85f5225607747438f0321ea01c403a8b7508f63d1435b893f144a1a6c6e48799248e164c39d8e9f1acd3c0e0268555007e047c297852d06d211dc335842312ee3c0a690d1352286004c09f8b1b1a42188432490db0e3a237c52a8aef11c22dcc895856d21aa30342c28091225d450e58d8d21228615b42b990d51819450e310864921b61c7423488df15de2d6c6e78da3228333546064da3a25638dc6d14d218c42192486d91350e3a23845b98cd5181a0c6400984691a42237c57783051c6e44ac3a686b91c5a4392690c6210c92436c38e88df15de335460683051c6e29542fa89a70122348289accd5181a192486d86210e3a237c5778a55214e192486d86210e3a23845b982370c8e432c709832722562b0c8974d2192ee40a2561c71d11d2225446f8aef11ce2f6c5ad807100ea15f45618e871a421adc34d8a24a25f38b487a512b8d321a545125125891e122429e4da383ba43d2276c4b10a9a368c276426b9aaa09aa85dc58f0b16004a372c70b0d0e1b92746cb2321b939a651186911455395686d9005007d38be3d2887a99c31dac322868f185620948828e2f0e1130ae66a8c0d21ba022c32281c32016185c1d686af1b622b44631465b8cb642fc1678ce08cb7436472a90cb1cd246345128697126e25bc05c82a7185621b443b8af715de203c448828919aa3814606865b163539a67028e8c9cab463486c876b12923b7485f90dd224a32926bcc0d7221d357631090bb20092d8651286950d2e267c49b896f236a34bc05c924d217e144c86e912516c133863af8a250d2a1a5c4cf893712de39a486c8f930a26463486e912516c227945c0c76b1cbd2d8625482a3183e42ac47b8cbd178a3b3442c8b3f0b8a0d1a3afc719133e24dc4b791691af21d7c74782d117562794734876502023a345c08c0c8ebf384c9268a2316c206dc167875f19c2488c6064ce193ca267c49b896f247220fa3afd24d1af2288c4cf893712de28943af8b7319c20a8416782d113ca468c7098d1100fe0a248cf87a5032602bc60680db16363a3474f86db09be137408c84610ad133863af924d1446289473481011d1a1e923afd24d19c2240c9268d7914462894734810116c22eac3b28c0d0ebe3822670c8a71026288c8b482cf05a227946888d5d0d5e344c856876519c135e68b485130a32146c8c690d9020235e48654b61a49a39a40808e8d144645a470981b716c230343b287330a26146c72a90dd219634446c54b619446493473481011d1a45a4709917916c225246888b1e96c3288c70981b721b6289491c8b61134139a689a8e691f521d943b586210cbe467c60651258af2395406d8c0ca2270c7c86a5105904a004c138870aa207140c27f80d50ff543ee412870ca1f307fc61e50f5a1ca289434d888ca1cb1a5c34885e4a1c31a4434d89a7124228aa2c4c589220943765098691141d35e63ba909910b60e1c4318d78a1b70a9470950d9940e1a4450150cb93f21a444fa4d799caa35e285fc9c30d2226fa85ec7690d9a1c24242829699ab1da43668cd4a16f092c0e146ab8d5635a27bdc0a91ef531865d886bb18c142c6321805ea15f1c6c59690fea14f0aa4494509f8d762b9a716c2a905fa38b401f509b8c9209e484acd9b0e19424e18588daa11f080c0c6508981723cea6d5c18f1741122e2458daaa0ff1dac2054f7f9742063c7bf478d89621e3272cc5151cb141ee265805b01d141e62a687878ade1e1c7b9502581c22a927f5c199204a3faa82dcaef1b9937c61c68df1093d2a463178b3715222f926b6c71f11c22cac2b08d6d089a1cf2490c9212426299a82ac30d0e99413e0a38174a07b15fc0a385ac80172bdc005903ea06702d414550258e2a22f280cc5091d510f661ec84c8907f0a8c41f40e18562038222fc74708bd3f562718fd4967b15e459e48d39852234a80bc6c518c903d606d80f49a5734ac043500d8dae1a0a801c3a112c93b5e50689bb0172243a452c8a5010d37de6fb8e028d4b19643524dc39dae28125cccb991e6534566e184fe84bb082412e4029805249cc1fc45978ece34547ff8d170b2e0fe27ffc7671a2a1d643ae86dd063e0fe27fcc6571feb39ec7f2c395010d041605f851902093f5690484f1184e03344db4fd18b060c2c4f04fcb8ab230aa5e5c4a917961c7a7e4c5430866021a589cb13010d3f162548b469adb12a46b6871e897f1c5439e84bf0bb104be46f812f15de07727e1c21f1c8d)) (q (ReplayFast.packedGroup 6 0xedc86540a1a1b2039c926823d02022c6c255855101f216148b4868f02de384c15a86210cba432c8118a250ebe38245bf80a0856b1614073924d047a040458d90d901f21dac8b48bbf0d1e0ad435786b10e1225dc4d384970aa224540058890856b12ac735416f8e8e1dac32f82cd04f20d5486b871302d21abc24b8b8681f3039c926823d06a6303407c81010ae62c6a093c19f158206d207cc0e7249a0d4c606876b0d1e15cc2bc8b1b21ba2a4c591850b2335039e0b7856d01f21abc073816f01f211f42c282e31aaa1c6c46f8aef11ce2a2c4708b2b047a44ac60683411a2503e60b7856d024e08f48b4858505c63554865871b11ce2a2c46f8aef11c22cac8958bbb0c0a43741d683b5056a303407c8341a42615fc73a42b5a17e036c266845b21b105be09390bf0b0a0b8c6aa871b11ce2a2c11e916902de036c3d182b5099a1a4435786d521b20d0430285cd0a1a35920b7c58505c63554865871b11ce2a2c11e9169181a427c2c282e31aaa432c38d8b5b1b9e303407c823d22d2239c545915d11be2bbc4708bbf02de438215ac58505c6355438d88e9112a1c6411e868f01b61da458d854d0b56125c384870f04f219920b7c58505c6355438d88df15de38da093c58505c63554865871b11ce2a2c474889511be2bbc5ad88f30d2225745b08c0d024e373c6d141278b0a0b8c6aa90cb0e36239c54588df15de23cc5b08c0d11d22254348895d047a45a48ae8b6b11c22cac38c8bbf0d1e15cc2bf8b1b21c2017c2af816f0e8216cc0938497056a1abc38682791c26436c5fd42b58c0a0fa415a80ec96c323cc3488769110a1e8e06d858505c6355438d8c130ed223a444a85ab092e1e8c6a5495d8b0a08f48b4909f076a126c606860501b611f460985aa91e723cc512858505c6355438d88e715164812479ca250b0a0b8c6aa90cb0e36238459580f9181a036c58d854d0e821a5c11e916911ce2a2c8ae88e9112a2efc4798df30b5923ce17190cb0b0a355407c8c0d06a71da444240f9944a1a5c4cf871b11be2bbc4738a8b11c21dbc2c2823d22d2427c8bc8c19135238244d08dfd01f10b8e1a98c0d0b0a0b8c3118a250f42237c5778e090afe2c1c52a88e1165644ac1548e3f01224392472c0870dcb0f141c988e485c7308c1a98c0d07be161411e916911c2239c46f8a8b15de457458386e5144a267c7048c1913420b8c4d446e586a630342c28b07165608f45df8e3f1c6e43821aac27921ae1b9412d835486a71da46a580db163615343b48585047a1a3c2b687a3092e121400888f321ba173413886d50e16188433090db1caa1c7417788e91f020d4a479c56d09c6166c2d58159112622445ad8b2b0e3e1d041508f9a8f47036c58d8769047a45a43478d5d21c6173486e871b0cb73d7c47045cd8b2a25722aac5551c79161611e8e68899b432c11e826b22d22c6c2559090885b48ec6d790c507f108f611e924d099a10b491b876b0b0a42fc5868e048b0b08f4926842d246e16144828809099a07d486d8e130b9a436432d819f198110b62c2823d249a13340fa8e13085a1b348108c0c8b9b08f4926842d0d9a303441286450ed62c8c86e857918551616266842d0d9a3034357823d249a19143a5874d247238143b58b230af24372266c42d0d9a3034412813f0d5e08f4926864522562c6c3d192370ed6173485f84cd11ee24143a5874d212e161418890dd21ea2c8c87f90d8899b08f4926876b0c8a2f142668b2319364372266c80910e208f492682a721b2196c05c8551095633042eb84cc8b9b08f4926864516361e8c91b876b085a1b3460686af161a218486c8e270cb6437447985cd1206425a3d1c42d0d9a3034357823d249a0c2c3a6890316560bd48109041155a384c86c891d217d10b611e924d085a30343d1876b246e2d8458d854d186b33ec88e4b61847a49343228b610f461dac91b842d181a30d485f8c2921ba142c39a81f505a530d611e924d16c21e8c2168c0d0ed648dc322891d1c2640845828f0296c308f492687a30ed648dc2168c0d21b2381447a8b1b186a23c23d1c42d047a4934322868f0e12125c3d18b0d1c0a389c11e924d161a436472f8b7b046a0b3c70992371bae2d82586c51916f51e8e60690bf047a49343d18b1b03ea2c34670c2d31cbd2c3611e924d0c8a1e8c58d8e05164643742bc8ce08f4708f49268645122a224c4388bc5241e326c74690d8885b08f492686450d1e1d9438482458eca2c342428b8c847b1e8c91b82af22562f8c46f8aef14aa08f42168c0d24722c1471b8bc922161d345a990dd0ada43d411b8245002643dc1ea8d3a885b036c3d18f45246d08f63d190bd21ba08f485f80d5011a48dc5f188df15de43546068e2d17922c6c2b68b1707a610b211ec7a3217a437409f923717c623ac3c588e9112a237c57782af225605cc86a8c0d24722ddc88583370e9a08f487a50d58d9a2a0a85ed23717c6237c5778b05181a036c7a2cb1b1587153469747a395861b3460686af0f461e8409f912b11c2237c5958aef0e961d342be83111ceb38fc87a4ac38f462b0c3478f45181a036c3b491131636435c384856d0a9a436c24b8e750e3d3d163a38ac31e8938b62b9854d11be23a45ad8aef112a373c7598da28f472b0c193868f217a1e8c71690dc8f471e8c0098ac317ad1e8e412868f1586) (ReplayFast.packedGroup 6 0x1a146f2880a821320d44f680d713fa04243228cdb07ca328241ac0d713fa1dac41a81088f0728bc0808aaa87cb035c4fe887115c649a48b341099416285c4d7894712fe28bc0808a211ee6002c43d40d78212035c2898645176a3092084c0d70f06282c4ed82a50a2627f4517862d021228a40cf85b51582292c3f588a713da3e9c2ce82f507ca297a084c0d70f06282c4ed8a2f036e0a94271889b13da21cc2a3810921a236d40788bae9137292c5054873a36a307c05788f711363d8a3c1c9fd13b626bc4a3897f097a336c3c185c710e627b4702897112c228bc553c2ab236a307c17a8ba1017623dc0c9819b10e2202442c90fd0b7e48724b0c4bd10e627b44ed82ab0f06336c31f8b9f154e25660c78be690e7035c3b58a928f07276c60084bd19b61e0c51489fd135e251c4bf8e05144225c453d887310e229fc47b89251fda0a944b043f19c0a2c3a06bc0d71cb6282c4e389db0562336c7028a2115f6483c0c78871199e23dc39e868f1d76256451740ed82e60b0c07540d78a16443c653850b1b4635944ed8c01138e0ac44fe803d17f60eb428589fd138e0ddc23083f11b6a213c05780d70f8603b40b98da113d935966b28ddf8a16368e73e8fe89acb0eb44ed8c011452142c6b282d31b4228bc2ce8ac1114d35962858b271f66443a655c48d145d1ebe514863f08f21eba27ccba9010d123650b848d0e2a13e2246ca17076e06dc6218883103632aa21ac6850d16123421a4c6b98d618526b1c9490a36195c6d389ed0cae369c39782a305ea358c93d8ccf0742063c66d8ba09ac70bd415186571466357466d8741174223dc0c7887110b216f42f585ef145e1ba41bb8f3d22cd35766ae85471ead357617a82a31efd34ee5cf83a499ef2954655ccab142d3026604861699073e546124c7b8d5e34824a8c95111f5319e2a689e29897279c4b989a31276490478f4b9f8c7e2e7a61dc63f0bd130de2858e051c4d0ee632683b917ae42ec625801298571b143424c2385f63e3414342c98c6a0b243904bfb8a16443a5facca7221d161e2b785790b0d2f8e1db8db0977f0e6c2f842859bbe0a125c4c54d129915c62b8854b093216aa280c3cd0c82402a27dc4fb0a012dfe31e8b61976a021a580c7590eb60c842e6495d835a23fe867861e91e7433c28347a386de021a3c4c30b1d5629223afc22705d90b6e6ad808f0116459416d85d786de39ea266ca2501f2358a23ec9bd0172280222ec8f7120a38dc454445b8a9a12c446e866f1a990ed65b88de087031b4c7bb875c86ab2dc459585d90e7a0ddc5fa435385ea16dc0b9906f149223dc47c88fd113a202445c833f0f16176479a81991022227c19c87fd04761fd43b8835d0f110d063588c8e847b27d44e58ee313b903e607c805da49a0d4c606823d068242fc3af8691134e25dc02e90cb014248dc5df830b1e3e1ce4709435381f2493402e90cb0682488c85f434181f2493402e90cb068243648528c0d01ba028491b817306a60d542b98b1b0ada145461b435580ba432c07c924d0a2a197439a82a1014248dc8528c0d047a0d542d6873b247231ec8734355814208f44478aef21cd0d4e050923701f249341a090d900ba432c8528c0d185243721a0c0f9249a08f425e81011636154405088ff246d002e2a8800a85c70ce412f870e81f303e460680db163615340508d2f246d03e62c280a1246e0b8c46f8aef01962384595912b160e03e417cc30f1c690b8e0508be3246d03e68c390f481971af482a405d8196017460680db0a9a2c6a02ec0a1246e017492683df047a09ac63388eb0f16237c52a8aef11ce2a2c157858522d244ac91c909f187624a4048910b203a2232065c0a1246e017492683df047a09ac82b405d814248dc06590dd00ba2c6c07c90bf055a0bd417c84ab21b2142c2a68c5305c61d9460642f9814248dc11e916910b223dc57442e3814248e47558740856b33dc3a0416f8eca11546d7802881f3161411e875f0c4a032c86e8513014248dc8b480f906ee0e1c2eb90d900fe2e2426f880b1c2602bc59d8abf07ca3e9a07cc0a1246e0bd42c2823d0ebe189406590dd22d2297c0cf85f31c25017611e81010196437402e90d11f1e08340b780a1246e036c6068585177e44ac91c80f9201226843a688f712ee269c35e918a80bb1a3c06590dd047a040406d8c0d014248dc2c2816f160e142c5df912b00ba1cd4150923901f226843a6882b12ee269c35e901d05f105be48280f9847a040406d80cb21ba0f7c07380a101b6303491c8cb9197a161406590dd047a040428591691c26436c0db8e9b16020a7a073c65f0be60e02065c0a1246e161411e9169076e039c58d80db181a03e44828cb91d36384c61480cb217e1ca43af40f9814248dc06d8b051819039e2c283b7014248dc27685790ade320a050c58502de432c073924d01420ad428590dd076e146402490bf01f225f46ff8e13035a117215ac16f2196039c92680a10ed6161411e9169177e44ac3478e8f1c26436c68881b7056a43745918a93217e443c01e805d175e2c6c062829d16c6204c0cf8b731a1e0c744b7899f1c6612e478942b581ce4934050876b1d1e384c0b790cb0b0a25f472890be82df039c9268d610143039c92680a1181a436411e8101163612ac2a880f90ed616148b4842d21ba329485f8ca91292)))) (q (q (q (ReplayFast.packedGroup 6 0x23dc66d8c1e850727f406b87cd15c5024e51789c7128e26bc25e850b0a2a2fe44fe8109111e209c40287bb0506024c03f89ec8507271c15380d7039225fc4d7818f071e27b40b98fe31872327c14188b506720c1c685438f871e035a406cf431f91024e40684bd0a2a2fe404989fc901b271c153810115f5024e2718a2f138e0a9c06b82cd128e26bc1ef851f0212201414382ef0ed609e465b8093069d04261db80cd054e29545e0829d18863f6c5f1875512a9008e3e68519097a2fe4285810913fa19644f682f5116a0c244e389ed11a6008c1538947135e21cc517880d184202bc65384e0901b0edc1538805101a29545e08b6b18ae02c47f14873a0d630ec2f7868f031e34023e6c6591416336c3e68a1712c227b417a8c1f054623dc5d0887123d51f3650586591ce631248c241098a2a143c28d81088127096c04942c9a4220b223c1ca030aa22862355c5b5141d187625889e08a6f25ec4a18a428a0302bc25e914b01520ddc1d084dd017a27cc06e8d3f0a46239c2718bdb0fae003483281a287470e8c8ff448da2b22c82229c2cd0c3910d615282a713650e6639a84dd054238421c7ce8f0cbe0b3413c85190a2a1f321b0c0db12d50d4e1af836084eb35ec39e418d9c0a036c06b80231f1e063468181f4831b159c0c6851501b6035c13a82d1010e0c961c980c109bd09d606d80d70a2a2f320cbcc4f0539063606d8023145228bc4fe862501b6035c0118f8f0392151c62489ed031a0a8416889c7032e1a8c1038a61010d065e514894712fe28cc6068352831b036c06b8c4913da09d432f8fa9138e0124156895903f1008e192802301b6017c28080d68047036c192818d004628d20c6c0db01ae1b84080402381b6008c3c18a0a8047036c21a8327064a28bc24685c70a8e251c4bf8527118612f438f88371dca238447388df11d22bdc59583f1178222546c1839911920e3c009813f02fe15b429a90bb0b5616b4229868b142e2fdc8b3802301ba07ec29b8c2717963d847268e4715120d9c0cb818c8733036c38f88e11656360c38c87410e7a21cc2f48283073110d606d8325091a151c4f682f5086a04044b8443581b60c945178f8f0ace1aac3708aa913fa035c4ed818f146a18b47ef432581b612342a38325086a25c651a8d2913d910d606d80d70cb21b84702432581b6258431e8325138e12342a38435141602e443949619892035a439ca350e3e238457b8b2b17a6133a21ac63d1f1e159c55481a508690c96192843581b6035c21a8a35091a151c3c188370e3e238459581a71b063aea3c1cf8f194e0b82192c643064a1b867c785670dc10c9670283250c862f5c4cc801301aa169e8678b16864b036c3218a35141612341928a16891b036c24682a9054e0a8c51a89c713da19645a2859d897a3812280c65900bd123606b89db057e28d21ccc48d022a0e64043448d81b628cc34a8697128e149c461914d0a8e3e3c2308a0b0ad60464697808705520dc438f854511c2237c474856d16e6295444a85ad18f2050c72344358c7a017a20ac64900bd0fc659590fe87b333c43a0439f826e01aa12fc74b04be1d321cace31137e35fc50742618cae095e34f825684bf3f4441642578bd617a4476839f072a10d2076cc7d06ee16ac8df8f5a81af035c07689ed149e252486485150213271c50b8a0b19b62bb465240ed81da035c17a8d5d19b6307c47b8a81138e358c5fb89710a020402076c0d701da042428a825713da197417a8a29145e16d44ed8627033e01fc52f880b06ee2cec5458fa70b3a00ec1d6841484af035c6b0810981da28a44ed80d7141604045878dd713da25c40cf8949138e0af404f40ed81ae192c117900a81af276c4fe8109138e00f406b82bd01da282c5fb8b430172095c4f6817307e20f6212bcbf71416285c4fe8fcb10da2f0483f878281db276c08489c7057a27f401e80d7142e21cc51982611452300407c819f1bc2226445088a314aa2dac3f9880f03aa097c076876b019a29f40758287060a095a130c9db0212271c15e89fd007a035c50b8651091a09843478ba701da1dac3978961019a20645b5886301d603a464d8e7b02d202bc51084d121a503b64ed803d13da292447b87bf01d9123632887e914aa2582130c8730ca228cc4ed8109138e0af44fe803d01ae285c4d7894712fe292c47e884f091a28bc5c18c3b18b23aec1bb839b035a063c1f781a7039a083411491ff175a1dac2d38e3f13da04fc52482611901292e328881b12c3276c08489c7057a035c50b89fd12fa03345178d49053921ce43989db0212271c06b89fd0d3e333c47686850d8a32aa44dc6451f9908e611c86990d361e643ce880304ca0bd47ec904d0eed21ce4fe89db180204244e380d7145232ac4ed819f0212271c15e89fd007a035c3228fcd035a074467b87e887cb0eb41db8dcb145d03b606680ec821327f44ed81090a320a941f285c716aa23dc52589ed05ea316c519873f0d1e375c2a384f919e10f9608489db01ae14644fe8a290ca22c644f683e514661ebc1528a17135e251c4bf868f174e292408c8fad11ee23ec5108df51ce2202465e8bc510b222547bc8beb167e171474283468f5f329c2f443e5821228a43288b1913da276c06b8519142e27f43d7869f199e28bc0c788ed0c5a06dc1db83e500fd20d61b8808687cb) (ReplayFast.packedGroup 6 0x261c32a824b0ed226bc04c82551326265c1419019131d0a0e12a899700b6261c32a8197035a0aa4038806f00da014404b804d0136013c38f86e311ce237c474856d0ae62a2c52a8895133616cc2a38541102a045c29e8ba71b920a0c14c8c05111a1d2431491908497016c4c382790caa0aa412a899707e6092c3478ba70132264c1da871f0dc62f7c47088df05de2cac5778e030e7a266c4618547093215b438886af0e9a0c148fd85408933016c4c382790caa129c3ca8814876b142480140998552156404c871e8497016c4c3827907e609544cb8655032e1a1c86b824b0e2647fc6718499226e42ec4ca89af13360bbc1da449997e641dc5f843f384aa265c02d89870caa065c0d682a90d52388c125871f0dc6071c46f856d0c262954539419784aa265c0cb898f0552025404d871f11ce2f6c24c83ad07e618a486789a28933065c4c786e30ada0aa438f88e717b623a45b58499133e026c04b88950b66151c02d898700e201bc0368051009a013c66c8c050c523f1c1bb87030ab2264a381c9970552025404b84ff0a1a13845b289828933265c0cb898f0552025404b809b0c5e12641f98993075a13fc28681070a0d065e0cb89a300b6261c567899704ab179c37141978f421c0c4c587e31186016c4c3866100e201bc0368051009a013c4748895032e264c38385e50c4609520cbc0970136065a383cea90a121c1c4cb47e385520c2c8ce8d3510551c0e154871f00b6261c3e689830552025404b88e916d62254617805b130e1f344c18097013616c42d987030ada15644cb8f3f13251f3613c82cb0fc51c1e2b78e568e070aa404a80970f991b8e15480970136290a083c0c5020d179e2b7857911851266154809501360e1c31786e30e410ed604b809b0ae615347c1874084ab153404c871a813f18ac38e409991d22254059405b80b626ac036806f009e01c40268051013e3014315919511ce2cec036806f009e01c40268051013e301402d89ab0c5602620cbc5490b6504c617a91aa80b709544c5876b00da01bc0278071009a014404f8c05012e065c4c7862d02623f1c381837715262fec4c18993020202e44cd8bfd00b640fa098c06d00de013c038804d00a2027c60282551316065c4c7862d109e1fcc04cc06d00de013c038804d00a2027c6028099012a0a94098419780da01bc0278071009a014404f8c05012a025c4a490c913060a944cb80cd036e065a12ac06d00de013c038804d00a2027c60281c9056e0bd48d5882b0fda09542f286270e0d095612a89a705ea0adc8d5882b101237e4667425585ea0adc8d58829165620ac3f6806d00de013c038804d00a2027c60289550d1e43943288c1f04aa263c3168e7f1ddd09562a38f570202389a04fc07100de01b4028804d009e095444682a5013e262c1da89ab05ea25548d588b51056063c45c43b5813e262c15283b509323aec34782f51191126604f898b054a063c17a90cd23550ed6027807100a201bc026806d04aa1264446409f809e01c4028806f009a01b412a888d013e26ac1da849992e217921dac09f1356072431e83b50c6a3fd44c743b58c7a027c4d582a5039212640c78087182e17ba04fca4f13060a9412a81c90c8a1dac5bd809f12c2265c28f85e7076925863228b608bcf072462c89611cf6070c2f3824a813f0a943b58a4f130636dc6b0899712c2264c254818f013d293e1678b8094970e4c26c4a438b6234d44494971857e067c3188061171e3bba4b0c64504aa013c038805100de0134036888d116a25544c5899712c2264c1528b19130625c41dac04f00a201b40378071009a17944468095012e3584066898f01d618cc1da87bc92e3265c12a804f00e20144037804d00da223445a8955131625844c98b1913060a940e48095012e17bc1d08c59035a03340cb49618ab233a405949599c0a266a4aac2f5056e232682991aa916b01c4037806d00a2013434790e50c7e17aa406c9af1cae02cc2bc8c37132d1f3606680ea8933126438e44799656380a12ac7cd08f2072412a8fcc8f9b11e46cf90311541175e34f8c2a89332b847774479854a11e432289aa88f318f431081c908f2239c59d870688f3013c028806d00de01c4026863d1fa617921f2d0cf132d0f662eb900a86cb41142d6428388622db4009418d80460aa451a40d78d3e1eba049cdf501d9008e01180d71d1e024c50583e52309024e06b80231a3e008c0498283031a3b12141c0d7138e008c74789ed05ea0ae40b98093146607244a3897f135e2884678836505060f6415a8ba1016e23ec47e830706121e2c19c8c3909be098c76583770ffa1ffc43c8a6509321a54228409381ae008c74789ed0cbe07244a3897f0126288467883e5138e0a0c0b980b105720bd460f82b511e223f418388d30f16285c5d08339164e30e413184790ffa20040cc8efb1d3e23421f2c0d70046347a1b2c0af050733c406b80231d1e46d44f640938046035c0498d1f138d024e0c6802309ba03740c6880c8047035c14184bd0a3214545fc89c713fa024c326896113da008c469818d03ea25147e683e50ada40aa049c2830a32024a141ca0b0506146c8c282830a36271c2878bf714161f345148fcb10da0d9406b876b16650d965fb8365145d1f363e680d685072584141438f859a1dac13c865f14a207e2141c9ed0506)) (q (ReplayFast.packedGroup 6 0x1cc40f3809a84a71d6c3ac82530b99026e6868b230bd217ac8e688ed0d11001e8ae88af0fe6095404d915d04aa25bc457881b115a21340d480050006259c0038e0712be000c4b381a9000a00ac0188b251e0e258a12ac8af103606a400283ab05420a946f48956835325ec154802f005a3332098c2a907550016002897b055204c404b88de8263001438f897a8133063c03f40058eca00144b7876b12b625fc017803101322e54457881b16a1026601686250c4e257c4ab873912a605cc185824a800b00143b2897e800b00143b5802f0062194404c8acb12ee1a7c7a98ccf016723b441a868a8133255c4ad82b7115e206c1d540058006259c002897f0bea01d44b1810112d6154404c876b12b502660168da480eb1964016850b164e114c15083ab12b6369440982f50a8e2dcc1cc40058006259c32c8e7312a600ac01680db0ece25ac4ad854d02e6307c15c8ec911ed000e0168031016625ac258800312fe00142b784f710f62cac03a876715d2256a03ac0b312d612c40168031000a15bc27b888310360264398800785420eaa002c0b312d600c4838813112f6188c4b780b312d6000c4bf8007000a1a7c4bb84b11c5d001e018876900a2256a002c1310c4625bc31589570c52257c001897f016625ac04c8005173a258a002c4e30b1a154443d8af71656307c616895b12a6435c13c831b0f9a1b4c07d8ce2800700c401780b312d612c4016858309ee21fc5458acb10f6219c5958075000e0014001890d0a9a14ac29681a91c061d0434d8699023e252a0d4c0b312d612c401680310b0613dc43f8a8b005e2b2c43d8867165624340cb4131816625ac258802f005a00c42b784f710f621fc4338a8b172a182c306896f0b7a1abc4bb869f0261065e026854d1c061d04295852d043e110c08f90b282631a0c2a690de816702cc4bd80db12fe00c4016857909ea218c47487a0816717d408080db12fe02642bc80b3020f2f14482810712a600bc0188dfe820f14643048b0512b502ce06d897f0af200b401884f4813302cc04c865112f502ce04c897b0c4200bc018896f172a22bc3f980b2813725bc015809a816725bc015865f01373e9c4ab40998bea1c6402f896b096218845298fa4812f29541d54095840e021c088842900d501c633090d680db389c3ba812d204e0e5202dd24b09061c42021c04305a2474a021c05b0c9a1b5c59a8615075a185c0d6804301b601b44f18a0d11c605cc6ff824b0ada0c14700406f9656219c295841b1c061a3c806406d80b6193436b8b350c2e010c0d68615075a01b468389e080db016c3268b35008615343c6806d0dea15b48e7406d8a9a33fa02dc64d0dae2cd430a83ad0086036c4da89bb137a01462b784ec80871b5c6904019809a00647be8042809f013400c802b14cd013604c89ab012a013c4cd810111860134059899700b6261c2f38e57111e2bbc63186af196e30a44c5404f809a02cc4cb80970136065a026c9830262264c04c89ab012a04044cd855100b6261c168806d00de013c038804d00a230140598997012e026c2f38c6d0f0e041a098c0b3132e01b4037804f00e201340288095180a02644d5805b130e025c098873920f2263a098c0991356146402d89871d1e02644d588c30a32262c17a809705460c2c098916f056904c617a82a323562de488441079126263c5e28f5d15c902ce02d8987013226ac08382d113060a84059898b05ea04c4415882910122cac1448c1d015e264c6da85470e81041e04c89ab00b6261c083865f164d041e059898b012a02644d589930202266c2a481068167016c4c380991356197c747876b10c2143c2038049071d02560d4899701661d1c02d8987013226ac04a809704aa262c1668283123a3ba44c1880d019a0a9c7648892850702644d5899312b206a44cb80b300b6261c04c89ab0c9a025c04d85510b0631b45c388930d5e2f1470d8e2a84ab02cc0d48997013226ac02d8987012e0c2c1518b4b0496209c0668aef1306418448e895884970a8c5af41a980b6261c04c89ab035231244c541a98166016c4c380991356193404b81a906160a8c09882f510560ad440485470ab20e644c941a9813226ac289850b130644a44c941978bce12c469240b391861534059898b020f025c04d8cff0b6502ce4d780991356016c59a89868133013c028806d00de01c402680990bca02cc31189a30c5e263c1548095012e09544cb83cd0e3e1b8c474856d16d613fc2838511020d02ce0cb805b130e06b4154804f00a201b40378071009a02642f2871d11ce2a2c059888d049630644d181c111c2237c577876f165636b414186af0d9e20943a58a9f010a15b420d85290352266a141c05b130e192412a8d21132d092e154871d11d61e2c125898b055204c2125c9af009e0144036806f00e2013404c85e5032e06b4154876919aa0c6c6028cdf0e4502ce0cb80b31eca013c028806d00de01c402680990bca0aa40cb81ad0166301439186af0496262c8178283060229a2141c04f00a201b40378071009a02642f282a9032e06b40598c050e461abc2da902f0e3a23845958b7105da1a14043868f0d422c2c351868d1a1e0dc465790a1097e13844c9424b85521c74475878b026102ce02d89870c92367c12a83e4813302644c587e311860aa438f88e9112a1534059409980b6) (ReplayFast.packedGroup 6 0xc640b285411a66134c26b82e100be19044bf90b100960b541ad497f822e15042b380c092e30f643a747958d2e1a541f2454f942a458c2b780db143d14ce299852f0f3a153c24c42b385520a944ec418b91be2954159818b0f2a38e42c640ed912a03b2469c8d30a9a25c44f3497b91a6278a4bbc2a7120a240c4848cbd1656225448b8b890e821e6c1888e39037a29c24b9cac1102525c62588e6d054e037464d896b1e2e21ec2da8b2b10ce065a04bc893012d25be0ee858c92d712c456e8d0f10b20c4c43d88911206326c04b49678c261632381ca1b184e27ca1b5c36b0e061f224b1c2f3240d1aae3558a10842b085440c49618c120f924afc58707c91e0e3c181e6835306a4511495b9cf20edc4ad897d199616f44e1495b876e26cc4eb80cd0b7a13a24acc92f04d904260cf8b7116562dcc492828b093202c4309404d809a042229bc04d0a6d255e02690b292ab0134723400380060134849400b8006013400542398006013411c41278006049a4a9c003009a2a9a22ec003009a11724a5c04d00063b2a0dac0030369248602680031241250602680031e3d20fe001804d107d24660268003170924360018dc091b7000c0268fb69193000c0268c688b2701342c948c3809a000c789418b800601340c548b58006013456d48a9809a000c46d488b8006013480a426d80060134136487f80060134445487d809a000c43e4347800601341a346db809a1b6a43cc04d22ad21860018c5c909f000c73048358006393210cc003009a0862415c04d0006321a413c04d213920660018d26902b000c646480d809a000c62a47e9809a000c8144125809a000c09247e380063bea196c003009a0cb23dec003009a3ad23d5c04d1fc11e86001804d1acd1e760018e9e8f37000c86347998006013452d419d809a000c0ce446f800611ba3cac003200d1e1e0268f908eff01347f3477980063bf23bbc0031d4d1dce02680031d391dc602680031dcd1d86001804d19111cde001804d1e351ca60018c7086fb000c026837c8e27000c0268e4a8e0f000c0268f2a801f000c007470380061de2371c0030ee5184e00187768c13000c3b845e780060134520458d800601346ac4587809a000c43c4585800601343d54529800601343cd407d8006013403e44ef809a1dfa25fc04d0f39015e0268056893301343cc43f3809a29921f2c04d18610f660018e52879b013463f43b9809a000c45443b5809a2a321d5c04d15110e9e07c873d050623c4577857921cd0e3e2c389e086c332ec39442c3876e2f0a15cc62d17750a0e0268003125e273c44589e084ab013400189271396222c4ee41e7809a000c49b89e51116274a0d4cc4b13a904c60cf8abe820f490c74c89d28137279c4f289c9235e27a2017c7691b5e00ba04bc00303ba373c6f14073a0ce0a44830403187a60212017c761002500b613c81a6805718f43d740038056237c52a8003026225ea015c0030f4225ea003d0cf0a75001632783cd0a22440a001c02d006200144b3802b1782000c4b184a90351000e003895f000625cc48c82a1012e00ae015895b10da000c4b9800712be00bc06d876712d639644b1920f12a60b3c39b402f8056256c017804d12c621b40028967095248644bf85790056223c4788073121a00c42ac905d22663f2c84187410b5a11147e1402f800a259c4bf8579000625cc003895f0c9600bc0188b191bfe254a015c00512ce00bc01682a3053a2064431802d006213d482f85790135001e003800512ce000c4b9802b005a00c4083897f01b61d948e9896b161a0a84258856f12a613bc44187c301d605cc66a895a820f00144b38007000625cc322802d006215e408384f4800f258c003896f070e00144b384a9005a00c482e886d178206a62778eff0ade026a003c00712a6000c4b981a9149e256a0d4c00712a6258c0028967000625cc1938d510eca49c44bf409b86c225fa003c2a7000a259c4b1800312e6001c4b7863f095200ac01680b901d241ec3de837716e6330c2f74007800a259c4b184a9005600b41c380b920f500160d4895b0136254c12a89570586000c4b980071dba257c002896f0c6600bc01591530fd62dc40f389630a162dea12ac1a90136254c0018973000e00bc015802d0c9a2c8c3bd8a5d12c506a60018973000e2ccc0d4895683cf02e44a041a9800a000c4b980071dba257c4b786330136254c15e8fab012e1fa204dc00312e6001c76e895f000a25bc017802b005a144c0d48957054a026a0d4c64d23d9026e319819f16c5001e003850b0a26254c4b1876b2252256a003c005000625cc01687650ed625fc4ad800712d6026c4ab81f50772151c6d2409b8ed6256c002896f000625cc3228ee30b0a01d63628c82800f00b42b983a6800b01d44b580050542000c4b9863f013625fc1d58cbd120a001c397876b223a256a04dc005000625cc31f87650d9a2c8c6044075800625cc31f80db12fe3814043807507b1001e00282a1005e00ac016850b0a26026c4b14005800625cc31f8b27000a38144b54005800625cc31f8b5712a62c9c4b1802b005a483c43b87c301720a9c07440038006259c0d48005000e18845918963005e00ac01687310e5e0a84289809b94ba254a003c00312ce06a4002802f0062001c2de85b512ee25bc34f82550c1a1abc3288ccf0e16))) (q (q (ReplayFast.packedGroup 6 0xbd402c4029805209343b589e2849b00a4126876500450ab632c80d6849b0c9c499824d13a220b41569021107e1d340d686af15e50cbe1f9846e855b09344e8832f143509361268a010cb20ab4739927114190ab6126893308fa09b2126cc51137a0ab4193882d126621f4506850b1d562322014c24d0052008c19d89e30ca226f4499887d04da2834591847c849b0cec1c0824d14350e0691289d10676278c0148023065f0c2c49981b7107d00a6014825388aa0e043ac424d95ae144c6a84029805218fc2468b308053286c2b68651005234342e685950daa48cc126924a80530cec4f186511b4e00a450e85bd1266283420389f3076e094c4e89225137a238c0268dff05ea05cc274847111e2223c0dd873f05fe12d4304879484a728340db832f0c5a362c4de85190ee900a6207869f14360ffc1298d170dbe00a2207c63f082a365a1ffc3ff0eb21d7436e832303f50ffe34f86c707fd101e506833b13c62b547798a010b4a26f21ffc75b09161a0a19dc40f07fe0cec6a5863f091a18fc20390c112f2356a20ac48d2035103e1ff89f30676101c4e88a1b036e18b42078fff0b2e15b4506897d076e26f429087751f5e28fa207ca1b07fe27cc203840f1ca2256c5f08a0c881f0ffc19d86511b4e10b46ec91ee87ff0cec56a8ef31a1a26f45068a011c4e2214652433b881e194439882cf137a0ffc50d840713a21c644f9833b12fa2c8c506433b8676105450d433b943e0cec1678ece8677287c2038e2713e628044e8862d054a06dc2fa8023137a11f419d897d007a295c2fc818f141a031417e84270ada141c1d68ccf143a1ac42de8ef916ba12743b04427a146333c50e440f95aa3bcc6868a011c4e103c4de4415943e0ffe87882cf137a0ffc56a8d0d1402389c207ca0d1bea32921ffc407004618fc87882a1059e26f41ff8b23141a37d44718c59035a37fc14e83ad197a399c4828c8a87ff101c31f8d3b08150fee1ba80868753023c045859a874f3c146728adf0c8e1b3c27e4191859a06421adc05710750d262308fb31bbd0bfe2af85ac85c31d9454b8c85090a08b216bc1b714f22d3c18286f1004509ce3288cac8337066c211425190a20f92114c08f0da635ba113c08f038640b2106cc73143105760ae808684170d6404341fb8b362914009419b90a6179a0aec3d31cc9055e4e08a1b0a9a1e320aac9f10c5a2842091c065024608a455440fd874239ea07bc0bf027903c60cd82fb1fbd017e07e805f02ae045c04580f701e215b40aa815d12062cac7ce81f18a8e134a0aec0db004646a4873874b180607c20aac08701fa045c04580f101b603dc0aa856d0046055c04685150a3205747a5854709a2134c1ba88f107b62bbc0fa874b03e3070c3228b1482bb03f4043808d0a6a21042708463041503c6045811701fa03dc0aa80db0046017c0ab808d0a82151416b85470ace210407880f909a623c40ae85190306059c1828d1d1a8e1abc322861482bb036c26988f115de008c26f80af02ba0e3c582895882bb036c01190e7081e36ea078c02301b214640788bcd1f260e9a0aad0bb05ae3fa207bc0fd00be055c08b808b01ee42ec2a082d70a8e036c58b80c501aa05542f1827282ab27ac2d48d7281fb021c0ae84331e963e3c103829504663eea07bc0db02ae017c07b91b1022e04fc07e856d0a82151c39140fd81f203dc8d88b0901fa45ec4f640fda3621d2c8d4871f17be238417a8b2b12460ee207bca350a9e49342d48e91108d017e0ab811701b60c6426b805f0a8234cc2a282d70a8e159417f841b03d607ec113822111ae03dc0b4817b02aa3e7c283820d069e1dac29180fd04a20acc0f8902f0c2a1abc154854f05c10c961548a30841b05a4150834901fa145439691fe81fb134c47b88fb16b6225438f854f0b5903de18c8157022e017c2a0856503d6235c699822109ae02342a2884105fe151c0b38881069a031415080f11f3e0364284872b00920b6420a81f3035a311426940f181ee03c426f405f89ae0c64043811702b2017c7a5914d084e138426c820b20ee07ac0328221018203f41a6405f81b6163c04384d702b215b418c81170116055c04685471f1e159c2b28535041a0bfc0f58227044222041a682a106b6017c0e181e5059a2a6419284a70e1a1abc26988f711e22d6c577871f07510d6e2a384d10e560dd41ad8e1d07fe0fec737870c86b70a8429182cb0ebd017e0ac834d0542036c0b1856d00be1dac1ad8647082a1d7e6c987238e3e178e47085a79656134a1adc2a10c36185c1e3836f0d5e137c06082cb1b261c7c08388e11d0e2dc41ad405f8542023406d8e6f0ed6036c193805f0e1a129c192833d0142169c51a8a27145a049c4ec45a7a00a09d226bc319010e045c2198f4b1d5a3e3c10381ea89a703e439e439f946a28a43918a2e86b728cc5148de113b50b8651a8a311e9a178c3a542d598b6289a0abc08702ae1a7c0b0ca6121522ea20abc39b02c2055c08b82d5041634ca16ac2e121620b52105c08b1f1e082c7a584e11f76109c1cf4161822e022c0b08f8f1a663d2c65384e1010a109c219806b041604dc7dd4161994e058216ac2670be208cc3af41618ca20b820abc11702ca34cc65382e100be059408b8d3305aa329c17090b109be0c642a0816102ae169c8318cc709a2418c29142d5822e) (ReplayFast.packedGroup 6 0x24144818bc500d913f62748739094d13a625e8e05005212ac07a85590a1e13a427e890512062cac60f8e8f13ce3dac4f244fd89d212f4702802901ea008c2b9850f0e9e3a3c5d192410b6a17cc26bc4ab0ab2135c20189b489d312f47028029095603d40118559000a36e426b8c49173223d207ad1c71892171c01184bd0ab2129c07a8029095615cc26b89b51e66248c05c886d10e2243c577883111ee100c3a58669032d135e2ac8c34894f008c2ac80f3134a307c89488f11b5226ea130c0db04c10ea602183a8891b1dac767448b897a3cec014447d936e26e44df8e8b1899060e099818285b718fc16d446f90f62f1457b8905116a1322075c90501d62422231cf270fc50d26285876b17f60d24397445996ea161c8cb445392e629e207ac657148e03d21e5c4531ff10ea606d86d70c2e18541e583c7206a1162170c6cd239e0ea417044478eca111c36986d508c3004c2e69272888f1d94580442d8eca191436691d317ae185c127924b03be3212203c76516610ffe36b8e1486531aa48f940f381e62bb417b856d203d03ce17b856d01e6407c6fa40f385ee312406d802303f60ffc17b856d080e0ca47cc916d0ed6358472880f30c66378453f88f909a6151c7c3432981b6008c2b681fb07fe101c8b586b1036e0ca4139916c865316f419486271fed07ee17b856d1ffe37d42b681fa884f1fdc2f342f782760bdc3b28df4882b1a7c2f5431f816a02ec4b042f7871e036c0118e0505ee0c7c8b58645082a1e1443981f4882b1914011838f080e31bc15182f5061645b407c8941003624f218fc0db00460e3c1858e0505ee0ffc2b686b11342240c194916d0ca20e3c21390211f520b4420342f78ada0bda09dc56d02760ffc5a48df503f70bdc702413b8ada07ec1c780db00460c2c09d8407063e408470289a122d61cc458682d284df161c3ca413b882a036c0118667063e0e3c702805f02764684185826f011e109c3a689a1180645ac8358611010d109e1c7830b079e3ed44dd426f871e0c2c0248667002609bc925882519c6351c0f98805013110562b681fb83f637d2207c3cf1421101e1e789ce87ff284c1e7c5790ade008c06d8028863f0c7c01185791bea15b4322865f0ca2040450782f71ad50c7e2b681fb8eba1d6419186d303f50bde8dd86a31a550b5e3ae87590da6004202dc2790c92016c30a42bf85262e5215ec31f01f50ade1e78de681270afc0494253838e40bc36586848473292c04341d5818a111a049c631033e2f3a014c09313a200a450c81d513c608e458d8ee28473024c4e881d513c60adc0148a19033e03843b286c7169236f45c68485045a01fc32288051436295416b41d581c207542088a1c83ab024c4e88029143203840ea85b71bc2226455c8cd51c2a325c50d41d58052024c07089d1143218cc4f987650c4e286c91189bd23a60a848528edd0eea389c6848a008213067c152828711b22dcc34d81b481c3094c0768a011ac227cc04989d10ed639444de803d0052286431980231266067c15e80e1021222743f6880920d207440ea906d035a08e4552889b1435042601180ed14020384333876b1ca226f404989d1057a00a450c819f1ac227cc01e8633064e24cc47b89051fda38fc7c583f30ffe231c7d087eb0fe22dc45b5884d20d204242ee837717f628346fa8b9118c63cdc0ee8f2d0ee61b02084c2bd0b760422070c76b1ca226f404989d1057a00a450c819f1ac227cc01e8633064e24cc50e906f1bc22264451889d01c22bbc3f9845d036638dc0ea874b0afa2062129c02313c600a450c809313a224cc416894081db03b45068df5097a1dd471380230052286404989d1126621fc65289e3137a24344a48dbf20b903b601184bd1c4e024c4e8893301da21fc4f140ed897a024c01490c90ed62a4c53140eb90e22f14076409381d6389c04940eb81d626f4125c65f0f0903ae1ff8a1b054e00a450c8253027627cc06e80931266197c6248b2313c615742af8a0d11c605cc026824b11e2223c3dd830706120bdc64f804f01d50ffe12980dd0c9a2ccc59189e3141a238c0b98c290046092c1828b3087032d9c868425384a62834499876b0eca278c43e802284a7024c2a389331b6a02bc3b5876513c609b40114093812628041c091a1137a197c6248b2313c6283417a897b02e6094c2b68cea8703024c500865f0ed61d944f1802305ea307c47e878b0f0a26f44168810849b115c3414093880e278c1c080230052286412689bd0126485c4f98387097a103c5068775228a21b44388bc111ee36b450e83ff1a95103e12689bd012631da203c24d137a024c63b8381004600a450c824d137a024c90b89f3070e12f45068775228a21b44388bc111ee420458d825307ff010c2b68702870300a450c824d137a024c90b89f3070e12f45d58513141a1dd48a2886d1b522432049c24d137a197c3b5876513c60e0450d8c1f11ee23ec4388bc5112a0ffc4f9851b000a024c50643ff8ed6278c3b28023183e23dc438824d137a00a450c8387228a131c28987151b190e063b589e30052286449985b5070227cc60d86250d361a641c38c1f11ee22744388ab7033220321c0c24d0e7226f219dcec30e99093605c802914320cec4f9824d1db50cee05c824d185a28346f682a1059a17e417a89e2849b21dc4078c4913c6)) (q (ReplayFast.packedGroup 6 0x14ac2968c6d1d2e3cc4239849f04ae21720c8c6ab249102d60088043004a036c01484ab0ab2171c05a8a11125e1d949118651244a27c417089cf12a6278205ac01101e60644021893b004a036c0148559097a1d949118651244a27dc170873113aa279c1508f3b09da0bd4855800b016a0ebc5d088911d06230a0c8c01101e6009406d80290ab20674161801b032106762e3802501b600a425585592446194449382e113ba307c00588f710f62244438837883233dcc005887a8023004425e804301e6009406d802909561564907886d10e22f0447b9209183e360470a8d7f080616f43638a1281db08345074011808603cc01280db005212ac2ac84bd1382067407689bf08fa16d43318d0f10b221ec47b8c1f1b021d9413c82cd17da0b5c0088e0d0b3503b60ce804301e6009406d80290ab2064432c877b134a307c17a8ba101da0ac20cec91b1376010c4e084bd01e6009406d8029095615644d98435028226fc0ce85bd1386098428f8f68833b036c01484ab1382246c4d98435028226fc0db84711a1e1c5c42c88d11952426443d888910da0edc7ea83fd0a563c3490c8261087e20d446189c30f4e07fc0fe894a828311c42da8911033e343c419871711a242641dd87eb10f6229c53f880f10da0e241fe903324320672021c02501b600a42ac84bd046a0cac07980430282088c4d28a6b2112375c4d94223804a1d9c11181410c8a00941d480f9008608d425e832b01e6036c01484ab0ab2334c47b88fb10e22f1444a84c70b560ddc24b8f01075a13cc90789ba844719141958235097a2c420a0c32b072a12f40128767081618fc11a8043008e03cc06d80290ab2050457b88910b56125c11180868283171c2558559098e483c1bb89bb12ea48bc347887b1122050461f4395808608d401282d323a5010e11a84bd065603cc01280db005212ac2ac80430b8e06444d29089183e26ec47b88fb10e22f1444a837982822162021c025008608d419580f301b600a4255855906f2269453584d311ee21c440484c9098e20ac03f4379966a0092195c02506560d163b389888657009421687651db90b8616791ee846b00943b282351daa00943228da71cbe144c16782e0856312ac25e88f710e2350c8f18ed884af1f1407541419eb62d041b38c6c81db063c20a406d8c66408a012c4bd01da01b44828871120612ac0128559098e19442ac8b2b17a501b601185730956149c01284bd0ab201b40a084c706ee49ec873848d059e370c7048ed88283009403684ab0ab205043478a8f18750506011857303ba1d2c3a784ab0ab2380c46e88f108ee20c429681490bce1f1c26480eb814e354a036c0230ae612ac2ac886d10e220c447b873d0e82087c296811f0d1e14ac221841b0e9e1d2c0ee81490d5e19ac23b868311190096012859d005203ac0118573095615640a08905120621c459588670e7a134c3a0852b0a5a110c333811f043e095c0364141804615cc25585590e961abc0a0886d10e220c447b852b0e7a43a42694141804615cc3a586af095615640a082b1111223dc87942b18ab2008c2b9874b0282199c71b81dd09560ac44fa8a2321fa2c1c26385e706f2214c43484230a562374432869d11f6087c3a042b18956095e53d846a8283348c53d917881d7008c2ce80290ae612ac07580250ab217d40a088f711e22bbc418852b0836095c07c8e37129e1e84337885884af1dac3228c490d8a367c7e686830d42398c2e781c282831dac322873d09a61a3c62490b71f9903ae01284bd01d603b670280ec81eb1f1c2f340eb81d6008c2ac84ab0ae62e8c07a8a7b10da2bdc4388831112223dc29685ad0e7a1d040a0821f0e9e077419589230f3503d688e89dc81d7167401485590046240c59584d30cce1d0439e821f10ce241443884ab0ae614ac2968443023e01b453d82f513b901b649b8956804b009423780f5004612f408080290ae612ac03688f711e22bbc3a78ba31ed64902036c02508de095c03680f50cba008c25e8101005215cc255855920820ac428d834501d60a0a1a2c0230e9e2e8c27492408563009412b84a6804b11bc25e80f50202095c2cc865d004600a42b985590ed62524158874b0e9e1abc1828d9d04ee09c41ca873d20821a3c1778709079612942518345004a004a1cac4bd095623dc4388bc51b863dac1ca43cb8e7a1a3c38484a5094601ac009811101b2059a158c905120621c4564800a84af01b407a865d004612f408080290ae6143c15885c70796135c12b90e689af15cc25589031656219c82082f513ce248c7368196856301b407a84bd0202008c15890c90f050ac603680f50a0e12f408080290956156426b89d513820ac468444d780da03d428385b501ea008c25e81010052432426b4507804612f40808029129206a43c185b5095613a427ed011208113a62da82f505f62724152819f1a1e06d207ac0f5219203cc23780f50c9601b401184bd0ab22524702802909d2367c07c84d31dae23dc478887115de3b6422d874a89d30eb4274868f206e03e2274d1331dad11be0368ff881eb01b47fc8d4f0c9601b41ef80f30bea008c25e85590e320a0c0f384a91c0a00a42378c0720be0eb43f78d9f01f2134c46e890f11ee02d47f789b080db13f42748023097a3814014857301ea198c2ac82790ed625246ce86af0e96) (ReplayFast.packedGroup 6 0x15fc1638a0100520ebc50f83271266238447388df11d22cac5b98bdb15162bbc52a88951c7e1cf43a0868f05f6248450c848b0bce14a43ee83f30f9e11242268d6913e618a41fa912d209e3af407280e305160a740c2c18503450e260268a21071238dc4828b5b07310e2601483af143e24cc38f88e111be23a45ad8b2b15de22546e7873d0e822c1c0ee85ab05f60e242f3404d80520ebc50f8327126600bc506871f11c2237c4748b2b14aa2dac44a849f1c7e11ac026840b01ba151c39e87410b5a16ac17d814308922552235c4b5096615dc2bd84e707560a72205c49f0e2a00a450f83af005e1c7c4748b6b11be28341638a01126601342088a1d081618a42358dd0881728740148a1f075e1c7c4708b7113e6145c78a8a191636188c64e88cf20e6209a026ca0d096a12cc5e08a55126626f420581e30eaa01340db81bb075621843c78f2c893f00a450f83af0e3e238418d87690f4a390c50e42c7894e00a450f83af0e3e23842ac8b2b097a24cc3a082fb093e0b1c3ba44a78052287c1d7871f11c22cac57b85590e7a11348a282c7805e00a450f83af058e1c7a24fcaf71a1e13242e085bf063d05460a88a18891b031c3de448b862243aa23ec8610fb511d61fe827517be157c10d834688df157434a8274805f1da40178ba50b9900be3b490c3005d0946123825087330ebc1cc446b876e16f447388df15162f047bc8ce70c161acc1da4461905a1d3a229c029143e18c4311862f13a2286c82189f2888300a451c8a1e83970bd40e5883e84b7124c12d896c886b1d34128c24104a110b61d780290e3a287a04ac209040e02540098e41010d108e01490a7143d094633986750b86110423a82510841105618b87448817238c14e43cf8052287c31a862b0c6227cc50d822f14310f2e34c83f2875f00a41548a1e8753176c13e873e873300a438f8a1e872b35a44f940c98192161a184c3090bcd0e2622483f286fb170430942c791c22dcc5958c230052287c51088df15de295404890a711c22cac87f8af7097a24cc1c481bb072a179c1638ee506f90e5651088df15de2c1a1c4c9330052287c51088df15de295404890a711c22cac87f8af7053a2c1c25e85870bce14a41f282c70f7235b439e8ee5089a36640694387941234bc4ef438191ee23c465e8aef0e9e4442117c22f070219041d085ef173a14ec66c86eb1bb90e0632080fc86f31b14386435196b609cc04b434991c2219c595854d1c06139432d432b8caa035a170cca7150d0b5e1a48380859b0dec2ec42c7858e154c2a8892b07e50b1e4998a010ac20fca157c8eb0f16237c52a830902860cd2052c2af11c22dcc14488eb0f16237c52a82f10106204424c80a51ea10b0e157830b16122d645e442b18dbe1732156ca23002228148d08dd713a90a6e165879684e723a444a88df15de40f2136c34d0dfe0d420a0c0f1036e050212bc02301c20bd40088bcd0542040412b826d0ada03cc6bc84fe84db004407082f5004604041368905120620245958c1f0a8e0b1a136c0e11792008a080c10113723a4c5c942578046038445280f30472151c67e40e1813603844f082570e72229212bc01113be026c28a90a5024d00d62ae803481c300444ef809b0a2a42944f3802311820a8409383cf12461ce44da80cd08e203844828cbd178a245c14e8c990eaa12d41d540e18022277c39c89b5079e248c5d881dd0e9638dc2c386a513ca03845958e3f1f163fb41f240e1819a204c43d829d0c0636c204dc0e1004627744f3801113be026c28589e1076e03cc28c89b517c626d44f3892311062f1440d890517621d2c3bd89291bfe11c42ff83ab096a32a2070c01113be026c28589e101e614644ee89e701b61d9401484b11ee609b443d89e50ca21cc416982ad0f4a27a204dc9dd0022277c4f380e11392095c06d8f69005227940cf8273013622645e08f73088e2782139c7650e660a847b489e513ce1b1c3ad830508a509b64f385b501b600a44f082618962411a12bc0e1024d07de453890303ed049e4f38023139200444ef827313ca042417d82a5024d03864ee801113be279c491865f1b4e1e1401189b50ef603842a3855d0abe0e0426e80f313c202bc1db804d17c603346ff910d100a1eec5e281bd06260e64074890505f62ec402740e18022277c32f8da704c203844f3826d04ae1b8426c426d93ba00444ef865f0f0a26d4011877b1246279407385b50c4a03cc4f08c8f076e013435e910d11e2223c1898fed0f361d02130c01113be197c6d380230f0a26d438c85270ae6234c4f08bf501cd095e0088ca713bd08d65688e2a84474004136420d861620fa0feced10b210676052829a83231a146c2870e828320640e94011804a111c00840b58bce034c7ee40439b7a36bc2304011816a0044021802501b600a425585590322050450786ab13c223444a4886d14f627c20a0c191002202d402180f3004a036c01484ab0ab205040ce8f7314ee21ec4f287a5082213320cec4ab0ab2288c4f38387213210446be4141828227dc4a489e682831d9406d80290956067490b8949139227944918140833b036c01484ab13ea249c4ee81411892272a0a0c2a50281064605a8043004a036c01484ab0ab20644079802501b600a42558559183e0bd424584ed11ee23c447d8ceb10e220c444a816d20ba))))) (q (q (q (ReplayFast.packedGroup 6 0x287c15d8a2105ea013425e802d013234bc5ef855f0aba07540148a1f000a278c15d80990e3e237c5e088e7151623845b982f517be1a3c697855d0abe287436380a5004e0782052ca1d0052287c00289e305761c7c697855d0abe0bd402684bd12660294182846c83c300a450f86290bea0f7c00289e3057624cc2b685cd141a1c0c7bc83b70e2a12d43058287209a08744b041d58052287c00289e305761c7c4708b730d1e2d6c50e82f5144224cc50d900d20ea106c03f80a5055e08741828307097e0fcc23685e7119615b42e6849b141a0ecc35f847e8133013450e800513c60bd40148a1f057627cc1cc88e116562dcc524868f05c21b1c04c8a1b02a3191c70f40998052287c00289e3009a27cc1cc88e1165638fc4998c1f0aba28647f684bf10060f9415d8a490d1e23ac3c58b73013216d40a889d1223619844de9199033207544728a0c83ab21848484151943200a450f800513c60aec48040998052287c1e7862302a22742016c399000a278c17a802d1436026450c804d0052287c4708b2b14921a3c0ea86290729075600289e30052287c47082f5005a286c5b982bb050e24cc00289e311c22cac71f8a490db61f7c3d88c1f0d2e1e542a388df05ea02642de8a19009a00144f182f50052287c15d88d10a022b1204cc029143e188c62d8b2d085900b6333800513c60bd40148a1f057600b458d8bde805b18f4016404d8052287c00289e31c4e34ba016c00513c60bd40148a1f05761c7c5ef88e10d1e2dcc04c85ea800b013450d8005005a0a5c510402d8052287c1d7871f11be295457780910052287c1d7871f11c22cac0168e3f1266287401a8a9507e6237c5778e3701af05942be85e6805b00a450f83af009a286c002871f11c223a444a88df15de2cac19389330cce035c5108e3f0d8a0754016873f05de0bec25f83f311960e2458583f5048e2a8410483c10bce1cdc3f4846916ee03741828087002605a4088816704da03640f082d88783013450d80050052287c1d7871f01ae288446f8a5515de0242123c029143e01341d78a1b000a1c7c46f8aef0cce238406b8a2103aa24cc5958e3f005a1cfc17d84bf11960fd41c486a109322b341238e270d8a239c5ed8e5d07aa01ec0ee8df50af2168c6dc84ff0c2a27cc28686210c9226f41e089d087eb15fc03b874a87ab0e2433f804d143600140148a1f075e1c7c47080d70d4224cc0ea8b2b1c7e2884016873f05f60fcc1238e270a8e199c474889511be2bbc19385e70e6e1fa423480dd060a42347c281ea871324cc0ea8029143e0ebc0268a1b000a1c7c4708b2b01ae38fc510802d0e7e0bec1f986c50cce23a444a88df14aa2bbc83a86830d0a025421180910bce1fa42348b77060a2674043816902ce0dcc0628e0b0c3d00b61238e270052287c1d7804d14361c7c47086c51dbe2cac347868307123fb450c863d045e366c01643898052287c1d7804d1436001438f88e101ae2884362868f0d06237c5778a55048e1a14211809520ea1cec0ea8b2b1c7e199c474889516e624cc24c83f312ae1f9c1c485e70fd211a45bb8305133a05a41438167033e066406281bf05390e260148a1f075e013450d80050e3e035c36286831442237c57788e7167607746fa8db913e6426c31789d1033e3baa123c1d5009a286c0028029143e0ebc38f88e101ae2cac71f8a2111d2225446f8a5515de24cc139873d0e823acc10f83f30122179a0eac04d143600a450f83af0e3e23843628b2b087615747c5873d14321a3c31e8c6a81af0c6c7004005809a286c1ea87470b32001409f856d1266035c50e839902cb238446f8b2b15de0ee43a540d783aa013450d863d000a05940af869f01ae1b146dc8683239a426c13385ec83ab15b41d7804d14360c9c4998a1903aa10b447088e711be2cac59d8aef048e067c1c48a210b323e2c7758fed1c7e1d2c25f86af100609944ae81ce848f013450d89d1048e0f5666a8a20848f075421688df15de15b40268a1b0e8e16643a586af03cb192469041d594320014046856d0052013450d8a1f12661884318862f13a227cc01b89bd1a7e237c5ad8aef19aa28842cc874b1b72117450e40058ada00a41d7804d1436287c0f283891442167c23483d509260fd450c82470c4218c4229862f13a206b46cf89f30142001418189bd140234fc56381d511bd091e01483af143e24cc21684411d0e238446f824716562bbc7f68f8b1c7e0fcc205ce370bcd0fd61c4859f092607940268a1b07aa14ea1c4c04d19aa286a0f2c04d143633542cc41e187a6187c7ca81e503c10b1e4aa85b082831b641ea88070c2a06b43108a58809b00a450f8933009a28841cc88e111ce237c5958a8b15de38fc583814114323fb471b892082830134510840b0afe00a41638a0107120e6446f8aef07ea27cc58388e1165638fc474889511ce2a2c59d83af143e0c9c499848b0bce127c0a089d10caa035c50e8035152a0fca0a0c5e70c5206dc07881410c1a0fcc1f4803d0aba1ca42d9402d8bd600b4386449f8052287c35787490d62477c50e89d10d3e09e432a846ba12a1a0a205c2c7140201341c4839911be2bbc1fa89f314422c1c4708b2b1c7e23a444a8a5516e60ebc49981dd1d06108c2f38c2307e50fd6510865307423d4c7b88a1d1bea38221c4c399009a28842a383890afa) (q (ReplayFast.packedGroup 6 0x12c438c874b120a240c6778cf3178a2164433821f234613dc29685bb0fde033c08f896082630bb43458ab306e21362093c04b002a24d409386d70a420cd2093c023009600544ac89e102172c643778e5080c7096c00a804b00c604e405f813309f20364085410d969e0a745b489e080c7096c00a808700c60dc434090a109c1018e00a86c70096096c00a80630a32036434582d9000a0b7c8fb86af004616646fa810d027a05a43a5813112110436268813507f6059c24883f880c7096c00a868b05b2012c26e8547026a018c085c6c7013716640b38bee80c700140258015018a036436386af00c61ccc377873480c7008c16782d115e20a0a025c01500c6012c043850b12ca0dc41b78ddf23ee140c27f8fad1a2a0354249859e8097021c031809b00d60bcc28580150d5e0e5c21490d107f60adc53691f70182151c1d683c507a6004c06a8aaf0ada0ac40ac80230e9617cc482804b1a2232e408582cf03ce2e5c0d4409b80c6142c04d84d9020b1024043409b80c6081c034808714c215a2031c50b002a096c33e853105da2c2c03290a100c5005612d825f040e082416c8005010e0b7c00a850b01361a3c051806b12ca0e4c1cd836f0a0613fc68a8ddf02c6008c05f8f6d021a151c1bb85f31c0610140d488f703ce34442da91a681471194051409b8d0628dc214896500d5005612f82eb010e096c16c8209040e00543418a37085210bc03583f912ca146406c83210b32059c09a813309c10056043810506de097c104809b07f20054175825b05b205dc27084d90a2a14641ed80d90306049a0bbc087020a0dbc12f820901360fe4175825b05b2081c232824d00d6145428c813507b60364093c167080e1662082c25f0412026c1fc867f0d1e005417582df010e096c16c820706ea0e4c1cb806b02ee151c268813503f6041406c8c5302ce1d942cc41058496070c025861f020a058c3b180231b1e049a0bbc30f02ee03da187c00501b20c3c62984dd0eca04cc2cc8166861f13540fd813d02d2380c47d8131912a2df204dc1310d1e0054043825b061e0f0c1b7848f07a213843b18547004607ec6c7809a861f097c33f825b05b20c3c190c7650eb50c3e01180050d1e166424a8e03092e2542098c25f0cfe0054043825b05b202bc347800518ca02fc187848f02621d8c50b895913c10c3e1ba84d518a61d9437e8599092904c61d6848f0ec6008c6fb8e2a802b097c17582df010e096c16c80050412081c70a81fb0b32043428a851901b2005405784d5018204cc0b38013085e1a0c1fd868f075a0f4434f8c491a2204c40bcc54d02f104c65088a0f139e1aac098401584b6097c10382d9010e0b7c086851901b238542cc82eb04120054270830f0d0610a4217806b23c20fe2187c25b002a13842a3825f040e0b6404382df021a146406c85151c2a16640fd82eb000a0824347867f08ca0fec035813502ce004c1e8869f189234440bc8a11141e26ec4e781b7033e40920bcc4b122623f5200ac25b04be081c16c808705be043428c85151c2a16640fd802305d60014104839709a20dc41b78a3700d631243b5813d038605e430f8013092a125c38086f9002a12c47ea8bc51126245200ac0151b3904361268397146e0c3c035876b09ba04d439786fb0219093626c896908ca0932187c397146e01ac3b590870df61cba173c4b11d5e13c216cc209040e017c7c7801305d6403a12fc25f11de021a12fc2d904be096c043868d06e2136428c8f6685b3096c85082e70ad1097e16c825f05cf119422b868884bf096c16c90a104bd0b6626e84e10a2a329c8d6425f9dbe01aa12dc2e704b60c3c04382e504be374c16c868d06e610bc7f483210b3d097e172830f04b6001419b868d0d161abc16c868f0646008c12f838188f2240a19bc08705ca0c3c12d8005060a10a41b8842f064225a4011851903f61dec3a783811212380c44a868f0d0a153435786f51712046a190c32306420fe219ad1b501c10c3e043831b0046105412d8005085e0b94346868b0d5e1a3c4a742f38a16346216ccf0b2071096e16c8415171610c47c7854504b60f7216cc05f01b640e46e38fc8823715cc258909712122194295852d112a24143df8af1239216b42d5811b1c9e10f43e283e483ef189c1aa81f6846b08d483042bb82da0c3c19a429789b229bc2704247804628d2094c7f510a2080443a8674824b3d1c2d683e502520bcc14440cb87e635c2016c2f5057634bc38f8bdf0abe157446f8b5b0d2e2bbc09283f305f20c3406b40298d3e1a146b486831b36451a002c02d0732237c5778297005a15e40148a1f048e286c16c86230b6a00144f1839911be2bbc17c80cb160e161c475878b14aa23845b98b71057624cc19b838912c61d341f28a751a622aec46880ad0e250e26002882d00590cde15d8ab485b30014016839911be2bbc16c882d0e990b6601682d90af200a450f800513c60e6446f8aef05f2091c50d80cb160e16343db85870ffa1f6c475878b14aa23845b982bb0e922d4455d8a7905e206ec13181a3066e0a2c0b98f6e85b30e6446f8aef005a0a5e0028460848f00b4002882d005a00144f1839911be2bbc3a7856d1722283452a8abb018a23ca10ec5091e5d078638a85d1176d003e00787d483ab3cc41c540a58332184a04cc129158900b600289e30052) (ReplayFast.packedGroup 6 0xc9c38c805f048e022c01280db0eea001400a87651c4e04ec0088a0313fe463c7b4878d1372489428d89cd0eae27bc3168d8a81170044502405f86160c9c02f89051206242c4048cbd16561e2c0458c1f05460bd481090ad15b201fc17881cb0a8e2ab40dd82190346088c23e8f1c81170044012804b1c0a24ac50287750431017e0258025002a03cc8734025802a009402f8447004603e404d850b011602844f289d305561e22050c08b004a111c011805f009606a402f8015088e008c02580a124b6022c04d802501f245a435881b70c4e27a492883550556204c481829f1d4246a2050c08b0136005401280f9088e008c02f804b22d2028405389e903ee2722053c0a10136142c00a802501f2111c011805f0616445c68e891f0a8e088a050c08b004a012c223802300be06a2045c09b0ed6022a04dc015004a03e4008804b088e008c7028153129e2802045cdb7004a012c54982d680bf017c285804b1892092c223825680bf004409689df1c0a00140128015088e008c07c911e804b017c0458025002204b2012c08b00be38140258015088e432401180251d26281c50289cd13de1d5c31690a28117022c02f804b0e32004450289df05ea040404d408b811620bc02f85130242381402587191c4e00444958a05139a277c43f809b82de091a045c5130242004402f804b140a1d5c4e689ef00960044502862d002a281c702816f00463a4c851405f810e0e6c77a8c5124f1012e02f868f0116012c6538c3a8117017c00a80f880bf029c0258f99010e012c04d808b000a017c05386450182089c0768b270b363ea44128c170c2e121c0d6854701421cf2076c04b014e0304076805f0136008c32280150e56021c5da8c1722aa03cc70e84d90a8e07c40f38d8f04aa23dc4e489e90c6622746f040ed961a3382060c04b00be209432280a71ac21dac06087112496120c59c40c18096017c32280a704e209dc0e183f91f1e4494623408b820a153439e88f70136008c322808b064e0302045c0a70096005416981e7164e022c141409b99aa026a060c105002a153439e88fb112a23c457788f7178a22742938645014e012c2fa8573129e38dc0ee86af02121dac59180ed018224547598d9d092e161413b8709119a1ab4360843b08b218cc6f04109929e15cc082854d0c8a029c025801505a627a4593845b0505041600a854d0e7a23c457788f7113a149c32280a70096146458c8da7004639240f3911d139215cc4a78de10d5e116c31982831e0a0952073c9e1193626d2060c9b31936273a053cc49014e026c6a7804b0c9a142c0738b830bfa41ac4b440a7802a03040fa80a68183012c48e82f70ef6026c01180b30136008c17b804b123a005438c8f17018224148d4845d0e95030665e8bc5021a06b489f8cd9104a0eb402f8e2b000902ce4f08c411375029e025891d002a001407c8e0311f6225447b82f7178a00142a680ed0dea022e5e2808a814323dc65e877b021a008a045c4b1193621642db89c280970044025808b0137191436691cf0eca11545c68245045a474c388848f03be1862045c09b009704b44e6804b011627bc3228bb5014218cc05340a180960d147028e2700463a4c0458645025a2ed44e68015140e24ac05080a7874a280a050cced1bc2227422e408b8ed63b72025c015140e3814002877513fe012c4a48e211372386464c82e70b0221ea025c9ef1c0a1dd409689cd002a281c16d8a030b6e18cc0508c94802b005470280050cce389c008892b014e0c9c09689cd00961d5c0458a030b6a0e44152841100463a4c08482fd05f606d45b88b2b16e60c746878f291f1612e41f280570fea182441d87d10b260e2c101897703b9022e3288011002a029c096869f0bd202cc2f5404b80220054053812d1c0a001450283ff0046012c31f900b01161abc4a7868f0f4630ea045c63f1aee1f0481a8e5d0d19012e00a8011140a029c1ff80150022281450180a7025a012c04581c3020a27fc0fd8e050eea27341528391064e0014713866700462e8417d82fd0182192c48986170d5e046a082c0870d8a43ba025c011002a029c0968e05020a165c04383d300963fcc0478404820b004400a80a7025a38140028e270eea07ec082820920ea4524347841b112d041600981c30c8a40b206cc20920ea0f5c8a440c193fe24ac4f7896b0b7616e4060831106261e6c3d0888e81831d3c30089051206034465e8bc516563e2c1a340a78182111c008801513be24ac70280051c4e1dd40fd89ff183e0bd415191b511ee23c45d08cbd10b220c459f81890a5a14ac053836b01d5030600880150137277c7028e2700463a4c67e4063a06a44ec176404b8b3e3fca00ac0870096096c17580150d160dc403190a11e81018e02582eb002a1a2c1b8842902c215a414b401596160054025811117dd012e00a825b010e012c33e867b05da08cc7fe8063072e0e6c03581eb035604dc55086cb0dd21bb437384dd038e1cc420084c480c7138426c813714dd012e04380630182026c26f84e10a32012a04dc397020a01aa025c51502c2012c0fd80d9002a1abc12d854709a215a421483fb09220f6c36b8023013605a46a0874a8183096c00a808702c200140318359009602bc060851903f6049c09882070d0201ac21d839707f6136453685470d8e0eb4357810b0046))) (q (q (ReplayFast.packedGroup 6 0x60e154809483030aa406d417f99ae091a0bccaa3021505de29f800482df151400241638e1a1c24138810080230044792416180220e1a0acc0110649055e00882b282ab00441cf41538022153a0a8c01105a905060088724827b004429b413b80223d3209bc01105d104d6008866c826700443a9413180221472093c011030104860088bdc823f00442d4411b80223a42088c0112361043e0088c10821b00444ec410b8022250a084c01113d504160088a30820300443b640f5802227ea079c0110a4503b60088a1481d7004429240db8022282206cc011138902ce0088a2c812b0044513404983e60b2c024408b804e091c04a856d0ae60014045817f17dd022e0138095048e15cc002856d128a2c4c08a808b010d0256013824717920044504855919f501be17c81dd0b0d010e2ac8d890e81009e06c8027008601bc04a86c701b6001456180110d06106c06d8005144e28b450a80e10b6a12c442c8888804f0044013806f064e46c465880db000a2cac57440278022009c0e480d900de0c9c04a80db000a289c6e28e91016620a400883271d221d0447b8809145a16d44a191b1127221640cc81a101da1e740b88fa2804f010c36380270d8e17343b180eb130a004406c804300de0c9c04a86c70792122424186650d121c34110822881d71b1c2e6876301d62614021806f064e1b1c3418edf090208a2075c0d900de025400886650b9a036c27f85091c4e34bc0088a271bae276206cc0430d8e036c83a80eb1506433c07a80d881d7010c3639075201a03cc0758fb101eb19240e1908481e71b1c0a840eb83fa1852055c4b11a99010e347806f01b600140558042819b043c29740ab88f2422a021c01116160464347806f012a036c0028667144e380c6e288f711e223ec47e8809178a20c444a878b01e603ac2da85b9145a010c50a854f01c214b4066864713f602ac7418424819b1b1c066806e8087004404a8a270d8e01bc58580db1b8a00143478e0311ee202447e878b01e603ac2da8a2d1506010c37b80d981b22f5c00940f38232036c00280ed802212dc25c84ab12860c9c74891b11bae01fc4278199034205cc3ce8fa281d7004406d868f1b8a3532066c0110a9e285406d80050c2a0eb4276406f802201bc20889ea80df025406d866708222794633806f13ce004431185b51246036c0028747236200fc13a871d05fa0bec34c88e111ce237c1f284991a1e2a2c52a88c50f3a06ec6f78b9508f638e4361406f80221044037856d071e38048d8830502822612037c01101b61044633809513ca248c002806f096212e44f08db913ba18bc59b8b2f11c2237c4748b5b05fa0bec433847914aa22543c3868f0b5a46c43e2900d0286043c20d852e80df1b1c06d841118ce02544f2800502a2277459b806f11c1025606682e5019a1b1c34f8683012a03ac7a985f10caa099a075c69f0e4e021a070c01101b6001450a84b10a9e371429540cd8d3e47a2059c01101b62cac6e28740816303e470140a1802228c45138e912459026e34280950d05022e73b826880bf1b54009404d8a2e3aa2025cca71ec5009606d8004804714cc2a5852e802b15f469e40118e320054025802500be022c04d801101e61dac01189ff1422284c4e78d611ca206dc0aa82a513e226ec01e8e81048e407c70a86af19ba464409f88ad115e21343f9881b1dee074c0e88e170429008e04d876b004a03cc008808b0096005402689d513ae273448f8d611ca2272c4d9895b17c6036c0118bc5014d013604d876b004a03cc008808b00960054152804d145624ec5028d611ca227dc4e0803d019a028406d8023014e1efc5e280e91b623de405883b3197a0a9414e89171fba06bc4b340a7920a117463140a1819a001473c854d193621ec44188670f86206c296852b01d2078c7ee814901d6107c07a404d854a004404d804b004a00540db80a11c0a1dd40268a07231e343c5f4881313de25245ea40a181361dac045804b002a358472880a1138626dc2de862d12b6036c1a080228143026c3b58e511ac206dc152802501e6022c0258015019a37fc4be829d108a27e465e87a5120a39e406d80231a46318a04dc05f00960382045c05f00963124070405f802a017c2e380f90116012c6be80251c0a1dd47138d4c8117017c2e38025002a03e4045809b1dc6273a04dc08b004a092c0798327013602cc011408b8116092c01280f3002a017c2e380f900961c64050824701b60014852817881430094079801500be171c07c80a081170094079801500be171c07c804b064e022c053802308be363c28a85470471029e00a85c701f2429411e408b804a005402f85c701f2022c0258d7d07be03b406d8005096204043d280a68203053c23c88a681db022c1db805f0c4a0f7c00a804b1afa0094011830b160a2b4c4828cb9029d03062138200811700540258a2b00be1a44012840f0116008c050c30b05ea211a045c0250096284402f85c701b600143b281570a9a0ab202fc02500961c6402f824701b6022c0508a2314223da428c81568143022c38c805f048e036c0028025002a42940508a0f01f227d423c80a790f63dca050c025064e1c6402f82470eca04ec04590a501b6001402580151ed2146404d84b11faa21ec5958c1f0f4a304a04dc025064e1d9409d80db126a33fc37a408b8096) (ReplayFast.packedGroup 6 0x5dc0888157054e2e9c15080d9082a05f413c81d68227044c113427f81aa144419e42778e5216ba134c1fd045105de3478157022209e45d386a90d3e09a40c6815902ae1954088827905520a8415380d902fa09dc10980f703f62f5c05980110b7a34747878547083604540bb4213860a084a07bc15301da1d3c423890305de09fc5958deb0e7a036c08a854701ed09de2b9894f0022116c5eb80ec84d30a843b4831b06d9017e3b4827921ae1a1c02f4261822e059a12cc3010535076e46f8aef0ae615341a841d9a19e440a0ebc3010699071e3e6866104f209642d086cf006d023e3308279011e128c87d85a0830f04540024185857203d20b1c3d306e900c62e18030823b0c442c34085854e036202ec3731ea900c62e281c2803b3314084400d81b6152425580b3021603b40a98121213211c444488d102463f0443683df09920e3408e835a80130024123800d0062041402e801d004a02cc2de802f0109048e0a980f504c203b2006c009048e0094018800d096200bc07640c39ad2195413c83a30bd1003600482470062017404a8105003a1a3c0178025016616f4076885b10c63dcc00640318012091c02e80310d1e030a081c52b1eb216b2061c025012a15340438bbf023604446d5408581b6152425580b301da054c090909908e2224c6548c6d076e0eec0e340318012091c00e802501b6042408280b30b7a0bd411e401d80ba025400482470d1e18f475d81a90d9a17a429d803109060072018c1230e1a075c0d3401d87ee303a004c01d00ba04140048031010902262b6821504b616ac412849702c5021604a863d16c2036c08580ed02a612a413b808510da223c2ac8c7d04d20f642d584eb0e96077422c83e10cd232a2042caef11a219a43a5403180ba025400e81870d1e002406d8105030a00c40768153095202543478643021617a41bb855907b242643348c6280630c144cc864317ae004c01885e90bd63f94321899917ae004c13c81d903b602141e9888701d62a640bd80d50602030c08140318c8600c430d404984f2012404441859332036c2ac818504d3042c076815312e106162ac8279012a1a3c3218bd700260614357870d1e7a303a0c2c6970392042c3a6913d120a0bbc17e88090db60c643ef8a9901b20a9c63c818514e1061e00e805d012a190c0858109030e185c0e6c1ad0419061e08485f50e8e042c357811f02221d34482890b10121e2c0e5401d8012007406d80110ab21d1c08d811f2279007602e8009003a073408280db01660c9c0e480110b7a042c134890313422c1c71b83110b0a161c2f388570f2a43fc17e80bb11ee23e44048ecd10b20cfc1468779030e30f2134c5590d2a1a5c0858af716561e9487f87950db60fcc3bb886b04d20a0e4d08b071c6e0c442f342698376042c4828909197222546f78acb0c760f9c1f184cf0b5616cc05c857f12a9073608280b304d2036a00ec011016600740868747023e06dc141401d821a041405985bd0022002406d81b705460c4c188801d163e428c60c84ab095e12b4254857d114e22bc2f3858d027a2dcc3b7881b10a61edc61e818702ae0a7463c80d2803b02cc086862d02ae0a8c1888313036e0c9c00480db020a042c2ac801d039a02ec17e85f8839b1a5434b87950db612fc2c38793100615f4583804104ca39b448287610fda073200ec0b90b7a1a542ac85f908060bf425784ad0f2a00742c38cc116522c1a151c10d016606dc008815714e10a0e08482a314e1002602e80950d1e00ac02e8095020a02cc00882a5001203b40a9920312062cac4828cb9012a042c3478e3f1cda1e5436d886110d60a0c6f7863b076e06ec5654283a406241465c85bd05720032004c0b30d2a1a5c3478283021a0024006cd6901e9002627185bd0c5a26045458833097a042c1568009001a0aaa156ca8b120e1d2c2bf8b071342229c3b785bd055a03041b48678855b16f408588a715162cac3b789070e962684583857f018230f442b8e3f00ad030612080c0855716f425d800f0fb221540d88f892146229c2bf857d0ede43e42f342a5816616f404a868f1de2241465c82a5021a35a407a862d197d0a9604a82838d1e0a0a14fc39b0bd10a5e5df808685131a3c01542838caa1eba13bc449089e11348418bb318f909ae3a686b905f22d4c2f3405d8b8e0172134c573095639b2133c10902161d345a982670d7205b41f2811120b1099e17c832d0e9907fe404811110b213040108776837316dc0ff819903721ea212fc4bd01b205040628ab084b708540fd801284af04441444255820a02cc00883612405093e3ce849882db05c40b6895e849b16f43598ae6849715442558b2b10ce43ca0afc15f002509162588348847b12ac27e412f8af204ba0f4c3b711b5019603281e88473019445f42338a4e15a2116c527087100162a18004845314f400242278a820012111c565000908862b38004843314e400241138226001208ac1150009045e08b8004842b163c00241fd886200120fdc58b000907de219800483eb10ac00241f38af224b2000c0010b2507c6154809083cf023c12741e388ce02520efc6911c1d074632a8436838f11146f841c380360c7a0dac635059106be2b98580803b007446140378c9e00da00fc01f111506ae151910883531b34579418987be09aa09bc027026d)) (q (ReplayFast.packedGroup 6 0x9e406a80670c4219540c1801500d205f209acb97075a021c0fb8a3706e9014e18886bd037a0cea00ac5b5002a042c2a6857302ce014c17e8555026a23dc47886bd10b22bbc25c84b71c6e04f42f383ab03321e7c3fb820282cf15cc2da8219002a059c47b8905171238dc0ee895e82cf16d410c889d02ce1a6c0d085da82cf16d442c84bf0932059c3fc879d0d7a080c0cc81bb0f5108667c58a3d18bd05ee0dd87d082cf15cc4a7874b02ce2412033c27900ce1c320b3ccb90b6a189434c88591bde093a07dc319153103563578bef0d9205ec06a8415069a0bbc07d8167022e15342b9813481f715b410a854d0269019e13c8d9b0432019c2508279082a31945f786f301f508666cd91ff0de61a0a0f2c2790c9203fe6cf88d51cc60de2046c18d055202140ab81110012023407f81e50d5e2094368894f01aa0c6412d826083cb055c0f2808c81ff19240bd8dc8811b0634154801101660444004815900e203d4034808501ba0c9c0ab80ff012a195407f80950432240c595808d0e7908664a785bd1c6e2c1c3a6828f0622179c2c388530f96023439e88f9067e19c45958b071122229c8c88acb07ce0ec42d9904f00aa108207fc5bd0c4a0a8c453890301fd01c60ab8111055201a404280370cc2071c3e68071043240bc3b4818d0d0a002400880870dca130c0c0856d24a908660bd827e84271abc0be41efa05e07ba0fcc207052a105410c81ea838b07f420a41958f3a3ee4309417d8d0605de0fb8086811f38fc2af8f82811b15643d780da806f00dc046808e81ff4644147874c81df1a0c76f81f500d502ae08b8bef013502960e3807081471d2c64885aa80d30aa40888157010a0a840bb82790462060c34780f5014601a40558025004e15340ac813b1c06029447b889d01dd02ae051817703061a3c07f80ab030103fe0888157010a063403482a102ee09e4118868f01fe1a84585817d017e084c0ca874f120611e40dcc221051906562b685730442071411440ff8222055c042818d00d2028c150817704f208c407a810b03061a3c06e832702b204ec01d80ef1132228453f889d15de225447c845d1fda3e2c71f874d01ef0c44189873681df2f94310862503b202ca01dc0f502160a84076815304aa029c324803a80d3028c0888157010a0a840bb8279046203d408581830d1e01a43b486f7031a02ac06d850d01da054c07781590276029c01dc859113a212425984b50bbe063c13e819903f2211c371803b06220c4c1f785e681df03b434782a10d422c2c0be821301ee0e045c840ab8ab244e447b889d10e2131c26787150502177a034c11102ae021413c806904b22c2a034c0a30222055c04282a102ee09e40c18159015606541b6834f01fe01a417791190c42192491640ab82ee04ec0ac80a3010a042c0c1868f060a02ac06d850d01da054c077854d004a06340538847113a09f42ef40ef81da1a3c39e80a511e200945778b91031902ae2ac8f2311ee227443885df0502133a051c17702221a3c0518025004e153409d802f014b02ac07640a3854204440ab808502ee09e4118813301ea060c1c2837702161a3c06e8327031a0a6c37b80a50a1a06e405180ef1616056409d823520de0a8c155890307c23a5c71b85b10abe255211ac50d0c4a0fac05989151332096c11a40ef80ce05f405f821309b61d3c1c08220814705dc1508157010a044413c823102660294286829b0dee1bf4374818d06ee03d40c1856d0ae608d4059862501460eb44c682ab1616088411440a38a1a14144b280a31ec601ac0778930846b13ec88141b982ee0a840ab8085022209e41188133014a14340c680f503060e141bb810b0d1e22444478b2b0ede2bbc7f6873d1c7e380c71b80570a8e215c26d80bf1616056409d83b90e96441c33840a5831a0a840888157010a05dc13c823101ea060c1c2810b01da054c05288931122223c5e28b2b15de416c7f68e3f172207741f982910bce0ecc27a40a582a603b40c682a10222055c042817704f208c407a818306f60e14085868f037205a40be82ff0b622c2c1f581590276029c8378859113a126425a80a50bb506e6088808502ee060c0ab82a104f208c407a818d02a60ab415880ed06f60e14085868f01ba0c9c1368305108e2e4411a8b3d05f60bf448280f701a2033c24c83e51616255430981591e4206e42c342b181da1a3c15083e307c224542d8816904da0c145c880f712062c2c09d82a2855b054c076829b031a0a840888157010a05dc13c823101ea060c1c2810b0d1e037419382ef06861cfc423821311ee23c447d829106220c4c350889d178a2bbc44a84f502b20f8c74b86930abe1cda14dc18d054204440ab808502ee09e411880f50d1e0a6c177873f11ee23c447d8bc515de225415680ed02a62e441828291032a13d40b48ee0855b0a840888157010a05dc13c823102663ff41bb8e8885370a840888157010a05dc13c823101ea060c3478357069e0a6c0b4817b060a2c2c0ac813b055a0ac405989a10c4a0a8c48142b18c922f5c42542ad81da054c12a8b910c9220944848711112a37ea118c0450cc2446411881f8855702140bb813b02b2060c3478157031a0a8c45389a9016619240ec408585520212153c0d1019e04f2152c1990f010a8e5b88b2b07510a3608a81d7810e07dc00241778552) (ReplayFast.packedGroup 6 0x9c058403984fa1c7c4708b7316562bdc01c907315b20624135862317fe279a13ec3df00720a44012802722d209f2148c3270e3e238446f88e915ee2cac5b98aef112a41cc87f8ad9031209ac3118559145e0c0c7c582731d66365406580b912aa16ca135c71f11c23fac13540398e3e238457b8b2b16e62b6414090730312343c1488db909a648c4260803883131c542dd818885232cac7f88d0f23fa12ac39e84d3051f1a3c0a041898b7238ec0c441c3804a009c255855100122f4205dc0b901761a6c34c83f303861ed47f581bb10260a7414c814d01a508c613c82cb04610a362e98286803f12bc3bb801f07ca133c57e911485030bf42b180bb0bf1048607684a9048e02cc2da810b178e343c43d88a71206162467c85870242234447b88991fda43fc88a83e484ff12cc25a80fa81330bf404c803e81f7015c1f2883b0c120e2c07d427d81f2017a055c115161602aa136c5b518c22482135c71b11c22cac7f68b71215e44541f28777212109a63198261033e2bfc13585bb0b7209a2135cc931d4509a60e186991d7238ea130c19f0d360bec67a425f925604b412cc00313bd095612a800313c109565e08a5515de12a46b68fc50b120fcc0f885e682c71c7c0bc800b11c1057e07c81070e4223845b88d2d20762dba01ccb2b16e641246878039004212b44b0412781f2280c0af8c75139a049c17a812d13bd056e0be808702b607dc0b14239a19e367a11bca2913b628cc0cf8a4c846b189c31980b3074e03d2115c57d0d6e3a1a10ac417111107fe8b483311475016605c8af716e601641458021043617543bb8e2507c903a605c885b0e2e100c5818b6b101e155c2ad84cb18f206843cc8019018e03a20fcc11503d507d610a87fa80ab3acc2d585ad08b2015439441e583f207f411c41e18cb61c7a0abc25b04d2055a0d9c4b50dc506be04383c718650696255834a80e70fcc25f80730bce1f8414c81b3034502d637180b4828715d40a185ac816b1ed405a419b8376080c3e8418d863a0df4687418983860a2c2e581e083071524019c5730956238446f88e904e62bdc4338aef0f42225401984c70a5607747e7835d033506062b6817082831b140be40338aae00ca098c62b139904964f0920313cd007606d84a901da091c04a81090216047c01d81410e9e2414484890b113a202444a878b1d8e0bc400e80d9173603d40988ea50bbe0f940cc8776803b2024084810b02e600740ff81248283047c06d84a901da12bc04a8247021215b42be857f028203745cd8131030206642ef889915de29543898158830312bc25484ad02161de409e87b504d6034c4828cbd1fb9050606d825f02821eec0628a55157505de6688ba282e305dc0b7409f858a027a0b3c6490321057e50385b71405056608f874c82af004c08b8226822305c47bd40fb83324142079c07d1d81039e0c482cc81ab07d40558004817f045404e84e109b202fc07940d18e3e328c07340cf95d6178204ec0051d6e089a04bc5731d0d02160ce80bc80e70c1c18440718216163409e83cd159a3e24307862d077901a607c8095020a08ac89c40678cee19cc35b842080bf1544303403b855201c40a9805f004a06340ab811104f201a404282a10076011401b8661038e1f342d0870d092e129403382530021019e3a58909112a41dc2d88169013900ee04b82a900e2054c02f8025031a03b407a803b0d5e019c36280730165019e01d86af055201c40a9805f004a06340ab811104f202140048067016620943a5890316561cfc17780fa80cf017c012818d055200ec35780f5012e01c40a9807301d900ee15480f5012e01c40a9805f004a06340768069010a03740ab811100ce056401d80b3002201ce1db8ddb178a32e403984f4807700240768279064e19243868497187e036c01d802b012900ee076810b014e216425a815301ea2f147bc889d00760e1406784f507660f8c2ed82a30332240c3098e3712dd033e14880d11722211c48482fb05fa22541634067855201a40ab811101aa017c01282a9022203d404b807102a60634076810b00d2021406e832702ae0edc03386210caa060c10c80cf112623dc4828dcf1fda03dc5c840cf978a32e415f84f4812f0aa4038815300be00940c68069010a055c08880970e2a00dc0e387cd016640bc73686850209025e0ab8167019e195404b40cf80be009415480f50e2a01c40a9818d01da042c357874b120a240c5e28b2b184e13c47bc80b3019e1b140ac85c5152a00d471f8960812f0aa4088806902ae09e43868d9b02ce025c07a871500e2054c02f8025031a03b4085868302b217142e180a7178a13c480982a70452001411b848502bd059e154806902ae04440c1813b0b6a043c06ac0b321361a0a04bc5470e2a0aa402f8025031a01c40768157022201a404280dd064e17a42f5832906ee0694035822103020236486905c80e70a4c307405f80e2055c08882a900d2021406e832700be063404b854d01da160c258810b011a2f141fe8073120624245958867035e11e444a8e3f1712065c34c8ed2812f0aa40888157010a01a4038805f031a03b425880dd064e2164046c90501da160c2a68e37012d017e13c80270ed20af402f86550cc2192409d8123016501c6088802f05520a840888157010a01a4038808d03ca02cc333818d01ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3ce405e8fa101ca2ddc4d6881481772f045778589168e179201ec041007a00741d38107003a1c7c4708b2b074e00e439e85470ede2dcc5b88bdf05fa0bec25e8ad91f1612fc24c80570ff220e442b80bb01d2033c1bb808081d3067c0cc80e901d705040ab86a116160c5c10481f881d32dbc4eb85d106f608ac033842104021ae454f40bb9fae375201ec327008217d400e84bd0e3e238447388df11d22dc45958b7316762bbc44a8fed00721cf439f812b012618bc56c8f8b07ca12fc05a88c51006273c0cf8de11f423bac1fa803d0e6d02d6317871f11c22cac39f873d02563fb446f8bc114aa2dcc5b883e50af23de405a85db08c60a2a05ac19910c211d2049c71f11c22cac39f873d02563fb4474889511be2f045778b71012618c448f89cf00da3e2c1f2883d0162177c38a85b9077d02c60cc85cb014b218468740938e3e2384595873f0e7a04ac7f68b7316e22b6404989cf033e24941ad8dd481271c7c4708b2b0e7e1cf40958fed11d2225446f8bc114aa2bbc5b8806d019e17640cc87150b723e2c2c4834680db04ac22584990af220e47b081d480830104036813701f20162046c6c5035d01b638f804111c223a4595889500da19240808e0301621a3c3628709092e245203acd9b0d05000e00189dc80db010413c864900b501a634780ff01f1016e46f8aef224e2c743a4804591d2225446f8aef11c22cac701854d0d1e028a020c041145201642fa80f90cce01140838db9141e160c258854d0e3e09cc3d088de808b03e434786c50d06106c38e88e116561554474889511be2bbc4338667126e17d42a68573012e2e2458e852f03ba255c0a4857101e5010600e804513b605fc7e988e11656380c4ed8fd311c22dcc0cf8041233227b2020c9db1fa623845b88de114661b14347868308362cac4928fed128e15541f98791097e200c1f288e716762dcc0cf84bd064e3e8402d89fd008236e41608a170fc6196a02dcfd311c22dc459589251fda155427787c90932219c5b9819f007a000404982870f3a1cec0a54045808a01666598e02808b011438e88e111be23a45958b7315de295444a8ad90d361a642aa81f107e6429c2f3854d1d65011631881070b9203e46dc81e1139d010e33f81ea80731a3c0a080f880670bec0d088b8803f12ac0c6401d807600cc06d801f0212022c004813b003a017c012401d8066042406d8559183e23c4577808b048e00740088158803b00cc08480db0ab2307c47b8871011604ec0828009023600e4099801d098d00e608480db225203640848b9b048e054c021401f8066036c2ac8095008a03d400f8025004e070c255813b016601b402d810c803f00cc06d804501ea156404a810b007202cc31281ed0242138c8c084af095a02ec00f40398066091c06d804502660c9c2ac80390c92016427180690e2a12bc256807501ba08e404a810b0012134c47b88f111f6227465e8aef112a177c71b8eb3033202d203ac64901ea036c2ac809501b203ac05c8edb10e223dc03a84d280d3192404a9099021e348202cc55901da049c254808c8073036c14080f502660c9c04a810d0c6609841348069007212ac362815a808b00cc06d8559012a03ec05985b5008a009401387690956002420188d101b22264552810d04620292022c0fb01660f7c1938559012a042c123815f021a198413c805901b2071c11880450f9a0b2c682870d223207bc7b28f49092e08940b485b30d0a169c44840598502091c04a85b50ab2042c05c80e90bf212bc25682fb003e016440988911206245c75987ab05320c4409e877115f2008200fc5590bf20bec1408247012a16d4085839d00a601a400f83e50cce066401081bb0fea423c405415f8b6a1564199819f0c4e0e7414088bd09320fcc3f58891114e240c3c987ff10be41f47598fa106ca179c0b5804081f733542fa83df0ab2025408580fb021a0a0401b80d90172049c6dc80090276134c0348d4d11ee18e425784ad101222c40108608824f15640a98ca501d900de118803680d3156404a8009020a04ec03481df1a9a12bc3cc40fb864e156404a819f05022e8417d80391b72134c47b88091736305406c4039848e1564085815301da12a40f9890d204e38ec448890301ee1d3a019c2a90066280c01c89ef166e2d6c49581270cce009c5058259166e23845958fed1c7e24ac7c583f3118e1ffc474889511be2bbc4738b3b16e62dc43178327025a27341c88fa11dd600f439b83f504e60a1c39d8aa4806700ec01c8033126e46344fa871f1a5e238446f88e915ee2cac1f88aef14aa225426987410e7a199c01382fb12ae28a41c1912d04e63acc26780b903e21ca2019c0390066009401384ab02be06240ff805b8d9a1da402d4033807200cc19880fa83131c7c4708b2b01f618bc2ac8c1f13b900ce01c871f11c22cac07d862f0ab23c8c4fe84d30e7a00cc14740fb8e3e238457b8b7320e6062456c826a807300ec01c8a0312560f7c38f812716b6009c50582590e3e23845958e3f1f1624ac83983f30ffe12643c983e511ce2cec5b98b71064e04b44e683910c623e8402082c10fc617741a980fa807300e449b918d0e3e238446f88e91a5e2bdc59583f115de22544f2874109a61cf417d86670822255c5148d6d089a44b41398eb3141e133c6dc80b91446122c394427d804a) (ReplayFast.packedGroup 6 0x16d424c84bf0f3a1fe40cc819a8003000c000806d145e279c17a80791206490485c8bc880f30bd403bcb2b0586307a036c0010006188c38e88e116e22cac5de806d13da307c75885470a9a0232036c06d0c460262036c6230e3a238459585b516e201b446f8a5515de239c54590a704d90006001801d000201dc311871d11c22dc45de88df14aa01e471c81bd02a901e62da86230e3a23846878b71165601b471f809100ae215c25f88cb10461fe424c883911ce2a2c3b784bd00f230345198c0b0bb6380c1af838b0332093441040798b6a188c38e88e11a1e237c52a88e71516188c1938079062a0a6404181bb015a082c30940798cce04fc03c8bef0d8637bc3ce80cf0269024634c855d04e901de311871d11c216d45b88b2b00da000c5de88df15de239c5458e3f1c6e09b2033c2230d420352030c1f70ada05ba027c1fd02dd00060018a2f19622c2400086370121000600e84bd000602d42718b2b1fda24ec7c58e3f09de03a45b98499009e1884802827900023c4431883f30fca06fc38f88df14aa24ec277829d015a011610584ba800315cc3ce8001008a34fa027c4e3064e1c7446f8aef14aa07c45958fed12763e2c71f84ef10ce0fcc46383e50f8a0184788871d11be2bbc42887f50ede2dc438a8201009e0fd434886a7193a019c0738826809f2cac7f6893b1f1638fc277886707e6231c1f287c500c23c445b887e50ffe013c0df871d11d2225446f8a5515de1ed438a8c05053a02b406984bb06a63acc5bb85d901be1cec56240618e3a237c5778573012e448c25c854d03ba1b0423b80770199013e38e88e9112a237c57788e716761c540cf80611f4231d47ef8eeb07ea013c39d8eb281d3007425e8003016a32c407483310a122cac5b98d0f0b92172c39e916f051503a649d871d11c2237c5958aef14aa3e2c71f8fed07e6231c0748d0f22d216dc05583f501d615f40f88c0481d73a1c357808703ee1a340b7820904b503a65778573224615341fa87a0816b24ec8b58a110e3e238446f88e916b62dc45958b7315de22546e78f8b1fda077424c83e51072024c38a84b310c206640008287016a18bc40a838b1d661cec2ef40b58e3e23845b98b5b1b9e2cac7f68f8b07ca21840cc82870e2a12fc46588df15de0774474889516e209fc05a8c9d07ea1cec3cd409397822bbc2c48d38811b02ac0eb406d8d361cfc10d85da80832dcc3d28e33049d00de517907d150a06dc53c8cbf029a0a1c0e782170d662062001c003003332cc13e4003803a01040018a29128e00644fe862f166e238446f8b71165629547f68e3f006e192409b8a3318163ac42db846f193a0dec4f68d0f07ca063c0cc80490c12010e0d6803d815a0a7201bc0e9046d006600189471452007425e83df007a072409b83a70e3e03e45198a1711c2237c4748bdf0b6e2cac52a8b6b05ea0bec17e8d371a1e36b44f684b50aba00dc00c83e504fe271c888881d0c1202c47968315048609043e8403d8006251c5148041003a12f44ed817f033e3f4c4708b7116563fb471f8925093220e401c8dd48007010400e803d0006468c0368bdf0d1e010c07c406d93ca45b40bb4003812600f4020801d0c920404036808d0d8a01d43478b0b0442000c0f3815680071c7c0bc88e116b6000c5958f8b149202d44f0407580ea1c22046c01d00da03e438f8bdf02f2238446f8b5b05ea0bec17e800316e22cac3b78aef14aa27a43178c9d1f162a44115809108ba066409483e480db12f41ef83a7011a1c7c4708b2b1fda23a444a88df17822dc407c84d317be292417e892313c227a40368f8b0b6e2f942ef80b107c9024e01e80410bea024c49b89e50072292406bc8f711fa20243c5830b0395024e01e801d0bea12f408080a701260e9c083871d04ea238447388df11d22f7c2ae855f16e22dcc59d8aef112a0bd417d90b513920f940cf8de11dd631d446287e307ea0b0439b40938e3e2384595809314921cf449189e10aba02d2053c68f01f21b143428683014e191c6cd8af50321029e34287050e16092413d40438d8a41d4077822102ad00f6020801d007a010c49b864904f2029c1d3806917be1c7c17d82fd11c2237c5958aef14aa1cf471b81f10a8e157407583f301ae2892053c937064e17d4507916d11561c7c01c88e111be23a45ad8bdf16562bbc52a8bc120b622540538dcf05f61cf45c881f101e6157407b847b1ff5010e01e804100861c7c32488e111be2cac5b98aef14aa3fb47c58e3f1c6e07c456c83e50b0e15f407dcc7b0e95010e193871f02f2238446f88e916562bbc52a8bc1112a3fb401c873d0e7e151c17e8f8b07ca0fcc71b81f10e6e161c06b857d16a61d2c182847b1ff6284c0a086a11616061c08a804281d30504067c1b9161502ee0cc80c0807b007402084bd007a274c01c80cf020e18d41d38937141e45b4455871f17be238446f88e905f60bf45958b7315de2f0444a873d03ba157405d83e509de218425a87b31e7202f440a8b7708f6037c27a40cf80720c9c25e871d04ea238446f85470aba157c5958aef14aa1cfc17d80cf01d6289485380e58e3a2384595873f05f6237c577876f04ea157c2ae8937045605941dc84350bc9033e49b84ef0f6612fc40183e50e3a23a444a88df15de239c59d88e116e6283c8b681dd04ca02ec43084b50326)) (q (ReplayFast.packedGroup 6 0x3b42fa8003007204140858dcd0771005e0768153048e025408584bd016616d4312801700120414008920319da2414481855d0abe2274595876f1fda2a7c1f28057016220ec66440178b6a03b40a98247021612f4024869b0d32174c00b89051206202465e8b2b1c7e13bc3d98d0f051612c46ab8fbf0089005e3a78305002e0bf42af8ba08067000400a80ed02a6091c04a810b003a00cc2fa80030072041409d804f11ee23c444e8aef193a07743a581990d6e373446885e7096606ca027c095003a03b42fa800300720414837813b02163e2c71f83e5009e2414481889d193a0664052404f812a3e2c00e80ed0bea000c01c810520de042c71f804380da0f9201cc667008623c4577874f060a01142a684b10119000e2fa809502161a3c004869100721b142a684b10d06106c295888910ce21945e2890311f607743a58e3f0006231c78486c08067042c05985b50066012408280112406240c595804e8093010c4788aef0e9e0c1403b804480871cf47018547000900ce2da8009006623c4577874f060a011425888d080671a6434d86910b6a042c71f83e50fea014c1018033120a240c42c8861033205ea019cb071b9a161a00bc6990d360f9458381dd0b0e051c0229079009100560008095003a005400b82350219005e000801d012a005401980b3048e188403080690276041408583a701ea005c2a685731c06253c6a6847911ee1ae435b84b9096e204c4488903101224a409e8199050e0bec3cd401781ea042c03188f711e223ec44e8809197a216457789290086024404182fb002d024671980d90a1a0762041c0fb07ca15f403c40438aba0e1424e85df08a2063c0cc8369008501e619690ed0b0d018e271810b097a3fb47c58dad1c7e151c1f2806300da2414481889d101221642ef828b01520d4c3eb406d9c6e0ee43a5874d0afa0472034c6210471018604a80091b7208d4034810c8067188412384bd0bea16d4312862701ea0434472803300120414008894f00c223dc47c88f1113a0cfc5778db3153e2c1c70489a1132215fc2ef81a101750186271810b1fda3e2c71f84bf00ae0fcc3fc8843050624144818cb90ede36cc54f823f159611cc1b183bc806703642da810b0cce00cc00c8e03129e11e447b86bb0d7a17ec4098903101224a414e858d0bce031c0ca87f703321ea41438211040500ce33386250216174c00c803311ee23c44048aef20da0122019c5730a9a042c34c869b0b6a38fc00180330092240c484889500c201ec036885880c3042c06589148093000c2b9854d0d321a6c58381dd019601e42f3888f22c100ce4498905160e077403040158002091c04a801d002a02cc0198009020a04ec00080950216007404188f711e2227465e8aef1bc232745f2810d031e066449488d106be010c2b9894f0972077435b813c8087192427184bd074e003c02180488107000404a906f021600747c58dad1c7e380c02b854710ae018c64e8899113a2bbc45b845d11a21d2c54f857d06d21082031c18f033e043432483a70092070412d82270452021c08b91548067000400e8095002a02cc1238db9003215342b980631c0611e447b88f1120600cc44e80f501661b14333810b0e9e023438a85db0106067c08c810d202e2c2c84d408d90621e840a4852c8107227462f85db093206643ce885880c715343628db9012a1a3c034809b021a067c03182ef1741018e03188fe80d309e43248068802b091c08585f50b6a00540048105002241bc02788f711f223c444e8cb9067e2bbc35385db153e36cc67c82a50e95013e4a7906f0b6a3e2c6d68e3f0a8e12fc1f987f9004615b42be857f0452179c20d8f0f153e090c6c388ba804738248518903047e48f200ac2470b6a12f433380190ae6013c23c8e03129e224448188f70d761af43a7889d0066176c2ec8199002a380c4788831021610fc1bf88dd004612e40a4813c809f091c3338699009e23dc47888fb19722bbc44a8cf9002b38dc00a8459122901e657780030815013e34c869b0a9a199c123810b1c7e000c00a84990ae616d40278891114e240c6308cf900c31d3c06591010bcd013e41c85b516e20c74687838b22421e7200cc045015610540fd804e80071a6c1e540018002006401380f90006468c5ef40038002006401380f9000645a40128061141e01de258885911ee380a030c02f003100160558045038a001200cc0010032468c4f28a2900ee27944818ba3061642e200cc0011452000c5118937003a00648b68a0f0e3e22ac47088df22f21ac4595886715de1d3c18280450962065a022c067015607ac103808700d607dc11080048033000451480030032188480282790e3e016c0008a290006288c00e80190c4240146aa88e50e3e237c5778b0711c229544df862b09c624dc03080450e2a17dc48b848d053901865148a2311be2bbc58388e1165638fc3b789371a26289426980f90e961d3401a8a950afe09442f240458002000c511801d097a2cac5b98d0f00c2078c611804480c31f341188252808b237c5778a55160e122c49485e70a521f7478881a3051602a40224019800228a40018a23126e1c7447088df11d22cac57788951c7e00647018b891de2255c2248914803300045148003003202ac043806101d500665148d13144a03e4743857f01c9000600c800080db) (ReplayFast.packedGroup 6 0x403180f50c5a0c9c08585c70cce00642b9854d00d22414481890912ee32f465c8b2b10ce11e444a8a791c7e2e240cb83130622255c38a8449213e09da011c1c90166091c08585c7007a03b40a9832b020a002400892030b7a24144818cb916561dbc71f8035152a000c33983f30fea22cc11f802315960edc31d403d8166042c25e84e30656041400480110b7a253c0298905120632f442c8b2b0ede38fc01a8a95000619cc33880570fea0da411f803d0fa9014e4a785bd160e38dc4d08079062214a400188f711f2202442c833f1e2219cc060820f05f60a1a001ce3f006a000a024c8e111be2cac57780439c7e010a007c001003a003c0248a2f128e27b44ed82f5013e18ac01f88e111ce237c2a3855f0aba2cac5b98a8b178229243478053142e019c51991510f2a01b44fe83b7049a0b742c381b10af62184613406d8742194c78c84e1031e02bc142406793da29244a385c70cce308c4ab405393da23845958a4911be29544738a8b16e628bc4ed862b05ea00fc2a389470b8e3dd44fe807f01e20abc0c98957049a01ca024c00f0002012438f88df15de00a4029830b1a8d00a608080288093003c000871f0202237c577802900c6237c57788e116562d6c8738179006648fc03a88e1165600d446f8aef11ce2a2c2de86b1134218a430291911c7e2a54121877e8067494445489e8805300a435780330e95003e00e8001001e1c7c0338a2f142e276c0368037009101b64a3869f1ad207a44fe4067803a003c0228001064e1c7c46f8aef00ce351c38f88df15de239c545806f160e01b410281791c6e053c0c58a1280df23845958e3f11d2225446f8bc115de239c59d893b22d627dc5088a2b13aa07747418a9502ca18d41f283f30126051c0a688610ffe16c427a819307d23e82036c9d72406273a033c69f00da001403381e5044201aa022c001003a00de32980fc801f138c193801d097a00040378a2f128e276c31580630e3a27f447088e711be23a45958b7316762a2c52a88951c7e01dc51985bd049a4544542803710de064c02287a5076202b40074077945e18ac38e88e1165638fc474889511be29544738bdb128e171c33380191c062e244ab8a850892113474180c5036a0fb42b689c7075a1434282406f803a01bc38f88e111be01dc5958aef02f21a3c71f807517be1cf458382fb0aba38dc245895e80ef0004193806f11c2239c46f8b2b16e62cec5778e3f02f201d45838e370916161c04382e1053e2efc17d8621031e20641f2846f157a275a03ace3f1456010e54a8035008501be00c8001161201b62b980698d3e1d2c3578edf034e0a5a031c6532031018634787ae80a704944f4404f8d3e11aa024c71f11be29544738a8b02f228bc51989fd142e16f431483b714764814126860b096a12cc0dd8879076a1b8c3838dd0803b0004653801c808b380c2a6814304dd00e608a8221013900760008655002f1c7c4708b73165600042f485ef0d1e063c39e85470101005628689651e9d000e54a83e48003000400180250a9a0254085801d097a009c004813b09a6353447e84b1097212dc3c580ed005e042408d893d1742067c0d081990f3a182440087ad0222227a001c01500060404000811b048e025400e8017009e00740008095048e000c0808015002e042401c8109048e0be4080811b09c6011452488f711fa202465e878b179215f408f825702b206744088712808b1a3c0048db90089005e08d8017120a240c4048b2b051a1cfa01cc1531791005e08482f901662c1c31285b5023612f400b8a4911ee227401c810500223bc44d08a9d15360c344c885e70bbe1fdc0d08199040100e60198bc90211005e08580090ba6005c2b685730156089c2a38ba0802b000c0808001023604241238095021600e40a980ed002a02cc024804f92062cac0a8873f020a1a3c3628045035e029a024c0ed048e047c5c840158b6a2f244828903121632e4595878b1aea005415d85e7061a1af48258eec8073000c08080010236091c01c80491206013a024c095165605440248104809f00040018101007204241238095003a012400481050276292483788fd0f162f242b68ce501ea086408f8266809304240858db9008a1a3c771810d0c9207347e640458d8a41d434180751b36059a01cc001023604241238095003a02cc01c8009020a00440508a490efa41bc54e8a9b11ee23c40cc8cb915de33e43c08e088073046c084810b097a00e448289031216202465e8b2b0f163fb47c58e3f09de1ecc08f82571022021201cc109048e2c1c17c80391dc629243be88f711fa068465c878b19f2161c3fe8263023e2f6201cc109048e042c00b80338ada15cc010c0ab02e1005e34c869b0d1e0be458387510e9601bc0b685e70d5e0f9400a808f11fa125c3c582e2802b3fb47c58e3f07e5000e0198001002a03b40a98247012a042c00e84bd002e17d40018039020a04ec0108905120622744048bc516563fb47c58e3f00ae13bc1f2883b0f6602c42ef8d0f1a6e0a2c6ab838b07c636c2010c001003a091c00a815301da00cc00b85f5000600e409d8105012a042c25e81dd0e961adc02288f711f22274404833f1b9a216422d80790b1a161403e84b3096a1eb442b87f90c26066401085df050e21d417d82fd0cee355c11f8816808b091c0a9874b003a))) (q (q (ReplayFast.packedGroup 6 0x1631586291395000e0078247002215342b9800319fa0422001c011001e001406d82470006000400b801f0025005e007800501b60044123810b0002000c31e827900261a7c01e4013895615cc0828009129e017c33788dc800b003c12380110a9a042c00080030bea171c00b82470ae6001400f81050012253c357800708b603b2002c22f0ae609e401880ed000a0414004845b129d004600782470216000c2fa80010b8e004406d85590026005e08480d7183d004e007801101b615641238001000618f41938013003e2d8400480ed02a644e4254913311ee23c447d8871178a2bbc44a905d185a16240ee8e9700a9004e06d85590216000431e85c7002e002489c88f711f621c444a801901da30fc899836721050046007824702160004001863d0042042408f8919031e3afc2f780391551003e008800f00262b0c4f64013800600442fa854d0e3e238468d80228023003c0088029006d0046009800f0002000c31e822f003e00a44ed89ed13fa18d417a8fdf002200d2014c0010006004c00f800f0e3e238446f8b5b16562bbc0bc80430065004e0078029006e00a400780030e3e000431e85c700261c7c4708b2b1c7e2d6c46f825f02f215644a6825480272f5c4cc825b0026045c113816f0a8e115c2b5811911c22cac39e8741043e05e45ad8161005a01240194029801e00040018b8303a200a409b89ed05ea2f7c34780391abd00a6000800317060744110822f001e00ac38f88df15de00a405f402b80022e0c0e882210c7a00aa027c79507ca154c39e4035831e2aa2018cb830c7a2f5c195822d02b900664cc825b0031008600180010062007c0104031800208bc5c1863d04f207440028221017e00ae5eb899904b6044c009400f8002000c007801f005618f438f88e116562d8401a8a0b19b628cc5fb8cb50e821cf434a821f0062343a01ac3270e3e00d40bc8048806b281c0978a128057003c00080030e3e2384595801f00420a2470140238a9a23a444a8b6b11be2bbc2b981db0e9607741398eb3169a05940794021845e2dfc0158ba7044202fa00fc5d711da3afa007c001000618f4007871f11c2237c4748b2b14aa2f0444a801f1416336c09b87410e7a0fc417d8a330d1e1a544cc802302c60082011c94717ee285c0a284131a6e0d1a010c0890031007e000871f11d2225446f8aef04f20c9c31e805b002e04b40bc8559060604bc3478999014615b400c8049142500665eb84150026045c0b7822700ca115c2b540178d8a1a7c0be400f84f20004001863d1706074438f88e11656003c09b801100c2380a008c63d0072005a007c71f000208bc5c1863d00b608840028115030e02fc113805d03e9001631e86c5009d000e00080030032003c08582470166043400280db0ab20434059801f020a002400885bd2272347447b88f911e221c465c833f15de3c346d98b0724063824120857f1d9a01c200fc5590216171c00f8905120624244388b2b07e2225489c874105f600d200fc69f064e15640598b071c6e0a04010801f01da084c6314021895615cc3a581dd0d5e1a0c20d81030a560854394401f803e0084138825a801f000c0078023006f336c69789ec804700042e380030046003e00c80030002171c193800f145e282c4a38cdb13b61c7c31590af11c2239c4748275007e2bdc59d8a8b112a087c01a8a3308de1e948a8879507e61ddc3b087ff1f79003e0018019006e1c7c000830311c22cac2ac8741043e2bdc5dc88e9112a171c71f8035064e171c0074037864e24ac50289cd0c561c7447088e711be23a45958b3b15de295444a8e3f160e1d5c24590a701e20a742c383e510321f2c2ae81d304ea44b407181748033000c00c824701b6156401b810901160024008811f1a3900de06d85590166000401b8105001200442de91391a3a253c47b88f911e20cfc57786730ce22c1c7048241083615b42bf85e702de08a44298115106e3b34035843b084100de13c8559021619542e3869f007a00dc076815307b2084c3a5403d807a002c481403d8ae615643a580a30d5e092c44840378d3e007e01081fb04b6094c20a86cb04b9006600180010b8e00645178a0b128e336c38f8ee51a5e238446f88e915ee2cac3b783f114aa225439e8741043e00d451985bd0f2a1b6c3d2881d10a21ddc00f84ad03760a6414e814d062a01ec35a90f8806b199c4ab8449089a16ac263856d0956008200cc001000600642e3802380461c7c00085c70606238459585590e82087c57b8bb907e200b4024840c805b23a444a86670306255c0558449030216aa011c71f11c22dcc595892b13be05848ad8e3f05ea00b42ae8e4512ad0066001812d000219542e3871f11d2225446f8aef11c22cac13c832700b644e42ac868f014615b4010800f91c22cac89c85590e82087c46f8aef11d22254759827315ee2ee41f8807500922ee42ac8957089a44b424584cf01721ca2001c001001e042c12380b3004604340018005821206dc1064003801e0004011810d0166091c00180ed02a600140828011240616f4482803719720612002c10d0d3e01a46b4890501ea2f1465c8f730c5a3e5c00286af044203ba001c10d0166042c000806301ea18b400c8105001200442de8035120a240c65c8b2b0ede464454a80030fa619ca01ac4e3021612f40294019821a) (ReplayFast.packedGroup 4 0x2cac5458a55000a2ba44f340059656380c2aa87950d2a1a5c002801f240a01040dd8def053a1acc06440158ca6142410e83a11eea04e420c84a50465003600a800b0006009c012800d002e006417a802102c62812010c5bd047a27342a6862b007d003600a80dd0016000c0138025000212f40068011003e2b0c4f3401f800a45dc4708b2b16e6380c2aa8ad90db61e943d8879d1aae06ac79c89c880231534008400d8ca6003200ac00b0006009400a801b958600660b189de802f058c5034015800219546538014802334bc4f4400d87420052005c003000200440058cd5004a153407684b1004e002408285c7016616f43d2812310b221ec329888911ee326c070874301b2107417d804d0019002e0018cd50002171c0018025004e00440098019064e1d1c00d81a5002e002c5024017802e058c098401b800600940d2812d0017154400540198006335400085c700060094013801100260c9c3a380450032006c347805880371da40614019803227544fb8a11001e351200cc005002f1c84474889511be29544738a8b11c22cac2de854d08de2e240bc85550cb60fcc4e7881f240a050c18a8a78802724fc509854d0ade12c438f88e116b62cac43384791b9e2e24295844312ad00460178002801f15bc122400b8e3e32d4470801b0015)) (q (ReplayFast.packedGroup 3 0x15340b988fb11fa036c05780b717420ad444a878b043a0ce461c80f5047636442d6849d065d00360018027000a041405985bd0016046c0048025000208f449e80db015e012a002c00b0006000400286cd035214ec0d683ad001a1c7c46f8bc114aa009414c83050ec615b47148ac313c1003600280078002000c3668006800b002c0018027004a0004002800d01ba2b0c068400d8e3e238459580250b8e004c70185550d2e1a540bc8163009e13bc3d9800d09721e940078a10801b3a545b98609017a104c0d5861c800b002c0018025003600340058003004e009400084bd003a011c00a80110e3e05e447088e711be) (ReplayFast.packedGroup 2 0xec00180250002002c002810900121b3429d83ad000e01440764007800e0026002800b0236000c0138009020a009405985bd001a03b425888d111e21cfa006c003004e001408280b30b7a002c00480250002003406c811b0212042c701823d127a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h27 h44 h48 h56 h58 h59 h61 h62 h64 h89 h93 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u91 := (R u27 Z1322 27)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4114,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1834,Z2610⟩,⟨⟨(R u71 Z302 71),Z3722,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1283 26),(R u71 Z1988 71),Z2742⟩,⟨⟨Z572,Z3881,Z572,Z572⟩,(R u93 Z1510 93),(R (R Z2219 u105 105) u123 123),(R u120 Z2901 120)⟩,⟨⟨(R Z789 u112 112),Z3978,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1701,Z2393,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3610,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),Z2647⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3782,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1375,(R u120 Z2040 120),(R u120 Z2782 120)⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u93 Z1575 93),(R Z2272 u112 112),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u26 Z863 26),Z4002,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1733,(R Z2433 u112 112),Z3382⟩⟩,⟨⟨⟨Z163,Z3645,Z163,Z163⟩,(R u7 Z1124 7),(R u6 Z1914 6),Z2676⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3816,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R u26 Z1391 26),Z2124,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z688 7),Z3930,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1628,(R (R Z2325 u105 105) u125 125),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z931,Z4026,Z931,Z931⟩,Z1772,(R u57 Z2503 57),Z3437⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3696,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1168,(R u70 Z1949 70),(R u120 Z2692 120)⟩,⟨⟨Z529,Z3859,Z529,Z529⟩,(R u93 (R u89 Z1460 89) 93),(R (R Z2168 u105 105) u122 122),Z2849⟩,⟨⟨(R u71 Z729 71),Z3956,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1650 1),(R u62 Z2346 62),(R Z3262 u123 123)⟩,⟨⟨Z984,Z4092,Z984,Z984⟩,Z1800,(R Z2567 u58 58),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1045 93),Z4120,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1839,Z2617⟩,⟨⟨(R u71 Z310 71),Z3737,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨Z577,Z3885,Z577,Z577⟩,(R u27 Z1540 27),Z2251,(R u120 Z2906 120)⟩,⟨⟨(R u1 Z802 1),Z3982,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1710,Z2401,Z3337⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u70 Z1095 70),Z4152,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,Z2655⟩,⟨⟨(R u1 Z377 1),Z3787,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u27 (R u26 Z1379 26) 27),(R u57 Z2067 57),(R u120 Z2791 120)⟩,⟨⟨(R u6 Z651 6),Z3916,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1588,Z2278,Z3096⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z4006,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1744,(R u48 Z2450 48),Z3388⟩⟩,⟨⟨⟨Z189,Z3654,Z189,Z189⟩,(R u71 Z1139 71),(R u6 Z1921 6),(R u120 Z2680 120)⟩,⟨⟨(R u27 Z480 27),Z3823,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1395,(R (R Z2140 u44 44) u58 58),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z700 7),Z3938,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1632,(R u48 Z2330 48),Z3231⟩,⟨⟨Z951,Z4035,Z951,Z951⟩,Z1777,Z2542,Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3703,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,Z1958,Z2701⟩,⟨⟨(R Z551 u44 44),Z3863,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u93 Z1468 93),Z2185,(R u120 Z2887 120)⟩,⟨⟨Z739,Z3960,Z739,Z739⟩,(R u1 Z1658 1),(R (R Z2379 u112 112) u126 126),(R u120 Z3299 120)⟩,⟨⟨Z992,Z4097,Z992,Z992⟩,Z1806,(R (R Z2588 u113 113) u122 122),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1065 6),Z4126,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1847,Z2630⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3759,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u27 Z1328 27),(R u71 Z2003 71),(R u62 Z2758 62)⟩,⟨⟨(R u93 Z609 93),Z3897,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u27 Z1552 27),Z2258,(R u120 Z2910 120)⟩,⟨⟨Z846,Z3992,Z846,Z846⟩,Z1720,Z2422,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1102 70),Z4159,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,Z2662⟩,⟨⟨(R u26 Z424 26),Z3793,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u27 Z1383 27),(R u57 Z2076 57),Z2817⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1599,(R Z2301 u61 61),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z902,Z4014,Z902,Z902⟩,Z1749,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3415⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3661,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z1926,(R u120 Z2684 120)⟩,⟨⟨(R u27 Z493 27),Z3833,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1421,Z2154,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z706 7),Z3942,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1636,(R u62 Z2335 62),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z975,Z4039,Z975,Z975⟩,Z1784,Z2551,Z3477⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3710,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u120 Z1198 120),(R u7 Z1968 7),(R Z2721 u61 61)⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,(R u26 Z1492 26),(R (R Z2193 u44 44) u59 59),(R u120 Z2892 120)⟩,⟨⟨(R u48 Z755 48),Z3966,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u65 Z1673 65),(R u48 Z2384 48),Z3318⟩,⟨⟨Z999,Z4103,Z999,Z999⟩,(R Z1823 u44 44),(R (R Z2592 u113 113) u122 122),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3578,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1851,(R Z2643 u113 113)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3775,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u48 Z2013 48),(R u62 Z2770 62)⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,(R u93 Z1563 93),Z2265,Z3052⟩,⟨⟨(R u26 Z854 26),Z3996,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1725,(R Z2429 u112 112),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),(R Z1902 u69 69),(R Z2672 u56 56)⟩,⟨⟨(R u26 Z437 26),Z3803,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u26 Z1387 26),(R u57 Z2083 57),Z2821⟩,⟨⟨(R u70 Z677 70),Z3926,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1613 u64 64),Z2311,(R Z3104 u122 122)⟩,⟨⟨(R u27 Z909 27),Z4021,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1760,(R u57 Z2496 57),Z3427⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3677,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u70 Z1941 70),Z2688⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3840,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R (R Z1425 u90 90) u91 91),(R (R Z2164 u105 105) u122 122),Z2844⟩,⟨⟨(R u71 Z721 71),Z3946,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1640,(R u62 (R u48 Z2341 48) 62),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z979,Z4045,Z979,Z979⟩,Z1795,(R Z2562 u58 58),Z3486⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u120 Z1207 120),(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨Z566,Z3877,Z566,Z566⟩,(R u62 Z1497 62),Z2203,(R u120 Z2897 120)⟩,⟨⟨Z768,Z3970,Z768,Z768⟩,Z1695,(R u48 Z2388 48),Z3323⟩,⟨⟨Z1003,Z4108,Z1003,Z1003⟩,Z1828,Z2600,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4116,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1836,Z2613⟩,⟨⟨(R u71 Z303 71),Z3724,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u26 Z1286 26),(R u71 Z1991 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z574,Z3882,Z574,Z574⟩,(R (R Z1533 u90 90) u126 126),(R (R Z2220 u105 105) u123 123),(R u120 Z2902 120)⟩,⟨⟨(R Z791 u112 112),Z3979,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1704,Z2394,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3611,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1089 70),Z4147,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),Z2649⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3783,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 (R u26 Z1376 26) 27),(R u120 Z2043 120),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z647 6),Z3913,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u93 Z1576 93),(R Z2274 u112 112),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z868,Z4003,Z868,Z868⟩,Z1736,(R u48 Z2437 48),Z3384⟩⟩,⟨⟨⟨Z164,Z3651,Z164,Z164⟩,(R u7 Z1127 7),(R u6 Z1915 6),Z2677⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3817,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,Z1392,Z2126,(R Z2830 u56 56)⟩,⟨⟨(R u7 Z691 7),Z3933,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1629,(R (R Z2327 u105 105) u125 125),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4027,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1773,(R u57 Z2505 57),Z3439⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3697,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1186 u56 56),(R u70 Z1950 70),Z2693⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,(R u93 Z1462 93),Z2170,Z2850⟩,⟨⟨(R u71 Z730 71),Z3957,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1653 1),(R u62 Z2348 62),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z985,Z4093,Z985,Z985⟩,Z1802,Z2579,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4122,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1840,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z311 71),Z3739,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R u71 Z1999 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z578,Z3886,Z578,Z578⟩,(R u27 Z1541 27),Z2252,(R u120 Z2907 120)⟩,⟨⟨(R u1 Z804 1),Z3989,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1715,Z2419,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1097 70),Z4153,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,Z2656⟩,⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1380 27),(R u57 Z2070 57),(R u120 Z2792 120)⟩,⟨⟨(R u6 Z653 6),Z3917,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1590,(R Z2297 u61 61),Z3097⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z4009,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1745,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3390⟩⟩,⟨⟨⟨Z190,Z3656,Z190,Z190⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2681⟩,⟨⟨Z481,Z3824,Z481,Z481⟩,Z1418,(R (R Z2141 u44 44) u58 58),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z701 7),Z3939,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1633,(R u48 Z2331 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z952,Z4036,Z952,Z952⟩,Z1778,Z2545,Z3469⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3706,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u120 Z1193 120),(R u7 Z1962 7),Z2703⟩,⟨⟨(R Z552 u44 44),Z3864,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u93 (R u89 Z1471 89) 93),Z2188,(R u120 Z2888 120)⟩,⟨⟨(R u48 Z746 48),Z3961,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u1 Z1659 1),(R (R Z2381 u112 112) u126 126),(R u120 Z3308 120)⟩,⟨⟨Z993,Z4099,Z993,Z993⟩,Z1811,(R (R Z2589 u113 113) u122 122),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1848,Z2639⟩,⟨⟨Z315,Z3760,Z315,Z315⟩,(R u27 Z1330 27),(R u71 Z2004 71),Z2760⟩,⟨⟨Z610,Z3898,Z610,Z610⟩,(R u27 Z1553 27),Z2259,(R u120 Z2911 120)⟩,⟨⟨(R u26 Z847 26),Z3993,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1721,Z2424,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3629,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1103 70),Z4161,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,Z2663⟩,⟨⟨Z428,Z3794,Z428,Z428⟩,(R u27 Z1384 27),(R u57 Z2078 57),Z2818⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1609 u64 64),(R Z2302 u61 61),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u27 Z903 27),Z4015,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1751,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3417⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R u70 Z1935 70),(R u120 Z2685 120)⟩,⟨⟨Z496,Z3835,Z496,Z496⟩,(R (R Z1422 u90 90) u91 91),Z2156,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1637,(R u62 Z2337 62),Z3245⟩,⟨⟨Z976,Z4041,Z976,Z976⟩,Z1786,Z2554,Z3479⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3712,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1200,(R u7 Z1971 7),(R Z2722 u61 61)⟩,⟨⟨Z560,Z3874,Z560,Z560⟩,(R u26 Z1493 26),(R (R Z2194 u44 44) u59 59),(R u120 Z2893 120)⟩,⟨⟨(R u48 Z758 48),Z3967,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u65 Z1679 65),(R u48 Z2385 48),Z3319⟩,⟨⟨Z1000,Z4104,Z1000,Z1000⟩,(R Z1824 u44 44),(R Z2593 u122 122),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3579,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1074 6),Z4134,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1852,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3776,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u48 Z2016 48),(R u62 Z2771 62)⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u93 Z1564 93),Z2269,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z856 26),Z3997,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1727,(R Z2430 u112 112),Z3376⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,(R u7 Z1118 7),Z1905,(R Z2673 u56 56)⟩,⟨⟨(R u26 Z440 26),Z3805,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u26 Z1388 26),Z2086,Z2823⟩,⟨⟨(R u70 Z679 70),Z3927,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1620,Z2317,(R u62 Z3178 62)⟩,⟨⟨(R u27 Z913 27),Z4022,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1763,(R u57 Z2497 57),Z3432⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3683,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R u70 Z1944 70),Z2689⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3841,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,(R u93 (R u89 Z1455 89) 93),(R Z2165 u105 105),Z2845⟩,⟨⟨(R u71 Z723 71),Z3953,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1644 1),(R u48 Z2342 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z980,Z4047,Z980,Z980⟩,Z1797,(R Z2563 u58 58),Z3488⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3718,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1210,(R u7 Z1977 7),Z2729⟩,⟨⟨Z568,Z3878,Z568,Z568⟩,(R u62 (R u26 Z1499 26) 62),Z2205,(R u120 Z2898 120)⟩,⟨⟨Z771,Z3973,Z771,Z771⟩,Z1696,(R u48 Z2389 48),Z3325⟩,⟨⟨Z1004,Z4110,Z1004,Z1004⟩,Z1830,Z2601,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1032 93),Z4117,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1837,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z308 71),Z3733,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u26 (R Z1290 u25 25) 26),(R u71 Z1993 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z575,Z3883,Z575,Z575⟩,Z1534,(R Z2221 u123 123),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z795 1),Z3980,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1705,Z2396,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3613,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1091 70),Z4148,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1876 u5 5),Z2650⟩,⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u27 (R u26 Z1377 26) 27),(R u120 Z2049 120),Z2785⟩,⟨⟨(R u6 Z648 6),Z3914,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1585 u91 91),(R Z2275 u112 112),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z884,Z4004,Z884,Z884⟩,Z1741,(R u48 Z2439 48),Z3385⟩⟩,⟨⟨⟨Z187,Z3652,Z187,Z187⟩,(R u7 Z1129 7),(R u6 Z1918 6),(R u120 Z2678 120)⟩,⟨⟨Z474,Z3818,Z474,Z474⟩,Z1393,Z2135,(R u120 Z2833 120)⟩,⟨⟨(R u7 Z694 7),Z3934,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1630,(R (R Z2328 u105 105) u125 125),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z4029,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1774,(R u57 Z2506 57),Z3441⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3699,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1187 u56 56),(R u70 Z1951 70),Z2697⟩,⟨⟨Z538,Z3861,Z538,Z538⟩,(R u93 (R u89 Z1465 89) 93),Z2181,Z2858⟩,⟨⟨(R u71 Z732 71),Z3958,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1655 1),Z2360,(R u120 Z3295 120)⟩,⟨⟨Z986,Z4095,Z986,Z986⟩,Z1803,Z2583,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,Z1841,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z579,Z3895,Z579,Z579⟩,Z1543,Z2253,(R u120 Z2908 120)⟩,⟨⟨(R Z814 u25 25),Z3990,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1716,Z2420,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3618,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1099 70),Z4155,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1889,Z2657⟩,⟨⟨(R u1 Z383 1),Z3791,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u27 Z1381 27),(R u57 Z2072 57),(R Z2804 u126 126)⟩,⟨⟨(R u70 Z661 70),Z3918,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1593,(R Z2299 u61 61),Z3098⟩,⟨⟨Z898,Z4010,Z898,Z898⟩,Z1746,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3412⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3658,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2682⟩,⟨⟨(R u27 Z484 27),Z3825,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1419,(R Z2142 u58 58),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z703 7),Z3940,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1634,(R u62 (R u48 Z2332 48) 62),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z972,Z4037,Z972,Z972⟩,Z1780,Z2547,Z3470⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3707,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1194,(R u7 Z1965 7),Z2706⟩,⟨⟨(R Z553 u44 44),Z3866,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u93 Z1478 93) u125 125),(R (R Z2191 u44 44) u59 59),(R u120 Z2889 120)⟩,⟨⟨(R u48 Z749 48),Z3962,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1661,Z2382,(R (R Z3313 u112 112) u126 126)⟩,⟨⟨Z995,Z4101,Z995,Z995⟩,(R Z1820 u44 44),(R Z2590 u113 113),Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3575,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1849,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3762,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u27 Z1339 27),Z2005,(R u62 Z2761 62)⟩,⟨⟨(R u93 Z616 93),Z3900,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1558 u29 29),Z2263,(R u57 Z2926 57)⟩,⟨⟨Z849,Z3994,Z849,Z849⟩,Z1722,Z2425,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4166,Z1105,Z1105⟩,(R Z1900 u69 69),Z2667⟩,⟨⟨(R u26 Z431 26),Z3795,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u27 Z1385 27),(R u57 Z2080 57),Z2819⟩,⟨⟨(R u70 Z674 70),Z3922,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1610 u64 64),Z2304,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z905,Z4019,Z905,Z905⟩,Z1752,(R u57 Z2490 57),Z3424⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3666,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1152 71),(R u70 Z1938 70),(R u120 Z2686 120)⟩,⟨⟨Z507,Z3837,Z507,Z507⟩,(R (R Z1423 u90 90) u91 91),Z2158,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1638,(R u62 Z2339 62),Z3247⟩,⟨⟨Z977,Z4042,Z977,Z977⟩,Z1789,Z2557,Z3481⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3713,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u120 Z1202 120),(R u7 Z1973 7),(R Z2724 u61 61)⟩,⟨⟨Z561,Z3875,Z561,Z561⟩,(R u62 (R u26 Z1494 26) 62),(R (R Z2195 u44 44) u59 59),(R u120 Z2894 120)⟩,⟨⟨Z760,Z3968,Z760,Z760⟩,(R (R Z1687 u105 105) u113 113),(R u48 Z2386 48),Z3320⟩,⟨⟨Z1001,Z4106,Z1001,Z1001⟩,(R Z1825 u44 44),Z2594,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3606,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1076 6),Z4135,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1860,(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3778,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u48 Z2022 48),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1569,(R Z2270 u112 112),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z858,Z3998,Z858,Z858⟩,Z1730,(R Z2431 u112 112),Z3378⟩⟩,⟨⟨⟨Z161,Z3642,Z161,Z161⟩,(R u7 Z1120 7),(R u6 Z1909 6),(R u120 Z2674 120)⟩,⟨⟨Z443,Z3806,Z443,Z443⟩,(R u26 Z1389 26),Z2117,Z2824⟩,⟨⟨Z682,Z3928,Z682,Z682⟩,Z1622,(R (R Z2323 u105 105) u125 125),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u27 Z916 27),Z4023,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1768,(R u57 Z2499 57),Z3433⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3689,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,(R u70 Z1946 70),(R u120 Z2690 120)⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,(R u93 Z1457 93),(R (R Z2166 u105 105) u122 122),Z2846⟩,⟨⟨(R u71 Z726 71),Z3954,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1647 1),(R u62 (R u48 Z2343 48) 62),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z981,Z4090,Z981,Z981⟩,Z1798,(R Z2565 u58 58),Z3489⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u26 Z1280 26),(R u7 Z1978 7),Z2730⟩,⟨⟨Z569,Z3879,Z569,Z569⟩,(R u62 (R u26 Z1500 26) 62),Z2214,(R u120 Z2899 120)⟩,⟨⟨Z777,Z3974,Z777,Z777⟩,Z1698,(R u48 Z2390 48),Z3326⟩,⟨⟨Z1011,Z4112,Z1011,Z1011⟩,Z1832,Z2604,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1039 93),Z4118,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1838,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z309 71),Z3735,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R u71 Z1994 71),(R Z2749 u113 113)⟩,⟨⟨Z576,Z3884,Z576,Z576⟩,(R u27 Z1539 27),(R (R Z2222 u105 105) u123 123),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z798 1),Z3981,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1707,Z2399,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3614,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,Z2651⟩,⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u27 (R u26 Z1378 26) 27),(R Z2059 u112 112),Z2786⟩,⟨⟨(R u6 Z650 6),Z3915,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1587,Z2276,Z3095⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4005,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1742,(R u48 Z2444 48),Z3386⟩⟩,⟨⟨⟨Z188,Z3653,Z188,Z188⟩,(R u7 Z1130 7),(R u6 Z1920 6),(R u120 Z2679 120)⟩,⟨⟨(R u27 Z477 27),Z3820,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1394,(R (R Z2138 u44 44) u58 58),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z695 7),Z3937,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1631,Z2329,Z3211⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4031,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1775,Z2541,Z3443⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3701,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,Z1952,Z2700⟩,⟨⟨(R Z550 u44 44),Z3862,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u93 (R u89 Z1466 89) 93),Z2183,(R u120 Z2886 120)⟩,⟨⟨Z735,Z3959,Z735,Z735⟩,(R u1 Z1656 1),Z2362,Z3297⟩,⟨⟨Z988,Z4096,Z988,Z988⟩,Z1805,Z2586,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3570,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z313 71),Z3758,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u27 Z1327 27),(R u71 Z2002 71),Z2753⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3896,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1544,Z2257,(R u120 Z2909 120)⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,Z1718,Z2421,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3619,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1100 70),Z4157,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1890,Z2661⟩,⟨⟨Z421,Z3792,Z421,Z421⟩,(R u27 Z1382 27),(R u57 Z2074 57),Z2806⟩,⟨⟨(R u70 Z664 70),Z3919,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1595,(R Z2300 u61 61),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u27 Z900 27),Z4013,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1748,(R (R u48 Z2459 48) u64 64),Z3413⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3660,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),(R u6 Z1925 6),Z2683⟩,⟨⟨(R u27 Z490 27),Z3830,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1420,(R (R Z2143 u44 44) u58 58),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z704 7),Z3941,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1635,(R u48 Z2333 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z973,Z4038,Z973,Z973⟩,Z1783,Z2548,Z3472⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3708,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u120 Z1196 120),(R u7 Z1967 7),Z2712⟩,⟨⟨Z555,Z3868,Z555,Z555⟩,Z1481,(R Z2192 u44 44),(R u120 Z2890 120)⟩,⟨⟨(R u48 Z752 48),Z3965,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u65 Z1670 65),(R u48 Z2383 48),Z3317⟩,⟨⟨Z998,Z4102,Z998,Z998⟩,(R Z1821 u44 44),(R (R Z2591 u113 113) u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨(R u6 Z1071 6),Z4131,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1850,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3763,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u27 (R Z1343 u25 25) 27),Z2011,(R u62 Z2762 62)⟩,⟨⟨(R u93 Z622 93),Z3901,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 Z1562 93),Z2264,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u26 Z850 26),Z3995,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1724,Z2427,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R Z1901 u69 69),(R Z2670 u56 56)⟩,⟨⟨(R u26 Z433 26),Z3801,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1386 26),(R u57 Z2081 57),Z2820⟩,⟨⟨(R u70 Z676 70),Z3925,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1612 u64 64),Z2306,(R Z3103 u123 123)⟩,⟨⟨(R u27 Z907 27),Z4020,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1754,(R u57 Z2493 57),Z3425⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R u70 Z1940 70),Z2687⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3839,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R (R Z1424 u90 90) u91 91),Z2161,Z2843⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1639,(R u48 Z2340 48),Z3257⟩,⟨⟨Z978,Z4043,Z978,Z978⟩,Z1794,Z2560,Z3483⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3715,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u120 Z1204 120),(R u7 Z1974 7),(R Z2725 u61 61)⟩,⟨⟨Z563,Z3876,Z563,Z563⟩,(R u62 Z1496 62),(R Z2196 u59 59),(R u120 Z2896 120)⟩,⟨⟨Z766,Z3969,Z766,Z766⟩,Z1693,(R u48 Z2387 48),Z3321⟩,⟨⟨Z1002,Z4107,Z1002,Z1002⟩,Z1826,Z2598,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3608,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1077 6),Z4137,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3780,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u27 Z1347 27) u59 59),(R Z2034 u56 56),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1570,(R Z2271 u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z860 26),Z4001,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1731,(R Z2432 u112 112),Z3380⟩⟩,⟨⟨⟨Z162,Z3644,Z162,Z162⟩,(R u7 Z1122 7),(R u6 Z1912 6),Z2675⟩,⟨⟨Z460,Z3811,Z460,Z460⟩,(R u26 Z1390 26),Z2122,(R Z2828 u56 56)⟩,⟨⟨Z686,Z3929,Z686,Z686⟩,Z1626,(R Z2324 u105 105),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z921,Z4025,Z921,Z921⟩,Z1769,(R u57 Z2502 57),Z3434⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3690,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,(R u70 Z1947 70),(R u120 Z2691 120)⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,(R u93 (R u89 Z1459 89) 93),(R (R Z2167 u105 105) u122 122),Z2847⟩,⟨⟨(R u71 Z727 71),Z3955,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1649 1),(R u62 (R u48 Z2345 48) 62),(R Z3261 u125 125)⟩,⟨⟨Z982,Z4091,Z982,Z982⟩,Z1799,(R Z2566 u58 58),Z3491⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u26 Z1281 26),Z1979,Z2736⟩,⟨⟨Z571,Z3880,Z571,Z571⟩,(R u93 Z1509 93),(R (R Z2217 u105 105) u123 123),(R u120 Z2900 120)⟩,⟨⟨(R Z787 u112 112),Z3977,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1699,(R u48 Z2392 48),Z3327⟩,⟨⟨Z1017,Z4113,Z1017,Z1017⟩,Z1833,Z2607,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
