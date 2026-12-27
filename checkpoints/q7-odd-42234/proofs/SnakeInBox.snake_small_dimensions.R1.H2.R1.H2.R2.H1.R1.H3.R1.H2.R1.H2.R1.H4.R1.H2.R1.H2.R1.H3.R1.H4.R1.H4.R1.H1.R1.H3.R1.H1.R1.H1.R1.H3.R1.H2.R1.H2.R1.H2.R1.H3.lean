import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16040911023) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 122060287959190)) (node (node (lf 385031) (lf 17114800353) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 1135030266232406172)) (node (node (lf 84023517546408279848181766) (lf 3227961) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 16040452267) (lf 1646665) (lf 6913024035)) (node (node (lf 6241624093) (lf 12483338298) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 8707854109071898132676) (lf 15638241481))) (node (node (node (lf 873787397950718084) (lf 1941737) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 15704662122) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 1117012018962432152)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 136352327729216) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 18143619768329) (lf 3227975) (lf 18143619768329) (lf 18143619768329)) (lf 12953460909) (lf 128107668906183) (lf 15638241477)) (node (node (lf 6375612447) (lf 15704563818) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 16040714443) (lf 495455339820105770))) (node (node (node (lf 1237127) (lf 2040025) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 126454038577176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 121510733373595)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 3342687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094107685) (lf 12175328519692063703115) (lf 495452590436827174)) (node (node (lf 14966841503) (lf 12214919222) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 15101206733) (lf 68726792429645))) (node (node (node (lf 630829) (lf 16980484285) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 6510321741)) (node (node (lf 86321931657363) (lf 3277089) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 53332622835744)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913847318) (lf 6241755211) (lf 66527500738633)) (node (node (lf 106113677893785) (lf 15436144742) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 6174687300) (lf 1957999)))) (node (node (node (node (lf 548883) (lf 131407411994831) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 13422960712) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 123709622509769)) (node (node (lf 647215) (lf 17114603713) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 69825498701915)) (node (node (lf 118207768879251) (lf 3309885) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 44535120453641) (lf 1876069)) (node (node (lf 14832345243) (lf 13422862408) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 6376005711) (lf 16712016041))) (node (node (node (lf 303109) (lf 1712305) (lf 303109) (lf 303109)) (node (lf 1026915284114751620) (lf 16912621692) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 34638576148511) (lf 52233044189267)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 119860189937736) (lf 129204361715875) (lf 129204361715875)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 252219172996694024) (lf 3244363) (lf 252219172996694024) (lf 252219172996694024)) (lf 483379) (lf 128106595131529) (lf 15906676901)) (node (node (lf 4228112407) (lf 16912523388) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 8781650092566125297862) (lf 131407411765419))) (node (node (node (lf 40134926082057) (lf 16712016089) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 139648178307096) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 122060556427418)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 123159932829786) (lf 7315365933) (lf 7315365933)) (lf 1026932878448541828) (lf 8265145767599913156766)) (node (node (lf 50031738740763) (lf 3342697) (lf 50031738740763) (lf 50031738740763)) (lf 32989107339284) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 53328528793625) (lf 12886007872) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559979) (lf 745555) (lf 15906726117))) (node (node (node (lf 1679505) (lf 8523726910) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 109963377180726) (lf 57727649128485) (lf 57727649128485)) (lf 35738356260897) (lf 68725987057693)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 118211393167559) (lf 15101321425)) (node (node (lf 981871590655615122) (lf 1106053) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 7315529805) (lf 13282196222757367775272)) (node (node (lf 8264866511433774596240) (lf 16644104312) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8389107771) (lf 1761367) (lf 69826438324303)))) (node (node (node (node (lf 1335429) (lf 140203773452495) (lf 1335429) (lf 1335429)) (node (lf 3020202019) (lf 14630920282) (lf 3020202019) (lf 3020202019)) (lf 1135012671898615964) (lf 119311441666201)) (node (node (lf 1695889) (lf 2040033) (lf 1695889) (lf 1695889)) (node (lf 58827026554915) (lf 139650460008506) (lf 58827026554915) (lf 58827026554915)) (lf 6644342851) (lf 53332690001951)) (node (node (lf 118208171532435) (lf 3277119) (lf 118208171532435) (lf 118208171532435)) (lf 11215841098488869093392) (lf 468418346611163144) (lf 55531981545509)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 6375989319) (lf 1925227))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 100065759117336) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 52232909905947)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 128656283091016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167980613) (lf 140202833862871)) (node (node (lf 119309428007063) (lf 3293521) (lf 119309428007063) (lf 119309428007063)) (lf 3691405347) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 10805829783) (lf 1187847) (lf 10805829783) (lf 10805829783)) (lf 1116998273120780456) (lf 53331750395977) (lf 129758144315562))) (node (node (node (lf 110512261243017) (lf 8389492796) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 109962437656616) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 1810525)) (node (node (lf 1677893651) (lf 3277079) (lf 1677893651) (lf 1677893651)) (node (lf 15906218155) (lf 136354072559706) (lf 15906218155) (lf 15906218155)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 10404369013426501156891) (lf 3342701) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499191) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 53330676293661) (lf 14362402902) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637226) (lf 5839151171) (lf 130307900350669))) (node (node (node (lf 1417373) (lf 17114718431) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 125356540198966) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533920) (lf 123709890977997)) (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 15101272225)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 101167352037526) (lf 14027432139) (lf 128108608659625)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 4362575901) (lf 51682885648406) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597575) (lf 1958121) (lf 1597575) (lf 1597575)) (node (lf 6778331173) (lf 15302008932) (lf 6778331173) (lf 6778331173)) (lf 35738356244511) (lf 136904298930329)) (node (node (lf 1433759) (lf 1144052860462039232) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 123158187999296) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570650179) (lf 69825364451407)) (node (node (lf 7895918115861830975622) (lf 3227973) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879702697) (lf 128106595147973) (lf 468429893160960036)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 14027448519) (lf 59930565173291))) (node (node (node (lf 188423) (lf 2072805) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 117657945423896) (lf 30239724199971) (lf 30239724199971)) (lf 106115691405495) (lf 414381199000682522)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 119861129461846) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 7969714099905612644488) (lf 3211615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825623061) (lf 58829979623499) (lf 495453140528414790)) (node (node (lf 12819095707) (lf 10201653272) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 14027448521) (lf 59930565189709))) (node (node (node (lf 237585) (lf 2072797) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 125355600674856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 6241869901)) (node (node (lf 1946361877) (lf 3277083) (lf 1946361877) (lf 1946361877)) (node (lf 15906218149) (lf 126458870415456) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 87046201075363972919820304) (lf 15033491552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466155389082) (lf 6241804357) (lf 16980484325))) (node (node (node (lf 253969) (lf 2089213) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 138550679928886) (lf 97318121824393) (lf 97318121824393)) (lf 12953575613) (lf 139103053766813)) (node (node (lf 47832446984211) (lf 3309867) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 139653681234026) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 6778806339)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 4362543159) (lf 14027432133) (lf 136904835915977)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 122610110881943) (lf 16040943823))))) (node (node (node (node (node (lf 155655) (lf 17114718415) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 12885426193) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 118761685827734)) (node (node (lf 647175) (lf 17114800321) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 119859250413626) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953559217) (lf 1826911)) (node (node (lf 84023517546408279781031942) (lf 3277113) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226791) (lf 44535120453701) (lf 7181459523)) (node (node (lf 10805813403) (lf 12885426181) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 1695823) (lf 15638241449))) (node (node (node (lf 1089541) (lf 1941681) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 16643981329) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 9150593986187843141784)) (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 138551351017536) (lf 129204227498147) (lf 129204227498147)) (lf 111063963566275) (lf 105785658228184424664121374)) (node (node (lf 18143619751945) (lf 3342663) (lf 18143619751945) (lf 18143619751945)) (lf 12953460905) (lf 119310502125705) (lf 15638241445)) (node (node (lf 2080595991) (lf 16643981317) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 14966972615) (lf 495455339819909162))) (node (node (node (lf 1368199) (lf 2039993) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 128653061865496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 5570256915) (lf 3211535) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (lf 918844288368394372) (lf 140202699579599)) (node (node (lf 1269787) (lf 3228003) (lf 1269787) (lf 1269787)) (lf 4094107669) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 8191210140627843104918) (lf 12482723847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 15101206729) (lf 68726792429613))) (node (node (node (lf 9887797121271134814212) (lf 2089087) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 139649252048936) (lf 26940786663433) (lf 26940786663433)) (lf 9371806279240076607646) (lf 8389402717)) (node (node (lf 83572884127876) (lf 3293473) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 53332488618016)) (node (node (lf 120409073901723) (lf 57349) (lf 120409073901723) (lf 120409073901723)) (lf 279253416822489110) (lf 7315497035) (lf 66527500738601)) (node (node (lf 123705863938201) (lf 15704342535) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 6174687252) (lf 69826438324327)))) (node (node (node (node (lf 548899) (lf 131407411994799) (lf 548899) (lf 548899)) (node (lf 24741763391523) (lf 14362001425) (lf 24741763391523) (lf 24741763391523)) (lf 139101174472861) (lf 136904298930391)) (node (node (lf 9961593105864873607174) (lf 2072825) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 3162431) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 44535120437257) (lf 57731139264549)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 4362543145) (lf 7449747535) (lf 15638012073))) (node (node (node (lf 565253) (lf 1071986469257216176) (lf 565253) (lf 565253)) (node (lf 1026915284316102788) (lf 17046683665) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823216705591) (lf 52233044189259)) (node (node (lf 1187977) (lf 3326211) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 123158724870216) (lf 129205167055019) (lf 129205167055019)) (lf 5167947843) (lf 140202833862875)) (node (node (lf 252219172996677640) (lf 3342667) (lf 252219172996677640) (lf 252219172996677640)) (lf 417827) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 6375596055) (lf 17046683653) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 1712209) (lf 130857723322570))) (node (node (node (lf 79790579942186610048679940) (lf 2072701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (lf 1026932878649892996) (lf 9371954918371161194654)) (node (node (lf 50031738707987) (lf 3178861) (lf 50031738707987) (lf 50031738707987)) (lf 30789681315860) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 53330676293663) (lf 13422362631) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 680003) (lf 16980484331))) (node (node (node (lf 1286277) (lf 8523595838) (lf 1286277) (lf 1286277)) (node (lf 2066251531580122365960) (lf 117659958689846) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356162593) (lf 8389369933)) (node (node (lf 30238247673875) (lf 3162407) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 15101305049)) (node (node (lf 981886983952621714) (lf 139269) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642742935) (lf 6241755205) (lf 13282196222757233557544)) (node (node (lf 8265006124671624773776) (lf 16912449543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 52232641470535) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 140203773452463) (lf 1597573) (lf 1597573)) (node (lf 6778298403) (lf 15033171985) (lf 6778298403) (lf 6778298403)) (lf 1564735) (lf 136903762043033)) (node (node (lf 1302663) (lf 2040001) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 109964048269376) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 118209782145171) (lf 3309887) (lf 118209782145171) (lf 118209782145171)) (lf 11215908654132681342992) (lf 468418346611146760) (lf 59930162274341)) (node (node (lf 14832345237) (lf 15033171973) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 7449731143) (lf 61030211084387))) (node (node (node (lf 1613957) (lf 6577340466) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 102264782405656) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 423388948615282762)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 136352864600136) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 101715094446217) (lf 3342673) (lf 101715094446217) (lf 101715094446217)) (lf 3691405331) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 12819112095) (lf 1105937) (lf 12819112095) (lf 12819112095)) (lf 1116998273120780440) (lf 12396576851988690042896) (lf 130857655943338))) (node (node (node (lf 6198790635083801870468) (lf 8389361724) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 117659019165736) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 6510321755)) (node (node (lf 1677893651) (lf 3162395) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 1843297)) (node (node (lf 87421711769747) (lf 3162479) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680295) (lf 129207314800843) (lf 1908841)) (node (node (lf 53330676293657) (lf 14630469639) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637210) (lf 5839151123) (lf 130307900350637))) (node (node (node (lf 1679517) (lf 17114718399) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 126456051843126) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666468384) (lf 139103322218715)) (node (node (lf 47832447000599) (lf 3195179) (lf 47832447000599) (lf 47832447000599)) (node (lf 4058562945784431853606) (lf 139653412798566) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 855785096552431766) (lf 13758980293) (lf 16712016103)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 8389140541) (lf 47834259308566) (lf 13503584176538449985582)))) (node (node (node (node (lf 1335443) (lf 16040927441) (lf 1335443) (lf 1335443)) (node (lf 6778363941) (lf 15435874321) (lf 6778363941) (lf 6778363941)) (lf 69823350956091) (lf 136903761928345)) (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 125357211287616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 3615931174303144902723) (lf 69825364451359)) (node (node (lf 7896026205551422750854) (lf 3342661) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953460911) (lf 110514274869385) (lf 486444291670442020)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 14966989007) (lf 59930564976683))) (node (node (node (lf 319495) (lf 16913465572) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 119856968712216) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 423388398255423514)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 123159664394326) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 7969822190145161576596) (lf 3244383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094058533) (lf 58829979607107) (lf 495453140528414758)) (node (node (lf 14966579355) (lf 11274616839) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 15101206735) (lf 59930565189677))) (node (node (node (lf 368657) (lf 2072765) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 126455112319016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548590) (lf 8389369947)) (node (node (lf 1946361877) (lf 3178785) (lf 1946361877) (lf 1946361877)) (node (lf 15906349229) (lf 128657893703776) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 53332622934096)) (node (node (lf 120407060603027) (lf 3342703) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945638) (lf 1053962173398221003) (lf 66527500755017)) (node (node (lf 106113677910173) (lf 15301640199) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 6241804309) (lf 15906676941))) (node (node (node (lf 385041) (lf 17114833121) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 139650191573046) (lf 128105521160359) (lf 128105521160359)) (lf 12953575601) (lf 1135030266232520908)) (node (node (lf 47832447049751) (lf 3178801) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 138555109113976) (lf 16040468655) (lf 16040468655)) (lf 8486466154191170060422) (lf 6778806307)) (node (node (lf 6241394717) (lf 12214255621) (lf 6241394717) (lf 6241394717)) (lf 3825655849) (lf 14832771277) (lf 136904835915945)) (node (node (lf 3422871587) (lf 12214255633) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 122609976533143) (lf 16040943791))))) (node (node (node (node (node (lf 286727) (lf 17114718383) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 12886089792) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 999917878962077846)) (node (node (lf 385055) (lf 2089185) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 123157785346106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953526449) (lf 53332690034775)) (node (node (lf 87421443301523) (lf 3178813) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 40136939708425) (lf 7181459491)) (node (node (lf 10537361557) (lf 12885991488) (lf 10537361557) (lf 10537361557)) (lf 66524816023607) (lf 5436465227) (lf 128108474212521))) (node (node (node (lf 73733) (lf 1908945) (lf 73733) (lf 73733)) (node (lf 774711505958748292) (lf 16644186232) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956063) (lf 1117015867454455960)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 139650862661696) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 105785658223678075989245982)) (node (node (lf 252219172996694036) (lf 3162443) (lf 252219172996694036) (lf 252219172996694036)) (lf 7084346957107568115856) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 4228112411) (lf 16644087928) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 16040714439) (lf 486447590205374506))) (node (node (node (lf 1630343) (lf 16712016089) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 122060556427466)) (node (node (lf 3025491222364862709779) (lf 3244303) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 32437539397651) (lf 3309923) (lf 32437539397651) (lf 32437539397651)) (lf 4093943829) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 1318945) (lf 12483354682) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 8265082710607389065360) (lf 13429720636300764741676))) (node (node (node (lf 1286289) (lf 69826438225983) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 102266795671606) (lf 57727649128487) (lf 57727649128487)) (lf 1581121) (lf 6510321693)) (node (node (lf 85771907383428) (lf 3178789) (lf 85771907383428) (lf 85771907383428)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 118210990497987) (lf 15101321437)) (node (node (lf 120409073868947) (lf 1105925) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 5436448837) (lf 57731139051561)) (node (node (lf 123708011454617) (lf 15704580202) (lf 123708011454617) (lf 123708011454617)) (lf 4094124077) (lf 5503483924) (lf 61030076833871)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485263) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751766563) (lf 14362484822) (lf 2751766563) (lf 2751766563)) (lf 1135012671898730668) (lf 123709622509721)) (node (node (lf 1302673) (lf 2072801) (lf 1302673) (lf 1302673)) (node (lf 58827026571307) (lf 136351925076026) (lf 58827026571307) (lf 58827026571307)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 3211583) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 468418346611163204) (lf 59930162520133)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 4362543129) (lf 6375989323) (lf 136904835670185))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 17046839422) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 52233044189211)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 125357748158536) (lf 129205167022243) (lf 129205167022243)) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 101715631349911) (lf 3178833) (lf 101715631349911) (lf 101715631349911)) (lf 417811) (lf 7969930299079227113608) (lf 15369543845)) (node (node (lf 6375858207) (lf 17046741118) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 44535523156041) (lf 130857723322538))) (node (node (node (lf 79791760533807327459983364) (lf 68726792364093) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 120960977551514)) (node (node (lf 84672462880915) (lf 3211543) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 126458467762266) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 10404224882845128286226) (lf 3195245) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 32988704571412) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 35736342732825) (lf 13422878792) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 679955) (lf 15906726093))) (node (node (node (lf 1417349) (lf 69826371108926) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 119858981978166) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738221944865) (lf 8389369885)) (node (node (lf 47830433718291) (lf 3227943) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 15101305041)) (node (node (lf 1286173) (lf 1187845) (lf 1286173) (lf 1286173)) (lf 104465954168998) (lf 7315497029) (lf 15638257893)) (node (node (lf 8265006124671624741008) (lf 16912539772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860061) (lf 52232641372183) (lf 69826438291535)))) (node (node (node (node (lf 1204359) (lf 1958125) (lf 1204359) (lf 1204359)) (node (lf 3020234789) (lf 15033573472) (lf 3020234789) (lf 3020234789)) (lf 35738356244535) (lf 136904298930377)) (node (node (lf 1433735) (lf 16711950529) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 117660629778496) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (lf 11879702701) (lf 114912455614661) (lf 486445941139456068)) (node (node (lf 14832607389) (lf 15033475168) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 7449862223) (lf 61030211084363))) (node (node (node (lf 1105927) (lf 2072825) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 105563317338136) (lf 56628003282983) (lf 56628003282983)) (lf 96111964126363120197550110) (lf 423388948615282714)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (lf 6778593349) (lf 140202833862863)) (node (node (lf 119309428007061) (lf 3277149) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 14966595743) (lf 1187975) (lf 14966595743) (lf 14966595743)) (lf 1116994424628641944) (lf 12396644407632502292496) (lf 1941613))) (node (node (node (lf 7379382255801213173892) (lf 68726725247036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 119858042454056) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 53332555817037)) (node (node (lf 1946329107) (lf 3195163) (lf 1946329107) (lf 1946329107)) (node (lf 12685025453) (lf 139652607492186) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 53332690051153)) (node (node (lf 102815008792731) (lf 3211631) (lf 102815008792731) (lf 102815008792731)) (lf 34638307680279) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 87045020344130017658339344) (lf 14630838362) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 6107586627) (lf 139104127639757))) (node (node (node (lf 1679533) (lf 17114587327) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 128655075131446) (lf 97318121824421) (lf 97318121824421)) (lf 292768064398032928) (lf 123709890977949)) (node (node (lf 30238650327059) (lf 3244331) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702699) (lf 136355146301546) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 6913040483)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 104465886920854) (lf 14832738507) (lf 15638257865)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 68723839311917) (lf 51682885550102) (lf 16040943847)))) (node (node (node (node (lf 1597587) (lf 1958097) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 15436226662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211759) (lf 1117015867454570696)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 119311039013063) (lf 486445941139210276)) (node (node (lf 2214846487) (lf 15436128358) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 13893198023) (lf 61030076801067))) (node (node (node (lf 581639) (lf 2039929) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 123155503644696) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 122610379350219)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 125358687682646) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 7969822186296669536392) (lf 3277151) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094058517) (lf 12175256455500821782594) (lf 468430992672604198)) (node (node (lf 12819095703) (lf 11275395112) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 123709085556937) (lf 68726792478797))) (node (node (node (lf 630801) (lf 16980484317) (lf 630801) (lf 630801)) (node (lf 8486322024707362447494) (lf 128654135607336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548574) (lf 6241869853)) (node (node (lf 204821) (lf 3211553) (lf 204821) (lf 204821)) (node (lf 8707709976289488486564) (lf 136354475212896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 53332622934048)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913945622) (lf 1679437) (lf 66527500754985)) (node (node (lf 106113677910169) (lf 15301927012) (lf 106113677910169) (lf 106113677910169)) (lf 4362575931) (lf 5570600981) (lf 15906676909))) (node (node (node (lf 647185) (lf 17114833089) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 105565599039546) (lf 101716705222821) (lf 101716705222821)) (lf 12953575585) (lf 1135030266232520860)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 8486466157489772093574) (lf 7181492323)) (node (node (lf 4093878293) (lf 12214902838) (lf 4093878293) (lf 4093878293)) (lf 3825655833) (lf 14832738501) (lf 128108608430249)) (node (node (lf 6644129827) (lf 12215001142) (lf 6644129827) (lf 6644129827)) (lf 95509714830349899919622172) (lf 122060287959238) (lf 17114718439))))) (node (node (node (node (node (lf 286739) (lf 140203773485287) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 13422362641) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 122060220711062)) (node (node (lf 647199) (lf 2089153) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 53332690034767)) (node (node (lf 100615582834835) (lf 3277117) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 57729796874311) (lf 106993846205060452603936802)) (node (node (lf 12684861595) (lf 13422362629) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 5436465223) (lf 16712016073))) (node (node (node (lf 172037) (lf 1908913) (lf 172037) (lf 172037)) (node (lf 1026913085091496068) (lf 16912449553) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 34638576148527) (lf 1794139)) (node (node (lf 401425) (lf 3260675) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 117661166649416) (lf 102816082649251) (lf 102816082649251)) (lf 4899512387) (lf 123710025195735)) (node (node (lf 252215324504653832) (lf 3195211) (lf 252215324504653832) (lf 252215324504653832)) (lf 450611) (lf 128107668906181) (lf 15906676933)) (node (node (lf 6375596059) (lf 16912449541) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 16040845519) (lf 495454789460115498))) (node (node (node (lf 1122313) (lf 16711884985) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 138548666662936) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 1026930679425286276) (lf 9371954918371161194702)) (node (node (lf 50031738724379) (lf 3260777) (lf 50031738724379) (lf 50031738724379)) (lf 32989107339300) (lf 129206509478091) (lf 130857454854342)) (node (node (lf 35736342749209) (lf 12885426183) (lf 35736342749209) (lf 35736342749209)) (lf 279255615845777434) (lf 712787) (lf 13429788191944845393964))) (node (node (node (lf 1417361) (lf 8523726942) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 105565330604086) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260913) (lf 68725987057741)) (node (node (lf 85772108734596) (lf 3227941) (lf 85772108734596) (lf 85772108734596)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (lf 127007083520195) (lf 15101321433)) (node (node (lf 837756402579759250) (lf 1089543) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 6241787981) (lf 66527500509225)) (node (node (lf 7084274890716363292816) (lf 16643981319) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4094124061) (lf 6174572564) (lf 61030076833839)))) (node (node (node (node (lf 1204357) (lf 140203773485231) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 14630469649) (lf 55528088969251) (lf 55528088969251)) (lf 1135012671898730652) (lf 136903762043081)) (node (node (lf 1433745) (lf 2072769) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 138550948364346) (lf 58826892337187) (lf 58826892337187)) (lf 5570601027) (lf 69825498701911)) (node (node (lf 118209782161559) (lf 3244351) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 468414498119122952) (lf 59930162520101)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 8120705081) (lf 7449731147) (lf 9150634525732254580904))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 92369177608216) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705567) (lf 51133398278171)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 126457259802696) (lf 837765199746654370) (lf 837765199746654370)) (lf 6778560579) (lf 123710025162959)) (node (node (lf 119307817394327) (lf 3211601) (lf 119307817394327) (lf 119307817394327)) (lf 3959873587) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 139271) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 53331750412361) (lf 1071986469458493610))) (node (node (node (lf 79791760605864921497911300) (lf 8389492828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 105564391079976) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 122060489179290)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 32989107224596) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 53328528777241) (lf 14362001415) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 6107619411) (lf 15906726061))) (node (node (node (lf 1679493) (lf 69826371108926) (lf 1679493) (lf 1679493)) (node (lf 3837174991453258285064) (lf 123157516910646) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666533936) (lf 105181121531399715726917660)) (node (node (lf 30238650343447) (lf 3309863) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 136354877866086) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 15101304993)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 104465954168982) (lf 7315628109) (lf 128108608659657)) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (lf 4362575917) (lf 51682885648454) (lf 69826438291503)))) (node (node (node (node (lf 1335431) (lf 16040960177) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 15301640209) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 123709622395033)) (node (node (lf 1695879) (lf 1843393) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 119859653066816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 69825364451415)) (node (node (lf 6715326495144419672198) (lf 3178821) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783081) (lf 119310502125765) (lf 486445941139456036)) (node (node (lf 8117414157133615939732) (lf 15301640197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 14027448523) (lf 61030211084331))) (node (node (node (lf 73735) (lf 2040037) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 109961363914776) (lf 56628540153895) (lf 56628540153895)) (lf 96114251527134608856825886) (lf 423388948615217178)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 139651399532616) (lf 3288703019) (lf 3288703019)) (lf 6778626117) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 3162463) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840787) (lf 1663051) (lf 61029808136231)) (node (node (lf 10671579287) (lf 10200743943) (lf 10671579287) (lf 10671579287)) (lf 1116998273120665752) (lf 114912858317001) (lf 68726792478821))) (node (node (node (lf 7379454313395251101828) (lf 2072813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 68725987057755)) (node (node (lf 172051) (lf 3244315) (lf 172051) (lf 172051)) (node (lf 12684992677) (lf 125359358771296) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 53332690051105)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 30239992635415) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 87046200935750735069642768) (lf 15033171975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103366643761306) (lf 6107586579) (lf 139104127639725))) (node (node (node (lf 918828892453732484) (lf 140203706269886) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 136351656640566) (lf 101716168335525) (lf 101716168335525)) (lf 292766964886405152) (lf 139103053766861)) (node (node (lf 47830836371475) (lf 3260715) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 138554169589866) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 7181475939)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 15906480331) (lf 15638257833)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 423386199232135190) (lf 17114718443)))) (node (node (node (node (lf 1597603) (lf 16040730801) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 15704342545) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211743) (lf 1117015867454570648)) (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 128655746220096) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 18143619768341) (lf 3211591) (lf 18143619768341) (lf 18143619768341)) (lf 11879686313) (lf 114912455614601) (lf 15906709733)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 94300641436780481776779288) (lf 14966972619) (lf 495455339820105802))) (node (node (node (lf 1122439) (lf 2040041) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 125354526933016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 122610379350171)) (node (node (lf 3422740499) (lf 3326221) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3422855189) (lf 12175328513094859710530) (lf 495453140528185382)) (node (node (lf 14966579351) (lf 12214255623) (lf 14966579351) (lf 14966579351)) (lf 2287666513556575436826) (lf 14027432137) (lf 68726792478765))) (node (node (node (lf 368669) (lf 16980353213) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 136350717116456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 68725718605853)) (node (node (lf 237589) (lf 3244321) (lf 237589) (lf 237589)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 436900847076114464)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 252231819058266134) (lf 5167996997) (lf 57731273269289)) (node (node (lf 123705863954585) (lf 15435874311) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026797) (lf 6241689621) (lf 16980484301))) (node (node (node (lf 253959) (lf 2089209) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 109963645616186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953559225) (lf 1135028616763637916)) (node (node (lf 84023517438318590189256710) (lf 3309873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 6241361941) (lf 12482723845) (lf 6241361941) (lf 6241361941)) (lf 8120639543) (lf 15906611405) (lf 16712016101)) (node (node (lf 3615787041520735256611) (lf 12482723857) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187757) (lf 999917878962077846) (lf 16040911055))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228605780ad06ee0dfc243843913f922764508a15185e28845148663188e22745048c25140a221c51680b1015e0244047806900ce213c42987b507b60fa4500878110561f84434886708261a0c34483d114220ac4322801f0ab131361ed885298970fa4429489d942a20dc4b680a10a0218944278853184a1ed43de87bf07b60fec5028063116a22744608c4b110e28b2625c0b1015e312c3f087e310561db450e4c4b936202bc05680a110d2219c20981ad0d26121c04583a3086227f2624c287049e27f2623ca29144228643db88a1188b285461ec663109d22865148841144a228450686090c1a282461e89f498871d846104c3d872a037461e4c41910a28b261eca21187a1efc44b8a0507e630941a4866d106231042f248a190822284504861713ea171c5128a29072a037441d85e30bca30f442684a50f6a0d3c10487810e5d22864208a250bd21b9c3698c2f144228a44b680a10122023c046806900ce01942808621023a30f43df8885112e28b4502841107e60e3c612865b0cda284432486450ab2007400f87bd00c6059c15888b707a2228420988dd10d611c434f81d6988326c44b680a10962129c2ef8063069e0d2445a81f5187f0cb45924c3d90a20fcc61dc897140930e620983d0986f1f844334b25913a2c9261ac5c9185130ce26b85ee98631edc4274c2f80d201943758680985b27d4615c5c7185303742f14c278f6a213a612c3f310a5308e06e8348984312d438a4c1f81161fc4464893f12b124964af8924881f127c2b984c8881b103c038840c983b0e84205c24f050d1026205840898372004129874898330e841b64c0189ea300260bc57d098530562798c130e8e181c40087ff022a027a609c01f09e61d1c3a6880104b130462be84c8981f0e44606c0490255302e6058aaf0eca296a605c7570eb22942604c6010a3a181a59ac6791669301e275874697b71dd43a44b938d062fb25c6cb6f12fd2e2e1bf8b8c970b2e2c5c28b93072625da5c9cb8b170a182c4b980e9071e260c5d0898b1726180c3068bdb13253016123837097272e2c5c2837f12f603a41bb8ba1131630144c384cd180e2e4a602c60b12e618446024bdb972a2f6a603c75b005600942874c05970a2e2c1bf897b071e260c1bb860b12e603a4028813f08fa0dba601c6af09d21812600c7ff0e8d2ffe3bb882a97fb08b41ad4bfb88562f325fcc99f0f6e265a5fbc2e508e92fd62108868978708b43a44b8f845a0dc25c5cb8b13462e3c1bb837912f62f14305897301d225b44b2861317852e2e4d18b8b178b2e844c54b8b8c1625cc0748029004e184c5fa8bc517152fd630589730052009c1d58b8a97e71a3c5f64bf18052009c1a74bef87e62de25f6c42110d52fae0458435118e255c4884be589ae1ce2305c60b13460e545c2c029004e0d2c4188b84977b16245de493792be24da5edc88f134d2e5601580271729232e4a088ad811622b44654bb987d20f0a305cba1131603a45dc860b06ee2f141be897a9773262c3058bb8972f20c42f2460b8c162e5c4c94bb9931603a401480271772260c5ed8b8b971625ea5dcc0e913162f945dc899297d3127427c4be78fda219a5f2c027004a074c0954be382ca0f625f0c7db00ed2f7e341886a97bb1f244154bdb874a2f125ecc4ed0c052f5e37a873897ab1bd439e4bd388720dba5e8c24f0e912f3e22783d2979b1a3c4354bcb89da1d1a5e4c7ef10d12f1e1bb836e978b25b44b28bc38c02180c1b8836f0382168c5e0c303013d2efe34986e1177b162c4334bbb8c1218025dccb63131e2ede3538600976b0c041ec4bb389da18125d8c3db07a52ebe3f1874091a7257c4694bad838211825d5c60b0c012ea6435859510d12e9e045814f118623564b088d4974b17bc2c9886697471a5c435464b8d52154c3254ba18056009c5cfc5c70bc92e761f1885297371ae42a9864e9733100c1e94b978056009c41a89a7172b198c2f34b9393362e461278370971f224c4c14b8d8052009c5c5c32706952e26344886a970f1af43034b858056009c2f24b8387ba0f025c0c3a906e12dfe2aa864e8813102403b4b7d8dea00ac014871896f71aec3034b798cae214a5bbc4d50e712dd6209837496e725744764b71888a0dd25b7c32916db00a4013834a96d7136c2f78b698b2a1ce25b3c4ed0e9924864ae892096cb1bf44194b638056009c5b0c5c90bc92d7e01580250a1e161c28948f792ae23da5aec32907d20d1a5adc4b50e312d6637a871696af17244194b4f8b4a2d3a5aac7f50f652d4e37b87b70f3d2d463db8b14969f0c1c04f4b4d8dee1e9a5a5c29d07a92d2607d80f916892d1e06e8a3c968b08ec11e8b0f961e00325a1c4530d8a21da5a0c3d30382192259fc1650c912cf6079835c967712d42f04b39846e0d6a59bc57f0f552c76006821b16392cd633b8076966711441ec4b318f5a1ecc16d857700ed2cbe1048206965b018c0eb88b712c22372595c8c31653018c45088b6964f227406b8b2591360032591c5550f612c8606f8b1f801a2c76031889b12be22d23ebc8c112be24b23eac7d70faa01da58dc55316331afc3224b17885621a258ac3f310a12c4e27685fc96230f3c3244b0f8116227c4b088c2961b230c0454b0b893e1eaa584c3a7027d2c1e0878602960b13b4581c24f0e992c061bf838f14cd) (q (ReplayFast.packedGroup 6 0x15601f8054969f01145a741178082045a08cc04102310976021825c84b3010c12c411b8082046a261c0330985039e01780e6845700c411541eb815a07aa12fc04304bd096e021825a899300cc26444c580661312265c033099508a60188228844f00c41134225806208920f4c0ad03d1346e0178d6c98bf15cc68d440f8066103a472c0f306c20d74116883118be1d3a44dc6f50dfe1c04006821d1136257c4724db783a60e342384db5832a1a046d9c075082136c6028813e9b5f154c3224dad89ea1d426d5c4d71af936a62a987aa9b4f154c40487aa9b4b0df459e4da3886221a26d0c0510281362e492853c9187058c1e948b79b1e1fa404588c312c222dc6c587bf0f7a018a6cfc4bd094536760dd83d29b371f343e780769b330a941e848c19182022a6cbc5470f55365616882b09a9b135c6a64cc989ae33226c9c6f70fe1364616383469b1f19a46c6c3fb10a5362e428884f07f60fe433380629b130bc4177835a9b0f10cc6c2c69510d5360e06c83fb069136060bf83489aff20c41af48bd80c624fc45e4d7d8d2e35ee2e785ee9af318943004d7781d20d7a44fc89f001935d639f80e9099a219c34186069233257448c42e185c60b841ad4d7385560f426aec2091ab935c61ed83d09adf0f6c06783489adb03240c280e49ad7080c1144d6980a204da6b3c20507a1359626687469ac7014430d813e9ac3194436e4d5f84761c0439d4d5d8f6a1cba6adc7e310cd35662d987d78fae022a6abc68910cd355615683d09aa71a0c4334d518d7621da0f4c1af030607a26a6cd4d0e71353e32b884e9a9b20b42f94b3187b20f440c38b3097c31f745f0491d92be24726a5c24f06d935261278c189a8f0cbc21583c29a8b2c5c4348d438836299a22ec25506e9116e22e809908b5350626b85f49a7f03cc2fa4d0b8cd2342c4294d3d886634ee34f886a9a7313dc2cc85a5105534de2268b4e9a6b0c04158447988fe11e41b64d338eaa1cf2698c44302160dba697ca8b07c62a7a696c6f5184134ae1c08d29865e349e20a835a9783010c5e04d258b922cea691c329064e2992690c9e9013d347e0de86069a3b1bd437b8aec9183257c4604d1b893e156268cc77519dd254e4af89529a2f022c07e88c712ae234268ac329068d344e22783749a2308b439e452d816202ac26684d70a592f7605880af0fea2f72687c6f50eb232fa683c8591a0e28a2686c41319ad342e0bc86dc9a131bf43f18cb69a0f19446838c251409341e0328069112e1a02682c32706fe0d72681c7f511393406209886899ff03a43034c87803a032c6434cfd93ea043c4fe4cfb81ba179a67cc01d09e6045c3034cf78fc21eb267ac08d136a045c679c0cb07a533c610c834a99df02c405787b50f6e20ac3fa8a2099db09243a44ceb8fc221a2674c8911449329e209841b194d339e20d886899cb1bdc38b435986b21cfa671c35d16920d6a462c8c50115338626b85f299bf03a409b4cdd8e0a20ca66dc78313f131261ce8c4913f1336600e8165190d14b62968a0899af03a41ae4cd581d217d2669c9f9183a2872668ca1d046e0d7a637c6f518dd333e209886a999b10e45004ccb815a02ac08783ab027d332637e8738998f0c9c1a34c91899a3242662c12701d2180a661c4690db9330610c8b58997f086438c4cbd8f6a1c5265dc0b1015613b43bc860f0a6532e606e834a996f08dc39d4cb5864e20ca659c219068d32c63fa87aa995f20e450c4cad815a02ac655c10f074604fa654c10f027d329e1e98a00994b171c6194ca3819e04e406e89f4994302b40558377073604fc4fa4c9f8ca230b405680ab0272033c6474c9d83a61b7264dc5c70be1326607985f0992f03a42f84c958fc220aa649c5c70bc132463f08738881702bc05583a90815323e2e385e2991b07243704c49815e02ac1bb83891891322e12a8750991309543a64c878ab2193a642c41b1711320e05780ab0ea61d8c14489f8990315643264c7f8fc61ce263ec68f10cd31ee05780ab07520a2263cc4d70e7931de3f1873a98eb12cc38a4c73882a0d72638c7b710a131be11b873c98db1994635c5cb0b9a2c7a634c6f70f7212dc38a426784ce04aa633c32f106531961bb8c63864e0d7a630c1cd01b2049244fc961113d2cae595808a98bf13342f94c5d858a0afc23b4c5b864e0d7262bc7a70f42158c29e4c538fc62fd2628c1cb083e11d2623c0d906912e7e06e8b9e91db074c37048a5871e0ca41ee8346913b229451688791139229644e8835144a311c50288391432314c6288a1d0eaa288437b89b10142023c03387e30e761ce44338869045a0bb42c881ad0826108420d808b13fa2804462837506da0f444528131056223b41db81ef04c208fa628c835144a20e450c8c510ea61d843b18a0913f221e451680b1015e215c446882b142a1f8443388690d1e10845068b0513f9314641c8a19106a28941c78a21015e02ac62b8209043231444fc8c5b0eee0a0a62dc08f00ce08b4124824f056227f41ad8413082a31661e88a0098af1bdc05880ab16b61c6450484a5185e14bc43c888d099a13b45168a15141a31562e3868f0bdd314e42d889c98a30c9c4fe8831015e02ac1048219067e27e42f2824f050612d43be8a08989f1df43a348b5916a018a623c88f113930be3a987750eee28244fc821916b5) (ReplayFast.packedGroup 6 0x228c106834b01ba28d40ea810f0dc618042d8861115253a2e2e680d70bc512ae2e584ab0bc13a26194834901ae279c5118dfd86ba36246fe80fe9d0f27cc4db83c3174e0f02742c8db11ba230472b8e83977a1b6a665c9fd13ea332c5064e81896a1c7273fc6f7158139f625a85e69cf70a8c3d64e7987ba39de0e584709ceb0ca41f38e7381be0d22738c019002a010a2b1c7a10ac61e9a71fc2190dea33043f78e3e9c271bdc3f58e129cdf086468a4e6d84321c725d3c2eb174d39ae2cf8c5e9cd324b42d94e678fc2354a732c83915ad398e32c8df69cc313b43ba8e5f8fea1d1a72ec4a50bc9396e2b286e29cb320e45654e578cca19845944e558726388e1948e229ca70d2c2eec82d0bba1c62728c83715d1393e106821518d5393641a8ad09c97194c61a4e498b9617345924e478cc238a2722c10f0275390e2eb88a29c83106c4354e3f8e322c342b68b289c7b231446781029c771f1c03189509c73286c4ef8b2a9c6f1d9c5564e358092074c0944e33821e1802718c7031c5f17544194e2d83aa1b8a715c23504622c3a32ac6551c5316c436d4e2787463896087836e9c470f94710c215068d387e139827103e2090a70ec5ab0db5386e1868b2a9c3310ac1ae4e178b4a13da70ac5990b89384e38b8b0d0f722ca2708c42f085a2caa707c6f7106538360a58b1e9c1715bc45a4e098b26307a703c9590fe1381605480a50dc1380e37a86f71512201c5454a1195ae2af43428aca922f284400c8015002e2512281c4b9001a246a24bc4970b0e178c2f080d70a06159448b4e01865220ca6facdf5029905be0ce80bd02de05326ffc4af09bd245e25c8917123a2c9438084de9bfb233c4624dfb83aa22ac4704df98cc237de25b85e09beb23545864df38b9217c26f8c6dd177e19845954def871e0e4c5274ded87260dfc52549cd87ba27326f5cdeb1bda2b2434b8aba9bdb1a243478ab89bd72b84563868515a937a6197835a9bcf1b0c36280189bcb166c2d185329bc710541f1846e9bc30ab45984ddf94ea1edc5384ddd837605a26edc39d009209ca6eccaeb0ec6298a6ebc301060a081a129c2530ea1375653b8a8d1ad62bf26e9cd9b0f55374604e859f0f660b441574dcf8eea1d1a6e6c0450082180a6e5c5a309fd31de37e8c769b932b6c32b8ace9b77350c6dd4dc7883610ac5334d4390d635ac6a14dc19b82371657c87b715d5370e0dd81669b832be46b68aea9b7f34746dec7b70e2936ee53e8bed14c936e64b289571adb1bdc38a4d6b885621aa637ca8914e60cbc21583c097332bac5318af318de29ea365c0990d9d1b1e365809b0d8d27c604b80930d9d27b640c88210f5527a60df811a80af02ac02b49e582260dba4f0c9450cae26d24eec07302cd276602280430ea12756102836c938b080c4e249d184322d724e6c329071632ca4e4c55509450b463d582d10f65271616682249383085c5ac4021931a00824dec985138926e64be89c0935326a44de49b5932a26e24d9c9a5136926464d689b292cb26844b24961931225824afc97512bd25764ce895c92af26644ab494d92f225324a3c981128d25164c8894492e310e45cc409f92e2027a4a1c971128524fe4b7893e807f00b401f403592ce00d248ac023122925a60188d6a80af00b402b4053805a014a02ac02d00a90136051804c8097028c025404f8146013a026c0370099012e01b804a809f00dc027409f92d2027a00cc019013d005e00b809e802b005404f402193a200824e2c9c9004127064e08020937b27b401049b993b200824dac9e9004126ce4f8802092cb27940104961939a00824afc9b9004125764f0802092af2774010494d937a00824a3c9c5004125164ea8020928726d4010493f9366008204ac0950041024e0498020808b011401040438086008201fc03f004100d601a8020922b25940104097812e0082020c0410041018e48a8062801b2454006408b927e022a454c93f115124c649f893091c724fc47148bb92ae22ea455c9571155229e4ab88a6924f255c4a3470792ba1c1a451c95d114524064ae890091cf257447348cf92ba233a459c95d1165242e4b0894c91e7258449348f192c223ca475c95f121523264af88f0918f257c475470792861c1a45fc9450e0d022e464808a9177231c0454063917e018a45cc8b900c522ae45d8062801b22ac00648a991520032453c8a70019228e451800c91cb0e244724d2d8eae34b260ac0191829304e00c8c12969300e45a44b4580762d1269cc0451a7133e600c8cf8913700a444d4d338dea34ca630c38d18c12ebe37e8bae9a6f011469b4d63875e358a698c3a31a6133063ac8cc081ff00e407f4313814e0c4a188c0a70621075605281d483b302940ec41d7814a075a10ec0290439040e01c810281fb00e407e410180720402120c03b048108fe01d823e848700ec12144dd807a1372270c03d09c1137e01e84de897300ac25c404d804a0132025c025009516d605485b48b6702a42d9404f804a013a6b5c2cd1ad5332e3098cca97bb1db45ee4be9808a2fa260bc033182d102e3bd840a982300cc60844ff808a13fa27bc04509ed13ee02284fa89fb011427e44f9808a13e2263c033098d015e01f80568b8b02c42e240e3805e038a072c02f01c90c96057832483cf02b40f341ed815a07b2029c03f00a5))) (q (ReplayFast.packedGroup 6 0x21ac20d86651e4621ac20d842d085e0e4c72a8b6f1c0a21721b1c65106521a0c34a869306c627dc4bb89bb14be19240a1847d145e0e5406e834907ca395c78e8e8888fb26ec4bb89f70d261a5423e8e8990d23a161e383c305760bac72b8b0c88fb10ac7798a4a86c711f41b14dd58ade2ca223ec3910dae037423e80a3025511f63138f2486c71b5c313847d06c6029c5118a2713f60e4c2158475111e280a1b1c68f0d261a54744869306520e4c72a8b6f1cae0d8c21589bf1e3911f636a868f0d06194423e8dd5014627cc505810f0c02181c30884cd140e1d9c288447d86522914561810f0c9218040a18d1b0c22015c742847d15423a961ee83c288fb043c1d1813708fa3892742c413083638941d18aa09bab1984332868f0d261a543138329072639545b78e57116a234c6ea8e910006053c1e183dd1d493756209841b1e3a271c4db8e27139d09a61dc82691d7235ac6ea8a4b13f63cb47424eb986521a54349868f1d7227dc4bb89bb14be292c6f6842b162e3a2c6fe8de91b1203746148b0d069607c475f4eb99d72189c36c8e9715f629dc2158f289d2f1a4c34a8ecd085a3a5a75cc6d90d1e1a4c34a86271d723a2657d8a7708560dec58b8e8907ba3c8275cc3291e560d8e748803900760d8c4df4e9187262dbc75c8e909e5710ac6e3888f14f109a61348f2b10d6106c7968f279e4e2982796c86b083610b42178f2d1e453cbe106834a9e5b1b647418ecc9e570ca47958a6114be0e5406e834907ba3c9a623c32907ce311a795c6270db23c967928e9715f63ca675a8f209d2f03741c886930d2a0ca476680811d2e0d2a792c41b085a1a4c34a8f231d9b03741c883291caa2dbc1a5820d1d9a00e401b812684d309a45308a5f1e4a21ac20d8f27911e293a792ca2f137625dc4fb83290d2a1a4c7798869111e293c6f783dd1d16229473a83c103e60ae41758eca9de71a3c52984130836389c527426984d23a36702886b08363a147914e8785161eb2742c86b083610b421783931caa3c9c5b7885d9e4a3a12134ce8d10d209a436cc0a9014a1b8a134c7e10d1e1a0c194826907ce3c9c1e083c315f62914561828b0286043c324864f0c0e217433b84a10b3a1eb42ac42698d261a54313832904d229144b989b71d163a441ee8e8684d31a3c349869506523ca41ee838b08de11c41e083c3061a0c3c36c86271d16053c46c88f71176345401e8005006e00ec4e782690532144463b8ef29e53189c7918ea587262dbc7928e9187263a447524f27872639d2791cafb1e43223c5504e8d88361a3c7468ac5111e2a52746c41b1e460ddc74683a31e413a36432841b0d261a543418e8c9e4b27ac44789c69e47106c2098e251e43291c4478a349e3f0fac42882bd07813c76217842d16193c6e5de85930a213c663e189c09c330cbc70c4f178ae2171278ac3e303a611c2716ce83118237ec46d85691c593c4e1e1862d10d53c465648f0f8cb6312a786c53f1256018c4d7800c9e17195c6254f09834602f40a74f078352067c0944f058dea1d6438c4f03802e2532780c01713653bfe5c5897a9c53199c7144efd8bea17bc06080fc9df702d42e985f09bf72ca46fd8b0c9df31f8c5774ef78b5e1b826fdc6931d062ef43338dfb0dc13bd63cc8298804b009c012860b024d3bce4e58eaf13bd3bc6087813c9ddf34547118eed841a2c7a775ced915c13ba60cf86dc9dcf234c45a4ee586520fa442883c110d21ed43cb828b0fc21eb456d479d8f3a0a62771c6131c653b8641b8ad6974b1a745d24edf8b2617ba76ec69d17cd3b6e1c9832907d2312c4288e551a2a39d41a4856f041a035c2ed88b51172228c41988d311921c0c0a7829907893b663318c4a9d071a4c7414ecb91823b2c5864ed781b604aa76ac8c1161a395c75f85e30bc212dc25788b51da7035444f4ed1896a143a767c77517953b364608b0d1cae3b3475f85e29d9b036c0698ecb916a12ac44f4ec991e62c32763c6fb0df2227a762c7e315b539961ee838b1cde3992761c41b1d693b0672b8c291d7f172c2e6889e9d7b230458688c5114622d472b84aa9d7708141574c97979a171c3478413192e0dba728caa3139a394275cce9711493a467118e75041a3a5c748842f085a21947424eb781be035c45a88b9164a22cc118804d04dd3ad61ee8db69d67171c5634eb1954a105453d4eaf821e2f62756c68f19353aae75482550c0e1ae47384bd98c222f62754c25509ea39c2753c4b50bc93a1674281d51be13a96194834b01ba035c7118e7516da21a443586950d263a9474788c1161a22bc46d88fb116a235472b81d5029e1b8c1e385b103f20134189826a9d4b0b9417582ef04d60f1c136814f0ece235c459804c9d47028c05382729d43050c3244e9f896a1d942f0882d16b53a7617282ef04d922fe41985e5092222fa74bc86b0d261a544348e75041a00a41948e97042a083410c80290652198472b8e4f117a2c3441987eb0fde0bac45f849107820d142f24e9b9072285a74bce8b1d2e172c2f08e99892220ca74bc8a711462364462814f05d60f1a74ac5e30bce392425b88b49d27230458688b51cae12dc2f34e919cea219c43486950d2610b4747c8c1118a2c3445a8e5709563a2c4514e8d9c4639d44c189c714060ca44348d45085a23044628b0d11b622d472b84ab1d16) (q (ReplayFast.packedGroup 6 0x221c4d6802f005a004c008800f13020cbc2159043209626cc705837f12ea3a144ca81e51eca25e41d68cd7026d3d960078011002626a441c89991c1625d44d689b306fe3a144ca842b065e25bc4b380230ec608641a5835d06b61774074822f106640cc37c89891eca12d474f856f0e393a16215896f12ce008c5e68d8510d22ea47424e0b8026004400789b3135226b41c4842b065e20e44cc80dd06b60d2c116896f12ce00b400980110046003c01881f1043608644bc832305061d4c3c587771312257425a86f50bca179c38a8e751c92382a825c00f0022004c8219049906a26a2822c4b5173d410e4c0888712fa410c4d6904507d210ac197896f12ce312c4348d6b17523c4c823c47d117d3ebe017802d1f5d4116017802d06ee0df41bf8975134a18647d7504393023b644ca5041891a14f281fc2ab013d40f63488ee8a07703ec2f8503782c640dc32750398d82191281bc7a907b140d602781269f7f03747df49e18026004400786510c8a278273cc4191cf13fd6074810f1fe936162178d84a06700bc01681e50c2e04e2818c5650ace324a2d6c975132a25bc4b3802f005a008c0e281d70272236c46e861711822ca42d68988a05f40b4238817b02ee323a816c18102fa323a815c6110c0140a61098ebea04f1eb44b2502587d22142811c24b08820dca810c4151301407e1708310a03b086c1f78346a0370b1c59550199652405e58690158862362443450019d06219c435896f12ce008c43282f11a16400436e501385561eb2808c42106b5403e2f6860700414036386884ea0170ddc4b7896700260044011800f075a257c7e280dd116a0d2c1098e49201320cc38885e4a00f39b410c85df06951c36419870d0bc140161a587130bcd400e2d981cf0dc540060cf8b2a9fef00b40188ff69fff170c29a4ffd8ec6086438b4ffb838a04da7fcc1c508e13fde19182889feb326c4c64ff38df21bec5924ff18b9a172c58e4fef90fa26b27f6c0130022003c3b987891fd72574687894c9de300bc0168ef09fd30bc45954fe78e7a03c47154fe5896e12bc58f4fe3805e00b40ee810b026d339610d8ce48fa71f4c3e880769fc308dc37f835f01f2228a7efc75f0e793f763c385349fb7136426d8b0e9fb303742f24fd78b8614ca7eac49d09fd3f4e0798a489fa30f4c16783d885cf0b9c0fc82969f9f0d747dc841f11813f3641783469f97113c1e84fc9942a005c00a89b49f8f192432781950aea01da58ec21316393f161fc87c310a13f0e37d832b10653f0601e8b291f753efe1f483489f7b06dc08b4fbb8b2206b45864fb986ba0bb41af4fb78ba2133c2f94fb581a20cb41a44fb38f0a01442984fb1802e00640204faf83ca05027d6c69917cd3c3e44b8a9a9db7106c79f8edb112e2a8276dcf9b083610b42178fab1e1e260c4e38a031db53eae44b8f3e9cdf0e4c7374fa98fea1d227d3c5cf10653e962e8889e9f4702a40518513140d3e8634c88669f3f0c4c70f4f9d8d2e2af27cdcf3f083622347ca4f99893a130a7cbc5c90c693e5644b8aa29f270c4c1364f91919a237408181d902493e3e1e08f8d83e60ae414c4f8b83ee08727c4c0dd024d3e1e06b88a29f0b0fa462588510cd619b471188bd129e3e144e887c49f0b0ca47c1c3c10f2e21a2722c1e51c893e063288c4a9c8b0e8c7224f7f871a308a7bec519093a13127bdcf7b1619232e46586a09ef73b1c4194f798942167427b4f7781ae3b1a7bac0370076276c10c826e9ee73a8c10c8a169ee306740ec4f6f896214327b6c1e50c1a32aa7b5c03d007217ca7b4c8af00993d9e03189329ecb0ca47118e7506963d8e59388b49ec322ec586893d0d4217245948f5f896219642f04f5d87260e2c5504b138c122c4a7adc66317393d6626b8f578e7220b42f74f558cd20fb44294f539a1638a445a4f51858e21427a7c3eb10a13d36138826f057e0c4a7a5c7bf10a13d261cb81d308e93a16197835d1bfa173405a80bd1d0a178a7a3c6111c653d1638082310e753d0e24f857309893cfe1348eeb04d22bfc5318f4315d6273479f4f4384d220e457f4f418b92178279fc88f15493cd62678f349e7b07440bf86dc9e7702d407f4e5185c609c2134c2691ca2295c4498a99139a3b8277ac3e906523ce20fec1fd1de9394676c8e509e730e446114f378cc61b6279ac5d10bdd3cce1f48c4b1b1e214433387c311693946728826911162982728c2691116224c7284f318b8e17ba796c77917953cae48f84dc9e5339d445f4f258c1e2c4a772cf250c8909a61348ee51e233b6456e4ee584d23ca44eb89931426295c78886271dca10bc2168eda9e533b641344f2795ea1bdc5734f2583761932791c1d51de722ec4704ecd8dc2159c36e4eb98ece012478d4e9784ae1d42748c25106d93a362c9850c9d13223c5334e65911e2a4a42ec2371bd111f6194885c84d309a423e8ade974f1dbc5e54b6f8df61be42b78b1e917f0ca41a483c30782035c0d38ba688fb0d8c7328a5686c7223c54c426984d20d8c435841b1e4e3a347258f2d15a2199433088be86c71a244e98a0f14aa2b4c5688e971d22106c4478a9684d309a41b1886b08363c9c23e886b083619943308f23117f03741c8886b085a10bc43383291caa2dbc1a58e050432083476688bd01062f9c3f48e4f117d21761f38d8088fb) (ReplayFast.packedGroup 6 0x3c0098011023600843068600a0430aac3d94cb3860e118208dc11b106a32ca599c2ab166532ce0098011001e26a4179898507e6046c0098011001e382c4ba85e90c3241941d7894d12fa0c9c1bc8837196626627fccff90271406e32d8c249fff08cc1ad4ef387e611ba776c32706f2107c07d835c9ce720e44d44daf92de259c01184d3842a3bb208dc11b110a26b211cc3f11ce5046e70589750236185c4c480130022003c4d985c712fa1b4c19382f3130a0de44b7896708420d7481780fb096608e4238846f03ae0b84779423992fa171c179898506f212cc007801100261084817832706ba03ec6d789a901f225bc4b3802307de08e45868b29096217941a2883913321d847638b5a89671a7426985ee84730bcc4c283ef001e0044009897d06f21084817832706ba03ec6d789a901f20d6c705896f12ce008c1708d89047211d443681d70bda236c46e8839164a2ca44cc84ab0ec212ca6d7c2f3130a25f4210832706f225bc4b3802307e621a458a8c25068e2ea46c4866b20352dbe180809f101a0ac2385c8fb0621046e0098011001e25f42f48e0b12ea0c9c179898506f201b4035802f005a1c2c4cc8839135210441f98b6f027203a408d81b706ba06f41e9902096df382c4ba82f3130a25f41bc806d00d6004c008800f038a077c2388413082a10844a389ad07a60f440b486ab10ee0c0437782b11b5e027a385c2f31c1625d42f490650762004c008800f13663ffc38547118df2228a385c97d064e0bcc4c283790e160d1c1a583ef07e2035c5b78711096a26225b7c96f12ce008c649871d16de1c627ffc0130022003c3b0871112c11c2e4be83270b8e1c2c4194711806600b43c58ffe8e17084c10d82610b8e382c4b78967006600b400980110046003c38886f50df21c2c2f2899d01be035c44f8b25116222d402590310a2625843be8ffea0cb00bc016800f027a05040d8811aa0b321ac5d488ca9c17382c4ca800f0022004c179898512fa0de4193900f111a26a2705c0130022003c705897d05e604741d98327130a0de4016803103a641641ad8475045a0c2c13f894d04c6418e06e812aa0b3003c008801320b226a44be82f3130a108443c89aca0c31a1464c505992fa0bcc4c2832706f2403a82bc0dd0249403e1f98c229c170bcc4c2800f0022004c41a89a907e625f4193837918450bce1798db991262692484cebf161924164cc80130022003c4d083fd8f6e36e2179ce0b12fa01b401980130022003c01882f3129a0ff44cc8905135224243a987670eba1cbc4b0899d0f6a1f2480788010ffe0ac404f843d1ae22142807c03100661cbc3e48e0b110e01ac009801100de003c3a38749174e13ac12c8559013210ec17e88970d9e0f64340864502d124264be8887135a382c0098011001e0bcc4a683fd133224144d4837f064e25bc4b3802320aa242482b895d046e0d7c1ad8c770862259480787e10fda1eb4586828b20b21c0437f889f01ae3a2c1a5866b0cda0854594505992ce008c4198ebf041a07fa807c0e90026004400788670e7e1a0c266900ea0af00c44be8887135a382c0098011001e0bcc4a683fd133200cc48289a912121db4397500787b619444294909864e0dfc82a896f12ce004c0088023001e1ed442788510ca219ac32d866d07f222d44a287c9134224246c48e858fd22302484c96f12ce004c037886910ce10c434188c10c8a160c2ac490580260044007894d1d0a0ff61dc90071212241410c876306fe0c9c232834b068e05f41fe82c1059209cc73684b5164f22bc06e804c92130dfc19382190ec62c9c1a58909068d2c9e10c8967004639b438b834b09221bec593490982fa11944b7896700460b241fe8909117a15b438c86fb0df22c9a82ac43306ba06ac435504d8f8239b4805c56b109d401e10c8763200e402a80cc0b70299402e1bf8327109e0d2c2ee870ca00f0dfc10c83270ec60d1c426900685e7413480c905512fa221c4d6904d2032382c82c900b06fe415c3288261064e20f44b780130022008c007866b0cb619b44a2906112be18840778c2301ba1a9c1ed83f9109a0d2c3228649116a22e429b816311ce08740f881f703e60d6c41987a508260bcc4b283d10b0640fa830ce0b005e00b400783ad03ca183409b811b13d2417e0b18648a0170dfc82b898904c20c9c4b78967005e00b401187611f8a19ac33684b520162ca482f88b112ea012c0f2860d0a2604dc4c68bbd01d234f482ecfb91619416682b898906fe0c9c0098011001e41644af8d83064641744cc8fc520bf25bc4b380230cd603741a584b5116a084c72485e4a0bb0dfc193806d005a00440188783209e1f2414187b5045a21441ad83db0826416e1e882fd056103be21980ef06b912ce25985670a1941661d68faea0af0dfc193802d00260044007803106461e2c7fb8283075a08b44af835f01e6008482990558cc62652829c033005a170c3048534a033413444389ad12fa4064828c897132940661bf832712de259c0118853109e363c6c38e8307f21ed482789990f824062827c03300621e0c397504d80260044007904b911e26a2821c12b0a1616ca819c14307a50bce4b789670046392446081f103e610c41708d8905e5402606e896f004630a42f281810ad6241e1fe88ab120d3d962e490089d0b20e44cc4e0b92fa)))) (q (q (ReplayFast.packedGroup 6 0x25e43c587771312257425a86f50e2a2d6c16382132172035c06e80df217a15a42b784ab0a262c9485fc8af009542f64b7896700462ca445a88b121772c9402584d10a1d42e64b78967004617942f388311c9215bc11c88b4a16f1d4c2d6899912de259c00980110046003c10c8e9f12c21dd44ae8cc11e0a12dc25790b5065a0cac59288a31d6e0d3c1f783f111713ade2d68999095e12dc10c896f12ce008c06e8b271d6e0b0c13950b58b5a266410c896f12ce008c1a58e2101ba3ada74fc5ad133208644b78967004612d45ad8e9f1cda20b441786fb0df215bc2f282391c423d8a857d0af11222652859c0e9024942c682490ad8cc642b2857c011001e004c8248b6f130942b680790ab906230a2853c0e9214d42a62128b2aa14f104c1b7509d8b9e1a142f85095823601ac09781eb03660dba7f1c11b087226044ca8fe31e7d424e08d836f01d2043c4c6904f8b8e338266fc6631925192e1bb8cdf134a046c035802f005a00c4827864b130a0e2c1c6897912ea1e24142836b026e04f40d9861903d5192e8278011001e004c66f89a50b5a266408d806b08721104221898102ce027c41a89a907d2312c63886510cc6196c4b289950c962512827c011001e004c66f89a5209e25341c588931379413e08d8cdf134a0ddc1b6836f0f12092c008800f00260ddc2d6899902363fdc4c2838d12ea20d408589a9013e2c5461287b50f6e196c4b28945204f154c3fc87aa99bf337c1c7898499bf337c4ca8395204e25d281fcdaf207d409e1bb8011001e004c1c989791fc6409c41883390bc6198c8254fe382363f8c03580130022003c2098445087211044d68167013e21ac5e688690d1200844a2810f17360dc44d0824f0fc62572813c5ad1332046c0098011001e352c1b7895d021e1bd44c68faf8b8e20ca66fc83d06ee004c008800f1f5e25741c789bd19be0e544af4ffb821e18343014473823600bc016841306d63fec2394faf86ee046c01680311f5e26141cc89790eee093c1424faf86ee0e4c4bc87771fed3db62e385f299bf046c0168f6d1f5e185c66f4f858c8a169c3d54daf901a1afc43b4cd7833e068443545ad802600440078837107226a408d896f0066008c018909312ba42746d7898d0b8e3e144c283f3212a1cbc82787530f0225344c484d7186617cc0d580e919ae409c1ba837108260edc2378471205e0474187830d0b5a075c28688dd09622ca2813c013001e00444ae822d04b60c1439e82fd0dfa409a66bc0130022003c7c289851072335a852c44f2147206443b4f85802600440078daf131a171c41c89a902363e1444b89950cc630a44ba83a306de3fd43479083910e26b27c2c0130022003c841894d213a20e44d4811b12de008c2098445087226b47c289809b5f36bc84ec0130022003c41b89b3071e0e4c4de908312f136be6d7909d1329426e06e82f29b5f004c008800f213626f4841894d107226a408d803300623b646c78663128e213c74587b50e5e1e044c48daf12ea42861d1909f821e2f4a6d7c00f0022004c41c89a90cc6037461485e71062172c2588daf069542760098011001e426c44b89bca137004c0078011107226a408d803300620fcc84a872f209e1e044a68989162a30942b7866d0cc6196c4ca89452132257c06e8f391f6a0d3c4188daf094e179284cc10f0c1a2eda84bc44f10ed42560078011002620e44d487b51629424e0098011001e20e44d4803300621db439787b521262c544c250938022003c0098839135200c4019876d0e5e1ed408d9093087240944c050938022003c0098839135200c4019876d0e5e1f243da806d212a20048495095801e00440098839135200c4019872f0f6a046c036874904ae424e1588851001e0044009883913520f6c1f483d1128d4246181825aa11f074c82b508d865a20ca845c25b06e9422608d836d06ea421e08783b6a10b19444274cdf931200bc016898d0c4218742e384d703ca337c2f9508382360e843c18ff6a10307ec0f88346a0ff0ccc2e68832a0fb161c2da45898dc616242d9507b896a310c41685e4a0f3135c2d950778cc6214a83ac6430f553fe625785e09c17196c429497d976e2512179c5c90cb6178a08dce0b131a046c4ca8ff9135a0bcc4c28bf312f938861f78e20a0e70fbc1a382bf857e11ba837c24d0e9d031606b80c4a0db0fc40e884709c173fe44d682f3130a25f4210811b132a17a470583791b0e21a45d4906f20d941c63bb8748a0df0bcc4c2897d06f20c9c6c4842102362654705896f12ce008c6fe8b0d01ae395c1f78348a0db17a4193896f12ce3a2c6c3886920d72ea46fe4c73864e0de4639506985560f627fcc8791ff141962c887389ff30bcc08d8995130a004c008800f19af26a45b7c6631849046e036806b05e641942089069135a003c0098011023600843588e0b12ea3fe466b82f3130a25f403680130022003c2098415128e0f445b788769ff31834017802d03be043409c4cd792fa0c9c179898506f2003c008801320ca26a470589750236008466b83f30c1a00bc0168ff8a0d30bcc4c2800f0022004c83289a907e6382c4ba811b004218344be832706f200bc016842106ba03a47fc506590f626b4832868305e626145f6897ca0cb0bcc4c2897d10f626b4210832706f2335c832506785fa1eb2832ce0b12ea) (q (ReplayFast.packedGroup 6 0x12d42578b2912c240d4458877d0042013c276812b0a62074c30489948063046c12785ad133200cc01680130022003c01885e5217220b42e38715188600843a9896109da0a0c297881f0e9d11ce017864b0b5a266408d80130022003c2398985134a09841d3895f01ba414430f834b001e004c008811b005e26942398985075226cc1d3895f0b5a2664325826101ba414430f8239201e1d5437a896f12ce008c1098e951eca42e438a4f658b5a26644b78023096e12d459488ab116224d4027812b03a63d94337461f81ba16b44cc896f004620c42f284b7096a12bc30f88af116a013c0e6812aa06b25bc4b38023116a2ca459288b101da40d2828c3ef04360d3a800c4d71fef173c34285ee9fe31af43004fef89f2181a7f6c0e906e93f8e187821704d93ade094826308e9269608d80130022003c4a68473130a00bc3258eb7134a0eac7f64eb78b5a26640098011001e253410c875908e6261437a864b1ffa3c1474f8fe30ada12bc75b861f21693fb64af80dd1fc716b44cc821919823c141a7834b05920fc46dc4f9187ee197c4294db98b5a26644b780230ada25c6257861f116911fe17e83d888e71cc4017864b023601ac0098011001e0e941d183a112be3f8c010888708fe25142398947087236e40b4897107a626a41ed8e0a9b73046c0088099022a422a239c9ad1f5a004c008800f129a3b6c239869b10d511fe23280130022003c017811b074a26cc1d1895f0b5a26641d0894d04321bd43258ffd1f2211fc06e834b069e20c4194900893c304541ba447f8236003c0098011005e0e844a685ad13320e944d9864b13a2251c21c86f51ffa1edc4b28fe30042221c4d683a312be08642328f911e0a15b444b847f132a0f441e982ab02c6027c2c186b90aa636e44f0869520013f8e84180130022003c017811b074a11941d1895f0742192c76e8fe31b7203c464d4fe380260044007802f02360e9432583a10746257c232869d0d3e36e62d689990026004400789b30dea25347fe82190eaa046c1a8896f12ce11cc7c88db90e7621a411a8bea9f230b24778c0dd069d36e64b789670fde2c3448587e30b5a266410c8f050ada008c71f87c7120b0fec06c834e88e7218c0098011001e26cc2d689990eaa25344b7896700463b6c6238e551c7e21a2017c473210600bc23989050f163fda482c0130022003c482894c92fb3f8c12d4905920a11cc232864b0236004c008800f12fa251c21c836d045a224c4d990510b5a26643b1896f004608648268fc51b1e09b445e88ff06260b9417188689313198c615497d920a16b44cc864b13a124160098011001e26a44478472805f11cc2d68999005e00b40098011001e26246dc87531fda26cc25a8905131a324c4be89950c3a3fc43318975135204f40748ead1fdd25f644b8472920b26246dc8753002600440078fed136611cc232811b120a3bc44af9067135a3fc44ca85e90b5a266425a80130022003c06e8f910bca03a42e4897c9fe316b44cc84b512de259c01180dd20f6179c2f2856f0cca20b47f88b5aa0cf004c007801112be22244ca906710fa26a2833c5ad1332198c06e8e7c920b26246dc8753002600440078fed136611cc08d890506de03a4087895f0c4a1b4c83388891359419e2f4847308ca3e427f1c30520cd3e462d68999096a192c08d835112de008c06e907b0bce1794092856f105a173466b817b16b63e4410d8b28920b16b44cc8989096a004c008800f08e6046c035841308721104221844502ce027c4d6886b0d0624144d490c5128a19243398fe30c4943162e486890bca265406e860d12e924162d680130022003c4828b9b128a172485bc65b0bc142be4138486a11f173c8624fed9b7226242d68999096a3fb2678c21919e220bc5ad4db988e636e4239908f1fee25e2847c9890c9616b44cc8761096a423a84ac7e310d1423e2d689990432004c008800f1cda1c6478287b50dee26744b287f51cbe1d24266822d0a1a09b4829c5ab171f0c2c415498189521be438c461f92ce008c19684ab86562c92239c61f13022614008800f00260f7419485ad1332192c08d847312c22e3c255836f06da27341a4897901ba092c85b8974895726044c28011001e004c1ee84ab215e26cc2d689990c9600b401884131cde25e4144830b08dd2e3e25580130022003c85789b3006600b42dc852f099a13a4275898d12ba171c5c7461f895600cc01680130022003c30f802108e625848298995211e424c2dc84e90a5d423e4c2864b0236423c1b7509382361134225809e88e712ac0098011001e42bc4d989850c9616b44cc811b005a00c43b084b51d3e25e4142824f0512257418586f518862d6c109821b217203741a2897508e6424a30fc011001e004c01884ab215e26cc2d68999130a192c08d802d0b8e187c4c487611d3e25e4142824f12ba135c5c7461f8026004400790af1366171c255811b0c3e13342f98b8f01d226741b7837104ae13ac226809e8c3f17a408d8033005e00b429785310b8616e430f9095132a04dc074810b1fea3ab404f8683135a20142258876971f16b44cc811b0be634cc0748b8ea18b1a5c2f8508f8236004c008800f01d2043c847895ea187074c09250c190a21edc4d050bd977a16d285bc10b013d12ae32580130022003c3a985ad133226144b38023216e) (ReplayFast.packedGroup 6 0x42c43688cdb1412171c2f784cd0f0214ca66dc9b1016202bc050896d09ae30cc2fa8f57105a174c2e887e10fc61fb4435873d144206a43e48e2b19b620aa368cd070da142c62f490b1216b1cc405880ab01221d4c3ad9075141142c63478a15011a023c0488697122e02b434180b10de6171c3398a290ca21a7434f89b1014225b42f084a50a5a178c427885302fa15b41648b29161a42463f7873f05da21a2368ca190da228543478a190da2218c2f4808d012228543679090a12716cc3705091811e023404885c70bde14b4252840f0bc2194c3228916a0eb14cc7ea85348da3225c2f486d1111a28a2368ca0510c602c4056808d00ce0194048884b07e62c546128c7108221ed43288a210de61a0c368886710d61f8483a8ca6a117022c477823e8fa31f4425f87ab0b4a128a844c3e314c9420e5328a911a122a2a833c37121220dba81fc2ad0f613826178868f1d5a171c0d48e090bdd40d6228880f10ed3f9e7ab85ef0bea1fb441685d10ba63f9a809c4a70bbe0d3c1a482c703ea0cb458f50098d7a05843244e438afe065403b45d58baa390a7fac7ff0d5e16a26fac335106535663448d570bc212dc25a8f9710d63a0c36d81a505e2356231dc63b0c6606940ba8df49f8f1ddc7d8c24d0e9131d63e08c749ecb0fa41fc843511d622d27b1ce290db61b742d7817916553b064fe8017002a00644dc4eab90a61b5c2384ea990d22ea466b82e516193a7e5518a8f1a4e29e274ac7490e8e139c12a80449ce341fc19888a29bc315b46eec06312a21f126e9c70f1f99257e4fa8017003200544af4dcd864e0de41ad4db983a2199436e400f801e3f1a6cdc00f1f611f4e00787d299e3003c7544be1801e39c259ac00f1d552cc60078de0812b003c04a49f1801e27c258ec00f1ba5024e00780928083003c0204097801e025a021c00f008527660078dcc808b003c02249ad801e27624d2c00f17c126860078b30933b003c6cd4409801e10224ccc00f166901de00780768fab003c3ea499581ba074c017905102563b04458804e931b1a5c43349858ae6155a4bcc18702cd25d616682ae92e30dfc663496f878e07e4120496787e621522d6c4b7095e2c7208dc7f50e95027e37a811b013e11cc2d6464b8b861dd4297461f8be616442f8409f96b2270404f45ad9c562c3413682c3165111ce11a8e9d0e75046e10b809f841e2c7a037c3a10872352a035c00f0086010419383291372344c4a3402f84260cac1a5402d87420dca011c0f30249004e06e874e802304541b7400f8b5a266408d80130022003c325802f005a25d41d583a7074626cc4a6898504321d8c01189a10dee3ff43dd85ad13321c6430f85dd01be36e44194023801e004c00885ad1332046c017802d12ea0e9c4a68219074626141d589b3114a251c239899d00460d9484988090ea216744b84023801e004c00885ad1332046c017802d12ea0e9c4a68219074626141d589b30c9622944a38473133a25e4035806f0f6a369c0368023013d01b64059012804711cc4ce811b005a25d4009800f0022192c01783a3130a0eac4d985ad13320e9c4a687631d3e2584757898d00da26b410c88a5128e25bc4b380230332042c0b1837507a6070c11683db038a077c7f1826d069e265418680df0d1e37c2037c5ad13321d8c10c896f12ce008c38b871d105e1bec37c8e21068e0d2c1f884b71ec501ae0078013002216b44cc811b005e00b44ba83a7129a08641d18985075626cc452894708e62674035806f134a0f4c0b4809b0aae1fd44b849a5801e004c0088945023600bc0168975075626cc03689ad0c9616b44cc83a7129a1d8c10c83a3130a0f6c1a78347105e3ff438c8cf10d2e008484480df134a36e2678c5ad1332004c008800f023600bc0168975075626cc03689ad074e25343258219068e20bc7fe87b510620d3c05c894507462614452896f12ce01bc4358867084a108c3f087ab0a6e155c319863b0b0605fc6fa4979801e004c00885ad1332046c017802d12ea0e9c4a68219074626141d589b30c9622944a3806d135a01ac037868312f237741e9886707b61f841a3882f1ffa1ed43d5859f0aad25e634180130022003c08d802f005a25d41d589b30b5a26641d3894d04320e8c4c2864b0ec622944a38473133a25e41ed834f068e20bc7fe87191fea037c6dc8375134b08b47f149798026004400783d107a60aac0dd8643013e20244b8c7ab0f6a2c543e589a880db003c00980110b5a266408d802f005a25d41d3894d04320e8c4c283ab136622944a38473133a01b4035844f0ffa21dc43c89a908220fcc7e58bcf1bba06ec860811b089e40fa40fc6630dc500ce3e183f510a100c63bb8bd0805b16b44cc802f0c96046c0098011001e037401689bd074a0e844d9894d0ec608641a5834f105e20c419487170bc60b244269008805b03742d689990c96414432580dd006200cc01685e48e9f1d9467840338b5a266410c8831069500b60188465005e047413083b7108e16b44cc864b006211cc4ce8465005e047413083b70026003c00884b512c21de4019802d0a6a170c85889948c3f16b44cc896f00460d2c1a7883107e2179425b8970806311cc4ce802f0c96046c0098011001e25e41d489b312f203742d6899912de00cc01680130022008c007861f069608e41098031096e))) (q (q (ReplayFast.packedGroup 6 0x43b477b8e3d08462fda77bc6931ded43b63108a15219b1a54856c42510d538f64d880a11c79415e58287e11d9d340e51286d10c4217a458287e108ca218c63d87750c3931ee871889c985f1d4c3b190cc960b019482b8753081628346178a250ec61d5436889f9143a340c5e8440b8ea61c240338b05144a102c50e875913f20ea463d8cbba1da08a2205cb05144a102c65d89f90eca2822582c7530ec61d543b089f9143a2c1450450578c42285463e88670c4228540328869083628046178a2508262834683808f011a02443418689122e19243228165215a03a408789f503a60e6c82b50e18dea1cea856c60706ea1334250822d0e7e250c22e8a1c98b30e348564c2f8c42285441a886196de28a242bc6571861019603290e090931bd43ac8cb680cb1f844248d0710ae27f40478863011a11942308621142a02448738917185e1bdc5f68a210d061914324855500ca1eb44308f3f18b130be8778a1d10921f844458a2510ae27e405880af1ffa1ed4617882aa1df27f442b89f91c371084675c2371b9921264fe84210c4228542328863016202bc047808d0122386c675882b1132212468387730f0e439c5f98bed122e2834341864521ca17f270dca2913fa215c4fc83810842188450a89b1014225b43da884f10a2361c5f68ba90302199c36b83f51c3611d242bc0b1015e43843f08857144a1e24415888b0f6a2c5451450ed815e02ac1448201050d43ae05780ab00ce210c755c289050e080411448578c4228544fe90e10fc20e1441e842108ca218c4d880a112da341c42b8a1d0dea1d543f687ef0fc62884871878b141243ac5148c751b0e2fb44608eab07ea0fdc45a50eb811a023c0488621142a27f487389170f961eac3d6855500ca2e4c3244065811a0194874801b055a059a874c08f00ce250c0b282aea1cf1a245f650e5894213e2871c621016202bc41587cb1131215e23288630c4202c405787771056215c44c50e197ea27f286fc835145143560bd8470994f0fcc1938348987726c40508bea97bb21ac0d485f08c4330ec4468a290c42329c3068617141a28242e38cfd1fd22f7267ec3f7194719b44294bdd8c42329c3068a0d0b8e2214516888d145222445128ba519fa047436989b1014225b486f8bdd11562ca446088e121b243540eb8869143a0b9423a8399070a27e465189fc97bb0fd44d880a1174a214446087c30f7e108c50c8a2110d22f743f78a1ca1bf18846538617141218345068885145a22445128cfd111a28a408e86d3014225b445788db125a22d40eb90d107320e144fc804b13fa437c50e8ca38eee328a86fc75b09ae42f428850d187ea214416184769fd319ac25885e0994f22145168891144a22342328621016202b4055806700ca1b445068d070de61a0c5f6886b13fa043c09c84111a36329a67ec885145a10944488a2510d622145168621011e0234048869f0d36283468389170c1a33f27e7c38506c114b605680ab0a5a323c2f980cf01d204e275bc4b519253a563ad873899d3403425c4c99840a0f62310c62119d130b61c1832721a118864fa8621073630ea310c88d145230b4335865b0cda3fa42e389f50da626c4050896d0c4227f40798c990be6187c74a8c3b07ea018c45a88b912823f3c4178e7109b23adc042841d0d460d8486dc2ef10d13ade05089b112da22d47e78331117a23bc5948fc1161a0d840e38eb704813a56079861f1932223451486d310a230ec050896d1d2a0b0c0318b291282436c35181c7083e11c286dc9b10142108475484709d2b26c4050846f083a108420f8c41915a250435146219fd2171c62088851fd2223451489f5112e281441e808d011e0244616865b122e19442e385e91362028451686d121b61b9c31090df21b243545868869143a0b943f0877508de3a541f18b3f1401437e4fa888d1452225c5028c2d0cd619b4050896d16520fd442890dd858e3bc286dc0f10d3e17c2620cba518813b7e2ca8edea1b326c40508423084a2c32616cc2d1fd143564d880a11dba2c34809c42317913fa667489f51a0e28344468a29136202c405680a1011e02344b680912026182437986830d621a9c51689170cb617242f180db0bc2382c4278f970c66219c435855f1fd1404e504889713ea43544468a29140a26c4050896d07e62e5c6128b15096219b48094fe9859206942c78fe8a1af0f8c42850d5872a27d2869c3f508dd43462108b3ca19f15543224b038ee22c0a67ec0b1015a33f437950cd97a227e267ec6a70da22832650c38519420e6c67e50cb8ec22d6a5cbc395184603745cb50c983921b72863c2c308dd43160c0834884f70dd413d836ea18305941eb50b98f6e1c5a858c96d014222e44d890b10462228a858c9b1014225b445c88b511462324195829b03fd3d9e7b385b29e5f05943264ccd864e0ca466689fc994702bc055824f074e0a1a368c6d1143a327c3b68ca299b70cac7974ca39432336c50490b901d212d46514c9f8da2287464f90b11acb219c3f085c71aca17ba64fd0b901d2327a651c0ad0156171c65185e4a173341c8588c9a99b71b4450e877519b602c405580690a6614d485ac49d099142c605880ad0d061a3c3798a1499b71b4450e80b101561dbc2998535099a12942e380b1015a17bc341868f142a1bcc32885e08da317a405880ab216a) (ReplayFast.packedGroup 6 0x16cc0e486950dc1036628589f9198208641338a251e0a15b42ee89f5072a1bd4239862110c63cfc0328a051062123c1a3834b0592036406890b1111e1edc514450b8c4228540328a05136202844b6850b1b0a32844b7888f14523ccc65688c092df01945028621142a099c512850b194217744fa8395188e361419482611362028450e8c7b13fa10ac6b58b1706ba37a43448d89161a231446a8b731e1225ba63dc065140a02bc0558c7a9943188450a80af01561a4c5f38d6b143a27f463dc7771839142e2ee89f50c4228540328a05015e02b4050896d140230ec5148d8f1f8a142c04380890d262ea45df8e8317ce219c2098667143a1f842c988bd12261ddc21a8cef1a7e214450683db1796121c3a48a09045a3c6c0908c648a17099c5128621142a17744fa8395187628a47e28d8f04c2019450289b1014225b465087c100c622f4594893311de31ec4fe83a108722c146a583db143a374c6568b0d03921a54370886b0b663c1c28585090e321cf4109823e995b1fbc43482ed21c131ee1ca89b1014231ea650c621142a363c1ca89b1014225b4428884f07b6199c5828b2913fa31ee19380ef202d30ee0328c2f911e2812582c0af015a0e8421c84868bbb01945028c2f141a30ec08e8267144a188450a89b1014225b463d89fd06fe361c58283ad13f208641a580df01ae17744198ec7119a237407f81d51f722efc5864b0584ce28941bf8065140a30bc5068c3b015e02b40558b05041208644fc827f045a0d6c1af841301d2121c6b7813698f730bc5068621142a019450280ad01560e8c656810f026e18440678a09096a179c3318c5d911e28a261dcccd064e389c4fe4c2f8c422854032868f0b8e326c5e68867174a30bc1aa81a905e20ca461d4c2f8b8e188450a868f136202845e6886710661bd437b8e08960b0c9c05780ad015625c41a583db019e121c68681369443099c5128065140a1c2403387530ec627e41d68cbb190511ae1338a2500ca281405780ab0ea61d8c3aa8cd288170c9c6d2426780ca224c50240658e12099c032878921d501964fc846b141a099c38480b1015601a40328a090c1e1e1c7ee90b50a6501961338b051442287437a806508d6283420587e1016202bc61087b5107e20aa510c06506a2099c2358ccb141a102c58287e11e5a282402484b50a1e1334445c7730e8d1c3610487b50e2d11ae3108a1508d627d41338c2b0cc6437a368c11920cd11ae58282670fc211ac50e8621142a02c40578773111620ac51486238f6a30f2235c2670c42285434785e9016202ac0488731194a282430d87871fba3f5429942678c422854512846b143a218c2328b050fc21f8c51090e30fde1fb40328351136202841338a0d0d1e1b443868c2f0dc2317408e86230a0216cc4968c7b118131763108a1504ce28343478a2508d628740328351160a1fb43f7886308ca1f843f18a2121c61c3461786e118ba31ee2128bcc98bb26c405088c5115a233c49990791df930be3aa8621142a26c4050896d03a2074c0e588c51182233c45a8efd0e6e135c504878b13f20e647f1470d8c4228542e38df884cf188450a8a2508d628743aa86f50e1a27d40e98c7b0e2a099c2b58e5a84cf188450a8a2508d628743aa870d13ea0e6c0e98c7b16b2317458287ef0fda26c4050896d185e1a54432808b118211d423888ff116a0c440be8266985f188450a8a2508d628743aa870d13ea0e6c0e98c7b16b2317458287ef0fda26c4050896d194230bc45a4ca188d6287437a8621142a28943aa8c7b0e2a1c344fa839b160a1fbc3f689b1014243b43eb81d30dc23cf48214c7b8c422854512846b143a1c344fa81d307362c143f787ed0fc6119443189b10142256c44c884b17ee1f1c4a58c2fa1da23025fbc2c3059211da4adc56f0ad21b8a386cb0508d628743f18a2500ca043c4ad8ca10e19256e032810f0c422854512846b143a1d5458287ef0fda1bd4050896d0c2228248658c431d260b1c43290d91b72391c594470d8dea02b405580a112da04e409f80cf074e41444fc82191ffa3c141a7856d07e20fcc71d446b944a2c143f0806508ca218c6178d03141a11ac650870d0fd6288487187771c7a27e2386cd03141a28942358ca10c42285403289b101421c344358ba90d061a5404588ff1c6618042fe89f501d213b40e98129141211d4238804912870b04188470d9a062834512841b1402109458288650c42285403287e1185e1cc44d880a112da36e43869057141212d47238943115a23044ad88b5058e364c62149438b5e3a32386c70d1d9e2822386c621142a023c0468091096a2d6c740882d105e1bdc3da870d0bca288432980cf122e1eb43d582ad0aaa250c8748113019911ae6818a0d0c4228545128065160a1f8461789b1014225b482b8a0917ee27d40878c7b1d26104c43284251b720dbc1ba8377074e08b44fc8fe3043237c4235826c9d2712d43108a15136202844b690ef20f6179c2f28665105a21ac5d48b5b0d2a0b1c74950ef896a188450a8065136202b405580a112da033c09b83a713f2086406b871913021bec4358ba911461a544624c7b944a019458287e1185e11944318c7b0eee27e41cc8e3d84323a725fbca251a06283482b8a090c4228540328b050fc20d44232886303a60e6c63d877713f201240958129016a)) (q (ReplayFast.packedGroup 6 0x33163c58cc49f8f07040dc86489f7f194c64e4fbd8c7218cc0d390189f770a2c16e4f9b845a43827b2c5c718cd3cce08880929e5b06f40664f23885a2f2278dc3af1b413c662cb8f169db70b2c1924c198496306275dc60f11413a4e3db8c3c9d1b09241424e8184ae1d22738c1c10e921d1c72dc5a30141393e16b83d08bef1a7c43581a90bed38f632d884e9c731f8c4244e2d90d6219c31982f10b1e307a6dec6f71b7938ae26b8bd69c431d5c5eb4e098aea15626f8c6850db5376e5438219149937461bc838b149536fe32786450312059a6d2c0710d01366e065816687070e0c20a8f149b27019400a8d9a98b32b6454e8c59148135e6331865b15912c862e58213164135de207864f0c8a06246b7c57d0d013466125836c9a1b03741c690c29a0f07ac0f6818b00a204f24d0c06505562682681c191082133d67008a8e99df13a42fe4ce59006334e0328017003200544d44cd18a6214cc2bc84c8999b3ad45234ccb837a2d3a663c05105113316028828699770c140484c83822a1802048c065012131fe03286c51bce005c00a8ec1008601041ba4497905a125a603c3f3180d308e1ca8c2298f71e446df467d8f76339233dc67b00e619f262ec8631f3530be4178e70980f0fec7b24be184c23b6a2d6c0290b592f6e01e8fda978300a4727426990c609a23e8c03b1c55150e2a187d0960b0ca47df4a298736403a512c0a51e4528664cd8e38942b0e348074a0d871638824e0c759138128262d38dd0940b1d9c6ed4a018dfa31fa4fec7591e3127e64008fc693eb00f47dd49b1900e1d424bac3a1204507f615e81fc92db0bf475d48a18b3a439244ec20312e918860658fbc88d7019400b8015003225721dac065002e005400c89bc815f301c056c065002a006400b89ac8157297c1278aee814301945e04091802e2f82033caff1d5a2b12032c621142a019450c83b500ca28640338a2480d3198c614406780ce27e45028c5d0c4228540328a1900d228243c280af015a02ac23586630f6a024405089fd064e22744fa83ad05120a1c104822d0696033c6bb8d68913b019450c80dd1972179c10480b1894a1cba050cc4b1402313458240918c4228543318c4b140231344504067940a0e4c6418c2f1452188450a846b0f6a198c13080691412019450c80b1015a02ac033872f094a028464985e1019e0374506883113ea18442998cab027213b44fe80e919a1019e23587b50c42285433180691412019450c80b10156019c04882090e5a08944e285350a5e007c44e87ad0fc225b44fa8c7b141a13fc63e8bda92db42ac65c40a18c4228544d880a112da17942f388310cc21994727834a995f0cbc5b24c9f885637a2641c065143201a43c08a08944b20dc5124a2d86f2331a430c90b161901a63108a1500d228140328a19076b20e4430408f90a61b741648cd71ec5023634486570db501a60348caf145101a64438a2d00d211ac3da83b500ca286405880af0e4220aa034c621142a0ed4280808f011a024403487e110ce355c6838683122e191450ec49f098514b63df87bd16550ed61da8065143220e4514846b0f6a1cbc3108a150cc620dc2968a0d0a0202c40578c4b14023094502882b110e1f8451688690826214c43383db0d060f4464189c48a5b14b450e86210bd20ed42808065143202c40578839106e28a4512861d08d6327c3da8a2d0ffa20aa296c5e90a02019450c88370a590ed60328a19076a1dfc51243b580ca28643b683b49943113c1b643b5876a2874280883d0a5b28340328a190c42285441c8a290c3a198c2e38c2b0a5a27d21dac06514321dfc3c18a2513f20e4c0328a190efe1db450e8621142a1e0c4fc8753136202844b683b513fa20e451486631db230947458a01140a10e471389f5194203740248c29099a04ac41685cb0e7a14440e485af1c553286310850113ea189406e804919890ed60328a190efe1db450e878313f208dc193835f06b606a43108a15194228146578a290cc6221c3108a15145211ac502841306a226c405680a112da28b42188d8f10a60f6c16490af1c5a04741da4caf80ca32ba650c06514321db450e878313f208dc1939011145a188450a887910c1320e31080af015a2c1424383ad19ea35e263dc0b10156184429a4c6581ba0df41a44c498d262f9a622c50d0daa30ca61dc4211b992f6e4038a2c80cb01945168879145201945168887140a0fcc31090771429288615687ac92df091c1b64711803603922eec64307a5142e238847705c60c42235c6211889099e37d81f10e2d03463fe8bda80cb099c51280650ea61d542358a21143a27f44fa8c49064e32e40328a2113ea11ac4fe8267144a1d845048755143a1d8c4fc8753016202bc055820919060a0c1168c6501e628345e584ed0fea2274299406584ce28942ee89f5072a142c4fc821900ca20c465c406580ca287428589f90432099c5128621142a26c4050896d187628a46c78fc5209a3f0c45c80d1105e0cb47fe88a31302346450440d192da02841338a250c4228542ee89f5072a30ec5148fc51b1e142c4fc904d11723f0c10c89b1069620cc068871081b32c9433288b480cb01945028c5d01b2142c4fc8cc104323c142b686f50bba27d43108a15136202844b68d8f1f8a3f0c41988b500c60cb459289330916260439c87ed1c7e) (ReplayFast.packedGroup 6 0x471e38c91c715d547668ec91e7838206e432351d9803647628f2c45708aa005a0c2c18502cd478e79f8a8e98f32b1c5798c79156d478657f8af718ee2bc25dcc329177132fe3908cbea3bf04f409f818b01c9477637e873aa1e743cc52b51db8b8e2a0265fccbf0136103c00d801f099201cc8ecc1670c99475e57c8aff18f62baa8eacd1d239d474e5728abd15c62ab48e8c4d71401473e38c8c7b043229728e6d1cb1bde473457b909515e1473643491c7238a00a463d8a1f13c6375454f51cb95ea425457751c99b822bfa8e3cd1d10d21c648e24ef99df22bd28e2cae50fc62b8a8e1c7870efe131a65fc721197d46b657f91ad15c1456657e8aff154a37bc8ac4cbf803e12943a9840f098e1dd43c58cbea37346e457851b5a36a2bfa65fd03f1a3a104c3268645079e1a0c35f8cbf040e082443591bea3831c6457451bf8e322baa65fcd1d082608b48dd91bd197e31dc5724cbf90da1f8c65f8a5ca37b296c65f8ae2a377298c65f8aeaa373277c56c8abf236f330c87851b595fa298c5758dc51ff9343e5748af11a1e29828d9caff158a1a3c56f51a9a3522af28d8cad90d1e2afa68ecd1d15ca1bf457151af958e337c57051ad8cc617828d5cac30d1e2b728d4c68f15ad469e3318ad6a34b1bdc38c51a3864e0d6a8d0c38f233f0c9c59c519d962a466e4278663153146662078644a32f101c03b51958af2130a8c9c15d03220f5a8c8cb4506b5463e03b918d8a9a2c728c5c1bd036e0f62214c75521c1109e2138429161946260e486dd230f06ac0945185846a1f9c39d4f9384623e4a8a3c017228d460e1918777050d4606087860696b712d46348b2196b63a2c2f38b210bc145fe3fc87fb1b2545f664985e10b922ae28bdc80710ed454e1249152a2f31d1c3a8877104b145963b887489c1b051c706512d89da44b28adc6c50d86024289bc107076d21ce22b86b710ed0b3e0dd83d91b3a0b3c158487190e61b0c43a887118fe379e12b837522b617ec129487390e6006c8a18de708aa115c89c4de7a28621dc3a2907890e721cc43b8de708ba457c303487388aa115c4399137227202b404b916522ef0dac3a8517582c611aa8b9c8d3029945c6087916f87460dca8b6c8ff0a1545ae1258374a2d3092c1b9515da2861b148ae5167848e27828b2c01909de1bc28b1c24f16cd45860858372a0e31ff4838515f89e601126f3c1151bcd45768a186c30029456e4f0837520f2379c8a7804093c3115c4f0515987e611c28abc4f51a6e112c22680aca2ab32ec3a651538ee21d328a8c11508860dd289fc4f50886110489f514f89e61d428a6c3a11721452e21c83d2a293093c1d08777199635228a3c015003226428a2c5a703820c1c00b4ed7839a3b5a8a1c1130c0d45066c98370a27f005c89c513d8ffe20046c9513b91ce22e289cc4f309ea0054022513784aa005c4088daca26b006400a8017004144ce12b8cf10c0d44c65ce83c30ca23a8283ec50f20fa144a897c39d0092049a137c39d009209ba896c77d0e9544ae22a904ca2530c9469c4de79022204c6c946f19bce181a30ec057027a04dc378861ca1571ab485551278ff60c644154e858fd63a127b7d0311edd44961d18bd299871a3c331885319862f32891c65b0c714486413882105b93bce324864502ba153403b473588421cd44344dd587e63bcc2388b15184a0b0c754817b1ba936662028d98a23f447c51a83851461447e1cd838914cd37c63298df09c2f1d2470b874c9e270fa41948f1318950aa61548016a23b1d443a4876f09ed446e20083ff00ed44663b780aea22f101c2028076a22b21a45d48c1ea18f0b2486342bf858a0afa889c381066208bc80851118ff21fec00a510fa21e29643ae8ae2a21f1d543b18a5a9c872ba43b18a6080cb0194721400f80ca003a3e9c0650fa533c60328cf0966b019459a4b3180ca2cc258ec0651639005e0328016802b019400a401980ca00626f3c0651bcd269603289a49a6f019469b499d80ca267260ac065182910260328408933301944cc405380ca014a02ac06500a92d3e0328b4e80ef019403b510da2162ba441a8ae6a21720e441b8afaa213172c2e68b44a20f01941e883d3054a057403b51058eaa086c5ac82c9068d440e3ba87ff09d61d2a880c0650122005400c8017008a1d2a87fc7fd01a21d1c27580a0a1fb1bd43aa871499530e9c65450b98dee42e287dc2d7045143e61d38e24a1ef0e347da4f0180ca00647804d2180ca1afc3608d20941b227c594832b141943d63db8d2ca1e729bc11b8ad8a1e31a3c2e3866318fa363c36e8c291d0621ac66b82f114491f5603287d50f5915260328077133215243224f0380ca00647814ccb80ca0dc43a68ccb0e9143be2d090ed8c9e2dec32290eb8312366a063c0c7022d43a622883d1060221da6cec1c11b39439600e801b099201d411450e38f621eac18082aea1bf019400b80150032251a671c415070a338a86cc2ff055d3f7e11b8fdea18716742508556a16b19d432450b1803e154415850ab80ca153403b867502ae192283dc77b0e912d9e3be8b66a0f3044c1ba50578442375a826c81310ed356632985c91ab1366e0db8d9a9feb13d42dd8ff4a0871db43a450238ec212d4286501988262f7a80bc15d07ad403e2098bcc9fc70a943d64fdb85f220aa7eac6af19dd))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc55a44c586de0db402082511b250366262888d098e03643c584a50ea63cfc90b4427945626ac4f78aeb15222bf45798a6314f60cbc11b838710661c642e58b9921c20d6c107889f0b26109a262c0d90ea6466493084c50eea12948e48683112e2cbe597851924aa31ec413c82710cd131606c919924c230440c284a5098a01cc92786830ea649968e48dbd965e36f492d524f8d52317c35692650f1e19346cd916b249d49963268d9b249e498e12b8374a4c303643a984c70f1648e292dca8f085629e26ded25b085636f4543525ba4b629c26decdbd1515496e53a8ddf1ad946666089198a42f2a1c90b8a8aa4ab2a1c20d8a9aa4a33d0c262857d0c8947ee547841b15451466545841b153d036643c84c70a4e221406c851924a21e2c44391fa87fb1afc36083fca49f00540b351fba2421d4c8e084a523f547065478afb14c229e45518387082a217206cc88710f2036281ccd9306e903660c291210ea6131c3c585270a32494468e84a51822132420790390c8a1934039855d0d56059c6cd80b306ea08b48fd8ae9134e27ac5138adf15e22bec5308ac5238234cc6498217041e136406c51fba3f631ec900cabd234e324a8fdcd2f238f41dc56d51218eea131a666d23b10a630c46974367999a2a8a0c2c72106ce06142be8a098f0e132a1b3c72106cd1b466498abc87970dfc5384367a49e127c5048185079626641b38529854a1ec21b3c3cb141206144cc86790ce615f4265878b0eea14a42938525249e127424f84a523f6223c202925b0ea6448492a8461003e007422681eb01ca0d9c1db86d0a243104c17f82f9238e0b721e5c1850afa132c3ba8a09249e127c24e852524b6104c2528753240235dc3278675079e0f2c03b8b232242471e10491c6a4bf324c562525d8b520062900ca09249e127c24e852524b612940e0920123de2c2c3fc8018a4b7114422980190d7e200c2d452598f061e2c26251fb838247ea73fce7f1579495e6f6923310d221ac5d4884f10a60fec92c909524ae1a5456c525995da29748cf8a74a4af42543de87eb143147b653d832723d9495692a8461037a07043025255889a17f435c9253802e4862928c6bb0bf9493e0c2924d8e423042925c3cf0c9d28263908a08a493312c5465247870e2ce2392c01d0aaa1c9279cca631e722922922cc291491490e33a8076a483171c562523f8652308a8f3ca8101e628ca5efcf3f23b61782504cbdf030a479c31e83070382304400f8a09003148f60de81b9019a024a42eca8f14f22bc442e8a60a4772a1c5ce8a9aa4733cfc5458a87151e376c85c43fd99a6006400b801507f947ee04d81b918be193a5efc18510b20614608840f082612943a98bdf23f6479a900c683082648028f3c185081e304400e87258e4a193a5efc01d0e4a21d43274725831206e40b341858e421c940c2840f0f620f3c32647258e421c924eec01517bd1c960c28725081e479c18389dd141219124eec40f13b90c1e18387aa830b1c840c24bdf97be2642910cb3f2442191291bc0150b3e3cba91ad09515120ca41f48f83204948ce57b8a7915e234245305231958a2bc4917cca51569420e5449083149928762b98a1ca45b2a3419483c292e700944b94ea586523a921b3c13906ce0502915cf3f152148a61ee8c22a44f2a7c84a8a9ca44b2a445528a4915fa0ca45145223813a1162910cc5f093e025a90fc37f0691487653c840b958a102c523521b86fe29ea90cc6b9003200544ec52179bb64692909cd93022648462778044a407127427b4dc1819604624f8caf7104f1f8c5784185830a103c901864510ea1a0c6e091e70e4a223c413888d13e2122400c864d0d720f3c1e5815d242212ec3c58077044e0b72908c413094a1d4c265855d242221ac9095215994a2b0a909c9ab158e2bcc55b920b1a81484620987530eee21ac907caeb15f21bdc8dd49f1881e131c293864d02ca27644f852038e4a37049018413094a1d4c8fd9198a407103c8f384a50ea62c6400c801519a60ff64b283fd12ad37060c2840f23ce37043928413013a0c1c181843b08a2112c326864502ca02542449203106a1d44903920d8d0637042528753111a1b3c90280e9170a180c29384cb0aba482e68e8fa310d6482601c8aeb15f22b8455287190cfa36e410988b51c922c9405a85e4a40f2c0453b8379154148164358c5b14f5480e252868324031d4c5974185881e479c0c249dd8c9a006400a89dd099147fe1948faea3fb2aac56c8ca515750616207864d030a191443a8579094a1d4c3ba878b111a347479f8a871bb61c620c2c40f23fa1912064c0c9030947f62528753082621d48fdc683165d47e655b8af323ef329456351f595d62adc57f8af31b8a34b28ecca8f154627345304579898e132c00e89dc8a4b14942bc84ca9b83146424e84c6997f2bac5318af31b8a3302597cb2f10d62bfa597c86b1b811c9665f801f23b22cbc39291f5002e058c0e0864718be15343c084c2a3eb0c0c8f4c2a7040d45162288453002d2cbe8ec8cbf003e129420784c70a3219140e09145002e094c0e0801708a20a9c0508413207e2cbc8f451f395c6425457251d98e4247628f8ca8d184628ca8f7c30705fe1eb28f6ca6315fa0e4c5318af3167229ea8ecc01f0992103c03991d8a38f34748e351eba3962bf28f4cd1d0ea6) (q (ReplayFast.packedGroup 6 0x1c84735849d0ea63e1c8e488990d061aa400c88011d2e36f27c3c683094a1d4c6e091d69cd71a0c44b8e6b0eea1e2c90b4e6b8ea639ac3bb92389cd71d4c3c78323090e0e849324dc1a556219a201ce6b10f2100a430cc370ea1100e06c886100ea127c73583fd093a007c0c2840310b6206482d875090c31c8426587750807036424f864d1cd61c8442583fd1dca1a0c2448185094a1d4c978855d09761e3c130920907b6100c43080191b821b3c8e686831f0e45ac87c80e9241a2e5c5244f879a3a1a0c90391f9145626ac4f78af915d62a9457091bf14f636e433e8213064e22e47c38348a3f3481c979899f153e29d4210920b2409370634186a71b82448497991f890c31a0c2c186b90d5221849598aee90c3218455b8af3188a2b82904c0d925e212ec2ae8075093e0ff43268e6b0e42050c772801f030a0f44158809d2411473657a91cd15f9482644686cf111e1e3c341920904f643e4074920d154a2b846868a48a41b483443387e315b22a746868a40a41b2a7c56d8d0d14854826446888f1a3a1a0c24484a50ea6481c90692f3145626ac4f78aeb154a2b848df8a7b241236e433e8213064e22e445a88a31c920312979c86710d61f8c96d520d911e2be454f8a7508424832978c0d9093e1c841fe8683094a1d4c26592518f164942977c2f705b94bae53b842115414a3e54d8bed14e149663f889531ea5493e5718aad194a2af28e1c7e315e20fcc54e512195622bb46528ac09fd72a8c7c2cbed14f139ae390883a9baf0a741e845dd8fc6131e54f8bed14e90ff67728f8524ea006206cd1c301b20ff42ee84c724b215cc7f544c78bba061406c83fd1bae39ac3909121098d39ae81f864325a9131e2528feb0ae6445c9278e6b098d493e7f5864307b20a9415587a900ee1004263924f246d17761fe80d9030a35546eb83fd01b2061494787f70bba1eaa947c683251e15cc883528f9e5e1eac61b89909fd719341e687b09cd71b040b28b33246d375e322857324b21c841fe80d91de60a9432481630c8a154c8908185094a0f4459f82d7098e2cc46eb8016898f3fac4ab43fd8e42131c1fe48619a3a21ac7d191d30e321c54163886705e239ac3f189e3153e1f1c21288609cd7277c56c8a9d071e10944608a1911f6074428543fd9cd61a0c89083fd0e4212943a99251a37a483a8e6cd5b15dd46f668e886725a21c648de82190fc62972735d12107fa036473587211a3a0614252875324a24bac3c582a107a2101416b83ff236a473c8e6822d25bd473e68e92d1239e4b7438c51cd9a3a46d48e688650e7646f2910c5c716c90ff606c8e6b0e4206143a9922110f24a3c0ae84a507fa0a9c1e88887082201d42645221830a49aa735d12101b248843418e6b1e5e25744b292ef1ab62642977c0d90e4248847358f2f012a12943a9887907f94bb695892a0a5d71914324857302ba01da974ca7508422a7a973c04100860ddc1bf837313714b9634191471d822fb41da51218e4244827d2cb0d0ba63e92971caf515ca297453a821912e14b862d185a70ea14b7e1508206a5bb086453052d999924b6296dca9d084229ca96ccaaf1526314c53452d783a6290296ac2ad07b147ce5388a9b084247ca969ca9b0f6e2a7a8e8caff15e22b1457b91d115694b468e28866a59f1f8c63e52cd802e09448f452cb8e3248069008ae88c8f058c3568646a3d347a400b52c99d5a2afa365c09d0d954b1e8e29270a58b095c1b640d9a3860362961d2bd24bd4b0693e8ac4a4ef49dc57840d98e42036295fcaab15762b646648ada9a5708dc69552bd90a60fa495dcc2514f94a261f49288a573042c6c94c45958e3acc64984d718894ade3538644a1c72be45798a63156e29ec56386fd250924f65458a5d21c629d2488c7e30dfa280463b8867007a0bb42c881ad117624f448886a1086a2f945f08a50a56b29fc20d8a92a567485455952b190ce4ac43f18af1157e337c56c52b195ee2b0466f8adaa38f471c57b52ab90d64aac28c52af86522d92956c0911b260dca955c7e3253d4aa65458c7715114a9e06580409d633ac454852a595f22bcc37e8c78a5472a3c3318a84a5433acc8d6529f9512106c54e529b837e4a6a94ed1ab15f94a6e0db86469f0b154c7c250e3865e0e1c87152998552081a94bc041008600b294aca850d1e2a02949c38f15494a462a986a90c894a3e324864d0d7e317a946c1a5029d3bbe37f8eeea5170f141e182e905314a261f98a7ca50f0ec409b528589ae3f7a941c25106e94a06038815b012a0aba93fce05142549f63318abaa4f717940bf85e084a702b412989aca4f303e45ed52778cc62b6293ac7ab06021ec2939c37f072a28c2938ca87162e29c2937cac5173e291a936c16101253706125836d06ea0e9c6e0526b90ee1914934c5a118bd131e3c584c6a4cf29f42108a64a42f3cfc90b513787d20f12871c42b1671304615487ac81b3304406c4cb185461ec206cc0d9196249643c5807300ea15cc928864d1b86006c8714cb181b206146588775226e103c772524f9dca15348cc86490d5a22628ccc15702c2466403b5137a49e1f843fd91110ff232ec8bf80171e0611ac4ab837510923b027a1c37506da44dc0204cb19e8632c43c7526187d239ba927c40f0f55485e5438a4d1bb63c1454451999cf6024a5cccac515e2) (ReplayFast.packedGroup 6 0x1d4c06a87810f0648cc06c87350a5a192432288a1167e17f43038625025e1c8c0988f43215e0f6c42992770cc646827a1c16308760f3c12e8f429b87153c04b48278a9e0062296c6511b4a14b46e1885307b6209a6e1c9a7144e2b7c5788af714c22ad474187e3140231dc745886709a21a543e8482788720f4c1e881650c82370c6b38e2706ea189407488270bf9370e15882fd012a0dd48b884a301d2209e2668dc31402209a6d2c0751b4914b63289233109e214c164925708260f6c1e981890d0201d42ae84130ca2214c1ed83d1138a0f4c0b1864102ca213c164915903de359c8f485830a5a29cc56c83fb1b0e10c450c452d8ca2213c42982c9234214b450f89e3133e29d46c3843107f63a3a296c4130ca2214c1ed83d105161f8c37e8a0118ee219c3d3803d099a0bb434a84930a59468652b8adb1a1229ba8acc84f10a60b2415882df012a128c266915914e62b641fd8d871d0628628acc84f10a60b245008a1f13c6267c5588a5d14ea2b6c7ef8d871d060fec74587011d9524464888ae09f0f1f8c8904f7d98fa4afa7b0d2c120b533ce5708aff12232dbc552473581aa2262375cc25154114b63038b9519e6189c1e983d10c820a2c25187a7008214f40f7892b115a003483f89fa81ab225c06a412d9222425206ac0d50f021e0c375812c88070fd48638850825b1d4c20184130259100e8f58def1ec228ac4d589ef15e62be453192a5156e2bfc5638eb3154a456467e86fd16d608d458a8fe91866068446090c7116904b609684031346279c5118aef15f62bd455091eb158610942118edd19fa14b458a412d8ea6438c952822d0259100e3a98def1ec21cd4096822d08062bc45768a9d157e2c543df87bd19fa171c2128423174a2862201cc77158244844328f86825b0db41ba83b7026204b420147359bde3d845ef92db10ca46fc7c392d9156229d454f873517c93d869138f61212a286c4ef899b1baa2bc27b0ca1f13c6267c6ea8af68dd7035432481630f024adc4508b3f0f061d4c30385fd01d218341db81170e461bac116836d079e112c7a1c2071b26153c02046eb8dd62bbc57e8c7715e91bae7a18a63156e1bac5244f43904e31dc6e1cab114ba1bac521482794b62abc52086eb81ba44ba27dcaf114c22bec55191a114f1109e16b841081ab225c06a429d870e467a06ac6710cea01dc15a86510da61e043c18753053a269c4f58a2715e22bdc5308aff156a2a8c37e87e3104e47442f48a01230a3d1484a84d109aa27d4212889f1d7e3d8406a85e2853b1d4c06c87830f0219c433a80770ca21bac82d829d099a13ec27e801f013a214c8de825b1efa109c1ba86d181d23db214ec65120b6214c8de83db1efa0a72213d1bd10a6438c8e186d125b24b6a14ecfd107a205943208163059a128c1e882a1053a109c4b2895d012e25844a68f430dfa135c7ef8ec08dd71e04338867500ee194437588a110a646f46e18f7d88261b446128aa49b8728246b8cd7110a52826327816505420a7402284ef09951bae37585fc8e430b5c1ea46d1a38621a2293caef14022bd2265c01902c6193a06cc0d902da15f43908775099513263e0884e830b17f43068cf882db05b40c290a3099114966498abe89931c8406c857d02da1b4426486731efa132c29385fd0ca2132c3c58dc289931c8420780d90afa13240b686d10c9e058c4cc84050a4a3df40c2881914120f42368c0d90afa1c840b68d770996149c7be8651094a1b442fe889725851b468e680d90afa1c84207816d1aee19d403b85290996194425287530f16497c8ea86d0a39f0fcc55051cd81b215f4390816d0996149c7be85fc884f109c12d51cb9b8e3ac28e3c057250d46fe5298abf158229ac11b91dca37b309454f505b984a2a527c3d1dd0e7e135c5584e6b95462bc457b8c5314f131ee3db8a9a97bf4bcc2634a09853a49723bfc04500821812113d11b054a3554113832122360b720b6c16d01b215f43bf8a08965f2b7c372ca85173a2a62213c2fd25dd05b67c38bdf030a036431f86e5133205b45978dbd169619cc24e857d0ca21d4c39084cb0a4e1dd43c5888f1a3a1a0c25291bd0d062b8455285e1193a17345248b07084d2d2e2028b4a965f2f7c06c86e50ce6266431f857d0ca206145974bdf90f21b92597c4a50e42132c3c58fd117bd1b9606c857d0dca1a040ca818f1f0e18fc3418185094a1d4c63d86bb0e42132c8e4877507a639ac5974c7b81b215f43728681032a3e1c31f86830ca20614252875320b6221c39084cb0eea497c90083d318f5416e25292a120b6132c3ba92b0a0b712943b692ec8dcb1b9406c4f8781b218f44f64dc3894a2f7a0b6d24d01b3036424f816d0c8936f635c86bd003134be3318a6e904b198c56d416d82da20d40b687730f0e1dfc06c849f07fa21fc3c484a50ea647d434191ce8bbb1774433416d81b2127c0b686448af30c8c1d0848688072094379416d81b2127c252840302da193477283fd0e4215e4341875310f21dd49284979951a472c5f08a5e82db25e435580d9093e1aec1fe8403003a19346e1816d00e612242528753110e1c8426587750f1634749659201005231ec54789eb144e298456f8ac524be085c1078661116a2c9419b8fae98f731ec69791c692f312940c280d90806127c77283fd0c9a00744bc8dc30306))) (q (ReplayFast.packedGroup 6 0x27ac5138af1151e298455a91e318ba0e4c369885d2132291c024886910d62ea43f788cb19ae461a4bcc9791aea2a241f483291e7e4264728cc23148135d64bc8d751e7e1a9c84c8e511c4e1f843d585551142450c303811518220102728ca2f07d248fa713cbe110d135d61a8897f13fe29fc6ba87e10fde1eb43d585551142389c34186a710d62a1495186dd1c52214c0cf8c069c4f450c3038947022a0aa26baca4d072629fc4ff89c306a2219c43484131aea2a147288a332546389c95e4e518d2606b41c9804918b2022c4898b6f086935d60d689ff138617a431386d3213228cc0248c5911962ef426a851098b308d4728497998b225e45444c599e7e1a9c58887e10f5622842fe86070c1a18847c0864896232c4443449799a4637b42f489c313fe29345328237167241541af843101d235d43f087ed0f5622ec2aa88a111a2180c5c3860718221a9c4a386250166047407f493d834204a238fc0490a1f143c28885650b6904b6116836c81771d4c04787830f0202ec5798afd15222bfc57c8a6306520fa41c9834916ca176c62540bb8c4e02ec5138af1151e2bdc8f192330fc61b4c1a8812c817725e449e83510c4e02ec79f8c4b0da61c7c62c89f714ba1f8c096cce7025931661f48be107264254434886b175211f450f89e3117d02ee4bf89ff14fe2a245268a8b25521f8c91a8a0110ce3324266859109a21a0c0d68a810fa20cb43038b6501d2043c05d912f146524f6841893d0e3f296c38f8aec927b24f43f1923516232c5c5f08a4a8e3f2f8491a408f8e3e023a4eed11b22951c8e9758afc8c3b198c570429d92ba2ad212ec5591e5d00863c08783011e4684391802108261144227845304ba46b414e8f010d7e2c44103402181b21d4c85186bf0d82008430e801723d20a9c6b3888707b20574208461d8d7e1aec27e861d110e0f6c35586bb0d7e1a0c208807302ba06440c683d90c9a0ac42ac82fd003a27741ba80e9193627a67b08ac493bb1a0c4f491c7224227748dc91591e624b0230ec3d107a60ac40b286430543128c04a40218d561aec35f84fd0d821a0c7e881651a36190c25180210542081c62c92cd07a208b41d889e90c3a0f6c89089dd0dfa1cf48dcd16f1ec2214c26b895d8cc62aaa010c02112ca25740359220a35b48dc59f4f019b860064760846b1e06364c4b28961008a1bf45bd92850041370e6e18b18853b3b042358f01053a3c0a8d0c783011e19448d08f87110e36d48d68413089e13ec9038c25153a293c8cf8a66a35b0f4c31f90a2a34322146d2516f956a135c562515990a62bc45308ab514f21bf47ef408f9072023a85ac44d0896005a81bd1ef0382416a774d0991469354e0b28b3f1fa20f4c3278f87032a15d4340400f82c63f440074c5987fe359c96f400f801e0f4a4eecc5915e1023e3c18781011e409c7be89dd228e2bcc55b8d530d061af48fb4d53a04e3df48a381631aa640dc32483d31fa206548c74d53882611348f64721938a1c8411249dd9dd2023c3c186831efa42d415282ad04b627743568d9d10ce1f848c78401113127768138f7d216a0ab415280191b26354c3f089dd0f56463c209864307a60dd420092e4a16b399c3d6505b802a3c02774c08f1efa409c3c087830ea63ba485a819902c6192432786510a9a155482d89a7144e2bc45308ab5158a497c26b8c8f0b8e3db474584a7019e2e6425980e90fa203348d9873f135242ac3f08e7aa0b719440b1885307b6441c1eb8413087a0a944358c2520b63e1c3478a98a16b11ac04880170032364c00a9135129a258426b85c718661a3c7e490b50fc21eb415290e39f0e3bca85ac8690e7e104c11b90af86ea26e27f7d1ef1ae53e1e33892429dd31e0477490271efa03540b1864f114217f4303810d0c493df68f785269ec7393c1124ee9a04e3ba420991ef10d203543f081bd0f563d2e45086069dd3149c06a8163206e42d47e8918e8a4f1fec4d040d58032364c7f7408f811e1e0455b878315f2149c06a4735887245ba293caf30d0647dc579875314c61bf48c28aff13de26ac51586830d4e1ae435e8ae1228e198c429884f0dba0f6c3df81c51ec6067c0e581c9154a292421d90af074647b2047c08f01aa1a0c3c0852710ce21ac8908af1155e2afc17887e90b8e326c7f481a90e6a19b450c890d87f23d2a39acc8f10a6037c1fc8a188a4f3e1c433408f8f02035434186a710ce21ac93f82f1011e1f8c4ef899b15e22b6445b92771dd1023e435886705e249fc4f1899f15ee2ac456d8663011e30f2097c8c111f60c4a06ac7810f061d4c06a8735025e47442938af321c62b849528ab7158e3acc3318439045a135c2f98c2901d245bc5244527a372149c5608adb0d1e4482293c7e3140231dc95f8f7d10ce16449608a0b1316294c55386951d1613443e8412f8e6a119406a87810f060ee43a9812f145626ac4f78af315f22b845318ab715fe1bf43318e8b1b1e214c427918507b60b243de8b29117222d4486852708720f441458f431146392425391ac9e870834296c32b046207fa293cafd14c60e4c57991ed14f610dc193823703520d7a097c73501aa1e043c18753025e2bbc52f8af51a1229dc21c8af515de149c63b8131899a08b42fe91710c4904be39a80d50f021e0c06c87530a5a1914450812f0bfa181c0878624825f) (q (ReplayFast.packedGroup 6 0x402c61e8cad0f862c34460920124122ca4801c92d2005292e878917f0ea632b480586d313ee26ec4bb86830c4e0e140198a4b23863e545d4902d14a543c636989f7137625dc3a9862721e245fe44b8a4ea1e332b48058cfd0066470c45e8b29175223fc5868311034211d27cac609176e04548bf882121e1207e7ca91bf011e30fc40f878ea4131a4c34a8663118237ec4299205925a05e48e6c5b30dc5207e3a991ed0dea47545be87910a02207c5138adf0d261a5476a80611382085c38c84af1e71207e40f89fd20161d4c8f686f523aa2df428086271daa470c5d491cca1e317f430084e909ca044c608877e9dab47b437a91d516fa1a3c34986951daa43c4462481f8152029440f8a12a4031a4c34a8b0d165247e633491f387ee214a7cac08f0f1e46fc7ca8c3ea3db08d43f790e0a3d715bc38a4ee99dd2299a8f4c2a500ed475e42685e2a3a31f342a686710b0143561fb90d510a5402e3e0900b21f93e563a986f523aa2df43c88f7323a23ca47ca51d18ea61bd48e891d5807a00ec39e51d18c4e1b4c4fe91c317521bd46ba8cad16fa14048e6d02d211b1bd46ba89fd16fa08646518719165222d445c84af123e3e04724908d1145470e37a8d75195a2df443281ad21c21ce401d859123853dce1c98f72a38740b446551bf8d06023c61f883b111a2c8c8dccf3f150d2c8e3e591a1054a101459190c112ae35548138f7d07ae06e400b51a193323bca8c3c54d0b01434e18790d2a2b319ac649856d109d328e1fd8ca2a1e324847c04cbd80c62ca44998b0d0b66335c370416d8ea6129465e816ca117326c7d785c7035202fc2f7835501162f6c48983350869420e67e90a8a08f431c4e0502d8d3e2c348168b289dab1a5476a502d8cda40b44294f81801608c426e873c9aeb12dc3e087148bd7158c24984dd0a7a23cc48f44958b2217ac24a84dc987f023c68e87531a9a212c6ba8a1f13c6267c5728aed14ba3ca44478a9e92970e4c3e3894b129e22f406f8cdb187e0d2a794c21907261c642578ffd0ada11cc70987ed1e7210947944f39872623044a587c700be4414196809e9e53431c3e3894b129e230445e8cd71c4f0fc42384e1384320e4c38c84af08e63d1439c873b10ce21a42c881ad13ea1f4475f908c9aeb023c6a68d1d0ea635d452d8ae31ffa1eec3dc888f14b60e4c5718219153a266c4ef8a1b1e521fa4713886b084a384c777c0df07e20d3a713c7e90fd6266c4ef8a1b0c4e21947778e13205e389a777c6951ddd3ca654e886710d206b42118f2903cf22348d841af835e060c0f34f298c4e17a471386931ddf223456c4e279336277c50d88cb14323b5419582389aeb023c68e87531c4e119477786271aea27dc4dd89770fc631dc1168f391e52219a79cc3771bda34041b64f299402164463b867d18d242540d682ed1f82022c5868e7501be244c01784351d7e32d26bac7e30726219c2148a011aea4252777c7e3142e276c52c8867140246146848eee9c4f023c3c7875318ee42543f18867140237bc68e86271c4e2df417681ad0b2200ec33e8d7513ee293c460808b084231a445a88ef01be00bc11f4d758cfa0bb42c88f7317c23ff410c8d749e030b9c3d34e27a12a104c50084cd18ee08b43f188670d0634748f98e270bfa0db430883b69ddf42542c881ad17c22faa296c6631b1e3a2c45e88b911f2228c14d852c9c7f1fb471f4ea188720f42713c7e3132e285c52c8abd1f5e171c433832d174a1a7c63b8a0109b21f42711c219217135d64fa87190f7223c4479848b05ce14f45a64d4d811e20ea67bc5df069d31e608984e5008931be369862498bb2a243f18a8a96db3f1c050408f9072023a5aecea1177117fe35386090bfd041e08380408a43181c29086008e3f0624327435989ae0d646a640bb86fe29a2047c08f01762bfc5488781156e1e0c5318afd15e627bc4d58a2b0ea63cfc19483e907261c7c1a48e751e72035c84c8eb310663fa4777471f94c60e4c54883e906522adc57989ef135628ac02b8a7b046e39545ae83491cea3ce46318de9041a033c0748eb103ca04e43068ac71d6631e47f08fe9117102ee04780bb0f921e0c38f8b6d15f5143e45689330a1d2db6546832907d2297c5f08979878221a449ec28b19ed1c7e04780bb0f92409c3c087830ea61c7a42ec1ab12791c7e31389790e3e21745b68a1b13be2bc452d83e918962f841c9886910d62ea48234b6d86a2189c5b689bb13ee29845288a5307d2312c1948edd18ba1f843d6828b16220f144328f1d02ea350446a8f0898bb135c4348be50e7e10b4217870121152db671387e10fda1fbc3d6828b17c221ac19483931c462c445b683c1078e27ac5138ab5158a0f9c0d384d71ede2caa588c3e906520f0242ec62716221f843d6828b10ba2bc41f48c6e90bb2c446f687ed10ba26ec4fb8a6114960fa42158f291ad521766f68d2317c20f041f4885c8e3f25fc4e189ff151e29fc5448a4d15020e4c26b8edd18ba0d446ba87e10fde1eac2aa91db1eda17dc2f788ad1176219449988d11baa29f478090f10e3d3c061a880fd146602cc6988c11128d35d61c98edd09ae2f946a6886910ce1cfc41786ff035608d43e8808b016a244c1a483f30869317676e84d7072627fc4e1897f1a46299459c90551fbe10c446287011fc125e631385e912f2) (ReplayFast.packedGroup 6 0x219a8bac0a90146282c26b8510a2db134424d458b8b26162c81150fd811605ec8b650f19946084c45a8e4910663d3e19f85e49ac33d3c6b044c98cce1322590c4b5164131ae2f385e101be31aa10fc2a52182087c4d942b998ee280484a82ed0b2227d426881ad118a23c44798b7318ae07e411f842b05ce1eec15c87169e9f1f0c7a7508d812e1562845c84f204a4a8a81fd027207e005a841c6250bf940fe3fd8c10a05b2ba48d38c4a992319ac6ee42a38aaa128c6488b1c843f087c15182dc9fdf012c2894fe395123f1e5ce8a9c9ee729fc5ce8a929e73153481f4f2d832601da4dac66313693ca66a98f2d00293c3e2aa90271efa132a782c073231d3c0e0ae864e99d73df400b452185ba4304104821f21962582091c123011e14843da8ae714be3304577452182462bbc6758af50fc614844334ed59b721b6c5948587125e1492290cd4d111e1a0c047812315de33ac57a87e31a9a2b9c52f878f1542212453b888d15ba4a7429080e9021e34345224ceb9a9a223c091808f14be2b9c5508ceb139a2a32675c08f0f1e048c6a680d91c263b5467582270382112c813905a9dab048c6a6808f0f1e03647098ceb1daa089a675ca5f15422bbc53b872319d53b56226844b20b6154c3fc924b0f5d2e6e0b28d5317360f6435e82ab00293a766ea8cf78846420a646c063165224cc6464cbd8fda136c39c4c8d961a16cc6464c3f8b661b6a2c0c44d0896416a292cb0d0b66072c36f4409973a2a321a9c495042f0d4c419420f814a029c23a4123987e023c3c78123041e296c57182170f960364709888d10d6104c79f82271511085e4cd89df1436140457882170aba1f342a685bf01b21604292865115b2342c61e886710d63a0c204421795e2266c4ef8a1b0a021d4c10b8a9d112e2b6493b8d0b187a219c4358e830f8210263e182f11979085e1cc8e41151221ac209910707b621444298dd3043233dc38c420f8246023c61f878f041e1f2c06c8e13042e2234204490ba22e1f2c40c9107204e27b47f78b231f8e30442aa923712ad102643584131216102488391b89217104c1139254842f1f2c06c8e130a021d4c4468217121525de00a8f029217295c4fb89bb12ee1bd44338be710d61fbc2098e9d0cc2199465e8f3f056a293403b8407220d085e44687cb01b21d4c7098501121649fc37a88670fde475410b490b8dea2df48ea927f1215384e3e5854d0b7e19dc2c0421790d6104c5f38b7d0dea384c74e86610cca32f44e0821705923c142ef888f1bde0d3a74ec6dd0db6335c460892d0b6612dc2b487149c272a6420491071ae73cfc542490b8dea212c3c88f28844f441c6cc9196841f048c0478c3f0f1e14041078997142e276c574822715ae469c6858c3d10a6219c5f386db05921fbc2b48cbc844f296436985c30a4a3c3c4ed8a170f220e647208867150e1fb43f78cfd10d6104c2128b0d1182242c46d910707b62144429866b0f8a08545fb834f01ba075a107c123011e1e3c2808753044e25dc4dd89f714c2083c52b8d0b201630f46568be70f8632f2107d17f13ee26ec4bb88670fda1fbc019820f10d5089e0918e9d24fe089a6b0cf551c21089e7098e9d0dea048c0478c3f0f1e14043a988670fc21fb43f78b7d23aa21ac8458ed5044e358443584130a021d4c7b98ac50d721af466991e3223635ca113c12310ce1f8461f82271ac301cc8c642278ea6023c3c7850102463a747098ed50dea2df48ea88670fde1fb4435908b082630fc3c88f7315be478c96e8cc11e0a1ed42b684af044e3ce4779819f1ac13dce37a91d521193b5637a8b7d23aa219c3f787ed10d6422c8468aa29c273a740918c3f0ea649fc37a91d516fa1e4476a8e129d3b023c61f878f02463dcc74e875323da1bd48ea8b7d17ce21ac44b8aa31fc6422c54a4fe397ce1d4c37a91d50a0217a48464f738ea63dca74ec7530dea47545be87911d3a3b564fe8f289d3b1d4c709d1ed0dea47545be879117ce21ac794820fa016420a091c08f187e1e3c34191bf024622341078a4b1bff3cfc5444a4b8f9646841528405204e3fbc8ba83d69273104c49c929e841f1a0c446820f14963cfc5264a4b8f96468415284052182409c7f783d702c63c0a107c393041d24e66cc91a0903f074c4ad86e30aca43f2107c7531ee61d4c8f686f523aa2df4341888d0a02083c02f8061056a270410b82c31e0a09cc257881f0d261a5404f88c10b9a22bc02680d30bc61b5c41980bf0249207e79f91a11509083e3a986f523aa2df4341888d0f96140476a8f3f150a384c8d087e11fc5048e8df8683011e30fc3c785010ea6207c50d89df1336296c578812315b249dc8d88c3d0d261a5442987c10f8624e41078955070e0e745398f471481255674e886905c60bb4136420f841e1c4c2f385e102fa31aa49cc9df143623049028a188247225c54e8399024514963e680d923a1048e369899b13be286c34187910a021d4c313846519fa00cc09185e91f2a29cc96d8869175225540428d890d4220bc292893892ab232c3f8905512aa20bc292cd751651048e0198cfd1336277c50d8abf0d3a1a7c2e38525165240b446e891f061a108c23a886903ae0bbc1388123024217946ff8f6c8a4b12dc3358524903f46fc0478c3f0f1e14043a9881f12ee26ec4fb8a611496295c34986950cc6)))) (q (q (ReplayFast.packedGroup 6 0x2bbc94e86451142425420982b921f2420a2d8c88d1a99069e57a8ab315de26643399095082616c47bb8a8d034e18fc35c86bd1696416a2d8d1ab2429069e33b9117133219cc20981a70573223c39141a7a1f23f441e886250c8228242fe4131811e03646a6812302621a0c968878b0ea6347434181a70572286c4ef899b0b622bb215cc683034e212c6ad8b7d23aa287c89090cb18861a9c16382b8834f465c557413181b23534091878b011e1d4c09881a70daa2b9455691c515c6276c50b8d1d0c4e31dc50091d317ca356c84a9271045a0bb42668591082606b492a85fd22e231bc46546d58ea60ee45728aad238a2b8c50b8d1d0c4e31dc5008d5b212a0bb42c884d113ea23c4479864518ae14dc17382bd0f3d14861948213164231b441941a78ea6023c091878b1a9a036468e8261034e2abc57685211336277c50d85b198d2310c433886b0f761fac3f4888d15b22c843328a19084a3992290caaf0ea6266c4ef8a1b096a432c6348c430f76084c590888d15b2199436a8e57116a144c4588e491fb2012a0d3cd4d0ea6023c091878b01b2069c8cb8d5b1a3a212c50f89e3133e432c62182c7111a0ae656d8e470f8e2c844a786651179069e6a68753011e048c3c580d9026234743c582610ea6189c0d3888d23aa14843f182b90a5312d47d1452196fa212c50f8adb2196310c16385210cca198471d41a7930e272c55887e3111a191429b879f0f76069a098cd1d04c2189c32889990ce60ad42d8852915c6471457291d3258e21a48ee8739082604c492a452984c2189c29491d50a4249fc6ad886b17ce2ac47698a8a8b6334741dc85b1142e2b8c8e28aad15ca2b5c43491dd0e72356c34982ed09a227d431ec8f111e60b9c62b45b18a522df48ea852124fe356c5588adb1c8e2c82294ca1b13be266c5578b5b15d914865be91d5034e47545be84b51f46178441885210fc60ae2290c4b50bce2b6c59080dd09c20d8e2d8821f91623fba0d3ca0715622aac84a8a0118ee1a3c349869518d20bb445688c1116a248c26e8495095e49ea06ccd4d034e0d8c10f85210f960364294863d0f96445c8839027206d087e0918363034e353410f8521951a3904790421f843e46821b1c1a71a9a048c3c5808f06c614845718aad10362a1c7208d6b10d6329454d8a7108262af41d086b90d7a3064956481b8f960364294890b0c7b01cc03a91871036463a294c9990c7a14a2290c9390a423eea49cc78b0a421d4c44689b28a43219c43587e10826089c6cc8f0486c7069c6a68123011e14845918a871c820d8a290c52112713eee5448e411ccb223c54e45218ea61e2c4468521136721ac43387ef17ce49fc37a91d516fa26cc7208f1d1f7648247324fbb9556242425a84e0936729fc62190cb058e223c4d945218dea148249cc86b111e24e2769d1d11e3926ce93f8a8514fa391c6dc90a8834f35340d389b3111a46aa4d9c08f034e2b9c5778d4d0d061f2c091878b1da6433c32486450a9a228440c9199207e26cc06586069da71a0c4cc821f151a3b4c4348f7788363c82769c683133219cc56e86950d261bd451189e70fde2c3410f8a8d0f162acc25a89e713461d4c19484e1906640a438c421f863e1f2c7878405043d069e0478d4d0f960364091878b0ea6069c270888d235138ae0a18ea489c32ab457189db142e265c3418b23150e223456b86931eee19444cc8e2b056a20b437f87010bc6178425884e110d23c747698e109eef1a0c5918a87219e3ddc209886524aa292c9384f778c92050c75283629c571a0c5918a870cf20a8c270886924e2104c92a8a4b874225bc4f2929689c3266415a8ad70d2a1a4c4ed8a1704c221943f7808b11fe0c440f38363911e2a6a0f3c3dd071e11ba0d3c7530f1613840f3888d0ea61e2c0d3836292130ca4542436396fa1bd41b191c310d21ce487091751c560bb455d90cb13ea086c48441a7911a1e2c3a98651034e3adc8e144e18bd248144ef899b155e12d44468ad90d26292c41686f90bca178436a902309c23ddc48f4a4b8d2a1a4c25a868314962a244cd89df14361f2c8658c43058e482c4348f1d1cae3eea905c9df14361a0c3c887e110ca445416f82eb2416433c32486450a9a154c8cc846aa41719442f085e710620d141e052058dea47545be85e90c4e22348e181a706c621a439c90e1035a0bb42c89205096a432c6218fa303e20b1c5868ebf1cae17821b1c6830c92050c8e186f50a4247545be88650b2a1fbc1b18695096a432c6218fa3058e2424586520996fa1bd48658c43058e242672b91d086c72a147528362834f470c34186f50a4247545be8651034e21a439c90e1035a0bb42c884b521963e8c2f081f11211481650988ca834f266418f86510dea47543e5862710ca16543f781a70d2a1b6432886f523aa2c348e8c6f523aa2df425a90cb1f7740a42f041a7950a284c46584b52196069c2f0820910620f0c1e383db1f75470e34186f50a4247543c88a07155629fc349869523860ca441991d110ca10b439c88ad124612528e8c64902863a9473251c394fe26648e18869111e4ad28e1c2b50d2a1a4c50386f523aa2df442587ef115a2c344918951065220cc24a8ebf17aa07c413387190ada1f1a290c7cb1e1e4684202831f054a14828dfc5d31065465e6ad8ab0a31b30c4576517f93e2) (q (ReplayFast.packedGroup 6 0x2bec546808f110a221c5be8adc929b2d6c577478f90aa023c4c38839129a1a0c35f86c10d7631ac3c087c9163633ac3c74c6b907200824a6c855130e023c85287810f061d4c4a68021904200824a6c7f70f9240d478787ad204e0ab46358c6f226a00542358ec1127e00d44b0894d122a135c11b83870b8e3db461981ab1fbe1cfc41787011fc236242ca88c498df114c6a9809298d72d0c06a498790aa20e404789870d5621543c086bb0d0648c44438c6a98db49dc7f14c6b853a19cc95e8ca524ed261e42a8839011e261c8514c458cc64af2620c1ab18812d762ba864e96670fa486f498790aa1e0c0478753104222144438819130e2ccc4d389eb144e2bc45518a8f15ee298456f91c10dfa461422b845519a6160c1cc88a51caa39e473a820d1d1d2cce047888508262ccc3288b5d2545261e209902723de1eb41458c45130e4702622d2bd16224a8a599c08f110e4af258dcf7d133a0574599471f8aa6308438f8b1a984326748134b7d9eb62a825adcd2b14ed2d2e1f190d707821ed47434b23802e00644ab49c18f762702590caf7153e282461243578e7a0d5c4194a09904a2bda4d9cae91333309454d499195122a0453f91db1865261e22b8cd292f30ca41c783dd1cf220cc8408fa49297333495191a7104a1edc86b8e93153124e642e8049062122c68128b1514f90ff62aa83fc90ab023c40dc87910751f7e00a85488f1f005400c878e853b2ad414e8f728f1f44d42358ca512c119ce5628641a5822a545ce8a808c3b251c5ce89bc8a9326a44a389bd136a2e72296c109008114961948a908a43035c2d644e1833a075a203c8310471101637a8b590b5a1c521b1c39514650a8e17e820504bd0a5e0b28096844f20c42f1416d88360f74194897881b328cc51a8b9d148d023e6a6888f01b22a940b6878b156e098414b8683011e2bac57986f515fa27bc4d58a2b0ea612d41138ae12196310c6dc8e47058e22d445c88b3042639242f280d701ba42ea113c683054505b66a6888f01b23534446922b01b22a940478afd052e35343c7888d15c2298c1cc87530d0636e45758af30dea05b442589ef135628ac8dd82191ffa15b425783630f22089c4a58413208d0d8e57e8aeb14c61bd47fe8753237615b41cc89ab14562be4292867d0ce622e2113ce13044d0aa65708b6f15fd0a8e35391f6852f0a5c44780d905462a4457f8eeb112e0a5a151c0d9052e023c5758af30dea0a8c1548b3f1366433c88d89910f9a3ce2154caff15d61d4c6e28a0923690a8e32880d915fe313432880d907722bfc14b808f15d62bcc37a8afd0ea60aa4570816d18622be41b1921b0872452c6aa818902ca0a8c973436395d61d4c61886f51aea27bc4d58a2b1f8a2c8455b878b14c646ec10c84af08e614b2154c65115fe206c458429781b2023c5758af30dea0a5c154840515220f6c57e9293065239bc531910515222a943a988a50f162adc4f789ab1456223457083630cc21482202c2a9052e03640478af3222e1f7c20384050a92266459f89911e722bf49498aa510aa223457042a9852e0364552808f15d62bf45798753111a2b8430e84e10c921914949922b10aa1e2c3e590cf204e153455b88a1096a311440c86070f5a46646cd82a92501138606c808f15d62bcc37a8afd0ca2266415a836395c21d4c5488aa513de26ac515929324560f741948e8b139a229473a878b184616b41098ab709c20d8c635461d852e223406c8ae1154a2bf4579808f0c3a190494988558ea62bac57c8afd0cfa1bd44f789ab145631a42928665116a22e4339878b156e12d486582131c92179406b8645164a14dc8b6467395d627bc4d58a63241e086425785df19b60d2c19688a28a4b2be43a98aeb18d219f437a89ef135628ac292464181b22be4552808f15d62bcc37a8afd13de26ac51587530ca2266433982b515c231a494985259d162d6c55b878b14c6483c10c9185095e190477786f5116a2ca404f891d164a24bc29286911f0119063f287390b223b5230ec7cb13663c3c4cc864112150a5e06c808f15d60a5c30e89388c8319040b28cb11321187657f83db18e22be44c38b230f6a0b6c42a90e30c392c8e57f83db18e22be48678b3f1322417c81f4987a00e2bfa14bc2971273023c06c8aeb15fe2a9454890d70f861f046e283e318e22e7457986f515fa27bc4d58a2b19fa198c45a8ae112722adc25a90f1219524e64928aa50dea27bc4d587530c4e1e2c5318d2b14f63e545638eb31f5e2dac19b83350a822c9425784d909350a5e06c89391366023c06c898715fe37144288181154a0fd4579898715fe0ee457586f5135628ac3a986270cd622d4464892516462be457586f514c6461414b4b2395fe3714575875314131e2c6108ab6852f2bfc3358af91b8a2bac37a91c9095e17645b2871703ea0a5c3d087a50fca14f24d9cb3f219e26441568d5507ae06e40ae899d207d24e649c8aa4930f22c457f49398ca2309457f490b854a0f5a40dc6751f0e267440d82a50ff21fec8a3816307ad22c66e2884e90370a947878e7b218226423e3c2090e311e7e80b815d0dab0bfc1e9463f9f5e2b0a2d8d1110f5904c600c8fc88247394c41940d981b204c457a8aef0246069e3418d5a8247048c3c58d4d01b204c457a8aef0b62069c6ad42b991920b9a0d3c1a715ea) (ReplayFast.packedGroup 6 0x3f4468180cc984321ac43384130fc22cc2365c521068d166e41a89e9106a21fc67986cb0b36168c807859f0d0620f40b68f611842409c0ae87b50c9a19448ce8af1221a1e3c6968fdf15693d868bf8f731ec22dbc6ad8adaa01f1a0c5798ac715c23acc57f8663194a491455b8fdf8c361e1c29584a5192533ce41a89e9106a21fc365883d02da3c0c6799121106a403a7b9cae324ee46327b0cfdf15313c0e2a98f0318413c565708aff1b8a30f2365c87f106a20f40b68f150d9e1b2c6ce81bb037e07046da83d91fa219342088073032203348c84f15906a21fc41e816d232e3c546798f7323563d84890c9f12366219a7b0cf61201f448480791a92377356c572500fa01e2a645a88adaa01f2dbc7efd2cf153d3dce0488d93026244d480783749e2b20f40b68835232e3c547b991ab1a3a3f7c5628a79236b0c9c7d74fdf9ec2171c7ef832714e629bc9678a74a3573df43e7899d1de636d43cf4f73876a04c489a8bf31d813c5641a887f107a05b45798ac715c2451c5758aff0cc6323c7b980cf197e063478a8ab723ea466e8cd8d2c831b07ac0c6879e997f2bac5798a63197e33048cdc7b51ef9465e04c81630c92193c2ba8db51b4a1a041eb81931e5246468788559003e0ac2878c555055a024a355c0fb24f11906144828505ee097a31fd0d7233505b631f88970c8205b431f86ab151a1a0c57e8e41154118fe3208a8d15de43c431f8641912219028c3c3dd1efd40b65528f7f149119063208835205a2a2478dcf1b15e146165789121a4ee309454e502d8dea20d489086f5106e40b28b6c0150032005c41b89568c83224c32051238bb60d224b0c0150032005c4b046418c82448c41a8a8ea26f1f248f7512382da1904341887f106a2a8c7208afe8c83212c32092a31f75448641b8a868c83212c70085c70c8143fe425894a82db43fc44b816ca1df0c741118cc682db0d9c57790ef0dfa2bd437a8ae7151a2a8487f87c9110a05b457e5111916a22e459288e701ae0d241a6838b0439106620c8ea4a1ff0d9c5468aef21de43c637a8ae710722b7476c8afaa1df0d9c31fc63f1519199606f86650bc543b606f85e29c7f1d6471f48b78fd622da1acc75b06b143ae35e92189bcf11546f3426f8ece09ba871c6d304d10b3e0e082cea177172489140c5865a0312858c35d01f603e48c8409f8eb2027a4bcc03b12f126561c68994917f165445f4c8d9c0a3232636c42118d93ca60b28f289d53029c7544497807a125a5f0c86317c104be053812e830b13cc0c24de79026379a167c099059d31fe3618c7e995b1d54656471f8d7e1c7a854c75923d9429637e9184a1071aec87650818eea43fa062c5cd01892cd612b8b349e871c047a1505f865244da392c725219d39163068e4499b70e4c66d4cf184ae33c2820c3b92395261604e90b08abf157c820449f893e2612032c2db00c9331e1d68cc69cef106473b5047814a029c23b503781be199464750358d2240a60e586dca00f108c3f7886c9fdf1bf43aa8df9220a2dac45a88c10fce08f48ee463f865218fa7f0c7c9204d3b0e8828e3b080928561948a1507ba308c57d4a3795562a4c7618a369fbf34744194ebb8c023aec3034fdd81e63ab263cc60f0c0231e42fe4e399c722b621b3c835106e0d9a7e3c29518ad3c6e93b8c4a9e2b186c78d4f0589b22eba6e3d275113a1ec26d0cceb10ed063e0c781c286cf22441b340138722004a27fc32f14ce3c54518436790fe224c1b38adf1326275c5098a8515c22a6420d84ff18d628f47718a6f18db0de46ea4c6b871a375227fc36709fd2cbe6368af086cf224c1b3895d151e2bfc55191fb1c5619224aec893188914c654990f5153d13fe56b8a8515b231ac55d43679126194427f8367165d13fe3288fc686cf224c32884ff1082210c77785fd0c0233bc2728e7b0aea1a040c9818f1f763cfc1948da106ce2bfc262cfdf15490d9e6e3860102260454262841306cd13fe4498da50ca220fc42088431aee3eec78288931e7e25740288fdd0a6216e441484ff0512007c1144fdf942a29227ddd2bd151d3c1695e878e92bb3c144ae8ac5236648ba6e3cdc706cf4af41b34f5b9d6a2a8a782cfbb15d525764ae8f5b1e093f1e5448fc715e138e656b8ae114ae2b6c71c8a6e9f931d7c52c4fbb956e3acc59d4fa595823ab456d4fa39b2600548ef4f958606097a7c0ca8f15fe2b7c5238aa31eef47ec75a478f8f1e291a7b9cac7185629227b2c4b5156d2c8e00a8b229e730804021495d952625745ce4f059e0a2a52790c5c714a53bbe7778600907f20fc0104f0f95c62b645768e9315e13c163478ca49ddf17f44508e7a9dab2b1c3f18ac09da747145754e878dfa3d9273dc64521d6193a732c22305b9394e20a8eb48a43037c2904e13997228d26ccca8514fa34345194d758b4215626a6ca9f070a29d2695cfaf152933ae04d922299c7115443b4167813600742a781670c9d32c61da88a521bd321e2b591ea98d71bd48ff4b7d8b4a43ba5adc0cb190e193c2ba864885a3154c1684b37865e338a4c3c1b3037a04fa42ac54d166d20665478ac51eca29e23c7cc2b1589008604788550f021e3c5778ab300421a0c35d9214804321544c3878f011e20e4410881916b6008481a8f0f0f5a416c1568c6e96b7208441c90270041261e42a88390f1e))) (q (q (ReplayFast.packedGroup 6 0x10f48cb4cbf94ce29e469791de96ff31940508b4f0e9115fe032877316fe30042bf4b7f906a354c03287730afe026c04e87ff173602bc3a384f1012e09241028d6707b205744498773137a0b6c69c49ada36617bc562457f912601943b9857f1836003c00b457f906a354c0328773135a31e45bf8cbf0942132c327880102ba1d2434082f70afe15ec4154c79808601143a64b7f8c8a19240b18c65094201124d6cd5318f21fd44ce89ad02ba2dfa65fc8351b4a01943b9874d0e8e200465d82b102c636d41ea4c8d8032005c2624c7b864e29c263ccd530daa01b400c8017008a094e8aa825298d72af457591a91e6131963a68cbb0e8d302e2d0859d0e8d2e6e3a485a50e990196448806488172bfc53c8aa30842102a5c0cc0b155a3f2457149d99bbe4ba42108c7a937b0c9416582d507a123b616c822890db375c03b48498f923df23e9c2a50fa61ec2423c5c714d51e261938c648eff335c23846d58daa058c6a992d501251b5604c809b1ec1019643f80648bf302448a045dd8432048a2d8c0dd0699166e4cf89e3143e2caa2a4c99713b6285c59544c5808a0104303436794f20c9c53c8a47022f0df465c40659126166c03283670d0620d408b88370d7a13144a58e6b15fd1316262919d257a1ed432892a3207e0ff48208b110a920a2c2d844c59b762bfa08bc83500ca045c8f18e0916de35ca06ac10f0756035208bc835106e166c03283670d7a1ae41d484c504960db408b8371021e149e4a58f80822f131408b8f811e1e47ba262c45f25590de618c824b050d045e08780d5a31a3892032c59b00ca20d441b852701aa1a0c35c86bd06f22f7c34184c5022d0de62ee8afe822f045c0c68663184a0de461089bc822f2a8c6e8811681ab149c41a88370b360354307806510da21243e38e388a4f20d441b80d50f0e166c30780651e5e014c29385f90d06472c22591c30daa139429985ab0efe3aec8ce83f3109a2e023bfcadf154623b452346d599a227642fd92828bf320dc41a860f18f233bc8cb90b5259a25a4727822a8a4f149c8e5886c8a631b541eb44c58aaa36f43fd902086f3333c5cd411795e22a8c5308a79064e08dc80840d580ca166c41a8837098a03541bc91f481ab045c06a86830d721af429885dd997e451a298c117031a3b8c8c244c5906a20dc032859b1e5e13142ee85f90a622a722fcc837106a13141f98eba8bbb20d42cd80d50d721af429391cb1b7a005c00a884722fd149e2258526898b291c5748a6100262ad20c6ca9917da29ba08bcae9156a12d468740658b361e2403285dd106a17e457f8a7b022e131435c86bd03191776032859b0f1220d42fc877f1fd62bfa032c8370b361e2403288350bf2045c34186b90d7a063463587c70bba2bc20c6c60f075e01447d18319031a33146b1814105fa04248c980e4822f20d4307811719de17f430083af232e13940848d9313b20c641228cc48f8f198c3e34b81953630c454f40658b361e243078501106a17e43bf8c6b10da1ae435e806516de43d41da4065948e2a8c53c806508420ab481f8db7133a0f6c80b486da35633bc30091971b251dfe41a860f075e01443bf91ab19de465c7d1477f80a21ae435e8fa30a4e0c640508cc48bf3183c1d485f9170234646778621822a364a032caf1134e291c5518a7913d610846db83db07de0fc40328683200e21b43f68c8c80cb1804310877f02222e6c03282ff21811e2641a8789106e2bac5798ab71a5a1ed48fa859b01aa3df481386bd228d3fae2628a7a9d77214c428899994121edc8d347899d7620dc41a878906f334744cc8a9d14e60de457849999a3a39ac4cc853106f30c9c1f983791066448c429499994e229a46ef8d2c8f8f46f474989988f131e2441a859b107a035434186b90d7a46143e383af18d63b8c7f547c78f8e3b8c09890f59efa3c3e3da919c9dc7198c6128a931536466c1da47c7a21a2ad466986f50eae12d4293831901421f1c14040d5a356035275dc8370b360ea468c88350bf20354787859b170203a41d48d19106a17e406a8ee3106e47ac87a4b818bf20ea45c086071d760dbc123864f089a02840b292108bf30ea468c85f923950356781919701a947b649985b2a1eb2b5c56f8aab21ea2b6a2fcc3a91a3217e28f5d1eb154614c62988a9aa3d72dbc6868a469dc70ea46028ee298d7264c4eb8a1315322b7c5378a3d084231aa8efcc2514f147465428a99230e28f2704cf3f14f92d6e3278e090c91131619384c4822f18046778b5b022d17e635c86bd0bf202445c051cb8d721af49294d198896346262dc37918b54726111872ea38705947978113089603341e9819101cd46b65338a6f1a1a28c2310c5fd0c021284310864ea32317f44508644822f18046779197022d43ae225844d01220dc216dc2db082130160878c049dc7184c7718e25089643aa797cee3021e0eac71286b9216a419a42fc85f222e1534797518d81420dc28bfc04100860dc2890c495175d166e449859aa163154c326484995fe27c45788ae914c2212453c406582ca118400a91ad07a601948134d138122364c6898ec084e73f44158404d915e22d4026821504e5166e41b859aa01f072c3704c8d83a63b346464fdf864e10841bc90b098df114c0b192d501321b047b08c6e9ee7114422983b49ec315542654cf39b3a) (ReplayFast.packedGroup 6 0x3874297441784221afc3608b1b08d6348400b9017002a24fc48a80350262364c04886bb226a1a0c59b83511a26437c20b8b710769105e1948db9071e0f7473b8c230692326c79880d709b6345c07e8417119a41cc8184b3790961afc36086bb226a005c80b8015127e245401a85c70d063b041bf83270cca326c07c80fb10722c8c3aa8df91fde3b0a58dc2110d821afc50ac7fd0159272601c8d16842321fc108497d8ef63f22355c6630b8e342c6478f3119363dac36d86dd0b0e2d2216dc5c710661c0479886ab1935084644386bb04222c6c16f8683183621e44be8a9d15462a6433189c7152a41ec68584db05b6323a4bec6bb10f2084458d86730d061aec16f82111636306c0b68879166e0d445978e0920f600f426684db193603a48fb927f08aa27244be80e906a20b7c7278a151cf2345a4bed1f708aa2b7c86b87b522d625f41ba4e09950a4a8c64e89ff138641ec26d8c8f193640d47044b378ce62cdc849ca9914fa3b645514b3785be424c597907b007a136c26c8ba124fe2cda849ca85138627fc5448a8f254641ec26d84d719be40d436d88ad0aca47b259bcb37201f29e477dcd2f1739393e1bb91691bdd27262e380b31df602542f284a51391382677d8d1699eb00f456c8a6f09b6136459b4c1b8422306c266887916361aec341907a9837203c35f86bb1cbe373c8cb4211910e084216dcc9b16921b72108c87f0d76084416d88790ce52d260ce811f14490b6e43c82db0422171c3cfcb2f0f3e2b6c5458ed915ed1e7e37e8cf5188a1e7a3ebce0114f9084643c821105432b74550825d96de2bea108c8790d7627a434182db10f2171c150850105be2e847988c9b1ed649fc60d82110cc6337c36d86dd0aca161c2d9819d0fad084616d88790d062e8479885c71ed649fc60d8c9b01d21334150850105be2bdc5518af10dfa36e426d84d91c9e2ba4807825d14f203e407d8b490421097635f845123ee09741ba809505fa12f4704500f89b2136c196832b17b62c9481a81cb125a19848494e4f8eaa31a433e8063165224cc58685b3201d306e2e38ad915b62a6456f84d9162a2d9465187bf0f7a0cb41958b1e97332b643ad8aaa92f3450c55786438ec22b8a150c6bb05b60b7c34182a102da21e44bc864313d2282493b86630b8e1bf43cfc90910650a8643c86bb13d221e434186bb05b647f422886bb0d7e13f434185c71732198c66f8853094a0a841ed879e85b71aec36086bf0d06206c3b68c1b18ca21e426682db1c9e097483d42db8d7e1aec360881b0eda31944028b7f10f2133434182db20f73cc4339425d803a059443c825d0a613bb653f8ddb0dee432a147c24d20f508461088bdb161a0a3c818421189b636e477680f917b62c340ff82112063395c59490310db541be3be906ea417312c5325209813202745bf917aa357208c8d55205825227ca8ecd1d90c9d47fe0288282a3ef115494151f5874e01441bc51eb8136154c6df51df87660a028b5c45522d547662ce84a116b536c61d68db08acb15ac2b286daa3972bdc37b8ae890db014c297479f8f3e21b28ccd0cf0c8a19242a68157133a46628e1d28d078946ae17a87ac992b16ac64a4643a57a2bc44d38a2715be2b1455a8af715462a3c37e875b09ae332439e87e70c85450e3aa875b155925e657889a7144e2b7c5628ab515ee2a3c55184d70eb61bf47ab873d0c871f944bc42a180ea354c35f86c122861144298816507a60f4432182a10561451618f828905b220aa8a1c017054e45141e84f5b81b24af456f8f5b151d336635d809d09ea20448a18cd8a33711240565197900e27b42aa84f713620bf441087ac9f6321dc7d88455049e44042ce874a9f633ec422c42dd863a121c13b82dca32733348ec8ae89f63204c7d8518d951e3a9455142db9b6e0bdc1ec83d102ba0b6c6a991858b8a20aa8a0caf515ce1edc57d4a518ec21d8c52850f5849a4592860c4e70a55366e73d855916b601cc6cd50b583a628fa6d0c87703722d6c32784a10e8d20464088da099b336fc4138cd9211940860e98a32a02f1afc36080189cd71dcc7354feb9c72302c3274fc990163ec27d1c24f07523e066658d4a9ec315546df41678c9e19140c481669e5f058c787c45319013b8e43f82969cd71ff48804e4f9026025427387469baf11448264dbd902213c43a34cf384ae1d2a12ecd531b6a0972640c09904e52f8e60d8016852f224c14b80650ee620d471c8be3003e306c00b86ad02c607046ce92d51b6a354c6404be380ca0a5c3b98e39106a2f8c3fa8e5f16ba463c0ae8dbd0d5a33ca6e8caa3084229e26decb7f1b7a44025f1c065052e2f8c04c8dd097c71dcc71c8b7f1bae31e400a8db717c5375e3b98e39003a22446eb4e398b46169c3a34e098946190c1ec4dd78d9e457c6324cf3838233cc63c85551dca36d41e94cf3837e07046794dd182c60704139c27307b136f640582ab0f662f8c2aa804485ef0bec17b87489b6f0bf418087489b6736946da82b1218135ce37b91b49a1f058c5ad429791220a5a5aec2a50f9e1eb22bfc16516ba2cfa14bc0650ee615fc14b8c1b1a1e026c5cd8255112611826b1c7451055354e0398db29a5b2a646e68a6e852f01943b98d0f0ffe302c3a3864f09e20a5a687c8350afe01943b98d0e99b316842ce8c8a96bb2d7466c4d0f96fe)) (q (ReplayFast.packedGroup 6 0x104c40c43df910e084406582a107be105643c871f0e1a1c948f284570fbd0f7e40888790c4e218c38f88870ce62cbc2e383df082a299c54d8b3714f9105641083bf070a403a1dfc5c71742403c27f84db088e0cbc20a8d27041e40bc1ae823d04762c3407c88d5077e3af21efca6f15ae1d541ef4821950a2dbc547481190f21c7c15080cb042245ec40380ad0826112439288110e92206611688139a462c0474f8d2d06b6198c5338b9d14c9204640387750eee208427b87ad1362203e10282588fcb45ec403872522391b068bd880708ae02b21efcad9150a2a6436083df065e0e1411e835a8e3f0a8438f87e508a621e4065813108a6334c21f8b6f1ee51f9610882a10e1b1fdc43b46e5998e080412f42a1910e0a82352c4a11cf51a461bf8a6a8c3f22e445a88a30c3e03e47dc42e1829e0f12150c87905c20a82291c7fd10ed0b8643c852305c219ca346c0fd0be50b862e3852305c221e43cf42e18a4621e433988790a460b8406582110d1a1a943fe88770826115c8808dbd257a1944504866325461a4454c8a5707c60e6442887b50f6e2b5c2379119061634e43a346a58eda252a346c8790a460b8406582110ffa1a3443b841308ae334c7f5814323191a4643b84571f622c62346ca8f0b8e1db48e58e008a470b841a880cb0422425c2278803001e344a170c87905c21a343398b2f0d22171c2918a0916e22a2a291c673165e1a4437e852314ce29f41978d2a8a471c345b785228d232a3c57b8e8714f11a3617088790042032c43186270d1a262c50589cf15764b045628a6b152a2b0455f83850dfa41fc4298cfd109e0f6c1fa87b50f7a22e403188b5119e250434891350b06200c37288c10d4a107411e8c9d01fe0d82372c1cb18a2414c371469182c6114c1e9468d90f232fc43c82e10d1a2a7454f86fd064e34aa346c68d16de1a4456d468d95ee1a34578445995322a8c4078a9e860f3cbc0b1801f16b50b8643c80cb04220b8440887fd10ee116440c876d1b410b8643c89e904221ff443b887905c20c1c821822d1602104c8d18cbe860f032c3fe821110ee114c3a9910108261b941838adb14ea2b9447287630ec2290c52e8ab100a21f92183c3071532203e7498a9a8fcb13ac2dc852f094a337a183c7fd060d1c366978c24860f032c108887708a61d4c8808b6f0ea6084456b8c310ec6194452b8b3f060e370a372c75304221ff443b841314f22ba472188e50ec2291c55a805109d616e46bb852e85c321e427f8b2104221ff443b841305c22a645518a671d262a6c821822d240e468a170c2110ffa21dc20982e1208608b46e68cbe85c308443fe887708a6032c3728b6f1742171c2098a27239629e45748cd3070a111c2c1870d0bc21c646b685e5058e395c586832705c20d14237470d896a420455a46e595be2d4456b46bb859a0ac2291cad91d0e2a1226dc4db0a451a4656c8a6f0d1b1bf48da463f849e459230fc8c1164a03e430f45238d1a3cc227fc03d0072105e7b689ce88131eec15f8716860f09245cd40d1956612d457340cb90fe221c0658aa110f22b7457d866304221a4422884088197105c40780d1163621e444386731aa244dc1088b1b10f2105c4078ce3110e03443398d5108261aec597883f05f2026404e87e50a4618fc3da903f060e20ac4098f17181203a406581090c92447c32886e5173a13fc1ae8a668a47203c6a886bb107e1c9417c83030826221c671809d14f22ba455191c1065e1bd43aa838506ba03a45bd860109f2148c28e82830e1a449a3f2c211101e221c6a886bb107e2a3c9518a7d184e2a1417c8099013a40fc183882b10263c5c2d58c090dc6042481046bba41220848f74417963621e410880d11836221c4028ce31aa2104c35d8b2f107e0be418182df0fca105c6578efb14cd32be58d82110d7620fc40280d110f2306c6a882f9110e338c20982df165e1f941818417065e32bc6228a98995f0f8c8984417907e026404e8a7915464704197838506ba03a45bd8601082e13e4291861107660a1a3f2ca8512fe270c4ff8a8f25462a2c53e8a6519fa213c37e838520fe1ed43de87bf105622ac45e88b50b56234447c86e30db6072c0e988c101fe1f942c68f0106c11aee10880d1163621e460d88051aa20c0c2098887013a026435d8b5b0286410c633c94b231931065428a8f15163a4c5434c1b910e19ca409c0991ec2025220bc01d082d1b065428a6f082a2a62068c2110bd20344360881302d91b0606888790422189c58d8805110e338c59786c1188a2d225b8cb9d153e32bc5334b498b8e2a145378a99065e10545b28b4b15b51b062e385e905be289c4d389eb15be2a3c53c8aa3065e0e1420a8d2706ba111c817823b01f22f6c83d868d118222ec36088d9116a0efe78483be966f1bd46334b1b8422204e2288691900a21da223c6912075034643c85e901320274108904d1bae204c223845506061aec88e8819209a0c0c04e920901a2465a40cc94b239620621efc5c71ed62e8456c8a13150a2b5c67a86f50bde3db45b58c40877f0f7c23782b7077d1b0603086611d9607c445246bf87be2ca235dc01d0ea2105e2508dbe84231afc3608211082e39ac03244178d821afc1088017202e005409886bb226a1a0c58d841719a626d42358017002a011401f80210b8e32942f08961094a) (ReplayFast.packedGroup 6 0x25843a7916c9883005c00c8015008a02443b9874c983b005c00c8015184e257c0228c1d0ee6094a60ec0170032005403289171856196c82446158c2a3072613c019002e00541d5917e983b1e1c7eb47d580e20a943ea4c1b8ba21c0c4194c098032005c00a886b179a1a0c262c4c522692f0e7148d0b1ea637ec75c88c0966f2cdc56f4bb38c122eca084c66315fd0106086810917c601025d5c5fb037e31925cec60f09da1de42fe8e3918ca06fc30140db81b6178a5becbd91d9e043489e4b7b90620e541a4420786ca104c45283dd065208241e083490516033c103923c92a32c0c279824f0ee22e6c31f907918f2117482b86209237283c0658a2a81731724705884f0bc20b240be856d116a018c48d895116fa02e419e8b7b0a3a20ca05cc009017233a25bec5c90bc2129c5bdc5e10ada3a2c5b8c4df16492d6e347868514f6032c53646bf92ca032c47243e187c21afa5abcaff0d122b4a5aace5f0fea2d4686187aa96972aec562865715712d266978a78966f2a8c53c8aff21ce2b4a597cbed14d52c862e38aba96373acc065879e9633299c8448a7896030f5c1e881b919652826758904124cd27b65438a8f18e22a2a4f4cddf14f127866f491e706c125966e28afe91cb2b2c56987b7159d21c655a84b515d121b65368421152d20fe32d8aa2903b41046f4481b8d662eaa40ccfd11a060f4a409caa514f6329c57f48119a8a499c434480d953229bc2108c5a8fcb134426a8b0e8fbf35e4569865315bd1f76719837106de1acc35780a08dcb0c9c5ab45ef90663f0c1a7832d0b6f2c941f888b48a3b3fcc38187c489bf3f0c1958cdd0f890a1e6058558850b22b449185c7193617bc68b800909bd08a61438285063a08a218bcbd11606110c5a742dd89ce12f4297410580a20eb418b83232306331c04881dd020a01c416c82cd05ae088c16e8987037a04dc07290e50b6e1d1428e91448b6f14bc40e8dce820b014419183ad2306331c12485b7183a0c5c03b8229020a3ce427384bd0a5e20748bc4105875a038408245b780e601d42df8229098226946b1852e897712ec00c84e30b6d1b3e1d680510dca0a1a364c6c901961b3a3cfc5c90b8e2ae218bc24d062e0a1a2dbc5b70a5d1cb66bc88528e4b027404c8317050e02842434105820a07746b4471f817205f458f470d8c02043418346eb91220a5c54888351dd62bfa360c465257919ce0658a828aff196c61545458b9e4182223ceb3088e2b1a1efc19f033a0d721b3cf6515d50ace0a7928a85431ef43df88b8853b006400a801712c909f60eb847484eb2f0c1ad40cb910a032a108c5c706fe441481b8df909b6111c595416d894213da06cc77b1f45032e43f80cb15ba21e457d8663110e1baa065c16d0196084406c887906ce2df46a882a1088a19cc1ef883f103609d45bd908322ba043c1b585450b2e153c846829d04fa081c15982cb08b31f74415427d8e5a0884436427584222df46a884450ce60f7c41f809b019613a42ce84ef0b3236fc322864f1cf6369460b815b134a20ac397832504fa09d41b843df813613d466c854521050a861b3821102da036444382a086cf036410883671006425a1b3c0d910363f8406c816d06ce10fc22c436782da206c1b38b7b01d221e406c83df08b3200c6a843df8826341465f43bf8eda1d1a1b3c87901b205b4065821109d216942ce84f509de16646a886450c9e10fc0108da5182e05741b389a50e5e20ac110832486cf032c10880971b662cfa150cb7d19d635420d9c0e91a09036644380d882c312942f340d981b206cc10880cb02da0c1c43c8c6f0e1a104c39281bd03722dec32484f90ca205847ad429d8c4a3bba0d9c0d90422032c0b6830710f231bc8bd88070d82104c22481bd036606e476786010c9e1924312854d0d02064c40991c7045a41c20b0c10d2055036610880cb02da0c1c1df8d5110f20f7c41f881501b204545bd8601053a0a846d2836709ca145c5ad872f02c23ce41ba436797d213e4312872f003e43e411242a1822a2dec1df900924d63b9439784a11e72278214ec16d0422032c18380d9022a2dec26683bf1aa20f7c44388790fc20a8468e829d09ca2d6c0b0804522ce443c39c8b2e853b34746208f1b22861ce206cc16d0422032c18383bf1aa20f7c40e8815110e0a8441f8879053a420c5c385fd24d203a408681b70c4a447c324852f0ca2011c06c812908b21cbc10492bd06cd116622c8ccd03a62b7a14ec21102da032c18383bf10f235441ef88870542205441f87e1099a15fc14e84e51b362d6c30081610a2e1844022872f0442348c8e092bd0cc6474214ec4cd165e1e7c4168e95053915fe5978d1d0e721d5457491a72475148e1a8887087bf08440b680cb060e148c1dfc1bd037247645bd4307802a3232150c16d019608442bf8307191905b6150871f077e05b440382d105421c7c10883bf02da45ec2098807151a032c36083df14ee2a84197887916962bea365c6cb0bc10b462a98b5505a227b44b68748877f0844150871f077e19ce4068daf0aa60b443d990d9003647aa1dfc887077d10560a781f307890efe10880cb0542105444383be87bf45ec403919a877f0a8443c871f0c4e19cc1ef8b2f077e31143ef43bf95be2a8c5478a79070a0efa3efc7f716910f7e150871f10f20f7c108917b0fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c64d835505b5082e2fc905b00d6451c07789770eba08d45f388670fde006400b8015127e00d42198b0d046e0e1c6ad829d0fc20ee41718921119e119448a91350f0e1cf483f85ff10623afc2e5835f09ba03fc024826f04e2082c09745ff8bf2416c07789770eba01ac8a380170032005483f82370e7a219c3f78be7008a24fc48a80351b2620cc61784d10916124c4b085e10c7626d42ff89448f0f245401a882d105e1c0437f8b5d06be228c05a82f30bc6251432889b50d4e3bca11ac2e3002e006400a85f920b603bc4bb875d00d6451c49f8915006a21940d68f45046a183c1c38237053232dc0f884e1105e1bfc456835f1146250405a82f30bc61cd633186a08c1f006400b80151b26024418342358bf2416c07789770eba01ac8a38f4505c6246400b8019002a245401a8d93012242a411a84310e7626e441686ff0e6a228c4af839301ae3a2c62c85e50cd6012425c42e3802e006400a85f920b603bc4bb875d00d6451c232893f122a00d46c980910726328c30e83b90c1e1e1c43381ad121e08d421882e30e7626e4136882d0e6a08544af88b90cd630a2487c90f118a10d411b84e08f0f01ac8a380170032005430e860f127e00d46c980910fda1fbc4628433060f0c1c4dc461d8bf2416c65180ef12ee0e4c00c8017002a24fc01a894716662f847898869117e21aa307c06b228e006400b8015127e00d4434886b17521fbc34188c50d3e046a270cbe70fda164439f4359905e0cac19688a30fa223143f7873a860f10e41ba4299906220b43ae8cb710ca491a035c019002e005414c89570dea17e482d80ef12ee1d741c9806b0bb90a6600c8017002a39cc06589170cb60a6400b8019002a032c48b8e0b05e605f432d884f0592245449f85c90bc215b445e894f116a234c45c8709006a0ee46898fbd091a30bc5b287c48533006400a80171896251a0f8c237070e1d7439d882f06be0d6c0d486ff0e7e3d141ac80f301f22f6c5928f6918b103be2fc905b01de0ed418383850532451c06589171362194c098865d0cb2172430e82610032005c00a893f122a00d40358dcd1a0a41cc45c88e709c20d2c2f281f1043a16b425a80f912c21e1c89a44e18532451c06589171362197400c8017002a245449f86590c3a03bc1da85f920b60c1c1c2806b20e62ca447e88dd1a0a194c13080dd09c2407c23a43078532451c06589170b9217e482d861d01de0ed41308019002e005401a8d13128e0e3c03583dd106632c41a490730c1e035c18349b181de0ed44d88c2519a52cf62e48b648c3b0a648a380cb122e03bc1da8019002e005449f8915006a104c4d88cd30b92196c7058cfd0c3a213c2f083db07ea344c2b683d3116a107420f814311823e5c2c690ba93630a6443c9146913720e45914307913611aa14cc0ef076a006400b80151b26024418382988f1315bc86e88b48533006400b8015006a245449f85f920b603bc1da829919a613161c78dd485330a644468130853303bc1da82990032005c00a8d9301222fb44358b7513710c1e2098421215d0b36056846a81df17e482d8019002e0054077837f136226e2077c9b11d820b3407783db0f1103be16680ef112e04c4443914710ce0a66341868f02370c1c89a40ef910e451c00b8019002a011404887e101de0a743f1846b0eee1d2a077c897026217e4443914713623b041938d890032005400b84c50532251c4a280ef008a24fc01f8915006a024459e84130646046c447846b011e334c3f682831b1e2304104834707f222d42ae9106967b2cf489a8c1d90d61206341830685330c9c0778019002e005449f8035162e38642158c471bd21f846c48ba9161a02b446a88f108d63c2484a823b078e351c15d8298859b26c47608327002a005c00c803f1b2602444af82cd075a0f6c1a383490412033c13f8481026d26c644b8131110e451c00c8017002a26c494b42cd802e006400a904b112e04c44439147059a26c62098c08859b221c8a388970262006400b8015127e00d494b8ec1064e415416689471666307458b842b17f60d2405b906a859b257c1d68019002e005401f809107a226c4158831d059a09fa4d8c0170032005494b8ec1112e04c44439147098a251423291070aba15344d84c1d8032005c00a89471666351a4d8c32720aa363c49f8915006a26d461e88530f6a0fe43d58dfb0fc2368a262c8970262221c8a384650032005c00a80350c4e1a245c486cd10ce104c17892971d820c9c82a84c520961a2432b85459b1e3a0c51286dc898b005c00c80150a8a13123c3c01700320054022803f0c1218562e1878b0a65183e00b8019002a011404889b10e9a0a743b886f712ad046e3bb811a8bf3183c2fc8ec1226a005c00c8015008a00fc60e89610c2a04c43c3861b1882257a3c3c01700320054022803f183a25843c38c268c1f30744b08787002e006400a8045007e183a620cfdd228e032c2a28916983b005c00c801518821dcc0328917106e255c60e90489883005c00c8015106e255c25a8c41122e172441a90b719a5310600b8019002a0114048874d00c9183e3078c27906e334260ec5c90cb62cea3a7c7731cbd17e600c8017002a17e41d2917e8bf3005c00c801510fe17e41d48c2712be03741da838d008a00fc60e9135188201943a786150c1e1b342fe474f92ee) (q (ReplayFast.packedGroup 6 0x38945298a6314ae26ec8db4907912e37ba44dc701106607ec39e45b7805e41442db834e828f051c1e1416182c214ba42dc2d306491ade28a91948d6b1ad435b8014840f1ddc2ff824f040e0dd4074874d0e9213342f68115036e06fc56385f30b9e241a103c85b11360e8455283a915fa093c3bb874d0e922e6c5bf8d37040e2a42483d1d915a9081e1bb82069137093c3bb8f8090b71ddc127874d09e61d242f689f9003e17fc42d8aea90bf0e9c8b0485b95f21bdc42d8a911636380242dcd3706ea06dc1394829803e385a411c8fb0a1520663fc87fb002920268558ee48bdf0e2c10c87590dea330438c9051069615b425788310bdd12b644f84ad16511f563d685a10f611ece4048dac8aef1eb43d985770aad1f3e1f98ef08f9b0e845e94787889641a222fc09b013a117a230c3d707a206e4230416f9dce05ba228c45308a2005239ac6c50029045e19381168c2b433c307cb3f0089181668d88188bf30ab41eb41939fc21f244248b5d0f561eb400a918f21e22cfc8d081931e51170637f8e2e89ef17f43578603175617f20d8c1b10de511ae71c8c6485a3213c57f4157887a0f420a9c43d0029025e303860109da189204ac1c11a3d024e3bb8323050101160498097012a0052021c5ff14f61ddc3fa8afd0086223c3e58aa50f5a1eac4fc8fa90e8e302c11682490942011400a815300ea25b40af885b064e0e141e9841306b5054e3bb80430f961fd43d687ab1f521d1c12489f9181600540a9822d0bfe29ec57e888f154a0e1403b87d51a522a420a9c4a1008a01cc0388153218625b433c885f1681010e57f8043113213dc3e487b50eee2b842ff87f513f23ea43a3824902ae353c56a85c108d63c0c16845c195c2353c56a80150b82457c84290088b830d9c8d741578eee1fd43a384cd1f5208b42ff8a7b15fa12040ab44f78eee0c8c08880430bfe29ec3fa8afd105617e41168747099a16642e28157820a3b3c5248ac7071203cc6bf85f282231fd43e6882b0ae21eaa021c7770fea2bf402181110f9a1704415411195fa22340218aff0eee27e427b87b5210a22343bb804313f213dc3da87cf133a1fd43a38157002a4a4408841578c0a04440ab864c89ef1fd441586ed0dd216ec00a919916a9044657f8e3d15a9010e44b888d1052208c18c831f0fea183c03b80431b2e0052021c7f50eee1d2418f87f50c1e463c56a8077061617fc53d8aa5070a2bfc3bb824904f2378c3d58a910ae6152c021815f0e8e010c04d84f70222033406782f289ef133456384f70b9e14d430b8fd30be5183e18f87770fea01cc30a860f0f55185618c80151b4e01cc3bb8b548c1f397c302d0ab218517fe12785f98eee3ea22f6c8010ffe00522eec3a31a020dba2b2c69715a512062758dce88d702749708e390eee09621dac86715f90e1e8ff91de86c32a041978a6a860f1ff476742758fc209d2171c61700a2185214ec20104b1094e55280cb152d046e44f8ebf09161792077c0511c66043c65481b51a0d023e31f8951049e2c0c5a781bd06e100d601c803b18c626fa00cc86705e221aa00bc457002b00548a38035142a11aa00ac5f920b6023c66980ef12ee046c14e82cd164600d4235801700320054022876d04a50b363b18e22853319ac105c7bd109d023e047811b053904c61a5834702fa0b24483408f811e21a4209889b01de25dc2fc905b002a006400b83931b2602443b186f704320e1c091408f8fc2023a08dc03508d61fd4047c2cd006b006400a8017053226e40488035082640e2035c5650bc100d6035914710d621a408d8481226a00d401fc7331f5d00d6398806b0bf2005400b8019228e21ac4348ba91812046c24091351746251404787ef127e00d434f8b0d026200fc48a820b12c2170c83a86171f5e3db44af87010dfe03b444f420b80d6451c2fc905b01de25dc10583b50eba21a43f78ba90032005c00a8035127e21ac6048481226a1a7c45d88e1118224541838399205e3dbc0eb88b5061e11d208dc06b228e21ac341811b002e006400a85f920b603bc4bb875d00d6451c43482e30e6e20c44178299181204c43f78ba910d642543988045127e00fc48a803517461a7c7b68945161a22ec05f808f11e623443e880fd060e25842e1852f094a2234649849b19a619ac2a043078092143a171c5f920b620bc07789770eba01ac8a3873d0032005400b8ba910d624fc48a803505c644d426c869f06b10b8e0358c1d228d0a662fc905b01de25dc10583b507321d740359147002e006400a8045127e245401a8d93046e10848898361202220bc418833317da1384434873d0d0617b40d587ef226a2c3445d8605113e2344268848b01fe258430481310bc23d241878e568417005c00c801505c6251c2fc905b01de25dc1c98d930122082c8cf8306841717e482d80ef12ee1d7400a8019002e082c4d483931b2602442098299070f0c9c85742e38bf2416c07789770eba005400c8017041626a41c98329053320e44ab86f50bb9082e03591470416187211ac7c90f59082e1718017003200542fc905b01de25dc3ae806b228e24fc48a8035041621a44358ba90fde183c1c38237248e0d8414c882f06660cc461783570356122c5ed88ad0bc2250432d87348417005c00c80151b260244183806b228e08d443387ef002e006400a893f122a) (ReplayFast.packedGroup 6 0x2a3a091c21302463f0a46fc97f13fe299469182da910742645194673849e0dd2201c6930d0e19cc54842c58b2a0b94460419b92fe172432985e310a605f42f0884f0ada27fc16488b511a618d405b814d03361b72011ca8f151a28cc1c485e923ce27fc4e18c9b0d3e1a740118b0d0862436c4f040238bd2479c5468a3312fe27fc4e1802311062a1a069c4210805008e2e3894722b22ca464d869d0d3e1a3c3e18033109e2144162802301a6177c763871a80470e242e385e5004612bc0ec88db11be23046178fb8928f19b406d4883951a28cc1c485e923ce0d444bf89ff138620e45478d2322b247c464d83f907f61a7c34e8b2920b9187615a890d15163f84404861c908b20e442245ef8eba09844bf89ff13862a1c6ed86f52152330438c8b0d0ada17bc38a84af01be2832411d0fd104d05ee0bd8822908b2a444bf89ff13862a3c61284c5162a33f476e82c108462d3a413d00b195a2caa160c4251a75059e448804d809a0b0454681671106212c95192ba82cf013442582c1151a4a8c5428a65152231445408c5916de29f41d2884506de0db44a3811500ca095c12a90df02261ae44138166908b104c43586830d122a0c0328a15227e21142fe4c5987560354309810f1c4a01943018e330b4607043664c5195222f342098c2b14660eac1b780e91d59218634185fb10c1311e35e90de83ab335c0ea46c18d2a335c36e445f8d2a4322160c04d150a2994160845f0d82311608e8663107a212c41d836301ba178c41889470bce213c65c8021094a3572360c45f0cc620f4425883b01ba1dc42f18b7125122dea22fc663107a212c41d86c114fa117c620c77116e1117e51986630d8229f422f8a911a62213c3da89c3236e2a0487c810f082611042ee8b890c3a1f8462e8da915052dc618b8d48858329341c9804d05822992248c0b905e50b06542884b149a198c4ff89c30d8229f416088310b92476c8458d8f15061ed42488a3301ba32e42f3856d178112460658a91074634c408785dd06e21f8459a906718ba08143d642c18cc63a2c2f185e1187a15b4160445f8746032c2228a831c4a0dbc4908a808583198c2f0866512fe27fc4e18853187a0fe419e88b5117a20cc4a7849116e101365428a65151e20e441a8a87151a117c5268ddb0ec60e4c0918df90cca0e4c3b1871512fe27fc4e18b6d096a310406e804d0e2e1bec1608fcc809b12bc25a8715024625fc4ff89c3009a3f0c7f2404d85920b0c1a384ab009931061c98cdb06960d3c7f2882f05923ff25b6c3930ec639b438c91a51c760b246e9445f951e117c43c8a9088bf2a3c41a8a8d08be0e3c4478a7c88bf2a3c4478a8f106a2a141308839150e25fc4ff89c314fa310422f8a81192e0e9c51990451329117e542886310722a1c62284b50bc23f64328865314662a0c1d3810f21f20dc422f8b6c988b29f41308a8512fe27fc4e18a7f132a28cc077c3a70c2203ba620ca8d105a20c48ed82391882048c8658cb90eaa29fc5198b7d151131068ed85cd106209844bf89ff1386086c10985ad1d7e392447e88b50cc2179c1a291f10a1643e42098ea908dd1c5619680d70695048e416883102450b067f98fe505820132256cec70e2e1c5410984ac89ef182427b49ad8c1a38ca45fce75117d147643189ac8003000428e471f804e1c7a40ec83d17c1201e1a8881c8f9f0e343e746eb81961baa17dc2fb235505960af8c8082b3201c3d5404582b201120afc15f0089044e089804481c3038402240e382ca0112059c0b30089007600e80e281cb00740724169803a05a20b5c01d02d5006e00d81688233006c08c4c2794c209bc55a4c1d907e2a5a13fc22104fe0a043c280549813194c8144c038b923d7a584c05116112fde5698adf0d0a2b125e9cdd115fd2eae2e48a9686130aac1844b7582aa4b52404cf871011056e0ad804489f31804303860909f12d6e7988ac496ab171c5d24b4f8cd60fcc74e88c117ee236c3c481d696830e5458a8d5d0f9d2cfe25e90c0966718246014b23a2a645e2355c0190d5529760bc81810db927961fc8d9110a11f7608787dc87030e046ea494b9c9220ca06ac3ab0c2638cc58380d513ca252a06ac613160e13d471981c101a9285689f84430e9a11ac1b591329297457c2fd845c905307045bf46ef95b23b14570452783a21b82114c82904510a5e2f6874a851f29bc09dcb5b14d50326032877b142a0a3c5e880cb052e01943bd85271126252c00a80c9106a032c7f5814314b903263bd83af0c321aa46058feb0c8a39ec06486ef0275252e44880cb0a4e2c0c4498297106a032c78a8dbb129646ca52eca0918cd2856449852700ca032c14b88350fc222442f68a1514b92c0e309810d1fe129764088f14942b0ebc4dcc10b1721149e449883501960a5c4488526936b13cc3a349b1946629fc5268013150d26a66148a4692ef30a451a49619546291c53c8adf1ca62a3a4afc15507b1255e3448d5a928f2a0c7258a32928b17245654941952e106c541493f94ae2f3452940cd819a01120c4c18907a5243e7ce8aca920f241c6f7890f14aa24fc5268f3f14ae3c2c43e8a60927f241c52b8ded1bde10e41bb8395145e3894529890f14aa4494490c0e92139120e241882a922b29743db8a58921f37bc48380cb1e7e29346f68439111e29841bb8395145e))) (q (ReplayFast.packedGroup 6 0x2434545861d25220ff43fd8809226e1eb460882fd020e0dd20d9c167107619449518a8f0cb62a0c07b80dd1466061454080cb152219ac0c08a8d12fe27fc4e18a651a460dfc5aa9055202a2c344f28b28830b008c95b86a7213218343248bb7232217f40db81850b3a437c6cd92a70f92202c60840f7951e4a8c07b8307112e4a2207bc1b3151e196c54180cb152219ac33192a30ca2059c41d870903022a340118a7f12fe27fc4e18b1510a229f41fc88b9116a22ac46988e10956119c5268cdb181e392451985e52132100c2538a810e62228c19688330e0e13dc07480f71d0a177227bcc9b018a1a7c0a8446781962a440118a7f02ce2a341d0835916e22a243ad846706da0dbc4b7822d049603a463b8a8b209e1f2494883fd15023ccc86f44ab99ae0762233c0cb1522104c05c909525222a2a201ca89151e196c54180cb15224a8c0118a7f13fe270c84c8a8113222d54670869f01d223043f785dc83672a3c32d8a8302ce20ec54687b5109a06cc2e6832d0bca0d341a484a504120e4c1fac72f070f29341acc771004106ce547884d254606040118a7f12fe27fc4e1835915160a840d9834910620cac2f284a7114506ce0b38a8d071e06ca1acc7b5151e196c541865107fa213433592a30302008c53f897f13fe270c1ac84a70bb20c1c1c383f51172228c195883303ee0d321fac7b5056a0b1c404834f103240fc1bb87ad020e43641b743878302059c546897f13fe270c519836323e212ac3c4430782ce0c1c546435982ce2a345cb85e5146620c48ed909906920dfc532418183022a1c41c8ca3151d0c1e5328d23243d06060b38a8d004629fc25a830703020132183c0df06fe0c9c86285e68303059c0118a7f096a037c5468a650bca179c2e491db03022a0c5bd888284eb0dfc193905484a31fb45bb419b864e0dfc1fd8d8110a504c63bb83231056225c78c412f8842131205cc4410886437a019ca4d0bfe2992011c02300661dd45444033804600cc3c58a4c8067059c011873100422a0c546839300660d440268781110a2a447d680b90bde034e34d90ac8173008c3a98167151a0e4c3c08a8719821bd41308ddb0e3215b43988021150600cc1a8804d110a2a447d6847312fe27fc4e180b9026220c4195832d095e228c1ac89290d36356c435853f0c7502e60b380230f020c1a019c02302ce2a341c9875314ca348c59c823718c606a413089c30f022a1c6ed86f5220a10a4699834708e609b42c98467025d008e05c8a8f0066008c5448839150e1bd48ed8cb5165502e60b3884b107602e40118a8900661b4c0698a81033606ce44b8a7c8337059c546838f1089034e44280b980662a040118a89150a02e454880cb15061a1413a819a81732a1402683510d1e006446f403380462a242808167151a25fc4ff89c30bd202e454881b3150a01341a880d3006611941288a870eaa348c37a8d87189220cc09185cb22123afc795873c84a301341a88167151a2a144bf89ff138620e46918a8f254630f46228e8b1946214c6c38e8307f209442188dfb144a256a128cdfd10d100ce0d98a7d006620e4410403380462a2405c81b3009a0d445048a7d150a140454380330c2228cc0b38a8d06a225fc4ff89c31a46491c4ca403382ce2a340118a8901722a440d9804d14fa2a145438c531516439c54183511412034c5fa87e10fda00cc3e58d230f5a409c6e68d05248e25a411680e9149a0e1c30082f5188d00ce0b38a8d12fe27fc4e18a8f006643546c388268367008c54480b91522059c546860904a20d4444b8a091b761a0c0d9860084a309445324307909620ea128c89704a109f61d187dc84a329f412886a7150609f40b3888d107509f641c901b151d09463048023151202e45488167151a33bc2fe86011c66133427281151466044c86f825104fa1d543ae8a87149a20e41108319151e0a0c28d8b4084fb280454592991032082460887b50e522d6454340b9910a032c5418275150a1724547865712fe27fc4e180b90bc509d60268351150a059c546897f13fe270c42588391a462a1c1bf87550b92194c2f085e31d162d9425b80df1d85008e0118275009a2a14276874d045a2f2c3f08167151a25fc4ff89c31cc22df41838c010bda28cc5488199071221a443384310d06100c34488c5012e2a0c0748d9b06be1224617427589da13da069c16706fe2a32011c0d307ea225c01140d381a62a445408a850d1e3cc42668c371b9d034e1fa888700470d4453e8023150e20e46918a8f184a196c54180cb01a5008e5408023151e0d4469191b501a6032c7018a830e8e21ec2668ff71509034e0b38a8d14fa0e141a88a91141209d4408402382ce2a345408a7d070a0d444bf89ff1386212c67e8c6701962a4450480231986034c69e88111b76456408e88ab116a2384162827c98cf25fc4ff89c31506314632d849087eb0fd45478b2b911a01321faca81009a2cac1fa888515210fd653e804d02ce2a341c7915916aa0b046288cfd0da625fc4ff89c3084633dc1fa8851169e214a628c97f13fe270c6ea4b2b912e013258fc1a910d528561278d490742332a506c41312a127f610082249303044c08a8be2920b1d6437a8c75130227f44828fb5163d2786019868f1ea60b04460416790fe2a444498a7d12fe27fc4e1883502ce31b4547419b8336) (q (ReplayFast.packedGroup 6 0x15bc42692d3109627b4720841b0d3a435414bc46f061a1282099c40f052e1dd464482f906ca0dbc1ba83a304ae005487f85c30c2e077c29981331096464c32886f3037603321b2c16104fa1dd4425841303ca2084201836508ae2f344b243658bda02843a54297852e43ac1b742978eea322414b837504ae059400a429786ca113414b43d587ea103c42582f9036624543ba87b5099a1b4440585c31122450441183a3104211741ba82570e8a00544158885064a259416582d51052057c1ea4829a5a60fcc41487b71cde2a2a414d2d313b6265c50b92551ba9208630b85c30eea1ed4414844d104120a62f68fdb002920860ef81c11041208e266880b0c2e170c207877506de0dc40f280a11052077c22688218de6194495e480b82c209f4201884b10151b4626683f502c209f442586d10806202e7fb88e5019625942218f308da3170c17c8185099a058413e884b03661dd43da86d11056225c442830b25a625942e385f31e62251c078869d22b21284211847508de047c8eb46d1881e212c3f087fd0e8a259428fcd0106e9103e0b0827d081e1334368440f82c20be43ba851f0216014c3a387e10ffa212c4b280e904fa202c325840f094a324c847865125362392405c84b12ca159e22188668a3f17b46e741618eea13b46448161022a159a0b0c2f90eea13b47578053030a181c30186830c12100c33186db0b5603740b0447b88f620aa17cc2f922c609f217cc0310ffa212c4b287e10f6a147c0cc82f907424b4c1d38185184a15bc43488670826108c34e8673094203a4630451f85f20e841d4824f22061dd400a85ed063220ac89685c311321b2489542f9849e440c3ba8d4b172206f400a85ed05f20de4837851f10552026434886708261a0c48791a90fba225c92a47dd82c63f447c386488e531edc3e089e3143e267c6b08a8a8c87450c321471d8d7a1ae400a470795c61edc5764387907a1c1c1c3806510fe212c4b28ed310ce1a0c719890e8c37224443f8c58870f1864309861b00ca0e1a383c84b228201944a28ae315ca31ec5b246a581963b8c0648f3f02cd161e42584030b0e12ac30ec88712c917de3478a11019625922c3cae50f7a1efc50b89971096342c03188b5126617dc2d98587177a3fdc35f45f7942e276c572884b0db61b8432b81c911ca032c4b28e8518f917be17488688bbb3bd448a45d99096206c41d45678bda26d4089451b89e613d44c0450786623372267c3a7099d11ae30185fd021a11aa27bc9f90029010627984f50081137e2f6882a899f043c5c842918522315a256c443080621ac00c8e831c5240f468584a08957110c201927f1a1638a42568e830955100e2018ad6895b212c4cc44ab90ce0064435884b0942361466b82c1086606a437089e90bea3504284850709562b944cb8a9b15c62a1c3df82a1165201bc5b988fd1f3e2452255c7b70f86267c92c44a188ce2b943e1859a88cf1efc3db8548888717a434791a908071edc56d43fd8f6e1f0c50f882715d90c1e34f8bdc84fb2b043db8abc83670c1c48a827d03650fd655887b715590e1e508924e860f06cc530827d8726087e449914083cb11042218014836706cc530838b154506ce48a81b307162a6a0d9c9150f6e0e2c54f418594861edc51f416982d206dc00d4169a54e06dc0b44181a0863332030cbe70fda4192026ccad104500ce665836c8047059c546897f13fe270c0118a7f0302013441c8a870ec212d405c85e11fb2179406b8061030a270c4ff897f004629fc0b38a8d0302013441c8a870ec212d405c85e11fb2179406b80611096086c33e90cb0e3a2a2c37a82c915122db44b88032830b22d47f9871901ef0cfc419406180c215bc2b384ad1cda087a05cc4b50ec220b438c8c430432086c1098e49115e22d42b785690bce144c06e804a809b2a3c0c0802314fe25fc4ff89c301ee3a2c429884f07f201347f485e1117222f425388a3129e137a026ca8f02ce20ec07b804d14ca2a341bf884f0f6a02e4519885307f23a2c6918c250302270c2e485cb23b62a0c0658a9120aa40540c2856905322a2c0d98a850dc63a0c51241b38d4e18345db85fd021a39ec250903f0a5906160658a91146606044bf89ff138622e46fd88a3150a07bc353860d176e17f4352852c817306040b3802314fe27fc4e180dd022e179c17985e3041212942588a830e5e2f041c3404d81ee059c41d8a8f03022a340118a7f12fe27fc4e18e8b109e1ed40268a3306c603742f185e705e620c42e584a509622a0c65c820909a60fd2026c351009a2a3c07b8c2514fa02e4540860d04f902e60118a7f151e03dc6128a7d074634c442787b510a60fe47458351009a06044bf89ff1386171c6478c931fd20cf425388b9116a3ebc45188d3124a1c043828a89151622245488b550a7e3ef45418da701724b1486f40f782ce20ec5478181004629fc4bf89ff13861944951865b0cd62a0c0658a9101ee033c06e80d70bb628cc0c28a8103660d44183885107f24a2419e88b908ce07941d18faf119e015c1fe8137114603a40f787051936041c5458683219d0c1e0d9835102ce20ec32892a3151e196c54180f701ba28cc0c28a810bb6035c0658a910cd606040118a7f12fe27fc4e18307117222f4467894f07fa137c45143fd899e3edc2fb80fc860f1ed40658a91056a) (ReplayFast.packedGroup 6 0x1ddc42581b3110e25942098181002627a43988a1f028e020a0c0c84b002627a46c381b8828f0c9c80a40f588261ddc48a884b0366012400989e90e6204cc197818113c6287c07a8de90466051c88a8964828f2b943e1841305e6212c065844911ca00542c1859b07da051a07acae50f86267c0998413109627a4179819908c6032c4728149010e0cbc1e183c71bd20d7442683ed03f203d40d586370c6a12647864181909627a4099832f08260bcc0c089650196112447280150b0608bc0a4835d07860f1c0d5884d0f3618da117c7b7142e265c4ed87bf065e38c46f48233045e119c70683ed07850606197841310c6118c0cc8f83175240541f6846681672ea443582f30d2a128402c8f550166020a024c2df0eea0fd44258777122a1d4c232801313d20bcc44389650302225c201869500920a5e0cd84a08373225c201418190961ddc3a9888712ca0b7c3ba83f5122a119400989e905e621ac21988970806342c02484a082672a2c059c7b7150d020e4f19114809301f4041869316be219c5e187e90f862b92009c84b0266004c0598049006206cc0bb896504fa225c2554049816609f4425817712ca04cc17992d3030224540d981b922821d9c25586d305820a5c03d830d084611d486a886921a60bbc3f58271133e0124596429796aa0b04179829723e61282179c7c10f7a2b9214bc2c10ade2d54137ccfd094106e63b980130e8e0604059827d109605dc4b284cd1122110c79f8d7b02ce3b8c4724181802600c20bbc84b0196239444392d3110a049e5f784028167004c42581810166259443b83511bce31fa059c12709e606040bb811506ea093c48a874308ba0dbc05984cd002604cc421811506ea08b41b783770f6a212c8a081b9030a34c496983f317c205944f641b98ece012413890530a2105de0598181024e13d42668133109633c400a837506da0b7c074851b021e0ddc3a987730eee06148a08915009244bc28881291e0e15a45de81768167060409384f5099a04cc42580b319e200541ba836d05be03a428d810f06ee1d4c3b98777030a450448a8049225e14445d4886b025215a442e817782ee1282059c181022a0dbc421812709e6060408a8375049e245422e80b309ea04cc425886b0d0606e4687815f11ca033434480cf05e6100a0dcc84b2282060408a8375049e2454099836f06ee2ea4116819910c606e4698818504de376c2ec8f3e83734b4c66690d5109a15bc14b4181824e13d4009884b082644fc969836b002a115c226896503721ddc3a1891503660be41868181109a11ba0dcc127227e212c27a836b002a115c4b281b9089a070408a841309e604cc1d2824f04aa245405980cd019e0bcc201895d11310bce08a81990bd20d4442586d3135a206c0c29141225e040c46782f3175221ac49d86a0874b004c3a4436b824e44fc209801310960b7c12b8455089625943a482f98eee212c0d992d3002643540c08ba9109a15bc3bf84a083931a0c42580150d8621ac4b241278026049c8bb81c90806181c04a841310961d4474b8b3522b60be20e4c6070dce180a093c0130392100c09386071d2e08a635786b30029049e009830b122a04cc42581c9080606cc445914119163fec0c28767024e4b4c02480e9022a044c09487511d2e08b400a82711fea11b42a78e0b11c9072609392d31096004c18581b3122a04cc1a8822912ca07243038e9718fd0c2e3bb824f0e9508a6099812725a6004c4258915036607243038e970d061c7468580191c5221ac47284250cae3a0c25041c981d2043c71a8184824f004c6458133109608a40748115021e044c0c289b500621d4474b8753122a06cc116836906d60054024858304e2049c094830b038a05dc2438897110e0f6c201896510a607242b786d706cb006425042299096181c44b84030452104c0f284450d720be64b28b8911c908a60098607112e100c341884b1d2e1c7447282f9002a1b144b281990266212c8a68d3122a20dbc48a8185045a0e948a0826f10ce08646858eb915ca006411442f98026181c44b840310963a5c38e88e50cae1a0c09985830d8625948a6836f06ea24540d983a5074608b48a08185009209bc10c8d0b15ca00648c482298caa119a009c5ed002609f408a82f908061acc303884b0ffa25942f6801304fa04543f0822885f3212c3fe89650bda004c13e81150fc2355c4728b8704531d1428f40138026212c3fe89650fc2159a009c22910961ff44b285e90bda1f8409980d90a02015c009810b0c320eac0ef813e8453212c3fe89650bd217b43f081330a0220243db8c7d10d2263443384030826239434187dd15160be428c8777049e217c1d0805504510be65f08914802724542808185002617744d88ee3121e219a099c3f5026605863ff848082670fd4099884b09ce1dd43a387fd12ca1f84632816104fa0be40c28c7d0806170c30b83650a56129462f8c930ca2196c32388e486cb139c44b836485f3212c27387750e8e1ff44b2816104fa1f8417c811d00a631f42fb840282670fd43ba83d5026617b4679801482670be40998053030a058413e840f0b0e17de32584a5173d161e0b0884b05f206cc48a83650b0e1edc4e88a8a8b0f100c13e884b0bee161a207c775191211340b243658332058413e884b05f206cc48a836512ca1ff46e74365999a)))) (q (q (ReplayFast.packedGroup 6 0x21a42848beb071204aa0e4c403015a004c68e884b04a213542d789650e72032c2ca8dc90db506e64258897080605e41fa80ad228618740c0cae50f7e285c05680131a3a2fe41798251238a31dc5008d5b212a355c17684d11f8227d47aa863c82f3225c20180ad002634744258501110e25940c081790eaa2b944ed8a171da631246ad90950d121a540dc818503920bb41748baf0bd61e9a0e4c2f30942230433490028373225c201884b110e259405681790eaa2b946ad86951892004c8878753030209f4179819d079631ec4f48d8f202a119a0cec61100a247d465581dd1c66379400a4179910e212c4b28501112e100c23280ad002634745fc82f323aa31240bc8ae5142e1efc6ad8c77212a280434a82ed1f8222b47aa892306a62faa0bcc8970806212c4438965015a31242808bf905e61edc3e18a1f033a335c413866902f2214a0ceccad1892067434a8827118219a449691cc833b342c0ce4181910e212c4b28501112e100c05680131a3a2fe417984430302342c65e801918fa381425091c519ae1f0c0cecf670dc1060644b884b110e259422180ad0eaa46ea099c6850cae214c164813282df1b0c39a41338b9e17c452e86dd0db220cc31a819d017e22d41dd917282431efc6ad90951f822802079c0131a3a02b48ea8bf905e612841fe90a515c902ce32f8d8c815b004c38340839dc6059a009c84b002602068a088910806224c3e34049a1360612009c0831096004c4b288850805004e02492d31096004c4f4838513b24354024801313b20bcc5d4808100f201ec25040818092004c4ec92d3109627a41c290c705e60124969808317f22ca449790bd11ba22d449b88d31096004c4f48bed0d0627645d4886908060e140568085010240543f582ef05ca20c4197833306622b947e7846f08ea2c940a680e9109a075c09080f304fa1a845d9863907ea12343b08512815b212c00989e900924b4c5f6868313b22ea40418403070a1cc45fc82f309420b0466b81ab20aa09f423a8fcf06660cc40568b1307e902b601d88b51652231c592892f048242f43b382630a22122c289408380924b4c425801313d20e1417980b3010602b44b289d917e6361c5f690d510d22ea413e868309420b7c17780151f9e13d467f40ad81660ee4425804925a60bcc06588e50cae214c36c82c907ee02b413e86850b9e427436e8635170a05ba056c2f31096032c47281330d160124969801313d2195c42983f70d0e128404080b3010617b41ed868321d202b427a887708261b643a38777122a08cc7e78b85092104ce059884b0196012496988e50cae004c4f4885307ee0f6c04185ed070a0bcc36d86dd0b56072c2348133002a07242c184f50b5212843a385370eee18cc48a88311ffd04ce17982df0a6212840a185850c6d02ce425801313d2012496986d3070a333405986570d7d020e425801313d20124041827d02660614086809b25a606e44b2818117da23943418b8709e6343a099c84b002627a4024808304fa0664969838505e60e0c0e98133037225944ec8bbf21aa11d443482e5094106e63fe8b4281074b4c4258bf312ca032c47286570d0a173c66688530c6a114c1ed90328093225c201884b00921ff44b287e10106004c4f4819905e6219c43486930862066e6c784a0809306e4425861d0cc6212c0cd88e50da6020c024885301660f6c21e88c28093020c04d80491096004c4f487b503660e2419181851056041478c85c50af63b920cdc84b002627a40c0c6890cae342c74180f4810711940098897110e020c0cd827c8107020c00a80491801020e2f687b50092225c201884b110e259404188e5063620ac2d5808c8107012444b80130196020c099818104fa212c0658965045e17b43a384f509ed02ce425801313d204cc197842b08061cc4059422f9096004c4f48133065e10ac2018731036602ce80a80b28303212c4b2840317f627a2041c0cb0f6a012444b85ed1096004c4f48083087600542c18c0104fa06041fa85b908f5020e06587b50092225c2f684650026066c13e808307a6446c24185bf1e3215ec326419b909627a41bf896508060bcc2218c7d1716361c6858019006a381425088b70b262b9469f87c31bf5060642589650886100c256866901e9020e2f689b501c630045f140498106212c00989e90eee06cc11780cb12ca051c17980490332066c250869303710126425801313d21ddc0d98049045e032c4b2814705e600542c18181052d020e425801313d21ddc0d9822f019625940a382f310ce21ac21980830f7e1edc3f4819b0a91020e425801313d208bc06589650eee06cc024886b0866219c0a3873113c6287c04180150b06307a041c22f1096032c4b2801313d21ddc6b58133010620f40b18bb125c508be425861d05f2012411780150332212c472877507ea0bcc00c886706ca12845de85930fd2408c572436580b2197c42981730c6e18d424c858f0f2a14fc4f18ec885f3012411780150332212c47287770366004c4f482f3110e259434c8147052d08be42588e5112e100c11786890c3908be44b84031096160c00989e91a16187407ac2f31b0e0d92041c777109606cc02480f5110e004c4f48965087a00542c18083082621ac0c082f310d21fac23387b70d06225c20191a90cd213d4429860702fa03a4113835c8107) (q (ReplayFast.packedGroup 6 0x212c1dc889121250e9642583898fbe312a1c3cb1508361ed4588828b070e1c2402483e91db2382c1c4823100c90e264488ac8870f3b644488ee086b3312c3318a1306b20e064488a2286b3196c507866314260fa41948c2313e60d642e385db14160d2484c837f13f50d661c089f706520fa432d90250f6a20f45078833070e035c1a682090e1e285c1ac8e5d0e5d0e1e1948833204a01ec03c8059070e235c47a814f03fa417a1c3c329106627dc4d7896b00b60fa447383831a2a22941bf8a0313f60e2445187011f860e1a1c4c6f90dfe0e1e50b8c4114350e0e3878f8a8703196c48d9025107a01ec03c805907d20ca41c98be106922c445dc80d70bb6053c41988d911ee07f21b5c48f1d310d9614b8a6307262bf21a9c33d044d0cce7f08849002a10f46ce86d480431ddc01043318a5a0332181cd9d03850be63458c0885e71bec6fa4281849e0a02177d2c525720dba090c7bd02410aa62de84c10a690a5e4488893154a20d4154427d830a1eb2137c7ad0f6216842ab426396a21d1a129c3d116021184181874881e30f44226844b002903b607880ed161d094654b86571545090654e89df1436266c53992db070108ce3bd897d0fea300438e9199002908c63fa87ac845f12bc38c421f8ff61eb20e7c709107a37643aa804315e507361fc8f511f99072606988c11d0a3e820e3c6850d1e094a0d9c0cb1549066e26b8a92830b36dc76d882a83032f6430884ed174e1dbc08685fd0b4e45520bdd2891c15020e79f808282ef088c14141278cbe22e2079c8050d6902b640180148103037451d405f9b0e22da024c84b0102004e07a92d31096004c4b280cb11ca049c4258013110a2592009c0f525a620f402483f5015a004c68e884b00be1d4c010878b00c2239448a80d31f2203ca02fc04907ea060420185c301ea4b4c05680131a3a1ed4425805f122a06cc887817b00c203cc2128cd710d211d43f08b8e80bf05dc02f4181815a03d4969901305e6312486691f90941017e05680f525a6404c0098d1d17f20bcc02f875515ca285c8e287bf212a356c673842502f622d42508fc1119216347808bae82f703d467e92d280bf098407a92d300263474056806123aa404c5fc82f307e6309482384c5084a1284460805f02f505de07a838f25a5012e3598c828093066c0bb884b12ca012c0098049228203d496980ad038e109466b8869212a21ac769869b0d2a23942018181030a42646a68471096a21342f0418182ee004c42589650092450407a92d3038e10944348ed30f8602b484a839b21aa06020e3c0ad01ea4b4c4258049228205dc4b290130a02004c3218d1d04a20bcc137419b82ee212c4b2804b0a02004c02491410c8603d496980ad1a3a2fe4179827d09ae3dac4198edd22ea226c0dc91d314020b046708d7d161a02fc479889f0a8212a424d404b9096012c0cd41b98e7a0bbc39c404b80263474056884b00924504280864301ea4b4c02591d517f20bcc12881c9202606e442982c907ee128403c8425024221ac0c08683240206144d684028373212c42681b90da63aea0dcc84b0092450405685010026190c68e80f525a6012c12881c711ca213480981c923aa17a42019099030a0e6c0dc904711960136212877e80971404009884b0092450432180f525a602b468e8bf904fa135c2e785d10ba62394065917523aa2f9439e896505de3b4c12882c10f8627843e88827118a143c1fb88b310a6012c1cd804c83372594065819a839303d4969884b0092450428080130c8627a41c28831015a347417989d904a2314c82a901521aa431c2cd41c781ea4b4c179865f0c5200644358425094106e64258049228203d4969884d0a02004c32190471a3a02b48ea8bf904a2219c3f191c510d61f0c2128181009a07340bf8c0c833717244724181815a1404009884b009245043218d1d01ea4b4c1cd825123aa2fe41798a1f15ca2ca44138cad11fa10940e3886b127211d2024c0f525a6212c02489e903362394448840310fe439c4b24049830209f430d884b03360124472419b802601920c0c181015a135c425889110fe259422180c91af623920c0c0ad0a02004c425891503662e040c0803b0462066c0c281b9015a004c68e887f1da62f920dcc0f525a60fcc0568bf90f6e086450f89048337004c2f483870026212c032879f1676196c4724181802614045c080ad09ae347439e41799896059a07ac84b043e221c07a81810b2a02b40bc884b112e100c1fa801305e625947698cad0d2a1284334885302fb05f473e418181ea004c68e80ad02f2450c425889708060fd4179873909aa05dc4b28181195a1a540cd40f582ee02b40bc914310960fd40098d1d12ca094405681792286212c44b840307ea342c4b28181002634748ea8bf907fa03d40c280ad02f2212c44b840307ea21ac6c38413035227a46a083a31c4a09f207ac0131a3a02b40bc91431096225c20183f523aa20f45fc87b503721edc0e4888712ca073c4338d0b10d61f841fe80f508261ca466b845f13d21b846e485ab0042120c41583d106420c6c24289d50561073e05681792286212c44b840307ea06e44438965195a1edc0e48a1f002634748ea883d08ca2fe43da86890d2a23941fe80210cd2073c7aa88530dc605f42d5822f0fc220ac191891503663032117d1d50e72) (ReplayFast.packedGroup 6 0x28c138823713f608b45058175025227ca0bad17102e904a603c807b00b601f402c805d001e286405380a3024e288c3ae8271046e27ec11680a51fda04a20a7c127029e288a0bfc17f144e21e4515418581d248120bfca2b024e288c1c9802102fd05d60108a028053224c501402187e6411a007c05b00fa017403d805900f200a42cd812714460e4c0ba8a27059a285c3b6835913fe00843b38a07030a373c3f085ed0ffa28ac434886708261a0c0fe800f141d07f634186970d12282c5898a12830b0d644ff84cd09d6139c2768a0b1e621a0c0fe8185141d07f668791d917c6038a0c2ce0b1afa0fcc515817f910e280a010c0290eda029c0518271045a1d348218b9b099a1f842f687fd1456219c3418021140e139c2768d0f14161a5c5074175824e288c1c9814f80b601f402e807b00b201e441c854904321d8c7514127824e20d45134127824e280c79b8895142504ae83189f2824f0fcc1c59046818720d45114085814602941ce812a80ff01244274029810a01fc01482610fea053c09380c3142e1f2439790431cbe36dc3d58b0b040a15cc35b90c3105606141998321055d049e0a780850052098403e807b00f2017402c805b024e1fd43e4872f1cbe2c2c35b84830309053e02d805d00f201ec03e8059046a049e2a480c3818608b410c80a7014609ac1c583931406224c51140c380523ea2042c261138a021411582d90461021613089c5046901fe74d883514461d8c4478a03073200a405380a304e208b47d440298eea016c02e807900f601f402c876d0a921d4c2948a068043028c0548510800b162436e4001805222f44a788b5041a392406b88330002134a001c3ed000a3eac1c383ed00062bf400283e906520d941a481fd14c6083472a926113de00a41ac8aa5204a214c2b7817f1bba030c3819110800b0fb41c3800315fa09840108005112e4a4c1a64005804209841f6800303fa00a41ac83e906522b845bc902510a60b1c2b788ab07062364419807f000a001c0f991c280430fb4001838715fa0fa44298f5508fa2b8444b92928007000c1308ca30109000e01083e90006214c6f782bd07750216001902507d2214c2b781fd058e00a41ac832911560e0c46c883300fe10bc20d89c7024e0014003841480ff0fa442981fd16222ee40f9862f000900861c38003204a0fa4429856f03fa0b1c01483590652279c550841b16222ee40f98175117a22d44a7894b058e1c3c3cc87c480070e1c00189e703fa00a41ac83e9204a214c163856f004201fc58881f3010a08646ee8799018707f4014902507d2214c2b782c706b222d4194894a810b40941f488530ade07f4163802906b222e41c389e706520e0c1c48005106501fe0fe8029204a0fa4429856f058e0d641d28003004222ac4818387023a1194194842b17c20e0c1cf82e080430e1c334889715b9000e1d2846503fa08241c383e90652409442987b5058e15bc00186690cbe05d423e82bd0786417c1bb8907082607cc191840f112e275c56480211c4a0a2466382811576011c5558b99088a2b5c10e872f11d21294498907c800740941f488530ade07f4163802906b20ca445588b9117a236447388f9112e09a413083831066000c0938005000e07cc1e083c5085e053a002c1fd204a0b1c1f488530ade0d6401488bd11f222e447388ab11b20ca410e8c712516030c0a78085034a110a001c00300fe00144eb821d16f231c41594445858e00a4638870f251620cc47c85d30ba222a21d2c897074a225c1c3844504d20fa442990250f6a07f4104802108ae1cbc252844888af11141f4889710a640940fe91a70e2611263318b97147911161c388971e210a061d08280885b0e1c5828a44877711f41a6c32906b207f401483e910a640942b7838305c3448c41942bd83fa409416383e910a615bc01483590652498440e839308fa3e0c6ee412783fa409416383e910a615bc01483590712049a11ac7f5046907f619483e9069a009c1ac902510a615bc0bf81fd0e120b8415e88ab1bba2364419879907820f140d280b71c16053a15ec32907d20d34429817f204a34541f68387057a3c7c1e281a5016e196c2d8814f11ae24042168afd0856106c1dd442d86520fa41a6885302fe409415e83c5016e3c7c0d2865b029e23542d886630f7e34541f68359072622941bf8907081e10b451e8897146910b642583b9085a225c5528c1d0a32271c77485ff1e3a2a5476e929e885b198c209884b15c22b6c4eb85ff1e3a49dc87c8edd24f9103e1bf8a6f112e299a1ddcbe1073d0b8619483e9069a176c42941fd86520fa41a688530bb60ca4419902500921e441f4834d10a605fc2b780271a2a0fb41c3835905c22b9c4ed8aeb1bba0e4c1e582bd1e3e241c2ff83c515c602dc38086ff114e22a446c88f91c1607f2170c3e910a605fc812856f004e0d641948fc51f8622ac45e88d911f24a2c32d8ca307d2214c81283290bb6035c419814f034a0eea0fec42d085e07f417043bb96222ee41dd81fc87130fa4429865f204a15bc1ac83290712103a221cf8d1621103e1c188328807196c56543fd93ce268c58743f58fee1eb21f6c88507ab032c1d243898c5e17540f9905e87070b1c89d8382870f0f541c383e90712382c56a438987aa212c440838887ab0e1c37543bb810a053a1c3c893070e))) (q (q (ReplayFast.packedGroup 6 0x16546fe808b018202f447c88331a8e0f1c15d879c807b00d400c8544807734f41b0905480730f041e381731e1100de2e486530bc500d605489e7024e029c4dd80a513de02a44f3808d13be00ec01c84ff006a133c4e389bf08423f3a01ac08d13be029c4dd84ff02f2272c01b89db075a023c01a40378152279c01b803d02e900d64df80c3006904fe3bb824f00620c5c42f85ec818702a41bf89e6814f029c4db813f0185029e05380a913ce1d9c4e5808d13be00e401e8b7d082d04fe054839313cd029e27f80a913ce0e4c09f89bf1eea030c4db80a7138e20e44f58b6f2036275c84c89d2814f42844e18003014d05e63be84ed0c2211aa0bac7611da104fe01d803918c504a61d38c04824f26dc1ca80c3806e00e47c4408d811a27bc052c0cb13a62214443887913ae271c5f789ea811b218c05489e7014a273c01d8963007a2ebc4f181270eaa276c41c89eb0006270c04689c711320fcc0618e0b0e82274c3f086a70325023600789eb1946276c4f18963112e275c3318c3d10a60b241ed8ddd066615a404689d2824f003c05489e7007a00ec5d7896317aa47544ed882d107227ac65180c3138e225c4eb8663187a214c2f082c91bc1030e0078ca3071e309458a81cd192102a641a8893112227ac4e38b6f13ad029e41c89ea814b00e401e8f6c8147003c64d80f916aa21ac00c83551ef5021615682a502be05542a5807680fb026404d80f108c101ee425910c80b7224c02d40798aca2b1202dc77b1cbe20d443f80d9052e1dec02d80791f5208b403d8ee3081601f461d8a35152a3074615407d94d628c42bf8a6c80f7059c5048387243901e627984f512fa005406c883510fe1dec3fa8fa904923ccc40d80791dc61af4119926d08b621540c7868080f320d4799881b0fea1f7c59b80791082180203cc8351ce206ec066860502f1016e266887f12fa1dec1d787f50e920924448805b136a44e43098b03021a18040dd81b5019a04fc0708279163a0444861405b906a0a5c02d805d152a315454c405d870e30940b38ee31af1016e920851c80b325a447687ac805319ac6fb40218ca63492007c0211426003c1c04021801e288c014802116de289a010c0c3001f05fc509805b00ba01e403d807d00b204a42a4800f0eaa286c3b08a07024e028c052822b141613b470286830bfa181c3088184801f02141168127004227ec11880a705c2280c007888f144d003e042800f13ee08b402d805d00f201ec03e805902521524054859b014e31dc50d8249049a0b8450181db002630c40ba87e10ffe17b44338b5302ca1a0c29b862b0996283a0bac05b00ba01e403d807d00b204a42a48c310ca2003c4fb8777010a09241268e3d141e225c509822b141626d438e860e814f016c02e807900f601f402c81290a9202a40ed859b1456246c0fe8a0302ea104c10788851426215c3fe80a7144d083e0428127208e0f6c01082a307a1076e02d805d00f201ec03e8059025215242cd86f7010a08b401089fb024e27fc1978c9f1066172448d40a9824e0214116802113f6076c501820f024e0214116802113f602a4118c413234502a602d805d00f201ec03e805902521524042822d0152286421487e100422cc44d0825e83b7049c042822d0152008415189fb1a52411c0ba89ff07b630e2054c0a501521fd40ed8a0305c205d4515891b08262214053827110ed076e042822d004227ec09381db041f27fc64f81fd910e28aa0edc00f13ee1ddc19181111cbe1fd40428249049a2d7488d8077112e284c1158a0b136a44e4022843d03b63ccc18140a7810a003c4fb824d045a00844fd8127014e02940fe841308ea37a4501843f13fd07f6042887710f6456c1188a12825304a40bfc2b303f904a60948a12810b02145098281010a284c17081fc810b021450b812981520294371866302fd0216042820f14060b64170891b1456284c09482bc85c300844fd842102e90b661598a02857b21e451342b3804227ec09380a7014a11d42108281910a28aa138c683144e284c32b86de841f003c4fb814f04e227ca0a7c323029d05d6093820e829f0eb4662412b808a01da010c1751406049c0108a27111a284c0ba8a03024e003c4fb80a701460294702814f141611d420990f9025505fe41c8a2682eb05d479b8a27014a02a413889f302fe1b82138c127014602948314231941608ae702814f8d0a1a3c48d4127824e0e3c5014127824e284c1ca89f306fe27ec0a78a271c0a05fe03e807b00f2017402c80a900b61a0c43e8a2b0d1e282c0878e331072181c3088549099a408c503414f86fe27ec1ca89f3024e284c1bb88871456053c3478a0b213e198c62589fe829f049c93f41298cae1b62093c38f03f9021650387610a51003e0938a230726049c511800f13e60374042400f80f201ec02d807d00b201740078a19014e028c0938a230eba053c5138271046e27ec052812908ea280c1d1817f1416427c00189fe82ff05fc094886b014a029c23a8a030d1e05d644b8a12825301e403d805b00fa016402e800f1432029c051812714461d740bf814f144e09c40948737046e27ec116841310ca00840ba8a0314160e8c66a8372825305fc0a78a27025231f4509802103fb225c501412982fe01e403d805b00fa016402e800f1432049c511875d029e289c4348413014e) (ReplayFast.packedGroup 6 0xfe40b684b103e612ac3c18a5483e708244c784a509621cbc0c280630f6a1f24118892b159e07cc3d087a50b1e157a0b6c59515a2037442585e50bce20c43ef8a29112e3072072c4b50bca39f433680b881b314e432c863281ab1d5486382bf16b10326333820a8153034c7d681da814b037452140a3981605b202ec0e50a590126448804880b73cc45d084971be1012643f804906a2017414b8663070e059c77185950b921a245b7886b00b6219a032c68910d600646248635034a132a02dc0190c6618d40d2858f0995012641b804880b302dc0b8814c8093224c02e804900b21624771816700ca16b43524059852e198c344928f1a4a29a48738a92809320dc02c8049052e01942ca884b112602a405185c91c161bd41f98cb514cd012641b877900b201743318f3f02ce3b8c02d84eb09ce30f43da804900da3ea43fa8259040a15da02dce5f00fd016602e8663106e016402d807e80b3017414b825f1dc616543448837014a308414b8689014a219c3f0878d112603241d7805100b21902064c5c90cc62dbc4bb40a591262f7a02ec89300ba2a6203cc89111262a8c43f80a515fe035403c80c901b23e1203cc0a500f221fc3418f25236503560528079173a4902064c0790192224c43f8aff1546029439880d5158a09a45478ee306f6165206ac0c9148e224c43f8aff1546029406a8f8486f714044c68019060e2fb476f82848193224c56f85b10b2a1f7c61a40a591220294562806510fe2b7c5ab87df0b2a172457f89a911262a8c5f68a7900ce2f341d590a6814b019443f8adf16ae1f7c2ca85c915fe224c5518c2917da291c62c8a78811f057c1e9408381a600641074079811e03241d5837b00ae01e4309810f1c4a2c1c7198371130e396a03cc0a501062ad443f8aff158a01e46528f3115e213343a7437b811e03642cd40a5956a20dc574837b14c21d9457b92dd01490dee04780d9011e0ea441b887f0106165455a8ae915fe2bc44f887571b562b14064810f0a51032641b85d1010720dc574808f019229847718167010627345514083912a21fc047808301930364032408f90fe2bfc53c88370b36023c530805b0192165444988911546439c56f408f8b3629e441b8ab515d21d9410c88931546023c3b98fa9045a0dec193887f20222bfa2dbc5b703ad166e03285950b9220dc5748ab50b362cea2e8ca4701ba21c45b085948b7b105c0ba4565977a15922dbc1b511c116c6551887f15fe3b8c7bb81668b5f0bf440745ad80b63cfa2d4c18702d1144606b80df0a21097e1c38166843f097c151821e8b43233c0fe44d3858233f42e38ba5184a126c58a842309a5162641e8e4d0da62b4c3ef85888b2b20f472685950b3722443ef4595906a2b4c2c4c893184a2a5a2c3c9c51ec5161604e80990d9115fe0fe8b73047d15ee08990668a97112c748453f8a9614fa2b3c92502e915960ed8e688a9723cc107436986d2033222ac4cd077d005e22a80168a9330042f68e81002914c629880148a8b08541fc89708a8326ac4cd87e3133d14c622682728a572bd41bf8a748a533e6c1b84521a4e60d1a28fc7bf0f7a05d228ecadd15864a7434280cb15a1146e6f68a5f06f629da28cc23103f9090612088d88a27072c07f4511845605d2201c1db02e9028e20189b2806b00d4617400f806a028a000c035001e00021fec00f07f90e0e00783828a1f003c6ee40b9806a003c05c412f806a003c0974503806a003c62840ed806a003c0764121801e048227fc035001e41620e4c035001e072202fc035001e017a269c00f006a2d3a268c00f16d90b1600780350589132e01a800f17d513160078035104d124601a800f0921046e01a811a87c3003c1f044ad801e00d42db44ab801e00d426944a9806a003c3f241f1806a003c0f844a1806a003c38f449b801e00d42624285806a003c1424499806a003c7f2448f801e1e2216dc00f05b5121601a800f0c3d120e00780350d95084601a800f04210a8600782a08903003c4e4447d806a140a23dc00f1c7511b60078fde88d3003c01a8c6c88cf003c01a8520880b003c01a840488c700d4007899488bf00d40078e9c88b7003c01a88ca88af00d40078cf68893003c01a850e888b003c01a91148887003c01a8dd4885f00d47f94417806a003c7424415801e4422205c035001e38b21f6c035236d0fa600780351ab10f1601a800f0c750f0e01a85d48777003c60343a5801e00d47f3439d806a3aa21c4c035001e16b204fc00f006a027a1c0c00f13e90dce0078f5286cb003c5ed4361801e3f021acc0351d7d0d3601a8e488667003c72b4321801e00d445f4303801e00d471f42e1806a003c74742d9806a003c78e42bd806a003c5e042bb801e00d470842b3806a003c6fd4281806a289213cc035001e3b2a138c035001e37f2126c0351151003601a800c848300d44534233806a227a118c035114508ae01a8b24841f00d40078b0c83fb00d400788c483b7003c01a88c0838f00d400788ac836b00d400788ba811700d4007808a8327003c455418f801e22f2031c00f00c5061600788b882ff003c5944175801e22d20b9c00f0fa1049e0078035116d030e0078b44817b2a640e38a948153296c1208af0814f294471b8a58814b42e4047cae9239621c438c408d801e00d41978b171ad610ac70c901520aa)) (q (ReplayFast.packedGroup 6 0x2a5a040c5ad111e2b4c0428acf0b2a000456884e701022b3407a80031506218c04387eb0032051c4348deb14da104c0378a55059a2b2c3b68549182a045422e8164810f00045648595111e2b4c56884e701022b340428d8f131e2b3c064890d00c624cc0c788ff030a2dcc0bf80031506119418982630332021c34a8d8719ae21ac53686e1035201bc2d98a55059a1d9c70f8acb0a121db42fa85491571098e1788693041d0216000888f0fbe098c0408acd01ea223c569800109ce000c541826d0fea2b246c78ad5131e1b0442788531d061ed416483db0f561eb40bf82ad041e02148a5814714d9098e0408acd111e2b4c00087f51592157433384c9109e2b2c3da876d04c509b621f917a81eb16b44478ad309d6000443186c7111e03d40cc868315a62b244c7826d159e0bc6093886684db09b40408acd0eda03d40e081bb0f924b543fa8e610f56287409887210e5d09b607a81c10332026c34185950002223c56984e701022b342328ac915a2263c56582f100062a0c2698e2304322b3c4438ad50d8e132443589551f8a363c433818f0fc223fc4898313086a09b44b8822d07b6453c2ec44d394aa16b44478ad30002000c5418acb01ea07040cc809b0d0602045668ac9131e218c26486c71f8a363c43381750fc2134c1918777022226d488d85d885e32b2c07a81bf03821a0c2ca8001111e2b4c0408acd15922b444c787630ec22954554867314da221c56a86c710ce398402f8ace81eb1a0c000888f15a602045668ac90bba221c56a86cd0b0613d42d38acb05e21d4c72f80f518790bc60408acd0002223c5698ac9131e21ac43382f100063f142648d8f1506063c0bf8959041e361c536806f14aa388c3f845a78002221c36685a70bba020456684f5077d177600088870d8d17666aa83d307a2057c15589168bab2ff43d945d1959e1bf456a800115921a4c56787e310d2158c3d38a0123ba0bb4249853d11e60e022d8c73b0e7e1bfc26e40818102223c56945ad910e2b5213cc2ed099505b63d58f19105502060008ac909ce198c3988465109e214c1fc888704f202040b68a6c8103139c398846504f202022d4c431179102d605a82328b373f2c84b82ab02dd134e567841710cd10ee178843a8037061c00d434b9ad61a54079d015088903960dd8f0e81631f7c61240018002221456a4013884a116a000c34b09ce225c2ca8a970da62b444c7800109a62ae2000c01315960d2c44b800114da03cc54b89ad147602c43e74013912e2a5c1a583f30e12139c2ca800114da2b444c78c2510a219b433587c3002605d40728dd302460d34419832d0932163e2f2833f0e3107ce64790510bca15ac257817504620cb411c40018696225c54b83f3064e16545688385184a2144336866b194e28b42ed82c7000207ca224c1db217e1122079c88515aa225c54b859515a20d2c27380f31572263c36984d28aef1ba441545398b520f62079c57714da225c54b86b115aa08a429c80f30d060dac54189a1159e219c3f18acd0b13498c12b88608aef225c54b86b117262b5229cc8750a71159e0eb84708a731a0c29c8897152e2b542b38bed14d9159e44b8a970896390454140f39cce03ca177c3a305dd09be8f4826e81e703cc56a45618eba429437e80611a1242546ad81ad099510ee174843a82571eac042c2ab054a021400a8547130a04aa2afccdb069910ee3d087a30e0615842c685670a79054e21d81528a731ad480c8ad4800b24cc00241e983d215e2273c59515a20e5451d837f14da0e3c54b837709ce427c2754529845226b2273c4e70b2a2b441c78897152d13ae0018a8289cf212c3ef8ab910a60d0c647441f883e083a1b5c3dd07721654568838f08ca0dac56a89410973339c1908e4086d7000c43c8ad28697223456941f590f22b52072c59515a21d8c3aa8a550bfe2b32058c59515a22a5c51d820901ca0fcc58a8aa9172e1ed43c080b082db0fcc19d8345152e139c1f98a9700062a0c651898f109e3a2c1b585e30bce40142e5856d2142061451d891902da12e2040ca6d09d6000c541871503ea21341b590a10102089c1a5436b9946263c55c879f22fa45646478185067a20cc1b5834f8e0208c20fac71514da13ac56a8ca3131e214c1a783471af219ac0fa80cf0bb60374040832b119a39142888ab909b20c1c34644eb87f2214c273c8971af109e6566832713ca16545688ad5064e405413a8a971946263c273823b09d6083c0fa8e8b04f113ae54b84eb15a9139e4c7859515a22b54193901504ea328c63184e709d7312444b8ac889cf076c10781b502ea07d44689159109e3a2c2b68cfb01fd12ae3358c930ada259a07dc0fb06ba06b464d4497974a456420143af875a038409b43ab8bda410a1d4c2210ee23a321c3c7f5105506c60df81b087071b0474184ca86f710d426589131dee238c0ea42bf8d8200f212fc75b1991096637a8bd5037215fa105c8d500b107de11e841d06b507d632d898f0cd605fa0cfc46f033e11da0f9c66d0cd6263c419838310a1039606e859515a20e540b685e30bca129c33680691fd2263c07281f3105e07dc514834907f205fc0c288dd11ce08746078f71225d07ce336859515a20e544c7883303ea0cec196822b091e21420b6c98f0b2a2b4406e80e515960e5441688310b9617345bd8d830696) (ReplayFast.packedGroup 6 0x4ce3e0813282d322144438a988053221c00e888501962a6454d8aa314fa09445d582f30bc241dc2f18029201a12bc1f584a081cb3e9c54a40c78f16014430b9074803b221400e40ada03625da00ec7f70f921eac00e853710f2032c00088630fbe2c6c0728bf70bc200ac248401d8fee1f243d58537015a21e400e80c705fe21dc34180e5819600043ef85c90c65031e3fb87c9015a1eac0638169019605bc44e887701ca127c00a872f037a1db47a540e58fee21dc3e480ad0f56031c443859d230233aa063cb4314420aac00a816f01c900763e487f710f2221c3d580ad0196007443b913702d6113c22983cf079200540f685510b3a151c303867b04de031c0cb416b8fee007443b841310f2221c06587df1eb500763e487f710f2221c3d580ad01961b140b786c310ea07b415582fb053e0bf40c38781105619ec2b8855700ee103400e816b032d061e78c882b0f0601241db802306da1f7c625896082d31e0406588870c2205a42b885972186127c7d989c50e5d05a6308882b05ea0b2c19280510a6614d4274849e81cb15442ce852d0c0d02b63e483f480f3012441d801b81ca3f2c227801b06ea0bf41018d671b2a01e40658863110a05a46bc824f04f61cbc25280ad16361782072c0e500f105a612d87fd077e1db484b85a3059e4402072c88507b6032c39640ad82de180484b86070a2e200c5f4401b889e032c00d853907a1006e024801b089e032c056809d06020bf417a9097194203941e98479110a161408985fb021e354c1db855b0f06128c25e872723090396065844f003602b41809097013a01e400092a702d201cc2ad88850b0a17ec2518d79094a3d02056c273056201c40b4401b889e032c00d82a70159006e8c5801a815b0a2c442807901ca425c0c381150159061e03c80e5212e032c0df8b4b030d06fe3f080e9019600046f9909d15b6061c31587a70dfa1ff456c418790a60f6c5e78803036e0052072c0cb089e098c65080e90d0606fc0b781190746032c0008df3152a2d2c6124079889e032c000807901ca425c0c3801b054e081435a816f06ea2b7c4908ac4830f113c0c38375074a11fc13943a581ca425c0a188850d06032c00087df1f2d061e07480e5212e1a0c0c380cb00021ac40878adf1c96291a0c3cc9b1589039603c844f01ca0e940c38bb504e5061e065816900e2061c69a8fca874b113c1ba88031975039603c844f0196039400dc3d100360f62072c0790602339203cc44f0196026c04c80e5036e042c08a853107a6098c23c807881cb113c1ba80e5212e0b3c0dd8c9881cb01242278375045a2bec57b87e101ca0594123845d14c22bc43ae91dc81cb1ff407242778b0e1cba072c01f01ca113c1b783750132096c40a888721460e9c13b80790e5e1274378412b82561eb21b4c0e1019901e65238aa3019600044428adf17ee3efa024c835009201e21abc0cb00010c0e85a8a9a8573017c63e420384061aea14dc2b9175d0a5e3298a9884c7081429c8d66841b083411941ff813602642984167a5922b6207acfad010503060b38a8c81630a5c57e4085871e4072040c6db0a4e321c0ba40018002021456940018b2a2b440408a97071e03d40588001159243341318acd1892404c10788f11cb21bd41b4879101820c0c195821303fe441414d4303816216545688081152e03044c78001159243341318acd2026396437a8d330eaa3124107830310660cb4119848b0b1d0c0e4c7835884cf0d9419691be81830da43c8859515a2098c5668e590eaa00045648081152e02c48669013189207f4467884b131e03044358bed10ce1cdc13383f10afe2ae41d28efc84cf1d5437a838f065600bc1098267220a3cf438c856d08f503062ca8ad104c62b3472c875501022a5c1c7812300022b24058868f10c637ac2ca8ad104c62b3472c87550dea020454b90cd202631240fe8b73041e076c1c7898f06d60fc4836886902ea1cdc1818c87047e207c1938c5b06ae030413843f1845a020454b859500022b240588263159a404c62490cd082621b4210857f06ea0db4130908686d71d5437a838f220a035410d832d10ca1c64119848b17ad0da62ca8ad104c62b3472c875500022b240408a97016243348098c49041e23c407a8863159e356c33e8c7705ce1742189c23f03f2002c62b412d84c21d741db812d18ed098e72c80b110c600041898deb1572020454b82630842108c2ca8ad1159243341c7898f19361e7c5aa8fc303b607f40f988cf01ae037407e4313810202c4131886d01ea2a0c209884b0b2a2b4454b80011592263c1898a3b21f229547578aa9026a1a0c41c8acb043236e472384b509a10c4e2f480b101022a5c13184210846000456490cd131e074c5df820f03fa233c68682ad1d16040a166c3f118c243dc08142ad9a1a0ccc08183ef21ed098e0008ac9016203d45418bcd10d62ae4341826314da04d451d8081152e0004564859504d904d60878e330c0e13cc8ab8e2506ea117409a836902be33c2136c11d1a1a03a404b42638b2a02c40008ac901022a5c4358683179a2ae462d80e9012e02c42ca8ad101022a5c1c7800115920c9c8398147179a21a45d4906d219a263c08e81f584e2001c17040f581020dac54b408d97520cbc046800704e102c604281f515a5021e1968230810b212c00080810162))))) (q (q (q (ReplayFast.packedGroup 6 0xeaa260c0b1111e350a201c70907be112444780b1077237020e8c0e9021e3ab412e41cb83a2072c20144b387660dcc018830088931c2443c83de87572cec1314195832a291a0dcc0f90465028605083aa80670954019419b897a0052014c017076637bc1ca8a350052117454a4029802e0ecc6f78029153a0e5451a819b06ee17a40dc8a930f16014417186170b8641d42d284e31b9645144428aa51e6228d4171859d0b4a170c30b80510f1614d434b81e30b8e01dc22484c10eaa2a6a0f1c1e30a221bca224ca350c2e066c50085f3153e03a458481e3163906e600b83b306e60e540148a9d1bde28d40cd875b0da6221455284b3105a01840dc84490aab1a7c58f8d4089671d6c6198ce1096606ac8488448833713347fd82e303362a5202dc68500b5084619382108aa71a3c35541b38366204a095ca210255126687a84988aa301c43e9454f8c4e19fa2a6c6270ab5151e31385568003193400045398c920002071c0e30001056e0ad80008a63153c000452f8cf200020aec15d0001058e0b180008a5b19dc000452b8d7a0002293c6ad0001147635480008a371a9c00045118cea0002284c671000113f62a9800089f71ae400044eb8aaa0002247c54d0001016e329805a89072fc4247440f89060d220a3c37f028d0656613826e831306540c440d98b920362013c0270a21055e1c7840e80fb055c03e40ed8c1603b20cec78b0339126631f8b22820b1df4082402b8056126223ec02b08f911062208c1885df079417744e78ede2cfa26bc78521dd0b763b782dc862f1dc418b44d38f1647d225ec6091fa912863fe9042893f3bfc17e43cb8a02190a0e7c1cf0161010e00e8042874f2e6417f43638d220972128c363018102ee05d826283d70f2c0df41c1a43602c20d9d2930161060e6ec80b08197127435b4091920e0c02014c377076637bc1ca8a3513720ecc6f785ed0061005e1d98def071e00a454e824f072a28d401884cf0bda2a5442f801709a6114a014c38f005202440e08a948123060c1c78a9901222a4c3ad90011eb2032c00087ed036507061c78395146a2a646f783b321f20e9c209849e8197060c1c78a9901222a4c3ad839507660d4426b8d41200230cc000882d0ba6032c0dc9293163e1202014c183071e02443988395146a37bc1d98377114200a42d184fd03d6346487c81c1074d07ae53e8003154607ac43c8aa483d707ac6e0402983060e3c0148aa310f24a4c6ad8a9f03d71f2c43387e10f5500a60c1838f15320e541d9884b000629f40149293057e356c3288251153e308430a4029805201e20c1c38f01222a4c3ad8731072a28d41d983770d0602f40878607099a22840c181eb08a6214c1a185e306e220b468841eb81221cc4341838f017a0ecc1ca8a35021e181c4508a9910f24a4c344800110b219120c1c651052e04de3228000812337bc3c58def07660e3c1ca8a3501de12840488def076616e41c78395146a03bc54a8051017a0ddc04d85c71e62133429784a5192617943288297019e0ce40008137106607ac0c186fd21622a7a048c4bd1bde0ecc12580911bde0ecc1c78395146a03bc54a801708a6000c273844d14f9139e5e383b289a711340018a7c897b0e3c1ca8a3506ee0ecc6f7837101de128607480bd19362a520e0c1c10b46024224fcdef0766092c087860722b61c749498b89000111fe3278000802f37bc1d98377071e0e5451a810b002e2e4454e401787660e3c1ca8a350216026c1bb847f002e0dba23fc3b3071e0e5451a810b153202641bb92930b8e20e454d86f507d200047008a7d259e11fc54f44918eb6135c7ab8efd0fda1fbc2d0447f8f96409c00a8479889a0dba22ec9ad0452092c1d3445384de0e3c55143a7821e0e9c1b8445190560c6c13d436994f234bc427412d8a5a0da2024c049025909b6024826c889f012477c443f809214aa1fec0490a350fd6024851c812f012404b43f180920ff21f5c0491e4d010e0248042876b01241da40d1809203421efc04922810f560248580879f01244a643c9809213ea1e1c0490e450ede02491ce8767012490343b1809248b21d6c04924490e96024924881570124055437380923d7219dc049076d0c060248a5e85ff012456e42fd8092268a17ac04915410b3e0248af4854f01241d9429f80920ec2141c04914ed09ee024889884df012457d426380922aca12ec0491585096e0248624840b012452241ed80922bba0dfc04915cd06f614183ad00a9065e4ba8f3e830f012412e8adc82d7433400c81da82d32fbc537415995b22bc432b8fe28147028c3a34133819600049448b7907aa2a1200ec879003a0396024883a8053012443c8029110e2a82014c01d019600043c8802902d2221c4c18a9b154609440ac8a9d0dea1d540b58187152a0394429833b02662d620c3c7f7189a166a0b5c0490eaa1bd44c180cb0002218c5339207064e214c42783fb07f21f040ba81851066254c1e1823b1abe2f542c98d890fe505660248885110e00a43fb81590d0602f484b917b14ce481c2098451064e17520acc049019605a444382511546260c01483b90fee00040b588310b9e175c54a8e611526214c1ed83fb07f2353c2cd83730f6a1b74533920711a605641ef814d0a6e18da0b5c0cb02d2221c128800102d61ed40ac816f8a6e18ca0b5cd4f1545) (q (ReplayFast.packedGroup 6 0xf7c3b6817302ca1ed439781b7092a02bc03a858e836f161c1ef87b504de1db43978165005a026c62f81b710e6410c058825505ad06de2c381b104de05941fb87450006030422683d3036e0dd21fbc5870ffa02c43da83df0eda1cbc04d8c5f04de059464482d7830202642c381b104de15740b28d9d089a024c09b83f704b906c62c383df0eda09bc2ae817302ca00b43da82d70e5e10346a98079016202bc04c844d082206c4644809304e609741fb816283631274065874509860dd428b81b088231db401883bf137a032c41540af8eda17b41df8e81015e3e6216bc58707be059416b84110bda00c44fe9042882305940b9858705ae0264101841087ef196c1fb44118136103420883d512bd163e3b685ed00620efc74080af240613c48944587911a00b2192c3d101810b4e04e809b0ffe1db488c83bf0c7e20ac278832505a6305c39745859ab607b21fbc2cf02e60bd41fb826e8a9f01d4038854e87ef0bf434b885307ee160628f801903911576016855d0761158e27984a28abb20e40b98651089209ba24ac76d0a911226284851100ed1186008801488a33294131416582e605921f3c1630a4e14e2013c703004d05960168165076322341ef4165876605941ab83c30162442c17a82fd08850b2e165831508c105961d8816504dd0ec60b9807a875f10c40ed437d8ac602c218bc37d040906ee1378181800603020b9c8970059009e382802682cb20e42e4828307d632d20a1c143092901ee80d82f4805b00b4058835702860bfc8868657110e1122016c173028606fc3b682cf00f600b40b280c10376300417f81810b9206f424481530442058c295828788fe14e42ba8286844300545f18db707cd07be341852b05761b6c2f685ab08a106f660983b1182906060df876d037630043da82ff221a12243df87bd02a6198c03485e10bc60814252818104ee098c0f784a7004d06ee12e83f50b8e20cc3c9886682cb00b4134405f83c20eba016c143037e05cc2ae877105fe0b3c17e802d00be09748868a1505720a0a02fc41313f21dc46008951002a0a0c21580c100be0924049c16504e613cc0db81bb0c0d017e3b88b670e9a13cc02f822102c9017e19181bd012500b60df89f90ee244342b88c0100be00541418317049e0454016457187ea21aa02fc2ff05fa017c434455d82e6050c0df877105ea157401882830e9208b461d455d90c61f842f687ff0aba158e1e188688abb0bd417f824f0aba03041ea885f06ea0514102455d88363ad45e68205099e09720b9c14302e6125624482fe82e7050c0df883900f605cc24a82cf03da156c2ae82ff04de158c141843907420dbc68c896f022a044c15d8273002a14c40ae84ef026e35bc25145638f7a1efc17e8ca302fe42546248d870862083a2aec143037e0bfc41c826f074b198c1d24495859e2cf40f6417382860bfc0b98489a21a0ede1db907682e709a418082cf03da113c03d848916ca356c1a8846505fe1a543498173099642520b9c5cd05fa0bfc34985cb0d2a05cc2f784950ebe31da24acbaf0b96173417e8495123e3d0c119455ba4420972244c28302861224218843303da0b3c17f82fd221a198c6c6851f1892076a244c44f10d107462ae81d10ac511261db88528807115c84a43e781c60f620e8c28b222e0f4203dc14300f644320b5cba502d501ee03d814d85ea2dbc17f407b80f60ca4060407b829a01ec17f83a308720f9c1ab80b103a20dba1f3c143037e20e417e850304dd0536193828280f701ec1378205106201a417f407b80f6050e38483df111e050c167844901621eec3dc82ff029a42541f381ec878f21a43f581a5a19a2ea410741718132080c03e414d81620b3c17a883105fe0bf42128423029a076c3328174829b1fa4349886682871c241ef82cf089202c43dd87b905fa050c0f6844f029a171c12e81710826223c17a83c3034a0f1c10241a5821e43e41ba8301045a1d648704171859e11240588143212a07b20a6ce0f059d002e10788f30dee2d3462b800b092628045d787590afd050e0a182cf0892100c17f86530b9202c434487bb0f720bf42f18f9702e2064c46c85c90c663e5c3ca80b7029a06944374403859e1bdc2018faf04b9100e38483df0286030422484890826100c2ab888f0785155e09a810f24c60aea201c88f05ea100c1e144898e120f7c22480b1059e1eec3dc82ff111e0f9a201c25705760a4a12bc9f90896095c19d836c87cf0bd417e886917520f9c3f087eb039605d42598e2687cf433420b8868878f03741c68239197200bc0ba8713069a17921d8c2bb10023a02149c2ff040a068e04b814581d234320a1c709059e112405883df0f761ee437b82ff0652068c34186890d2a1a4c2018557059e0bf40a183c1078e0f9c2de414387720b3c17e8293052a083c0bf80df07ce0ec40a181450a7211fc1f8852d091235d444784b30691100e058844f111e100a29ac20f09c70d6441943c7878e1e9c0a1853708fd130612d85fc8807339c17a41a3859e1c241ef84490652068c20142bb8a5613ec00a41a3898202c43dd87b905fe0bf429a855b0fd21fac271825d0b8e199464d817f0576083c0d183c689c7155c44784e28ab702c42ab886e8a6b02c429a85578836223c17a45358f2e21bc05844e385fe0bd475a89cd040a133c18043ab9d5e) (ReplayFast.packedGroup 6 0x3ec6c4831686db129c043c32b010d05260a484188013002424983c486832cbc54a43178116381a15cc4cf04090ace56b8761155509161228a988003123c0958000854711340e14029871e00a2122cae108362a12100c5630a9a026c2cf8cf883d72b8454c86ef17ea29ba0f0c6850d122b1a0eac53103a907760ee839b15322e2455241dd947a2e2452441c1954a0e6453141318d16083a08cc41d083d044665a8282820b13f409b40bb887209541b683750746046204ec01f013a150c158407f8f4a1e843f4853c80bb123c3d8403d817601741cb83f5007a0d5c0e083fd07660c8c18b820100fe04143c5814f0d9e0914433821f089d01fe03f87e1017601741cb83f5007a0d5c43381c080ff02ec02e8397007a0d5c0e0807f0766044421f888f057209ba088c397007a0d5c05d83b3111e09bc02e83f505fe070412e82fd062e080408e807f08ca0ff4151878303d613246858fc505662f3201ec0bb0766078402e83b300fe02ec100811d08ca221c0e0839704ba1a5c17f86571b0e00f202ec3b3110e0ecc44b80bb07660ff4100831700ba04c408881ed111e09bc0e082fd00fe0bfc0ee82a30f0607ac62484c91b1e16a46c3820f1f8a05fa192c4eb0f550a8e191816c83bb223c17f826f0fc220643fc800303ba043406081530546070c0b1868907690a8e34183b482230c8c3bb88971cbe044470a8386826302ec1d9813103c3223c137413181760ecc0b98c3d026101761fe83b3064602ec18b820106ee04143c583e3029e0d043678cc710560a8c1228f95111e0f7c2df826f00ba43ec001832480bb1e2c26b807703c201721a0c1dd068108f66af823d0dfe08c211ecd5f0e761ce411e84a884531834114431d863a0ffc1528e64876349d400a8527026d0afe27e8551057d0dfe0368a210f5613f4275848f02a6005488d808e820b041404d83de86f71eac5ae848f00ed08a6114870c8257058c40c812a86d32d5469e820e86c7219c64a86da862f01fc1bf839705fe0ecc447862304dd0ace218843305650ae617f82fd05720972100c07f24e60c5a0a0c04108d50176308805104020d040a0801500ba06443924341821a08063088db08263225c17f40bb86fe01fe1d9813107fa01fc3c183b3064608044bd834114f20ec4369836901761f84415837b14e60d8c27b85c503320444093843e86f70ec4369820106d20ff403f878307660c8c05d87e110563c643f187ab087d0d8e1b483fd00fe1e0c1d9832301761f841b140bb87620d041fe83b306ee02ec68083cc86c720ac2cc8498817721a414192730766077410080bb07620d0453c839508ca0d8c00a82df0006363c1bd869510cd0d8e1d883fd00fe1e0c2068a73180231f41b1440d86d2080405d828307620d0453c8395076611943ad8d570006363c43381ad06f60bb463b843f0ff213f43d543cd8646121c1ed86d314f234bc429436987620d043da86d306d10ec61d9889714dd0d0641c807e857f122427e81d58a3a04da03fc3b300fe04c64438a7a80ff0ecc44b888f14f201fc69783b080ff0ecc2328283072a49cc44b8a6f111e29e40ab81dd03c204c440c840d00fd055e3448657057d04c60f58283040202ec1d983fd112e29bc1e6888f14f20d041ca8d8f08ca13244bd8fc502fe23740ea8ef702ae04c46674341840202ec14187610f6a2674428843f068242e2206c3b3112e29bc4478a790cae07ac264897b1f8a363c0ba88eb000611943f0881910d2219c21f89e9035a10ec21a415783d60a0c10080bb02ae0ecc1fe8323112e29bc1e6888f14f2000c53283951b1e1194264897b1f8a05fc46e81d51dee05d447581310dc221ac00c85ab086a20ac0d4877714e6356c6a0843f06c60f4415282ab00ee0aec1fbc48f026d04c64bd82830d061a5409b84c5026229ca1e6c1eb0506080405d927307660ff4191889714de25ec32883b1038a077477b86dd0dc61a542d5888f14f23f144278d8f00fe1ed4262881917fe29ca1d8c1eb05060ddc0ab83b307fa0c8c44b8a6f072a25ec23284870826223c53c8bcd17521b04434800309923f144278d8f00fe0d8c15987e114ca1ed426282df144210f453991390eee1d1a0abc1eb0766223c141815714f20f6c1d98c71087e000c429885114ca194432b87b52236123c0008163079a20643d7405d8e220172100c28324e60e5c1fe83b106ee0ecc10087d90f6a0da2100c4d707c61e2c0a7805106460a24100882b111e16e42df8a791692041403b8f9503c2121c200920a87630ecc1fe828324e60f8c1bb878b029e0144191828904023aac87d896907610f8e0a7878b06460c1436787ff02090ec61d8814f00a20c8c3c58289040245142dc81051f2a29e41e8800314c90f7e3c58323013a16e426f86ce876311947444397912e0eca1c9c15d00010b5e1c98090853729e403c8a8e8407054c1e940af89b208aa03ad2c508c100b6016888500ea02c42278173015e20e4167826f03da080c17a426581121bf42c8858d14022ebc3d382e703f20f8c20d823f072e099423742038f7a1efc37e82fd080633f4673886910ce02242c681b78a3e0d840d8c29b0f4d05962c282ce81e3038c29c40af876200b203ac0750f6a00b40b281730b0e0f7c3b680af0132080c0d8826f013603c40c040af8bda00c474080150b76216c41540758b0e))) (q (ReplayFast.packedGroup 6 0x3cc407484cd06de0c2c19d40f7898e36e407d85e90dee2fb44338019219a25ec3f481b5041e23440928a3116fa29a405c90cb01ee3a9a092c2ad193903ee2638db9178a1bdc433801917da43341a087e9108e3ab406dc8331bf202fc0b584811886074c2b286e0817b002c433888d0016063456b8adb0dee1f843f487eb00ea21ac20982450836025c2ab8257057501d64468b2115760d4441982c110d6326c798841301d202fc266836f09020c2c08e833a8017223400586890d321a5c34d8a9915b62b5c55d85c900ea2b64377875503d62fd45b291dd212a404c11681fb082615fc1fe837480eb002c344888d0d2e2aec56b8adb15321a0c03a8bf514de339c04b40758d122b5c37b869715761a6c34187e110ca105c03a86e514dd01d656b8a99014e01d41cc81dd099e295a053cad70ec60acc52b824f225901d61c785c90dee264c07d8409150a05d409a865d01b628f2005c0750d261a540538d1d017a260c54f8a9b153a1f8c3aa873923ba489c1768381022e132c00583bd052a138a08bc415042d02f60538d1d017a01d434a86930d06223400b8117024a2b947698ae310d2404c209808b038e07f4477892b116605f488783cb0eba43e40278a3f0606418a0bec3510e724774266831307fa181a092c88d00ea029c00b86930d2a02f408b8d1d024a05f44cf81f315d905f6673835110d2108c04581c711de23e449581a302fa10a20d1c42303fa104c4cd929f080e07440e58a18824b005c08b8d1d0d2a1a4c2a0886503461f8c3f58417024a0f1a08bc11715ca2b8c6298a70822f127c68e811710d24b6c0f9c7550839045e24f811703472bb43aa841882fb0c4c00589c105cd049647d8125221e25e43b180ef25ae0e8a08bc8650d2a1a4c34787e30fd6105c539820f11f60e1409287630746074c0f940a7817a01d434a86930d1e1a0c44680a713062a7c54d86f7002e05f4434811714ce0f7c04b87d705b2172c1ac88f31f8d045e37b8431064e06d40e3820f1066234449585cb06b2315c109802f03f2045c79d835e82fb005c54d8a9f0dee260c34a86930d1e1a0c43287eb036a083c468817d14ce0f7c04b87d721c60ca41ac84cf0426384a0becd0520fe03a40be80fe814f02f403a8683111a029c57280170346339c4348a8708420f7c53841a38d2a1a4c347868310ca1fac1368a3f03ea068c26791b883eb101c4cb8a7118f641cc0fa40a7817a01d434a86930d0622340538ce7012e09c4974886884e321a4211842103b609c204bc3df012e133c75782f2812f025c0748d9887bf04d404b8257022a17b400a8ecf09ea1302138c017093e101c1388b7d14d21d84147cc6907bd09c68d680e9012d029e39880bd00ea1a543498683111a219400b80a7062e0b940a3826d03ce29d452181351515029e43287e10d2a1a4c34786830fd6105c1e38271014e0a3c2678eaf1e7e0bca147c6f712e6025c09281150ea61522053c6f7026a25cc7678031014e0492138c8fb0dee127c09287610ec60e8c0e981f314d22df451841f3a0fe0c9c138408d9c320234074817d823a025a05ec0750d2a1a4c347888d017a2b0455e8e7f02fa46c43f1875517ea1ce48ee90952026339c1c0808b001623c447988ef05ce2704189417d8d1e262c55e888d017a1a543498017080e05f46738869252a104c21181fd03b607440ba81cb810a1eec4188087034312bc1ff417d817a005c347898b0d2a1a4c3f087eb10ca105c0da820f11f6234409287610ec6118c49f83a30dae3a2c07f8c5b00620a3a092c92d18d2102419981750822072c2d9817d08e101d64468a9915b62b5c0f985e900ea2b643aa9095084a108c22d8591140101d60f9888d15ae2b6c54c801700ea2a14122832119cd01d600b85e915321a0c092886908261094211842108b629bc2c18bbd0b2204d403a9023081a0cea092c5e90d061fa43f5845b034206ac4068135147a2d1c09241f3911a2b6c4468abb15ae1bdc0f989091f5d07ce4468abb0d3e1a745908ad70dee2a644c9884b083e005c7d7832b10d2104c21181d1036a07f40ed8935010e07cc25780df0cde324a20fc88d15761a7c34e8b210dee2a644c987eb082e21940fe88db002e3ebc19581f3205e037419e856687ef14b41fb428585fe194c12e85c718523adc1424407880e199220ec6f50e72048c434901307020d641b586651bf20d8220cc7ef0fda1a54432812320da0354170420b9306361487183291cea048c26782e10436384a0d1c135034628fa041cf970416020a208c1cb06661b8a206d163155505ae34787bb02d605d21ffc8331e9e1c6a12cc32907ba3e3c452400983fa083c7e18755010a0dac12c8009010d0ff6087804887c7134c29443e1879a0e3c1efc67d02e90f362e4865d21d90bce7768a8a81f71724069838f05e62ea443486f70fd6105c41981fd041e0cdc11883e1095e11bc93d8d6d058605d2079c0d301e500ee691803d10222ea401d8a9501f6299a01dcd23007a00ec18b82e5202a11bc1ee8a6486430f7419043c595d62b1c53d8d7315f10ed687c844b0a510ece17a838d06e6081422e830084f306b413c43a388ea250c238439b8b8e21a418391b504f108fe0fd823e816b171c79a8c9b1d4e0bcc05a400f8b8e003a1cbc01502c614e21c7c5c91cc500ee1c7838500750e3e1608a6a81f7) (q (ReplayFast.packedGroup 6 0x17fc79f406b8f9604ac035852d000101ae3c3911707a60f5c22682a5002a01dc27e852f072500ee1fb85390a5e01da01ac00b111a00d45528ae115d629ec01d8af30dea0e140e789ab0f22212c1938407220a41fc091883300d610141ac834d08f615a408c80810b222da2035c385064e0d6c11d8b3906ba07dc1089105080e1bd483f8833080a0d6405c847b12b6233423185128077002c446804300da48aa01ac00b0f22223400b849f007601fc5048d23006a2a6454d8a6714fa2a7437a835b1c0236146248414806b01ac40890cd175201d43f7820f006a020e478825880ff00ec4468017093e002c03f8a991536299c54e8327010610c421980a78dea1d5462481230a69025e34186950a723cec32885e280ff002c01d888d002e127c03f90cd01064b6c2118421189207f41078a71080e1d5437a812306b20b84419821b045e021a041c7cb10d221ac3f08683064a2884078852f06f501fe56b8a6f15b21bd4210901304ea46d427f403b911a005c00587cb0f221cc43fa87ad051601b450488111b7600ec03f86830bd22a645338a7d0d2a023203fcd23002e204403f90cd088a362417281e714c901fe5c18a8480db002c3e587f50f56123c192812b00da28841bd911707a62eb429780f0806b2994543897f070a1bd42d4886b0d261a540d280d503fa0ccc01a8833082a404201ac8311ff200d203aca7315120e14197834a80d72b5c5378a8515b20e1419786f50b523ebc82a84fe80b31984035402f8ca61a2407a80d311aa003e2e4800e8043083c0fe88f316e605f2006c7e108a9002e41c888d00160bfc00680b1059e0084167895703d9008644682ff037e00841a886530b9202c417a8731185208141d582ff0d12433443380190fd20a12010c0b10d120f0c435400d801602c4006844f03da06fc167888d05fe0bd401088310b9617342ad837d00ea01646ad86930d2a03741c6802f07e1008600580b1001a07b40df83eb059e22340a182ff00420bd203ac205034e043c71986070c2213347108262804320cc6ad86950d26008402cc42321290086195832d03420fc2006c00b07d60b3c446814305ea00342e3825d004201d406083df09f60aec1ea805880eb02c417f841b1e7e3ad415c402181620f0c43583c30b8e09740df80b105fe0bd4341829316fa034401082130e35008617e8359078d0036010800b07d60b3c4468143001901662ab8256801b1cc405881bf111a0bd417f8db917da0bf44198fc307fe37e419684af096a0e240158087001a0934115871712522524477876900fe0dcc187828d095a090c593826a8043002c44683f50d060fac08883df1c020302005c00b111a2b845758af9154a26ac0108db9002e01645798755051e19f437b812300e90166005888d002e2a9457080211b722bac04180591b7226ac41880b9156e2df452481d31972118c76682bc80b32bac57c86f71f8620cc19380588107002c4468aa515c200846dc8af916362b1c57586f71f8620cc8da8059865a29ec103818300b2298a010c00b15d600845798755111a2b8457c86f7154a26ac00b8123080e19f41478075869a20cc196802b0bca0cfc8d240218d06002c57c8aa5111a008410381c100ea0f7c9154075840e298c0c18ae115d61bdc58d8833080e3f0c19680598cfa086401591a480431a0c005888d15c22bac57c86f7154a26ac53d838500420c9c419840701722adc2768b7d0c0e0514524402180160f12007c5e300b23e5a005c00f0016223400c807515322a7c54d829701b2008436d86c10ac901d6007888d0016219c0698e4100ea2b5c57286530b921fa404185e280eb003c446800b00ea0fa456d4075911a00644338d5b03921fa449680d9012e01d456c40978ca6008461f4075911a219c3f4801903921bdc5f687e1132629bc03a80a707c1003e005800f012e2a7c6ad8a9c812f003c00592d1017a17a4446800b001e34745ef8031012e2bb48038755133e36e47208351219a01840da81fd041e005c46c88d1024a048c0a8810105c2031410d822f046102f6446800b001e34745ef8031012e2bb4803835115823e942e384db194a37e405ad0cd1066159405f86e103a6120204bcdb906a2356c4358867003243344cd84130fd2105c0da820f11a2025c2f4828f024a443c87c8a40812f219c3f48d5b1336433400c8db9157e059c2e380da80632b6c6ad8ad8801f003c1a8803115362a7c37b888d1532260c005886b10ce00643f087e9016a2a5404b80171e7e082c267824f0ec244b451b40b58032171c1838ead1e6220cc6fc820f09960cdc19a80b50902046c2b2811f0dc1003e0188a9b0016299c54f86f7111a2a644c188670032361c3f4800f041e0d0400b832710660d6409182130ec21d8c7098a9302f2293a018c88d001602f40188ae5251e0d444cb8e4110d6219c00c90cd150e104c3f087e9036a083c46880f70bd204942ab8a3e81ef005c0da88d1041e36e41a88997157a03ec6358ead023a1334240830b000e1c5452c821505c100c600580bd01ee39040188097801622344358413012e162415d403180161cc40188ac110ce00648668b55062d00c65e28db910d6219c00c90cd08261f843f48417036a083c46880fb0dee0d4408e8135051e1d8c0188a52826b3ab47d780bf01f903ee5e2835101f6049451c40fb9d5a) (ReplayFast.packedGroup 6 0x23a446888b3000e068a01cc1eb030625fc5448a8b0d821bf409382f10d2609344299095048a24740ed83530eb60bb48908832802303443e4879106461e0c38480230652000c0d7800b18923614791808b036a07f447488d911a222cc01c83a1000e05b43fc881903ca0042003c2610a02013c0034039839207a470c8b17127a00e2003c3290bd209841a8819d0376308c04f8cb907ca040c003821c849b363c064824c824f363c093426ba5d2126c54f426795b22b6c2b08a5684c7073c684824484b3363c5768a73024f2434064812682471a2432b812284af06bc0fb8d5b039d093e3e4816c849b24340ba4245a12a356c13c8c76805b00b458a416f82de1eaa093c1751b0e049c43388690d260eba121c7cd08821882004c0090a9d07be00481ee832b00240ca424180122d6a11ec00908a5061e004818682b300240ac4079801201e200dc009003508ce0048fba845f00248b7422b80122f4a113c00905a1086e004883e836700240d942198012490210bc009163104260048108842700246a9421180124782105c0092319081e004878e83f7002421341f980120f220fbc009236507d600491e283e700244f841eb80124a8a0f4c00924b50786004926e83bb00248fd40678012019a0e9c0091b69074600489a6839f002457b41cb801209ea0e4c00914f10706004826e837f002455141bb8012291a0d7c00915e1069e0048ade834b002457f41a380122ad20d0c0091589066e0048680831b0024530418380122a3a0bec0090375030e061823d10ca0d6a0bcc68308fd05ae15d84fd08fd059e15d847e82bb0024578806103fa2dcc0e3892b15ee27c44ab831318ed054600488331c020c9c14d4145950201bc5354141828203520a1c0a3072504d60048aa3151e47ec19483dd19ce39040f3804d05ca0b1447d9073062104c6001802282571a246a786570f6a0d8a092c5cf0d2e26345d2830700320c5a047c08f0029048e5c480190705047e155808482371fd42e1877504f904662e48034822307a48a54105947a428454241018cc60ce411340ff80122a3c0378a7881f7194432d851b1e8e03ba07bca0118ee4254176836481eb05744ce812a81e70e546518fe918523f6441984a706560cb4043822b030a0fe4241885081df146c30485c30de614e444b81ae81cb171c419832d065646d413384811ed9037e183849681b7036c54a812f14d5036e2e3915916aa0c1c0bf845f041e051c53340d9893e140a06ac51b0c01034600480e4818b146c58940bf87ce3f4424440b78d12219c3f480191712194c2e4803707063e5c31986c10a0e02dc29d851881733cfc01140a78d1e3592004c88f001101b6304806c813f0e547c4408d872a290a042c2bb010704141cb40818bd235ac58b842b0d06023203fcc23146101b6025819a80d71724957405b83fa083c118817f0cb23a2a015c5730a8d003e19382f90ca6392c5b185c91c62141c41982330462016c46688d701fe31cc7dc802b001d00d62e0834f1065002643c800880571a1c0984009911a00d400482f51096443405882ff05fa00ac64280c080570ee4329868901a63a2c0364009911a01ac01a800910722b847258a490b92194c2f0803701ae0f3455282f913562bac1b3838f08ce12bc4528a91005601b62e485e1095e3f0c120800e80572b8400b803701ae26ac34181e10d0e0f7c0778af3013e298a005c65300e90026005884b111a00d403588390f220024015829700e900ae3c88c8500d900264c98a9915ae034c2e48fc3079a002474585e30bc200ac23384af010a2294118890911ae01fc00740099532002420d8ea50c5a3902004c017071e0f342e48a9901a6264c1a88a8500fe0064435808115b23eb407a817f0012086c82885df09a1020643380190f221cc418b8b550b162aec7308aaa80ff0e3c1e685c91f862a6406989930d061a6434b8abb07be2b6480980a9041e0dac0ba40758d121724360840b00b2178431980191f5a123429f406d8ca61a242e486c100d901ae41c806a80db00bc205406b806a002c446884b007a1e4403589ab154a2b845758a7b0b9200dc32981cf064e037c06b840f0bc20e241f784b708f605d4217871680d701ac94783e9031901ae01e87910d122a6456b8a6f0b920c9c21088330dea03ca01ac839006900ee11a89f9113900d6005803505ea00ec036806b01823904058406d806a223417f80b105ea002c01d806b0182106c75a82050d060fd40878e330c0e184403580c10162106c03688a11c5611fa036c06b00ea030201dc03501620f0c435803505060c9c01e83c30162223417f82f500161a0c1fa869500fe01b401d80c1079e0f741e0846f19ce0bac15b82c50e1500ee3e5812b222e242c01d406d80161f2c44687f500da39843d687ab01823c6479f877713f233b4415831f055d01fe34183f6806b002c446803500d601fc4c18aa515322a6c53e8075153a361479180170652029a03fc00b006a01ac3c8888d109601fc4d58ae115d62a440e7807515e6005c9158525010a08e41ee8349205a035c202847b1bf22c6c05c80ef156d01fe005803500fe01ac20d802280ff002c01a806b0f2201fc04080231e46020c0d24081801600d4035888d002e020454480bd87ba12e2040c06b00ea008a03fc035111a002c0358a8510d6339c00b832080eb)))) (q (q (ReplayFast.packedGroup 6 0x541df803b89e2038a018cc01037a054c11080990a560082015c76d0fea08d43e4837f0f562714605872f161600aa017c0070171009632b868902ae219c00c86c11d0600941788316800f0344000876d000e04240218c4b10a6213c65183f906a62be454887b50f7a01bc4fc8a7b00620364017403193562c6c56384470a0e306c242402f83de0082003c0d1064611943b6812b000a001c1dc806f093e198c61e85530f6a27e41b1868300422b040938144804330040a9801502c611fc29c81890aea066a003cb8d1882001a002c3230eda1fd43e48387000a0dfc01d872f0a2a313a003c00314ca049c54540058eda1fd4127400181a2000479f8005038202c417f866308920bfc0e0811901821f2417f81c10cc607b40088021000e09742b8811718f900862e4868910ce1f840b7400781ea001c200911b06f6123c3fd8166800f001c04e401188ca0d4403185c900c9001e008831b05750016002800712220692003c00500023cfc0688709000e2b640d38993150a2a6452b83f31c361d744298a6f0cd619b432d919d202601340908adb0a1e00c410a81cd15761f3c03080e4800f00040028f3f000e07d40d781bf031a31240179013219a1d7402c803f0062073c0f986fd212a356c2098683004100c607a8030807f08ac0fc40318f0e05ac01840078cc6001c1194005800203443848465000a2bcc0d28ae113560424531922b0eba328c427885305920f6c1a9808515f203245b290a50a3e05fc1a682bd11fa3e4a002c46500023cfc068800515b2069c4c98a8514ae1d7465182670f92140c0318a6f21e616a413a854509c2047c0ed817522b22aea002c0011e7e1194068800503ea06bc0c68c490eba098c3ae8c4903a211943c887c9020a002c0e480f5064e08dc9238275202a318c20981db041e071c0da808f11f6248c46887e11e9a07c47a288670e7e16c41ac85051fb2025a002c0011e7e11940688709187a0014331885307b60b242328553172a1c246c78085007e2afc5768a5b04b2428428f8a4101ba157c034403f8cc6214c1a98d8f05923a0c36084650e1200fc0ae8b3d020500fe6c7866310a60f6c1648e8308ca154c5ca83511d42271405285e10bce00fc8508f210ac22b02052c7b50e1212942b6872f0a1e1d4c122403f81ba02942b08a2e800b198c4298c3d05923a0c3608b951e7e29346ff875d0ac2363c287856d12b617842f3882d01ba0d142398280800300140e080b105fe0edc17f81c101a200fc000811982e630f2000c32305fe07043c187c901120a0c193811100020fd42b88867022f104c3f0808e82231a2405ac66306c500063e4809d07b6446c1a38001041215f4397409d81ea00442fc84fb0576087c0a987fb061102263e4832305fe07043318783013a0fd41b1403f85fe0e940e0400581a21c240028af3034a2b844d581091db23a2c6128a91154a328c113885305920f6c1a9808515f21bf428f82a116ca23ac492834d0232172c58d803f14f608ec1ad8c63035210dc04487e7052102163c8850f0ad215b436d85e10d0617240084005800a072a02ccc49034207dc10c806717e63cc4652886700b21ccc05a40318f0e021400a81d3089a0f4a003c0d10e1230f4331885307b60b2474186c1172a0ee45b78ca306a62a742a98a95000e46f491386fd0fc6255c08840078f22002c28780f50ad215b42fc86db0bce1a0c06780dd08fe28d42758330800b03442328007077200c45e2800515b2069c55d8b21194645645aa8503022e29bc03186ef15b61bf44868b6507360614782808680c71f240314117860e328c2d491b5039a125a031c43901ea023c1ec87e10f5205e443340058062001c1dc832308ca03443c18709000a018c12b812b02b9018e5e287910f92002c03181af034207dc03381c9179a00641aa82da80c7198c429836307b61a0c0084005800e00c45e283b908ca03441a88439020a095c3318c3d0aa6214c74182c9157e2b041ed83fb048a03242bc80630eb60714002410588721e443e4800b011e03d43f089dd10ce123c0bc4031800e045c0ce8adb0dde264c0d38ad908ca00c443481ad19460a64486819302ea23840ec810514de0c9c2d48b6506c207ae1a6823b175d04161dc90a10f9a04145a390b2833b045c0d38ad901a21f2404e8a6f0b5209d406c811f8bd203d427f8413011e1fec15d808503d60042047c0f525aa1eb43d5837b064a0aac27e8401011d02763e4831d0872090c01f8a4b0faa027488d41178bd20c8c06887830e1206740e881af1892047c0e786fd1ab6255c84a86950826080c0e48327202a045c41981c718ee2ebc2e589230eb61372101c243007e292c88d853109de12fc251411f8f221f2400580f5023e1a0c008853903d711fc2ba911a823f219c1b187e10ca2047c3d6419d87720c8c232812b187a198c3da885306c60f6c3418011007e057661e866310a60b2474186c1172a328c1a9825902061bf43f1909502232d94093824d0996172c49282e918ad040e5ca86630a1e29d42b6895b0b52179c06e8280807f10e48508110802303d423f84fd0405001e2328011000e00e41948003035e06840fb8f31007e219a01cc1830aa62a02008c1a700062a12003c0d10e12004423282610072000c0d781cf03e61bf46248d851e46425458b815d011606d40fe81e90eb6) (q (ReplayFast.packedGroup 6 0x1241f3847f0a223de450e89a50e5e07ec030ce5f02e101260ef81630a4e026c3b685c30c2e139c0f186f3134a14242448fd1089a01241c3855908fd010e3b685ed0086013400a804f0a2212244d28059862a1bb4415404f8bda1db400a8031008e050c3b689a505ee15da026c89700621db42dd851d008e144424489a508b20b4c024c2d50595011e05181368087170c30b84e70077058401d40318eda146c6008031037a00ec0b183e7050e14443fa87c906f500ee3b680a1044100c63b68c010a3603144fc801502c60f9c23f8511091228744d291c8804b001c00987310002225c012813103a206fc0d0818303ba04d41ee8e4119ce0b0419481e708e20c34162839d088a236c01881bb183634547da820c80631b4c08e802b8472075a012c0010026225c068876d004a04c40dd81bf03060f7491f40258c1a0502009c00101a2009400981c105fa02c400c82f508d20a0c01680278f9203d415f8f7d07aa02fc00a4013804a000436980d10e12004c57981a51356225c55283f3004e2b1c58d84ab184a2144328866d00562be437e87bf0542147c5b291b5119e239c49b832b065a021c26c8f310be606ac07e86a30f9e2dac3ae821c80571ed43848791057e0ec47be850f091e13ac00a82b5218e149c03b841316ea03c2013c0010a36069455283f313563094328853901ea2be437e8027135a03ec5248ab701ba2dec079402794f606cc19385db16c9004e01283b90002034400c802b0026009c4cd81af15da2a7455f83f322b221443df8b5508ae126a013c02703a206fc0d081cf1dba1bf48da8faf06560cb480982c101ee0d94045875d175e23bc11f40278da61c2401383f3178a328c58a8c2520260134097856f00621f8c4868d5b02420a8428f8403031e064c3ae8b73119223fc470826503ae142a018cac10a1e010c5aa90d1023a16da013c983152a2a7c8ac86fd0fc63b747d7832b065a328c486839b02ea02bc5d7401380560064000851b0026266c0d78aed153a0fcc0138aaf184a2144097866d054229cc4d68a411ca20db45cb4027953a06bc4cd812f184a03ec53940138bd200ac00c80010da6009c0df81f3039e1bf401881a30eb6219c39c84d52026004c84a4031800203443048781037e146c62990950392104c7a3804901aa06ec077806d031a03a404f848904960c640238176804f00040158019004a0ee406887090076146c2f486d300620d444d68ca312e6009c6128b152026126c328866b026e14dc02186fd0fc624340db8d5a8087290c28782c70f9d009e5498027153d00ee0008025003200ac2f483b90da600c41a880fb237a3094429806d053242546ad898305be06b41dd403199462f7c01783f3162a404c0268bf109fe116c13588650b1a164437e890d0362147a017cbdf1946260c5338a9f244e0c9c0a38299121a2d941b081eb02e900ae00c8025000203443e482bf1efa005401581af153a309432883e68057000406887c9004a0afc7be80150332006401580f50da600c40e881bf0342086476e9013036a071c0ed8935126622bc01781a3045e1d6c827889b1ede16d428684a708da03b40e4803b037500be0df800101a21f2415f8f7d002a03d43c0802f007e00ec22681e125aa129413b402f8a021b4c130802f009e06ec10381e11dae15ac337403199462f143e482bf1efa005429380f5006214e401d8489056a036a018c2bf002a149c018403b8f0e005429381df02160a8a018c03b0062309201dca95146a30ac018c651010500be2e180c680571f2415f80f50a3614e423f8511091213ac1bd82a51032462c27c40278eb61bf40308244804b0094003c007034900960be80250002225c01381bf0306077405e40278da6000c9448a7d151225fc540915904663b74428866d08be0b1c16190d10f9e067c80985b6804b000400c81310a3606fc0c1813506520f741308c23007e26b40dd4019912e0002003c003152100160018a8914fe2a0462e825f1515000600381c105fe001432b8449000a001c17f800101a2009479f80c100560062012c007000a0bfc05881c101a200043b6832300321f240884019838205cc6a74005800e0bfc0e086630892001c0e082ff01a200040028f3f018200ac08c400583820bfc06880050231001e0e58007003200864c98503034d00660038ae11326069c06880010eda000c6518a85004200ac0188adb15762c844868307092e0b7c0a3801914de1a0c21c801f0bda02ec00a83bf007609ca00fc16303fe007c1434021834e000c5428ca313261db4002806f15b60084537890d15762c840a380de800f119400080d1000e07440d280250d1200dc32980dd00ea06ec05b83b904d221ac09f81e8804b001c0d281d108ca0344000876d004a3cfc0c1802b0062073c0d081f70432019c5aa8bcd00320c1c0fe84cb064e141c07c8c1b046100960d281d10eda00140e7802501fe060c0a383270042068410c806718360da428381b8804327e415d8020804b361401280a7034100960408c410391001e23280010e62001c01289ab0a05001e0688001000e00bc015876d0062010c0848af91636178c429884f0f7a0cf416480271065010e232806501a2010c24f80590d82018a032c5531581018e093813b05e1016669781271049010e3b684390cc6214c1ed914b07a2058c6db85ed0176) (ReplayFast.packedGroup 6 0x2402a825b06f20aec2fe8601022a484a004c001007a005c16b83770646007c00c800d022a044c00485310882005200fc24704fd003600682bb0c0d006e21c82028033139427481e51495004e000803d002e4284087800d01a20ddc16b800f0042004c0d281af1aae1f8c00540138002005c232803d06a2000c0918a90801f04a41918783021e0aec3038e2503ca16942778599105626940ad812c801b005c01e897505ad00060008885001a000400e835701a2004c3fe84a1077e08b4266800f003206847fb81a680330d5c099801b003e0c9c1ad841310ee1a0c6bd8abb17de2a52007c0d100260004006801d06ae1c2400c81bf039e069c29181c9006e035c0074019800200741ab801901b1007e0b48a668027000400e8357003e004c00080d906ad004e000800d0025007e0e781af0dfa17240a8401980f204ca009c01d00f20d5c0998159039e01ac0c1400d910e0002004c4e51b3d000600c80090002004c012873101a2007c0d0898d001a35f200fc04307e6011c58a80b317e21a5c2c0812480030344000800900260064011802b0062007c19d86b30eda30540278b13013225cc01f803b0fc21d2411685af006a1ed412983db10a206fc0e48327202100fe28181a4807721a4281822a806b1db42d7829d0e5e130c109825280630344000800900260064011802b0eda1acc5898055003e00d415383a9013200c43e489a50fb6365401f87e1102e00ec144872b040100fe0aa89b51e6603340c8807c8063015401a82a70752026401887e10fea00ec2798095012500ee799815f019a033c073818b036634040e14035889a2542018c76d180226d4676815f1e660334073819100e6151c261872f0f5605c200fc0d1000200240098019004600ac3b686b3162600c401d801f007e305419d8041006a1ed445881bf03760ca48c34041a0861f84408811506e100d601f833b045a201c0208d230069010608a825506de48f4073807300e2130c112872e807700ec060403f806200fc3f08811141a21a201fc74917a208b45048d2306b600d610b807e804703443b68c010bda005424a8c6516fe2f8c5d389b50e9227e417b8db7045a015c14f8035004600fc4d2804507b100fe3b6882b019609da011cd23007e1ed4011803b204a06fc91481ba807f348c068876d1056032c3978023041200ec0ca92890a4100d63b689b50c1a010409e860101c226942bb402fa1360702015c0990eda30041144009802600240e0801900f5002600480190026009402481d1035e06fc0d0869717463b7412088670846109426c873303fa021c7d740098032004c0048025834a406c55240098032004c0268009005e066400c80250026000402481d1037e068c2e48c03079a3eb480980a903fa236c47d817507de00d40dd860d0056012c01f40359fb20db47bf40098032004c026800101a21e042e1802f003200940098053037e002401a8059007d00262e481d10c120664004804b0376072461483270cba308c41985c107de1c047d6901300b5016619d804e80a7000401780190026406c029404f822a11e201ac6b3009d002630486b303be043402886f3001200d2029c6b3043617246148a35009f04345dd403585523cb409c402f803200bc0d28aa52036004a017c0190026013401a802f0032004c00086d3009207440df81a3031a404c06980a911b6300c1e6817507de0c3c10a8477140a075a024c65b184a010e4c18502806b0064009804d005e17a400c80250026000401a81d1037e068c3ad8fad2026034c05481fd11b623ec467802b0376010c1a882cd0b92300c7ec8175094e0fbc0438c22808706fc0698fad03a208ac0e48c5b10d60c9c07585c1018500ae0df82610da604741da822b03920e8c193802a806b010c1da80d8805f000430480d10f02170c00c8025002600bc02680350676014c29984e909ca0054027803f00020124068404f8a9615ea01ac03504c21404384804f037e06ec0e785c901ba1bf461488330cb20cac19683270bca404c7d680d308fa15fc2458bae809f196c2e480ac805f0064009802f009b06bc80d8a9c805f03440008013003200bc012804d031a00fc3ae810f166600542258375045a0c144d08210809b03440008013003200bc01280498cb60ee46128a4f0ac200d48de402f8f02170c1f182e309d20054024802f133606bc54e92db088500be017822b212a073a017d01b005d01263e49126808f262c281404392e6140a01dc42d038100d63c085c30f92206441584bd05f60052012c0070032004c01281d1035e06fc0c181dd0652082c0a48fad1e463904318814b006a07f2018c3ad034900960008013112e05ea00fc17b0305004e00080d100261db401280b1008e00c444b80430076097417a82050a4e30b41418027003d011e0be802581a2004c3b68001004a00c4021803b0a4e058c02383e708fe19442888f79143a081c42989a50e5e0f6c030404782c6149c04d80d1112e170c1f385090a2212244d2847f008e014c08d82dd0ab1011e3b6831f04460e1c62f872e8077010c3b685ed0076011c2888489134a013402c8014808f00ec2f6804f00621db428e8046807717b444b876d0b8600ec2448459062a0c7c4de8161014100ee2e1804900a60b7401d404989ee440c28e81d5049203c2021c89700621db4021852702c6))) (q (q (ReplayFast.packedGroup 4 0x30ca00acabb074e2b645558adb0dde3322009c01307da2afa009c663003635c45e2885305160d0c64785e30bce2b045538ed5105a172c258824d0f4e31246c5400f81a21f240038001007a005c16b8783064600540b64007800200f4004801701a2001c007800b834a2bcc5708b1b00162be2007c001007a002400b80d1000e095c00082d7007a134c00b814f048e034426b8009000e0ac40288783001e10e400d83d104e6446c0b184bb01c5003e004800f00062a22007c00100062a1454591db001704045b240078016069400f800680171f2416b87830646331c028814f09ae003c0d381af00160ee400c86530021002e3c8824712da002c009400f801e007e00c801b978a140a00cc4390f92023c00acd311031003e232800e802701746e3807709d6041c02f400f800600e45424005800a07dc0d081af034615542484009800200f4004800f112e0eca007c0010012003644b802880130024068800d040a00bc000803d040a0e44180838d05ea0bfc0e0801b1db20942006c0d10012000401e800d001e0bfc0e090a11e160302006c377001a003e0c382f4801b02c4850800d0182003c134400d821e42840cb80c080130024000801700260b5c19180d10f060e545248a3d025606ea004c00106ee00f4068801305ae005c191801f0f06) (ReplayFast.packedGroup 3 0x1e4002823d00520602002c8870007001c0e08005000200f400482f501a200b417e81c10006140c01380c08013225c0024007800a00340004005801200140e082ff04ba001c4c48204800f00140e0814d001200141fa825d03da11440688009000a0fd417f81ed01620704000803d000e3cfc06081650cc60042003c50108ca1c2408e80b103820d44130814f073e08b448189270ed631dc1678089030100160048001002e0e540688005147228f45248a410002001c967808c800f1a3c000839503760b5c3c183230f9202d2002c0010012005c01e8007001e002c1ca8351000a10e400a801303ee06840d781a30432)) (q (ReplayFast.packedGroup 2 0xa4002c89700061cc4000803d000a005c17a84b307160e343fe85ed060202ac10280b110be133c2098570800b221c0028001000600f48a48091072208141bb80d10eda001c06082ef224a00cc3ff810709e20efa003c0050002000c01e914904d202c2002c003000200f48a482d68007000401e8003003a) (ReplayFast.packedGroup 1 0x803d00061cc4002800705ea12cc1b9838d0fc21ff42f6830101560814058885f089a339c06040078002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  intro h26 h42 h44 h56 h58 h59 h61 h64 h106 h120 h122 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2839 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 Z293 7),(R u128 Z3296 128),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z4080,Z999,Z999⟩,Z1627,(R Z2381 u106 106)⟩,⟨⟨Z499,Z3583,Z499,Z499⟩,(R u71 Z1152 71),Z1799,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3912,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,Z1952,(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 (R u120 Z2896 120) 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4006,Z875,Z875⟩,Z1541,(R Z2273 u106 106)⟩,⟨⟨Z315,Z3320,Z315,Z315⟩,⟨Z1035,Z4099,Z1035,Z1035⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z532,Z3645,Z532,Z532⟩,(R u120 Z1204 120),Z1833,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z695 7),Z3930,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R u71 Z2000 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R u122 Z3090 122) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z4026,Z921,Z921⟩,Z1565,Z2311⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,Z2424⟩,⟨⟨Z579,Z3757,Z579,Z579⟩,(R u26 Z1280 26),(R Z1876 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3950,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),(R u120 Z2051 120),Z2770⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 Z3202 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4046,Z951,Z951⟩,Z1585,(R u42 Z2340 42)⟩,⟨⟨Z448,Z3472,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4146,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1914 6),Z2661⟩,⟨⟨Z777,Z3968,Z777,Z777⟩,Z1484,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2844,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3992,Z845,Z845⟩,Z1522,Z2254⟩,⟨⟨(R u7 Z297 7),(R u128 Z3300 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4084,Z1003,Z1003⟩,Z1640,Z2385⟩,⟨⟨Z504,Z3603,Z504,Z504⟩,Z1158,Z1806,Z2541⟩,⟨⟨(R u70 Z668 70),Z3916,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R u7 Z1967 7),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 (R u120 Z2905 120) 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z896 u90 90),Z4012,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1546,Z2277⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4104,Z1043,Z1043⟩,Z1696,Z2410⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3665,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u26 Z1223 26) 57),Z1841,(R u122 Z2585 122)⟩,⟨⟨(R u7 Z703 7),Z3936,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,Z2005,Z2742⟩⟩,⟨⟨⟨Z161,(R u128 Z3095 128),Z161,Z161⟩,⟨Z928,Z4031,Z928,Z928⟩,Z1570,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4132,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1744 u106 106),Z2430⟩,⟨⟨Z596,Z3800,Z596,Z596⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z746,Z3954,Z746,Z746⟩,Z1456,(R u57 (R u42 Z2070 42) 57),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z4065,Z964,Z964⟩,Z1590,Z2345⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1777,(R u128 Z2469 128)⟩,⟨⟨(R Z628 u69 69),Z3898,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1356,(R u6 Z1921 6),(R Z2672 u56 56)⟩,⟨⟨Z787,Z3974,Z787,Z787⟩,(R u26 Z1488 26),Z2170,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z850 26),Z3998,(R u26 Z850 26),(R u26 Z850 26)⟩,(R Z1533 u90 90),Z2258⟩,⟨⟨(R u71 Z303 71),(R u128 (R u120 Z3307 120) 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1017,Z4089,Z1017,Z1017⟩,(R u1 Z1650 1),Z2389⟩,⟨⟨Z513,Z3610,Z513,Z513⟩,(R Z1186 u56 56),(R (R Z1824 u44 44) u164 164),Z2551⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1389 26),(R u7 Z1976 7),Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z4017,Z902,Z902⟩,Z1552,Z2289⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4108,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u42 Z1704 42),Z2414⟩,⟨⟨Z563,Z3694,Z563,Z563⟩,(R u57 Z1231 57),Z1849,Z2594⟩,⟨⟨(R u71 Z717 71),Z3940,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u90 90),Z2022,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z187,Z187⟩,⟨Z935,Z4036,Z935,Z935⟩,Z1575,Z2329⟩,⟨⟨(R u26 Z424 26),Z3427,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1093 70),Z4137,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1749,Z2434⟩,⟨⟨(R Z604 u5 5),Z3817,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1322,Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z755,Z3960,Z755,Z755⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2078 57),Z2785⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3245 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),Z4070,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2357⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,⟨(R u7 Z1130 7),Z4156,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R u128 Z2480 128)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1935 70),Z2677⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1493 26),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u120 Z2890 120) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z860 26),Z4002,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1537,Z2268⟩,⟨⟨(R u71 Z311 71),(R u128 Z3313 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4094,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1658 1),Z2396⟩,⟨⟨Z522,Z3635,Z522,Z522⟩,(R u120 Z1196 120),Z1828,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,Z1393,(R u71 Z1991 71),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2977 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4022,Z909,Z909⟩,Z1561,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z4123,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2419⟩,⟨⟨Z575,Z3752,Z575,Z575⟩,(R u26 Z1272 26),Z1860,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3944,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u120 Z2043 120),Z2759⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 (R u122 Z3196 122) 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z4041,Z945,Z945⟩,Z1581,(R u42 Z2334 42)⟩,⟨⟨(R u26 Z433 26),Z3446,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1102 70),Z4141,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,Z2444⟩,⟨⟨Z612,Z3824,Z612,Z612⟩,Z1339,(R Z1901 u69 69),Z2651⟩,⟨⟨Z763,Z3964,Z763,Z763⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2122 42),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 (R u120 Z3292 120) 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z4075,Z983,Z983⟩,(R u128 Z1617 128),Z2365⟩,⟨⟨Z490,Z3524,Z490,Z490⟩,⟨(R u71 Z1144 71),Z4161,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1376 26),(R u70 Z1944 70),Z2681⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1499 26),Z2203,(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2840 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3989,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 Z294 7),(R u128 Z3297 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z4081,Z1000,Z1000⟩,(R u128 Z1628 128),Z2382⟩,⟨⟨Z500,Z3585,Z500,Z500⟩,(R u71 Z1153 71),Z1800,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3913,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,Z1958,(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z35,(R u128 (R u120 Z2900 120) 128),Z35,Z35⟩,⟨Z884,Z4009,Z884,Z884⟩,Z1543,Z2274⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4100,Z1037,Z1037⟩,(R (R Z1687 u105 105) u113 113),Z2406⟩,⟨⟨Z538,Z3651,Z538,Z538⟩,(R u120 Z1207 120),Z1834,(R u122 Z2582 122)⟩,⟨⟨(R u7 Z697 7),Z3933,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,(R u71 Z2002 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R u122 Z3091 122) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z4027,Z924,Z924⟩,Z1566,Z2317⟩,⟨⟨(R u1 Z386 1),Z3384,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4129,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1741 u106 106),Z2425⟩,⟨⟨Z580,Z3769,Z580,Z580⟩,(R u26 Z1281 26),Z1879,Z2630⟩,⟨⟨Z735,Z3951,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),(R u120 Z2054 120),Z2771⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3211,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4047,Z957,Z957⟩,Z1586,(R u42 Z2341 42)⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3473,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z622,Z3895,Z622,Z622⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1915 6),Z2662⟩,⟨⟨Z778,Z3969,Z778,Z778⟩,Z1485,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2845,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z846,Z3995,Z846,Z846⟩,Z1523,Z2255⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u120 Z3301 120) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,(R u1 Z1644 1),Z2386⟩,⟨⟨Z506,Z3606,Z506,Z506⟩,Z1163,Z1812,Z2545⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1386 26),(R u7 Z1968 7),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2908 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z897 u90 90),Z4013,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1547,Z2278⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3327,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4105,Z1045,Z1045⟩,(R u42 Z1698 42),Z2411⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3670,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 (R u26 Z1225 26) 57),Z1846,Z2586⟩,⟨⟨(R u7 Z704 7),Z3937,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2011,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z162,Z3158,Z162,Z162⟩,⟨Z929,Z4033,Z929,Z929⟩,Z1571,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4133,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1745 u106 106),Z2431⟩,⟨⟨Z599,Z3810,Z599,Z599⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1884,(R Z2643 u113 113)⟩,⟨⟨Z749,Z3955,Z749,Z749⟩,Z1457,(R u57 (R u42 Z2072 42) 57),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u148 148),Z4067,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1595,(R u42 Z2346 42)⟩,⟨⟨Z477,Z3498,Z477,Z477⟩,⟨(R u7 Z1126 7),Z4152,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,(R u128 Z2473 128)⟩,⟨⟨(R Z632 u69 69),Z3899,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1365,(R u6 Z1923 6),(R Z2673 u56 56)⟩,⟨⟨Z789,Z3975,Z789,Z789⟩,Z1490,Z2181,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z854 26),Z3999,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1534,Z2259⟩,⟨⟨(R u71 Z308 71),(R u128 (R u120 Z3308 120) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z4090,Z1019,Z1019⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z516,Z3611,Z516,Z516⟩,(R Z1187 u56 56),(R (R Z1825 u44 44) u164 164),Z2560⟩,⟨⟨(R u70 Z677 70),Z3923,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1390 26),(R u7 Z1977 7),Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z4018,Z903,Z903⟩,Z1553,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4110,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1705,Z2415⟩,⟨⟨Z567,Z3696,Z567,Z567⟩,(R u57 Z1232 57),Z1850,Z2606⟩,⟨⟨(R u71 Z720 71),Z3941,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1424 u90 90),(R Z2034 u56 56),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z188,Z188⟩,⟨Z937,Z4038,Z937,Z937⟩,Z1576,(R u42 Z2330 42)⟩,⟨⟨(R u42 Z425 42),Z3441,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2435⟩,⟨⟨Z607,Z3818,Z607,Z607⟩,Z1333,Z1892,Z2647⟩,⟨⟨Z758,Z3961,Z758,Z758⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2080 57),Z2786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3246 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z4071,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2358⟩,⟨⟨Z484,Z3519,Z484,Z484⟩,⟨(R Z1132 u151 151),Z4157,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1786,Z2483⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1373 u123 123),(R u70 Z1938 70),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1494 26),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2891 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z863 26),Z4003,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1538,Z2269⟩,⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z4095,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1661 u161 161),Z2398⟩,⟨⟨Z526,Z3641,Z526,Z526⟩,(R u120 Z1198 120),Z1829,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,(R u71 Z1993 71),Z2710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z4023,Z913,Z913⟩,Z1562,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z4124,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2420⟩,⟨⟨Z576,Z3753,Z576,Z576⟩,(R u26 Z1274 26),Z1869,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3945,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R u120 Z2045 120),Z2760⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 (R u122 Z3197 122) 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z4042,Z947,Z947⟩,Z1582,(R u42 Z2335 42)⟩,⟨⟨(R u42 Z434 42),Z3469,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1103 70),Z4142,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z613,Z3825,Z613,Z613⟩,(R (R Z1344 u59 59) u155 155),(R Z1902 u69 69),Z2655⟩,⟨⟨Z768,Z3965,Z768,Z768⟩,Z1481,(R u42 Z2124 42),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3293 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4076,Z986,Z986⟩,(R u128 Z1622 128),(R Z2376 u106 106)⟩,⟨⟨Z493,Z3545,Z493,Z493⟩,⟨(R u71 Z1146 71),Z4165,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1796,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3909,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1377 26),(R u70 Z1946 70),Z2682⟩,⟨⟨(R u1 Z806 1),Z3985,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1500 26),Z2214,(R u120 Z2836 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2841 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3990,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2221 u123 123)⟩,⟨⟨(R u7 Z295 7),(R u128 (R u120 Z3298 120) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4082,Z1001,Z1001⟩,(R u128 Z1631 128),Z2383⟩,⟨⟨Z501,Z3598,Z501,Z501⟩,(R u71 Z1155 71),Z1803,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3914,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1382,(R u7 Z1962 7),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 (R u120 Z2902 120) 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z892 u90 90),Z4010,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1544,(R Z2275 u106 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3322,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z4101,Z1039,Z1039⟩,Z1693,Z2408⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3661,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1210,Z1837,Z2583⟩,⟨⟨(R u7 Z700 7),Z3934,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,(R u71 Z2003 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3092 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4029,Z925,Z925⟩,Z1567,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z391 u137 137),Z3385,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1074 6),Z4130,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1742,Z2427⟩,⟨⟨Z586,Z3773,Z586,Z586⟩,(R u26 Z1286 26),Z1880,Z2639⟩,⟨⟨Z739,Z3952,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),Z2059,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3231,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z4063,Z958,Z958⟩,Z1587,(R u42 Z2342 42)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3488,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1774,(R u128 Z2464 128)⟩,⟨⟨Z625,Z3896,Z625,Z625⟩,Z1353,(R u6 Z1918 6),Z2663⟩,⟨⟨Z784,Z3970,Z784,Z784⟩,(R u26 Z1486 26),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2846,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z847 26),Z3996,(R u26 Z847 26),(R u26 Z847 26)⟩,(R Z1529 u90 90),Z2256⟩,⟨⟨(R u71 Z301 71),(R u128 (R u120 Z3304 120) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1008,Z4087,Z1008,Z1008⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨Z507,Z3608,Z507,Z507⟩,Z1168,(R (R Z1820 u44 44) u164 164),Z2547⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1387 26),(R u7 Z1973 7),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4014,Z898,Z898⟩,Z1549,Z2280⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4106,Z1048,Z1048⟩,Z1699,Z2412⟩,⟨⟨Z559,Z3689,Z559,Z559⟩,(R u57 (R u26 Z1226 26) 57),Z1847,(R u122 Z2587 122)⟩,⟨⟨(R u7 Z706 7),Z3938,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,Z2012,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z3178,Z163,Z163⟩,⟨Z931,Z4034,Z931,Z931⟩,Z1572,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3424,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4134,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2432⟩,⟨⟨(R Z601 u5 5),Z3811,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z751,Z3956,Z751,Z751⟩,Z1462,(R u57 (R u42 Z2074 42) 57),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z4068,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1601,(R u42 Z2348 42)⟩,⟨⟨Z478,Z3501,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,(R u128 Z2475 128)⟩,⟨⟨Z633,Z3900,Z633,Z633⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1924 6),(R u120 Z2674 120)⟩,⟨⟨Z790,Z3976,Z790,Z790⟩,Z1491,Z2188,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u120 Z2887 120) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z856 26),Z4000,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1535,Z2266⟩,⟨⟨(R u71 Z309 71),(R u128 Z3309 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z4092,Z1022,Z1022⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨Z519,Z3613,Z519,Z519⟩,(R u120 Z1193 120),Z1826,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3924,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1391 26),(R u7 Z1978 7),Z2703⟩⟩,⟨⟨⟨Z88,(R u122 (R u121 Z2973 121) 122),Z88,Z88⟩,⟨Z905,Z4019,Z905,Z905⟩,Z1555,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4111,Z1057,Z1057⟩,(R u42 Z1707 42),Z2416⟩,⟨⟨Z569,Z3746,Z569,Z569⟩,(R u57 Z1234 57),Z1851,Z2607⟩,⟨⟨(R u71 Z721 71),Z3942,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1425 u90 90),(R Z2035 u56 56),Z2753⟩⟩,⟨⟨⟨Z189,(R (R (R Z3184 u58 58) u64 64) u190 190),Z189,Z189⟩,⟨Z939,Z4039,Z939,Z939⟩,Z1578,Z2331⟩,⟨⟨(R u42 Z428 42),Z3443,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1097 70),Z4139,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,Z2437⟩,⟨⟨Z609,Z3820,Z609,Z609⟩,Z1334,Z1895,Z2649⟩,⟨⟨Z760,Z3962,Z760,Z760⟩,(R Z1478 u125 125),(R u57 Z2081 57),Z2787⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3247 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4072,Z978,Z978⟩,(R (R Z1612 u64 64) u160 160),Z2359⟩,⟨⟨Z486,Z3521,Z486,Z486⟩,⟨(R u71 Z1139 71),Z4159,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1940 70),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1496,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R u120 Z2893 120) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z4004,Z868,Z868⟩,Z1539,(R Z2270 u106 106)⟩,⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4096,Z1032,Z1032⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z527,Z3642,Z527,Z527⟩,Z1200,Z1830,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z3928,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u71 Z1997 71),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z4024,Z916,Z916⟩,Z1563,Z2304⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4125,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2421⟩,⟨⟨Z577,Z3754,Z577,Z577⟩,(R u26 Z1275 26),(R Z1874 u5 5),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3946,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,Z2048,Z2761⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3198 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z949,Z4043,Z949,Z949⟩,Z1583,(R u42 Z2336 42)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3470,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1105,Z4144,Z1105,Z1105⟩,Z1768,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,(R (R Z1345 u59 59) u155 155),Z1905,Z2656⟩,⟨⟨Z771,Z3966,Z771,Z771⟩,(R u26 Z1482 26),(R u42 Z2126 42),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3294 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z4077,Z988,Z988⟩,(R u128 Z1623 128),(R Z2378 u106 106)⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,⟨(R u71 Z1148 71),Z4166,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1797,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3910,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1378 26),(R u70 Z1949 70),Z2683⟩,⟨⟨(R u1 Z811 1),Z3986,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1505,(R (R Z2217 u105 105) u123 123),(R u120 Z2837 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3991,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z296 7),(R u128 (R u120 Z3299 120) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,Z1634,Z2384⟩,⟨⟨Z503,Z3602,Z503,Z503⟩,(R u71 Z1156 71),Z1805,Z2511⟩,⟨⟨(R u70 Z667 70),Z3915,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u7 Z1965 7),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 (R u120 Z2903 120) 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u90 90),Z4011,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1545,Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3323,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4103,Z1041,Z1041⟩,(R u42 Z1695 42),Z2409⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3663,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u26 Z1220 26) 57),Z1839,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z701 7),Z3935,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,(R u71 Z2004 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z141,(R u122 Z3094 122),Z141,Z141⟩,⟨Z926,Z4030,Z926,Z926⟩,Z1569,(R Z2324 u105 105)⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1743 u106 106),Z2429⟩,⟨⟨Z590,Z3797,Z590,Z590⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1881,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z745,Z3953,Z745,Z745⟩,(R (R Z1454 u61 61) u157 157),(R u57 (R u42 Z2067 42) 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4064,Z963,Z963⟩,Z1589,Z2343⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3491,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1122 7),Z4150,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1775,(R u128 Z2467 128)⟩,⟨⟨(R Z627 u69 69),Z3897,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1354,(R u6 Z1920 6),Z2667⟩,⟨⟨Z786,Z3973,Z786,Z786⟩,(R u26 Z1487 26),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3997,Z849,Z849⟩,(R Z1530 u90 90),Z2257⟩,⟨⟨(R u71 Z302 71),(R u128 (R u120 Z3305 120) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,Z4088,Z1011,Z1011⟩,(R u1 Z1649 1),Z2388⟩,⟨⟨Z510,Z3609,Z510,Z510⟩,Z1174,(R (R Z1823 u44 44) u164 164),Z2548⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1388 26),(R u7 Z1974 7),Z2697⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z4015,Z900,Z900⟩,Z1550,Z2283⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4107,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u42 Z1701 42),Z2413⟩,⟨⟨Z560,Z3690,Z560,Z560⟩,(R u57 Z1229 57),Z1848,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z714 71),Z3939,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2016,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z164,Z164⟩,⟨Z933,Z4035,Z933,Z933⟩,Z1573,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,Z2433⟩,⟨⟨(R Z602 u5 5),Z3816,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1889,(R Z2645 u123 123)⟩,⟨⟨Z752,Z3959,Z752,Z752⟩,Z1468,(R u57 Z2076 57),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u148 148),Z4069,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2353⟩,⟨⟨Z480,Z3505,Z480,Z480⟩,⟨(R u7 Z1129 7),Z4155,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,(R u128 Z2477 128)⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1925 6),Z2676⟩,⟨⟨Z792,Z3977,Z792,Z792⟩,(R u26 Z1492 26),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2889 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z4001,Z858,Z858⟩,Z1536,Z2267⟩,⟨⟨(R u71 Z310 71),(R u128 (R u120 Z3310 120) 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4093,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2394⟩,⟨⟨Z521,Z3632,Z521,Z521⟩,Z1194,Z1827,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z682,Z3925,Z682,Z682⟩,Z1392,(R u71 Z1988 71),Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2974 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z4020,Z907,Z907⟩,Z1558,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z4112,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1710 42),Z2418⟩,⟨⟨Z574,Z3750,Z574,Z574⟩,(R u57 Z1235 57),Z1852,Z2613⟩,⟨⟨(R u71 Z723 71),Z3943,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1427 u90 90),Z2038,Z2758⟩⟩,⟨⟨⟨Z190,(R u128 (R u122 Z3195 122) 128),Z190,Z190⟩,⟨Z942,Z4040,Z942,Z942⟩,Z1579,Z2332⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3445,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1100 70),Z4140,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2439⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,Z1336,(R Z1900 u69 69),Z2650⟩,⟨⟨Z761,Z3963,Z761,Z761⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2083 57),Z2788⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z4074,Z979,Z979⟩,(R (R Z1613 u64 64) u160 160),Z2363⟩,⟨⟨Z487,Z3522,Z487,Z487⟩,⟨(R u71 Z1142 71),Z4160,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u70 Z1941 70),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,(R (R Z2196 u59 59) u171 171),(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2895 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z4005,Z872,Z872⟩,Z1540,(R Z2272 u106 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4097,Z1034,Z1034⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z528,Z3644,Z528,Z528⟩,(R u120 Z1202 120),Z1832,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1400,(R u71 Z1999 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u122 Z3089 122) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z4025,Z919,Z919⟩,Z1564,Z2306⟩,⟨⟨(R u1 Z382 1),Z3380,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2422⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,(R u26 Z1277 26),(R Z1875 u5 5),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3949,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1449 u157 157),(R u120 Z2049 120),Z2762⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3200 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z4045,Z950,Z950⟩,Z1584,Z2339⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3471,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1110,Z4145,Z1110,Z1110⟩,Z1769,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1912 6),Z2657⟩,⟨⟨Z772,Z3967,Z772,Z772⟩,Z1483,(R u42 Z2135 42),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u128 (R u120 Z3295 120) 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z4078,Z998,Z998⟩,(R u128 Z1626 128),(R Z2380 u106 106)⟩,⟨⟨Z496,Z3550,Z496,Z496⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3911,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1379 26),(R u70 Z1951 70),(R u120 Z2684 120)⟩,⟨⟨(R Z814 u145 145),Z3987,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1509,(R Z2218 u105 105),(R u120 Z2838 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
