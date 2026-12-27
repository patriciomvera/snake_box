import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s1643516 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773452463) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 1761367)) (node (node (lf 385041) (lf 141304358887615) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 13422362631) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238511067168) (lf 121510666272924)) (node (node (lf 118207768879251) (lf 3277089) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 123156577386536) (lf 12819226795) (lf 12819226795)) (lf 8486466154191170060422) (lf 6913024035)) (node (node (lf 14832345243) (lf 3490121) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835849238) (lf 139653010145376) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 13355938164705535475754))) (node (node (node (lf 873787397950718084) (lf 13577312605488510795824) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 1106053) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 122060287959190)) (node (node (lf 1187857) (lf 1157564758318907584) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 10200743953) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 48932092846103) (lf 3195179) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645491191824) (lf 102266795671606) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311039013063) (lf 1892455)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (lf 35737953542185) (lf 13893198023) (lf 7315742797))) (node (node (node (lf 1237127) (lf 9445818464107209818288) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 12885991488) (lf 127005338427555) (lf 127005338427555)) (lf 96114251527134608588390430) (lf 15101272279)) (node (node (lf 5570256915) (lf 3178761) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 1785873) (lf 7315267629) (lf 7315267629)) (lf 5167980613) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3424567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 128655343566906) (lf 3959857203) (lf 3959857203)) (lf 58829040083011) (lf 1071984270166769830)) (node (node (lf 53330676293663) (lf 3424613) (lf 53330676293663) (lf 53330676293663)) (lf 864792845495894168) (lf 101553901350691461298487312) (lf 1957999))) (node (node (node (lf 368645) (lf 140753059381432) (lf 368645) (lf 368645)) (node (lf 57728186064937) (lf 17046741118) (lf 57728186064937) (lf 57728186064937)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 86321931657363) (lf 3195157) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 141302345474257)) (node (node (lf 837756402579759250) (lf 3408193) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 131954818023496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 132506789404873)) (node (node (lf 8265006124671624773776) (lf 3408241) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105016045559963) (lf 5839151171) (lf 110620845065368920025317422)))) (node (node (node (node (lf 286727) (lf 9372026984762365821102) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (lf 4362575901) (lf 52232641470535)) (node (node (lf 385055) (lf 140754602934462) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 1785863) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389089) (lf 69825498701911)) (node (node (lf 100615985488019) (lf 3195173) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 7047241765)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (node (lf 104465954168998) (lf 131957099724906) (lf 104465954168998) (lf 104465954168998)) (lf 5436465223) (lf 131407546245291))) (node (node (node (lf 303109) (lf 132507192074449) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 1187973) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 1777753)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 426001) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 140202833862815)) (node (node (lf 84628054252196339615170568) (lf 3178801) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 14631223350) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125705) (lf 61029808365607)) (node (node (lf 12819112095) (lf 3162463) (lf 12819112095) (lf 12819112095)) (lf 11511056563710617616408) (lf 16040714439) (lf 7584194637))) (node (node (node (lf 40134926082057) (lf 811059) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 14362386518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117051) (lf 14564384921)) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 90673421238059478307651620) (lf 15435874321) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 112713432342723) (lf 53332555735073)) (node (node (lf 32437673615379) (lf 3178809) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691405347) (lf 117660629778496) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 1908841)) (node (node (lf 87045020344130017658339344) (lf 3359079) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399003) (lf 132506252353743) (lf 62129856929839))) (node (node (node (lf 9887797121271134814212) (lf 25502122044) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 10200743943) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751483038) (lf 1810525)) (node (node (lf 30238247673875) (lf 3375385) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 9445746397716005191888)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 126458199326806) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755205) (lf 128108608430249)) (node (node (lf 2885984291) (lf 3539313) (lf 2885984291) (lf 2885984291)) (lf 104466222637210) (lf 6241804357) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 62129856946257) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3408255) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 12617969311018801217558)) (node (node (lf 1695889) (lf 17249067233) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 15435874311) (lf 32438747504683) (lf 32438747504683)) (lf 141300197728433) (lf 69825364418639)) (node (node (lf 6715326495144419672198) (lf 3227943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695688745) (lf 13422362676) (lf 62125695688745) (lf 62125695688745)) (lf 57729796874309) (lf 7315726405)) (node (node (lf 2214846491) (lf 3375445) (lf 2214846491) (lf 2214846491)) (lf 104465886920854) (lf 7449731147) (lf 130857723322538))) (node (node (node (lf 1351813) (lf 132507057856689) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 11275378728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148511) (lf 53332287348809)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 12482723857) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 101715094462601) (lf 3375413) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 131953610063926) (lf 132504104607917) (lf 132504104607917)) (lf 128107668971721) (lf 13208364209916567142438)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (lf 12953526455) (lf 53331750412361) (lf 893005))) (node (node (node (lf 110512261243017) (lf 2105561) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 15033475168) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 14564270233)) (node (node (lf 1677893651) (lf 3326221) (lf 1677893651) (lf 1677893651)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 112163609419908) (lf 12986944728738332016672)) (node (node (lf 102815008792731) (lf 3440955) (lf 102815008792731) (lf 102815008792731)) (node (lf 92484965266054652776169490) (lf 128655746220096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129207314800843) (lf 62129454243913)) (node (node (lf 106113677910173) (lf 3506535) (lf 106113677910173) (lf 106113677910173)) (lf 34638576115755) (lf 132506252353737) (lf 69826572574799))) (node (node (node (lf 1286277) (lf 2089087) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 425991) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260913) (lf 6510321741)) (node (node (lf 47832447000599) (lf 3522841) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 3490115) (lf 6241394717) (lf 6241394717)) (node (lf 34638307680295) (lf 15034171488) (lf 34638307680295) (lf 34638307680295)) (lf 13758980293) (lf 15638012073)) (node (node (lf 6644097059) (lf 3473779) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 6241853461) (lf 140203907735759)))) (node (node (node (node (lf 1597575) (lf 62129454063665) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 3539327) (lf 94569074278532) (lf 94569074278532)) (lf 103916332482716) (lf 122610110881943)) (node (node (lf 1433759) (lf 17248952545) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 16107044871) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 1253401) (lf 3457321) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 15435874356) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877768) (lf 1603340847951921188)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (lf 31339772813337) (lf 14027448523) (lf 1941613))) (node (node (node (lf 188423) (lf 141303419117745) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 12214902838) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672815) (lf 6510288921)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 13422362641) (lf 4094009387) (lf 4094009387)) (lf 4899512387) (lf 8265145767599913156766)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 117660227125306) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 62128917192781) (lf 131957302051020))) (node (node (node (lf 237585) (lf 1777849) (lf 237585) (lf 237585)) (node (lf 31339370061863) (lf 15704563818) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 1946361877) (lf 3260687) (lf 1946361877) (lf 1946361877)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834773) (lf 14631370824) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398212802) (lf 7584161833)) (node (node (lf 123708011454621) (lf 3457387) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455804051482) (lf 8855446076609906933904) (lf 69826438324303))) (node (node (node (lf 1679517) (lf 210015244501054) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 12482723847) (lf 101716705222821) (lf 101716705222821)) (lf 96716463925156082222497824) (lf 123709890977997)) (node (node (lf 84023517438318590189256710) (lf 3277083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 811075)) (node (node (lf 85837127663781805736280084) (lf 3375433) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 93694038668630720082395158) (lf 17047437438) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832771277) (lf 59930565173291)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 1531274456747098132) (lf 131407411994799))))) (node (node (node (node (node (lf 286725) (lf 9372026984762366017742) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 52232775721031)) (node (node (lf 647185) (lf 140203773386943) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 13422878792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208974138999439392) (lf 123160135041180)) (node (node (lf 100615985504407) (lf 3293473) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 8486466157489772093574) (lf 7181459523)) (node (node (lf 10805813397) (lf 3162443) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 128658296356966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8707854109071898132676) (lf 13355938164705535279146))) (node (node (node (lf 1089541) (lf 13577312605488242360368) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 139269) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 118761685827734)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 10201735192) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 140202833862871)) (node (node (lf 31338296188949) (lf 3260715) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 61029942616135)) (node (node (lf 6375858207) (lf 3473751) (lf 6375858207) (lf 6375858207)) (lf 35737953542169) (lf 14966972619) (lf 7315742765))) (node (node (node (lf 1368199) (lf 9445818464106941382832) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 13422362629) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405495) (lf 123709622509721)) (node (node (lf 82814444134824463330082835) (lf 3211529) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 1786001) (lf 4094009381) (lf 4094009381)) (lf 5167980613) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3473719) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (lf 1486230763086635074) (lf 127558852591782)) (node (node (lf 53328528777241) (lf 3457381) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 132505178595533) (lf 62129856929895))) (node (node (node (lf 368669) (lf 7315628093) (lf 368669) (lf 368669)) (node (lf 89462576903014139050622984) (lf 1187847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7084410014100092207262) (lf 999920078253801626)) (node (node (lf 85771907383428) (lf 3211543) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 98530627489893313900199942) (lf 141302345474209)) (node (node (lf 981871590655615122) (lf 3440961) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 139651399532616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 132506789404841)) (node (node (lf 8265006124671624741008) (lf 3441009) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399583387) (lf 5839151123) (lf 132507192090855)))) (node (node (node (node (lf 548899) (lf 9372026984762097385646) (lf 548899) (lf 548899)) (node (lf 3020234789) (lf 3539325) (lf 3020234789) (lf 3020234789)) (lf 4094074925) (lf 52232641372183)) (node (node (lf 9961593105864873607174) (lf 1153061708313116862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 1785991) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744825) (lf 53332690001951)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 12214255668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729259987013) (lf 7315677253)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168982) (lf 139653681234026) (lf 104465954168982) (lf 104465954168982)) (lf 6376005711) (lf 130307900137643))) (node (node (node (lf 565253) (lf 132507192074417) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 10200743941) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 6510288983)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 1187892) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 84628054252200188107210760) (lf 3211569) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 123157516910646) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147913) (lf 13208364209916567371846)) (node (node (lf 14966595743) (lf 3277151) (lf 14966595743) (lf 14966595743)) (lf 11511056563710617518104) (lf 16040845519) (lf 7584194605))) (node (node (node (lf 79790579942186610048679940) (lf 679987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 1785861) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691372719) (lf 15101272265)) (node (node (lf 84672462880915) (lf 3244301) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 15436226662) (lf 11879686315) (lf 11879686315)) (lf 918844288368394372) (lf 12986944728738600517712)) (node (node (lf 10404224882845128286226) (lf 3211577) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405331) (lf 14631305280) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 7584161895)) (node (node (lf 87046200935750735069642768) (lf 3408231) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487979) (lf 123709085556937) (lf 69826572574823))) (node (node (node (lf 1286289) (lf 208914457788476) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 10201653272) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588483047582) (lf 6510321741)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 3359043) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 16175145161)) (node (node (lf 3422855203) (lf 3359091) (lf 3422855203) (lf 3422855203)) (lf 855787295844155546) (lf 6241804309) (lf 140203907735783)))) (node (node (node (node (lf 1597573) (lf 62129856946225) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 3441023) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 12617996333166656798742)) (node (node (lf 1302663) (lf 17249067201) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 15436144742) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728417) (lf 69825364418591)) (node (node (lf 7895918115861830975622) (lf 3375401) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446959) (lf 14362001460) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877828) (lf 7315726373)) (node (node (lf 2214846487) (lf 3391829) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 6375989319) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 141303419347153) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 425989) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705591) (lf 53332287348761)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 12483436602) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 101715094446217) (lf 3391797) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 139650191573046) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 13208364209366475784230)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (lf 101717107875993) (lf 62128917192783) (lf 892973))) (node (node (node (lf 6198790635083801870468) (lf 2105529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 15435874309) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 1008925627905540248)) (node (node (lf 1946329107) (lf 3162383) (lf 1946329107) (lf 1946329107)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 12986944727638820388896)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 131954281152576) (lf 31339638579237) (lf 31339638579237)) (lf 129207314768067) (lf 62129454243881)) (node (node (lf 106113677910169) (lf 3359083) (lf 106113677910169) (lf 106113677910169)) (lf 34638576050203) (lf 8265082710607389065360) (lf 69826572574767))) (node (node (node (lf 1417349) (lf 69826438225983) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 1105972) (lf 101716705222823) (lf 101716705222823)) (lf 35738356162593) (lf 6510321693)) (node (node (lf 47832446984211) (lf 3162395) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 11274715176) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (node (lf 34638307680279) (lf 15436824678) (lf 34638307680279) (lf 34638307680279)) (lf 14832738507) (lf 1080992019110232232)) (node (node (lf 3422904355) (lf 3506547) (lf 3422904355) (lf 3422904355)) (lf 35738222026805) (lf 5973254165) (lf 140203907735727)))) (node (node (node (node (lf 1335443) (lf 13577312605488510992464) (lf 1335443) (lf 1335443)) (node (lf 94569275629700) (lf 57349) (lf 94569275629700) (lf 94569275629700)) (lf 105565801250972) (lf 119311441649815)) (node (node (lf 1695903) (lf 17248952513) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 16107233392) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 18143619768341) (lf 3506473) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 15704342580) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485861384) (lf 1603338648525766692)) (node (node (lf 4228112411) (lf 3539285) (lf 4228112411) (lf 4228112411)) (lf 35737953558569) (lf 14027448519) (lf 7584194667))) (node (node (node (lf 319495) (lf 9445818464107210014928) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 12482723845) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672799) (lf 5973286937)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 13422960712) (lf 7315234859) (lf 7315234859)) (lf 4899512387) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 14631256122) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 12953526441) (lf 62128917192777) (lf 131957302050988))) (node (node (node (lf 368657) (lf 17248887001) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 16107044869) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 3556974613) (lf 3293455) (lf 3556974613) (lf 3556974613)) (node (lf 15906218149) (lf 10200973336) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 3309887) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 123158724870216) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 7047028777)) (node (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (lf 11584834534455803985946) (lf 712787) (lf 69826438324271))) (node (node (node (lf 1679533) (lf 1720444884026638398) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 12483354682) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238779568176) (lf 123709890977949)) (node (node (lf 84023517546408279781031942) (lf 3522845) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 811043)) (node (node (lf 10805813403) (lf 3408201) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947558) (lf 126458870415456) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906513101) (lf 61030076801099)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 4094124085) (lf 1531272257321074708) (lf 140203773485263))))) (node (node (node (node (node (lf 548869) (lf 9372026984762366017710) (lf 548869) (lf 548869)) (node (lf 2751766563) (lf 3441021) (lf 2751766563) (lf 2751766563)) (lf 4362575925) (lf 52232775720983)) (node (node (lf 253959) (lf 140754603065566) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 14362001415) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 1826911)) (node (node (lf 118208171548823) (lf 3424547) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 128654135607336) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 7181459491)) (node (node (lf 12684894365) (lf 3195211) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 131956831289446) (lf 105015777091735) (lf 105015777091735)) (lf 1695823) (lf 13355929156955920744490))) (node (node (node (lf 73733) (lf 13577312604388730732592) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 1187845) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 999917878962077846)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 11274616849) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 123710025162911)) (node (node (lf 84628054144109948558278664) (lf 3309867) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030849709) (lf 109963377180726) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614601) (lf 61029942616103)) (node (node (lf 10805829787) (lf 3490135) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 16040714443) (lf 7315742797))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 13422862408) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 14564384969)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 15033171985) (lf 7315234853) (lf 7315234853)) (lf 598085) (lf 53332690018385)) (node (node (lf 1269787) (lf 3506487) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (lf 1486246156383649867) (lf 1071984270166769830)) (node (node (lf 53330676293661) (lf 3506533) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399027) (lf 123709085573321) (lf 69826572574827))) (node (node (node (lf 630813) (lf 25502253148) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582308) (lf 1105937) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751548590) (lf 120960977551514)) (node (node (lf 85772108734596) (lf 3227927) (lf 85772108734596) (lf 85772108734596)) (node (lf 3288719399) (lf 117657945423896) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 123709622460577)) (node (node (lf 1286173) (lf 3473729) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 14631485526) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241787981) (lf 15638257865)) (node (node (lf 1335331) (lf 3457393) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 5973368901) (lf 140203907735787)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372022478413690945710) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3557105701) (lf 3359103) (lf 3557105701) (lf 3557105701)) (lf 4094074909) (lf 12617996333166656897094)) (node (node (lf 1302673) (lf 140203706269886) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 15033171975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691323553) (lf 69825498701903)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 12482723892) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 7315677221)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 101167352037526) (lf 139654083887216) (lf 101167352037526) (lf 101167352037526)) (lf 7449747535) (lf 131407411765419))) (node (node (node (lf 1122437) (lf 141303419363505) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 10201636888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956063) (lf 5973401673)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 12214255633) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 140202699612375)) (node (node (lf 84628054252200188107194376) (lf 3309873) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 126456051843126) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 13208364209916567371814)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (lf 106115288719529) (lf 8781650092566125297862) (lf 7584194637))) (node (node (node (lf 79791760533807327459983364) (lf 203416228479026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 1785989) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 15704342545) (lf 11611234469) (lf 11611234469)) (lf 109964384813188) (lf 12986944728738600517664)) (node (node (lf 1270031589472165906) (lf 3359035) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3959840803) (lf 123158187999296) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 7047274569)) (node (node (lf 87046201075363972919820304) (lf 3424615) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064487963) (lf 132505178579145) (lf 62129856897103))) (node (node (node (lf 1417361) (lf 208914457788476) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 11274616839) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371806279240076607646) (lf 794717)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 3391811) (lf 2214830101) (lf 2214830101)) (node (lf 34638441930775) (lf 131955757547606) (lf 34638441930775) (lf 34638441930775)) (lf 7315628109) (lf 16175145129)) (node (node (lf 2886000675) (lf 3391859) (lf 2886000675) (lf 2886000675)) (lf 103366643761306) (lf 5570600981) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 62129856913489) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 3473791) (lf 774711505958748292) (lf 774711505958748292)) (lf 105565801365676) (lf 12617996332616565440534)) (node (node (lf 1433735) (lf 141304358904001) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 15704342535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 12913153249393488019486)) (node (node (lf 7896026205551489900678) (lf 3408169) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737416605737) (lf 1785908) (lf 35737416605737) (lf 35737416605737)) (lf 99135754491495030974873608) (lf 7315431461)) (node (node (lf 4228128799) (lf 3424597) (lf 4228128799) (lf 4228128799)) (lf 35737953558581) (lf 7449731143) (lf 129758144315562))) (node (node (node (lf 1105927) (lf 141303419314385) (lf 1105927) (lf 1105927)) (node (lf 100616656707747) (lf 1089588) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 48934106505241)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 12885426193) (lf 3288703019) (lf 3288703019)) (lf 111063963566275) (lf 140202699579599)) (node (node (lf 101715631349897) (lf 3424565) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 105565599039546) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (lf 12416639145) (lf 53331750395977) (lf 132507057873101))) (node (node (node (lf 7379382255801213173892) (lf 1908953) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 15436128358) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 3556941843) (lf 3211535) (lf 3556941843) (lf 3556941843)) (node (lf 12685025453) (lf 17046683665) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638579221) (lf 139650862661696) (lf 31339638579221) (lf 31339638579221)) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 123705863954585) (lf 3391851) (lf 123705863954585) (lf 123705863954585)) (lf 32439015923739) (lf 8855378520966094717072) (lf 69826438324327))) (node (node (node (lf 1679493) (lf 210015244632158) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 12214255623) (lf 97318121824393) (lf 97318121824393)) (lf 35738221944865) (lf 761933)) (node (node (lf 47832447049751) (lf 3195163) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 100066832859176) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 843875)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (node (lf 30239992635415) (lf 15705260138) (lf 30239992635415) (lf 30239992635415)) (lf 15906480331) (lf 1925227)) (node (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 4362575931) (lf 6241689621) (lf 140203773485287)))) (node (node (node (node (lf 1597587) (lf 13577312605488510992432) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1105925) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 122609976533143)) (node (node (lf 1695919) (lf 17248821441) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 17046683655) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 140202833862875)) (node (node (lf 31338296188951) (lf 3522857) (lf 31338296188951) (lf 31338296188951)) (node (lf 91880723694654925561987088) (lf 16107044916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147973) (lf 1603340847549022244)) (node (node (lf 6375596059) (lf 3359063) (lf 6375596059) (lf 6375596059)) (lf 35737953558553) (lf 14966989007) (lf 7584194667))) (node (node (node (lf 581639) (lf 9445818464107210014896) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 12483338298) (lf 127005875314855) (lf 127005875314855)) (lf 96111964126363120197550110) (lf 53332287234073)) (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 14362001425) (lf 3288703013) (lf 3288703013)) (lf 5167947843) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576596) (lf 3359031) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827363070096) (lf 123157785346106) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443753096) (lf 130857454854342)) (node (node (lf 35736342749209) (lf 3375461) (lf 35736342749209) (lf 35736342749209)) (lf 12953526425) (lf 101553310987325458780586000) (lf 130307833036972))) (node (node (node (lf 630801) (lf 17248886969) (lf 630801) (lf 630801)) (node (lf 31338833174537) (lf 16107217008) (lf 31338833174537) (lf 31338833174537)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 3557007381) (lf 3326223) (lf 3557007381) (lf 3557007381)) (node (lf 15906349229) (lf 100065759117336) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 126457259802696) (lf 31339638464533) (lf 31339638464533)) (lf 5436448843) (lf 62129453998121)) (node (node (lf 7084274890716363292816) (lf 3309935) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584825526706189451290) (lf 680003) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 1720444884026638398) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 12885426183) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568160) (lf 123160135155916)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 117659019165736) (lf 16040468655) (lf 16040468655)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947542) (lf 128657893703776) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 61030076801067)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 4094124077) (lf 1531274456344330260) (lf 140203773485231))))) (node (node (node (node (node (lf 155655) (lf 8855513644349823500462) (lf 155655) (lf 155655)) (node (lf 3557072931) (lf 3473789) (lf 3557072931) (lf 3557072931)) (lf 4362575917) (lf 48934106488855)) (node (node (lf 647175) (lf 140754603065534) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 14362402902) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389105) (lf 53332690001999)) (node (node (lf 118209782161559) (lf 3178789) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 7047241797)) (node (node (lf 14832378013) (lf 3293515) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 139653412798566) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 131407546245323))) (node (node (node (lf 172037) (lf 141303419363561) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 1089553) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 122060220711062)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 11275477032) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 84628054252200188107210772) (lf 3457325) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 117659958689846) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906183) (lf 61029808365639)) (node (node (lf 10805829783) (lf 3539287) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 14966972615) (lf 925805))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 14362001413) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405471) (lf 119311441666201)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 15033573472) (lf 7315365933) (lf 7315365933)) (lf 630853) (lf 53332689952801)) (node (node (lf 32437539397651) (lf 3522871) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959873587) (lf 109964048269376) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 130857387475110)) (node (node (lf 53330676293657) (lf 3539301) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399019) (lf 132505178595529) (lf 62129856929871))) (node (node (node (lf 630829) (lf 25502253116) (lf 630829) (lf 630829)) (node (lf 89464347790445215167578120) (lf 1187975) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588751548574) (lf 122060489179290)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 14630977560) (lf 4228259887) (lf 4228259887)) (lf 98531217821735768159698950) (lf 141302345375905)) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 123159664394326) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315529805) (lf 15638257833)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 104466222637226) (lf 5973368853) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 1974385) (lf 1204357) (lf 1204357)) (node (lf 3557138469) (lf 3383707) (lf 3557138469) (lf 3557138469)) (lf 95507501207548606221221916) (lf 12617996333166656897046)) (node (node (lf 1433745) (lf 17249067249) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 15033491552) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 69825498701855)) (node (node (lf 118209782210711) (lf 3211559) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416622121) (lf 12885426228) (lf 35737416622121) (lf 35737416622121)) (lf 57729796874311) (lf 6644342821)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (lf 855785096552431766) (lf 5302214727) (lf 130857723322570))) (node (node (node (lf 1220741) (lf 132507191877809) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 11274616837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148527) (lf 5973401625)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 12215001142) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 119307817394327) (lf 3195187) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 128655075131446) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 13208337187768711561254)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (lf 106115288719513) (lf 1712209) (lf 7584194605))) (node (node (node (lf 79791760605864921497911300) (lf 2105577) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 15033171973) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117047) (lf 15101272217)) (node (node (lf 29138736029715) (lf 3293453) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 15704662122) (lf 12684992683) (lf 12684992683)) (lf 112163408068740) (lf 12986944728738600452128)) (node (node (lf 87421711769747) (lf 3391803) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840787) (lf 126456722931776) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 7047274537)) (node (node (lf 88521357631641) (lf 3457383) (lf 88521357631641) (lf 88521357631641)) (lf 33539064422427) (lf 132506252353741) (lf 62129856897071))) (node (node (node (lf 1679505) (lf 208914457788476) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 11275395112) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 6510321693)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 131951596797976) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 3424579) (lf 4093911069) (lf 4093911069)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (lf 14027432139) (lf 132506789159081)) (node (node (lf 3422871587) (lf 3424627) (lf 3422871587) (lf 3422871587)) (lf 104466155389082) (lf 6241853509) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 62129722499121) (lf 1335431) (lf 1335431)) (node (lf 92370051022980) (lf 3506559) (lf 92370051022980) (lf 92370051022980)) (lf 105565801365660) (lf 122610110881991)) (node (node (lf 1695879) (lf 141304358772929) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 15704580202) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 12913288357932668928030)) (node (node (lf 7896026205551422750854) (lf 3424553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 15033172020) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527523827993837576) (lf 1603340847951921220)) (node (node (lf 6375612447) (lf 3473749) (lf 6375612447) (lf 6375612447)) (lf 31339772813353) (lf 7449862223) (lf 130857655943338))) (node (node (node (lf 73735) (lf 132506789224625) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 12214255621) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705567) (lf 6510288969)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 12886089792) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 140202699579551)) (node (node (lf 119307817394313) (lf 3473717) (lf 119307817394313) (lf 119307817394313)) (node (lf 8855234388183685070992) (lf 109963645616186) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 14966841503) (lf 3473761) (lf 14966841503) (lf 14966841503)) (lf 12416639129) (lf 62127843418185) (lf 132507057873069))) (node (node (node (lf 7379454313395251101828) (lf 1908921) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 15704342533) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 17046839422) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 141302345490653)) (node (node (lf 120409073885339) (lf 3162431) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 117661166649416) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 7584161865)) (node (node (lf 123708011454623) (lf 3441003) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455804051498) (lf 8855446076609906966672) (lf 61030076833871))) (node (node (node (lf 1417373) (lf 210015244632126) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 12214919222) (lf 128104984289447) (lf 128104984289447)) (lf 35737953509409) (lf 761885)) (node (node (lf 84022336846697872777953286) (lf 3244315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 876643)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 16107913328) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 61030211084331)) (node (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 1531274456747098180) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 111225344864161882050265136) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 1089543) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244535) (lf 122060287959238)) (node (node (lf 927837191354318982) (lf 141303419248833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 17046757502) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 48930482233367) (lf 3162411) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494582086001678942224) (lf 17046683700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 1603340847951675428)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (lf 31339772715033) (lf 16040730831) (lf 893035))) (node (node (node (lf 1122439) (lf 8892402629997261095088) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 12885426181) (lf 100617059360931) (lf 100617059360931)) (lf 96114251527134608856825886) (lf 123709622509769)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 14362484822) (lf 4094042157) (lf 4094042157)) (lf 565315) (lf 9371950412022486253726)) (node (node (lf 7969822186296669536392) (lf 3408183) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 130857454854310)) (node (node (lf 53328528793625) (lf 3391845) (lf 53328528793625) (lf 53328528793625)) (lf 12416524441) (lf 101553901283135817486237712) (lf 131957301805228))) (node (node (node (lf 237573) (lf 17248755897) (lf 237573) (lf 237573)) (node (lf 31338833158153) (lf 17046683653) (lf 31338833158153) (lf 31338833158153)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 83417800140907063963435012) (lf 3522835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 141302345474265)) (node (node (lf 120409073868947) (lf 3375425) (lf 120409073868947) (lf 120409073868947)) (node (lf 93089501971846011145191444) (lf 128656283091016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5167996997) (lf 16175145191)) (node (node (lf 8264866511433774596240) (lf 3375473) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584834533905444192282) (lf 679955) (lf 69826438291503))) (node (node (node (lf 253969) (lf 141304358887647) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 12886007872) (lf 101716705222793) (lf 101716705222793)) (lf 11806208975238779502624) (lf 123160135155868)) (node (node (lf 100615582834835) (lf 3211553) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 14631108648) (lf 11745452199) (lf 11745452199)) (lf 8486430125394151096454) (lf 6913024067)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (node (lf 11437233557518980268054) (lf 131956428636256) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (lf 4094124061) (lf 1531274456746983444) (lf 140203773452495))))))
set_option maxRecDepth 524288 in
private def p1643516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c4798a33114a0d9447e8939039a22ec4cc8c718056009c637c66d0bfd31b644d88750fa2296a5e3c1bb178d317e52380e7038e293c6358c5f14bd31ae0cc805f0002286c2118429029603ec47a89fd11c531a6342887498cf1fac4434bc79496289450e86ad0cc2199c31381b9111a12cc2b985a1178e155a500ca031401000e001811d0332017c0008a1b18ba25d2632c3b518c708f41c6493b8fba24ea630c89910ee1f2c52d4c5f8c82314262eca3318b700a4013833f06ca0dec62ccbb51261315e45a89ca98ab1a143104c538ba21bc2628c6a30c410f3e35786268007039c00183cf01e228dc517821d189f0ed41c64c4b8aa6199a49dc7df01151c9645e893a879f066402f8001143625d41e78a47000628bc08f811d01ce0dd41bb8749043a04645128a1d00461c945298c2100aa290c3ab8a5b1896293c0e38a3f189b0eec199828a9897289450e86410e861cfc31084fb0fde1a9404f4725805600a4013872514661d341b28a43126224e432288bf1176188450689990d0a17fc43e866d14be1a8c5274c47917e283443b43cf8332017c0008a1b079e25d2622ca0312660d921e7ca47000628bc10e811f023a039c1ba83cf0ee21db43b38a4314b6294c37a8c47188a293a624c8bb1331311e0158029004a16ec28d897b116a26fc38d4c458c8200ac01480250e3626fc45a897b0a2e134c3114c438bf631064e189e7132d30fe1b28c3d933230ee4dd8938987325ec61bca03132530d63e5851b10ee11d44bc43cf986a294c6108a43146600ac0148027004a0d9449988b512f60f3a61ac02b0052009c51986f506ca1c6c619cbe3126d309e31089238d32292a23aca0f14190f3e491851684b71ab431340058dea1c6a001c21d023a06640738003000a096c1e780f1146e11d42c2821d1466017c5118029004e000450d8c271476052c47a838d072222a41d8841d08b2235451f8a5f01160bcc43b8a0d117e24c4616c40506d1309e5198c2d068224c445f894d186628fc1f98c2707ad30ce1d8838c88eb28cc6198475147e28ec1f98c2d126622d44b0847b184f10741c8491193ee24421e7c0050332017c0008a1b148e25d410e8227184e294a002c003043a04740cc80e700be288c01480250002286c00280f1146e0f3c1368913122a22fc45a8a0d126630b451d814b08ea23d41c885851152107422c88d514be022c1798876985b30b451943cf946e087402f8a230002286c17283cf07a930c61eb8c23917e25321e7c58508ea0f3c51d447598620e421e7c585186628fc23a847314660d046118a0f079d30ce5128a1d07620e3c226844b013d30c65128a1d08ae115404f40058332017c0008a1b000a25d2616c3410faf00a40138364879f0c340dd894d141a0f5c1f88475147e0ec41e784a0800b291c10e811f023a0664511802b004a001450d8375044e088c5298c211486307c45a897b0fad307e0148027126626061b28a3287ab022c61688d4879f224c44d8a5f14b61f4443b435f8a2e0bae45d898080c32294479814c80070bac03080030e9e066460f83cf07aa04740148027004a09b448a88b512660d7a617c4e10c1a165c395497581f630b4471400380c20664175805f0006000450d89750462243c616c8a911ea0532615c9a1185327e4509497594a6087408f811d01e2291c4ba8c2798421d6c5214c2589e61d0a4baca4714a6288c0158029004a001450d826d123622ec4c08c2114861f5e3eb85170116139c46b89f712e901860cc82eb183e0f3c1ea805f000201840a64c238052009c498835f86be28ca491c4d30e851f5e01580251845018612d82eb00c2288c0018a1b11ea23e445488af11aa238c487892301160a5c519821d023e04740158029004e00941af8931126622fc45a89c912f61f5c0788227148e294c6108a431847145c2c4851a984313cc3b287428faf000c0008a1b01f608c427086fd0fae1caa60fc06100be000c000814b052a307647c8c1b93b6248a60cc34107f60d8260bc33f072e089c1b2872f182b24c4609ca0f13913046262871a981f1bd438c4c0d867e283450988bf116e24c44af894106c611f408d837c97f716a45fd4c0b900216a404f4c0985521e5a603c6f70f361e02602c2370ece1d0a601c7e30f2d300637b879f0efd2ffe37b879f174e1dfc5fec9ff13a7283c4e94bfb8612027a5fcc88f11092fde2ba82d100f92fd63e18b7a97e715d43324bf188ba116c04f4bef81ea03cc5f54bed9286273e4f389ce97d708a41158b9d973a00325f4c45d0d6e22325f3c18d07d12f960af866097c722e44e14be181e20df25efc22706f52f7630785f917b72f3c4ce4bd98b021e3a5ebc4dd16b52f5645a893306c52f4e45480d517a3229c0064bcf917e26425dbc00d041e2eda5e6c45b07dd2f2e3c8879705ba15d403e4bc9860a07fa5e3c7fd0ff6027a5e2c8d5178701a4464c8a911912f063e1872c9147228c0064bbf8aa61e525dec0d5177703745dcc00d176f01a445189fb118d2ed6507893c97632ec44694bb385a20f9a5d8c9fb13152ebe45f84dd13921caa5d6c6b10cb92eae219887697531e9c5d3c40510cd2e96279861e974713145ad4ba189d22e7e2a784b4973b022c45389fd11a92e6e46a808a973321945cbc8b714092e56258878e9727134c3974b91820e188a5c7c0510511) (q (ReplayFast.packedGroup 6 0x39c6138c950c8219145278a4318e228cc4cb8399074a22e451b8a2f13863194529874d000532561c98c1f192a28da5e7cbcf0bfd32464c98a03136530d601580250b761d4461a4c27948e33146488c270c82293c0148027004a328451f885918e228cc4c98999116a22ec4758939025a26041b48c1903760fc419f8a3b0936110c51b4c27948e33140738029004e335451f8cbf146628dc19f8365127222ec4cc8c2718e2293a66ac0e7198a291c6608ca18056009c0128ca099a7266420288bb12720da2665c4af09fd331e214838b146d3246662802b004e324451f889d1136293c6658a5a992333140158027004a324452f8891198d3246648841d01ce10a451b8cd190a60e2a648ccc5192228fc44e889b149e333e52d8ccd8056009c665c66d0bfe265445b8a0519931e9c4324c91948e33140158027004a32443208cc7949e32860e3812d11d622d44c98c6e9923331401380251922297c4488a4f038e04b447688b712c63282648ca47198a039c6608027004a071c0968c9111d1331631780e7148e18a431086391247248c5274cc382be0fba660cc27149d247645e891c997f0ec460f4cbd8fba21d248bc9f9122d32ee43c8c7988ea26f21e4c36902433114434400589e6188a001c02b00520012000c003024218bc0788a3701ce000420e8a330792322451f4c45972e24d21e4c41d028a0e8c62283f1079231e265cc66d127631f265bcb97132900060738199000604840788a370c5e00041c98a23147e32b451d8cb1117e27ac51983a5068228bc1c6823d0bb6294c37a884c996b1f2c37a872a99671bd43974cb1932231f2657c7a70e3d288e1d18a32879b1bd43e5874b0e5900060a28027004a04b447588b5126628cc62283f10002288c52f4001804a009c0968a33188a23ac45a89330052000451f83b1195a28ec1e68364995b110c1c54ca5847a1cfa511ca2314760f344c04a2388b20fa2000c025004e04b447488bf141a23b445b89630002120202fc68910f1000602f8a230002286c43c88770d220ba41ea4975937e2452090c19900be000450d812106d625d264fc6b518ff1ffc4424c6d89e61cf2622c029004e0094096836918430dbc4754c1f944a2874606c6210c460e341c581b70b4e2fc6182809e979f265436988b7136924ee4cc88691176282247acbcf14190dd6226838a82970dbc4b04121948e000c0cc80e7146e2fc451f812106da0ddc1b9814b06e923562c6887486eb009c0128c1f147e00a40138a3306ea311448a43758c520dd431d8a4286eb00a4012837510c20eec3118a2f09e609a43a78a5286eb00a401287490ee231fa1b7ca031265052e02f8a23004e00940008a1b113a224c5278a5f087210cc0a588f511522354045868d18da283445f88e9181a04b2090c003004e009449d812106de0dd46108c1f825a23ac45a8c1e993b16ec52d4c8b8d3218824c0c029004e2602610c629043a18ec5218c9f1842218452983bb193904860018121191531764bd89bf940626fa090c12118b931ae5da89129277000c0cc8027004a24ec1b78c0d025a23a445f8a0d113a293c635805f1446000450d887910ee1a3417983d49277000c49d8c8a91df26ec4774c8b991632561cc8a3286bf0d7c50b4c8b8056009c012812d11d223ac45f88b5127a264c64a493b8332039c090893b18d7224c52f493b98d6290c314893a981b18e46064c29985221da49dc05f00021884311868509a613cc43c8a53142622dc4a089cd06f621241a3893b1916052a635c63d181b2274527493b9446286c49d873297e328dc5238199028a289450e805f1446000450d8bf1181a32b420e8c6b084a107c52f8a3b029623d445488d501161614652888711121adc04f830307dd32b651b839d18b932ae3e5887699531a8c4444ca78faa1cca652c8910c72293a651c93d141e257a606ca4717e218a451b839d01ce0ddc6518a5f0c4228cc3428405181a21e2651c6290c7231445274c9f843a308464f4ca188fa101451948f393f623ca64fca530ee232761138a2e992322fc5068c5510f12fc651b839d000600ac0138025025a23a447588bf116a24f44c98c91083a325447688b712c623a445f8a0d033210745128a1d00be288c0008a1b08fa12041fa82e51476052c47a88a911aa022c2c28bf114be326e43c859710ed32663568660992f19a43304c9191d622d44998c90992b0dec649c84b0bf532460a28029004e32441b48a3299230fc41fa8c789917235408fc9fd11e904763a48029004a089c1368a5306361d7c52d40618d5a292a001c19901ce047c00180f1023a28fc51b8061149e322c20e844f14be323e3448879141a22fc4c88c70991b1e9c3a58c0e991728fc51b8c8987620e2a030c05f1446000436081cd00c223f2643c60d0b2a21d2642c8bf141a21e2641c333093d198e34d85510cc50476001811f023a30b60148027146630b4640c9391176266463e4c7f84d228ba409c029004e10141b489311266204c49a4c7d8056009c63b4813917e22d445b8a0d12c2281443b847b1026219a63dc5c9108131e61f48a3a98ef176c2fd4c7587ea21a2639c93704d2246645c891898bf21344988a0f13d52f1e35585510ccd000e0018a470332017c0008a1b18be25d420e811f023a06640a280e700be288c014802700020dcc5e38a5f0866) (ReplayFast.packedGroup 6 0x107443c4d598f8222126abc5db0bf106fe0df86d09aab090c3a34d5384861d0a6a8c5570cb9259e2ab8666917b22f44b34d4f8aae19926a6c7d50e55352e34488749a93176c33685f91a8f32dc4364d4584a620726a1c86d172f2e5c4e04d418b76209269fc0af01560ed41464d3d89ba1cba69dc7d50e5934e6129847a9a6f130c38b4d358f3e21b2699c0f11a63107c1be4d2f844e1cba696c66f1a5717742ef8bb88f431bdc3d084c70e2d34a649e8a0f11d1349e3cf88669a4b0d1c4264d2386f62f4661489408a1b18442868128914f27f445348a9915212fc5e84bc5978a022a640cc810a25348619f837c9a3f1e7c5d34d1d81ae0d8a63bc0db18ed346e1f9847c918f231c0344d138d0a1bba45bcd13158e19b456780b1015e01bc03687bd0dee1e7c42a8851155621145698865140a22dc4ca89c11a362aec3ab8d149a3718a43228651157e2a8c68cc5db1a2f036c2fc4d15898a1c5a689c8510c522b3c05788550c82192c3278aab19d62afc55d8aa315a61bdc3cf84c50bb61d5c06d88a598861c5a451c8a51145344626e860c97332e644ca4d0f880a21a2686c0db06c5342e38b8d0997322702683c4c50e2e31042fb4d0581161f8446d89ad13b9260e4fd8982882f12c42b884ce882b105c03b84149a0721a44ff88bf141a2eaa680c3f1094133fe11e828a99fb1fbc120873e99f70eb41c44cf9910a22242298bfa944713ec5114cf78b021ef267accf516b619045ab4cf58c8a192c5b34cf38afa133a672cce50eae1d6457d4cf18fde210a677c0ad01622afc56386410de133b63a58b6899d701b403780b10f7a2112674c75b16c5339e1d28049025933965b0875b160d33866678b5d0eb62c0a667c74d0e9e2bea666c1a703661272663c5a50b32210a64ec44f1111323e32686f098a313c439e4c1f908a0bf441d4c0d846a0e324bfc9e712fd288e3f6873c938708743a3493389a61d1a45cc21d06f5181e219805e87930ba42404061843a1cfa000c061079224cc3a4839301ce204c51989bd138622fc45c89c9132e00045238c7d0c0e18b452187710eca28bc52983970dea28dc397821d071900060738933000228ac5118393181a293c40989bd117e283460f862118a228dc3428a5f06da21e2606c813138622e44cb8a33072631c43158637148e290c60f8771146e0e5c5174a238e9200ac01286290ca2193c3248a43149e291c64e8c7c92670e4c0008a2b10c218a43278a33149e333c0008a2b0c92291c314864f149e303451f839301ce24cc1f883fb147632b451b836d072e323c5178a5f0666112424c43c980c228cc5118a3f113a224c44d8a4f14be296c1e48ccd148d0f261c980011456039c32483c9146e0db4310868519731e9c3368c6190f2316e4c0886494470e4c0738395074228dc51783c91446291a606c4051971288e1c5838d083a08f42028a531266293c44c889114b6297c5d48c61130311d44ff49338c5632e21e4c0011456039c5128a1d0c92303208ec7490eca288a030c3c9000228ac5198061148e04740738933147e331c0148813138622e449b8c5b1301204e3a4802b0052204a663c0e70052009c4308ce5133222ec49c836518b7306419f8a3b195a28da499c11d18b624ca64ec993132e22d445c897b1386327428d4c5b8e9200ac0148027080a316c1b4493390c233843278a4e823b00a401383b7077a0efc51b8a3f145e0cfc1b28933116a245408e8cc699cb18a463e4cc78052009c1b289391176266449a88b7140a24c445f89eb19c2293c2ed8c7d109a18b437b86f51486295c6638a5299bf1f945fc4cc7880a2ea44338a5b0f3217443f1883a80c328cc0008a2b01ce00ac01480270c92018460f8861146e1d2419f836518b724dc45c89c31027309c38f87a714b5047601480250e9204721e4ca3301ce0f2462d8cdf149e227444c8891147e296c52f8813083a331a66fccdf147e226c52d8ccd8c563332671ca0510c9337e6708a3298b728cc0008a2b0052009c1db83bd077e217451b8a3f145e0cfc1b28931126622fc45a8a0d122a258466f8a5f0852316c43b821d044e1f0439f8a5299bf00a4012888f14b60c6c13183771983101423d49238d12336a1e4ca33000228ac0738a470c9201844918cc10052009c638866d19c226641e48a3f11760fec49c8a3b06ca32b466f4ce1880a19b41e44cdf867e28da491ca47000228ac3248a3301ce248a64ecc271939248e31086230d0a248c01580290c6e19b452184f314a61bd41e48405147e224c44d8a5f14b61f2c3d3887518f21c7266eca0f13790f260148027079101860008a2b0c9228cc0738029004e0edc1de8a37147e0cfc1b28931117e2834310868519b6018452f4cdb885221e266cc68900be335e615860c99ab27e44d04cc597b61832658ca0f1339328647a8874991f193c6478a4e823b04741344c2d982626f2613c7490ebe288e0018a529357022c21e895991b2276c4ac49a989ba1caa46ac58b11a925364fd89a891bb0ddc24048b3811622cc46e48af91b222bc4d586948003039c0008c2701e228dc6168393198a288c51f8cad147632c445f894d194132fe20e805e994328cc1a0838b083a32561fd83d8990327245078978985b309c0788cc501ce28dc5198c2d147e0ec46568a3b068232044c04c65883a0e2a613ca47198a))) (q (q (ReplayFast.packedGroup 6 0x9f413d853c9caf1a1c36885890c1939562dd87c30ea21e7440d4e538c56359a728c44d02060e2a727cb4107ea2d42726c57b0ba5341e37a8d069c970e6c1a3841f06f527b64f6884c98bb317428b4bf180862fc2724c7f308b6221a723c4c516b1391619487f31085390e545809e9c8311844444e3f86820cfc5904e3b841a38ec66e4e3d8366189a692c6f50dee2e0a4cecd25133a35c24bac97504d1315e26e874d109a315c39548d393f6234a71dcc3306c138e62588556985b1cac61687169c6f21344ce860c9c6b1fac5694e33811603dc46c89db11cd38c61a083609c5f17dc620871a9c5b11641c84e2b8e9613142898c390bed38a63a587189c4b046c6ab4d7387f635be502886c9ad71e7c4324baf86362092506c74b0e2d1b7e6778a0d15961b5405880ab00d601bc3348683175e2b5c6b586df109e2264569874b1c16134c26e8d6e9ad72ebc56b86f5155602c405780ad0de218a442a864f0c962a8c55d80db09ba1d346ab8991141e27243958cb50f8235ca5d7c6f50bb602c405688910de2221445b864b1ad61f043f28abb13222b4c3ab8bae941b01ac03786831c4a02c40558a2900de283455d864b0a7614f427684ce941b33bc5068ac30bb6389430080b1015e01b4533809100de19a4283862d1c521f8c5698e1f8f4e387a4cac9f9132938a639e84fd0aa61e3c3df88991085389e4488dfe9c4b33bc334875f0eca2b4c55d8e238f4e38862ed862d1c3f131470dcb990bed283645b8e1b1419387662087169c371b5405880ad00d601bc4278e1a941b22dc035806f1c3a283444c86829c3b1b5405880ad00d601bc70dc6f10d0528365678ad30f3a01bc03586690d062194448889d140e27fc56b8ab713ce283c3e289e5141a21dc2148aaf1ac62a9c70cc31b0eb2207270bc7571c2b2194709cb970e3127064fc89c091db27e44764e059c0a2852708c4b30ccd33be6778abf00d601bc32086829c1f10a47064cef8daa2afc31080e719de2abc05880ad00d601bc33486830de2224444e8ad7156e10a45558e0d867e343c1ca8e0699df2afc36a86691c1a1b043208cef1b4222745518ab7109e2aac20280db0746343c50289f9126a0da46bb82011a7e2a9a706c06b00de1a0a6cac6f50e9e3652705c7a7196a36e4432497d93f225f2704c6fd0faa3622703ca0512820df24e1c7c11385251e4b489469c0b273c3954967803a03244b34e03883a1272700c01d09f204443134dff8fea22126fec6f50f4e34526fdc7c10f2137e626285fe9bef0ee424b4df581920fa26f9c20d06c937c6306872b1bdf273c4d14ded9bbe25924c9c7490eda264a6c2c6311b0937ae6bf88749bd302c405787990f3e20fc3f18ace9bcf1f043c74de5883a0e226f1c4d30c19378650a88231bbf279c4f2499393261cb261dc5bb0a2526664cc8c3b06c5377621188769bb71e6c6e84dd98f9613746ebccd710e937565ee837c9ba72ed44c84dd18dee1c6246bc8d70115373e3e08840937326ec4dc4dcd8f3a21926e5c01d02be259a6e4cbfd0f01371e3d387169b8b224c05780ad089e370e1d8849e9b830fec4344dbf88b2221a6decacf0fca21026ddc1fd055934be37a8d2e9b73304c4ff4db790d208346daca0b0e4a0d826d9c81b1b6328346d7ca0f13bd36b6405878e9b5726044344da990ca369e4c088749b4b110c5594da3940226ca6d0c0ad0156041c1db81409b3f1d9c5534d9d8f86366e37e872a9b330cfc1b04d97903a1f044434cdd841a303a49eccdd12793656106871a9b271d7c4214d918f321c5a6c7cc131321363605880ab09e61d94322853a9b17036c1b24d89844e1cb26c3c6371b0b16ec3654d83844e21343968c5798ae27b26c0c37b142625064fc89409aff284c6bec9f9139935ee1068361186630426bcc107075e05026adc10702811b5636a806f00d61a0c34c86808dab02440468d5b0daa1af26adc06f00d61a0c34e868097bb26944dd8944933b267c50189ec9327089c55348b5932622d445fc9b30d9922ee2ed84dd098a18345ed85f68dab1b5455f80ab17ba02b445d8141154618bc2ed86850cd201bc0358aab0d061a0406d869d1aae2b5c4c888bf133a28346b88d5b155d22ee5ee8abf0d0a19a405680ab00d628a41c98aab1af22a8c09d83b7077e0ef406680e3155e2a9c55b801d067e35ec05880ab00de28a46bb84cf127214f445d8abb133218b46ab4d7b957e02c4055809114ce01bc51484cf041a0d9449c88bb1332355c3168abb0eca141429a4cc5998a355a6bccaab0726176c31780db1aae26444cc88bf1176267449c8d71155e0ec41da8ab7154e35de202820d06d12f76037806b0d0619a434286d71556039c55f85db1aee2a8c31780db17b935de55580ad015601ac5148d7701fe0edc07181429aef039c55f85db016202b4055808d14ce01bc5148aaf022e0cfc00d801d018a03240a18393077e0ef45538ab71aee251445d89a50c1e185431684d31576133c29a4d77811e01b41bf837d044e1074214841f15962b5c559888707de1fd41564d75898a2aea6b9c84315a535c6078860e9adf14ec55d4d619ac20d8a6b6c31b103935ae31480b1015a224432586ef157619a426285f69ad31a743774d678bb617da6b2c7c10e55358e05780ab076a33fa6b0ccb11261357e3e288749abb1f0443a4d5b8716) (ReplayFast.packedGroup 6 0x71c1d38482842b0b3410a4a4d868e107c1cd822706f62886651847a943b082c6074a0f867e3baa501c74f1c7527f63158d48917718b445d49fb8e9632d2010ca5d004127d652489f493e729044f949f1947227c24f7ca5113dd27b653089ec93d729644f549e7948a279a4edca3513b526ee51689ba935b29544d649a5946226924c3ca3d130d26165268984813f28a404f4971945225c24b7ca2712dd00fe016803e806b287c01a495d804625724fcc0311d3127de17b8ee880af00b402b4053805a014a02ac02d00a90136051804c8097028c025404f8146013a026c0370099012e01b804a809f00dc027409f9442027a00cc019013d005e00b809e802b005404f4021953600824faca87004127ce53f802093e329dc01049ef951e00824f6ca9f004127ae54b802093cf2a0c01049db94e600824ddca6b004126b65498020934b29bc010498794f600824c2ca8b004125c6533802092df29940104095812a0082049c0930041011602280208087010c010403f807e008201ac0350041257650e8020812f025c010404180820082034c95d00d100364ae800c811726b4045496d935a261a481c9ad120523364ed88cc9163276c45848ad93b622b2455c9f71155242e4fb890a91cb27dc47248c593ee23121a8c9fd06a125ae4fe8984924327f4490490993fa2422470c9fd11c1255e4fd8956923f27ec48f490593f2241246dc9f911b507de4fc81f692d3280c4f644ad940612b24a7ca03129d23ee50788fa91a3283c468417992d205e2061c9690185254e4b4895291e325a447848d993762362497c9bb13490b264f382c8909b27d4426492793e62132482c9ef109923ee4f5884c91bf27c442644ad92da12b246dc96f095923664b884ac91a325ac2564351925e0d42164c927059107de48281f682f323ec0bc40c391be030a045c8db0115233646c808a80d3234403448cb919601a2458c8cd00d10036458800c915b22b400648ab91560032705c74b1c1510fe3e5843e9af71d6c6bd4e178f4e385a616c6f51859341e3a68d0697df00e45f74beb80762faa13ec04504f937f63a88dfc9c0300647004d77874235da67cc04519f133ae0578cea994f1bf46534e9d877e3a72749c3bf1d2539461d78e5099bb1d3c66e4c0b808a302a07cc03901f10c860538320863f029c18f41c9814a07220e6c0a50399072e05281ca863b029c18e42118052084207dc03901f503de01c80f6845f00ec117422d807608b2118c03b0461138e01e84e289cf00f427344e5807a13922dec0a90b790136012804c8097009402545c1815217022dfc0a90b7d013e012804e81bf009c06f4e99859a3a62774c0af1dd139360588e4c9b4319246d04ccb808a332a6b1c7671ac533ce0198cf28bb302c42ec4505808a141227ec04509f9140602285008a07011428144ff808a13fa266c0330999015e01f80568ba702c42e945d78162175a2eac0b10ba9038e01780e2866f02bc19b4335815e0cd219dc0af06750cf6057833c83bb02b40ee41e3815a078a029c03f00a5015601f805483bf02b40ef4bfb808a2fea088c0410221044e0208112822b010408a424d80860932123c043048d045e020811681cb00bc0724339815e0ce210dc0310435078605681e08497010c125424f8086093a124c0430491133e01984ce899700cc26544d18066134210cc0310431085e0188216842b00c410a4e7f815a39fa74dc02f1d3538e62b88e38882f00cc20b4eed8c82187a775c8490692084438c4ee985960ce2773c1c7074611f2772c18d0d063b8e03d841a9dc301440a04db19b6221da76fc5510f1d3b762d5859d10853b6e41e859f10893b66284881a9daf15443fb878e9dab0e645f049d993ce2762769c63f0c3d3b4602881429d9f11d46af4ecd86c224d64fc893493ab280c4ea4ecb82f6126a764c1b107d13b1e3da87b700f9234e469808a9d8b1a744444d9b89ba366a761c6850b5e1b42760c7e5110d3afe17a82f306f53af621d8ebb8d1e21e275cc0d7081a0d8a457c8af0115233e03489ad119d3ade42387169d6b1e7443346e58dca2112759c83d0af6210a6d9c5bb1b66352a758c1ab093d279650a89e713ca3abe3d3881a9d5b0cfc078839906fe2f743094eab9402267a1bbc377024d3aa6738881a9d4f26046e64ea58d32187a453c8a70019232603488c912553a8e11d87429d430a9c1f34e9f87e20f9a4d0c9f91342183a74ec7710ca2218274dc0c702fa038a74cc1fb04313a5e0fe83e6976316f43e98bb09d2b36c440e4e9380a219440a04e9186fe080410e82849d1f1fd444649598f822232380c743043a0dfa114c2290e021cb221fc7cd0f9e022c4ac843e9d1b1dc4745c64510c13a263ea887497632ec40454e8785520f9a742c4eb0c453a0e1f884989d031ab44464e7f834a05ec0ef4e7d83ae05740dc4e7b87e2219a73cc7a710cd36be3d38e72939336bc4e44e77913a39d63b888609ce72074738c8671cdf28044f04e6d87de0f9c0bf8bca8f771e643c847b98f7201ec3dd4e6b847a0e224e6c9f9139a1cb2734c23d19f5399e1a3843307b139965d588771cc7108c591446784860e42232c467013211920b7ca05136a19cc434816f0d99398621d869310f1397e07886350c2139764248e5b9c0a21da72cc731185330a44e6427d89fa166c2d4883e84f7)) (q (ReplayFast.packedGroup 6 0x108c21a8433086e0fec3368dc1140a27fc5048995126a11d44dc8813154e2bd457c8caf075618ac31c8afd1f8e2b621d5ca6d145e2a941a08fab11a62e6c4a483ab01b6345c1b38e8b840e3f32657c42315f210cc57a8a6d145e2a9c5528435086e0d047188f9106c6035406d8ad9195e18ac7e38afc995f11d4103820f1fc5204e3368dc1141226e44ff8475140a24d42118435086e0d041fd8fef07260e944098ae1041a0d9c06a8caf0bce18a431b88fb10c22d1c37a8765169d32be51f8a7d156a26544e08fab17363ec47f88b4690273fbc1d283930cda37045028935138210d4219843706820fec74586290c5618dc0438ae3041a21841b387490ed617cc6578aee810f36843148a05126a27044ff834107f6083443083670e92204c06e80d50bce17cc7ee88fb0e3e020c04386fb0df23fce3d987b117713a2e7f783a5072619b46e08a09137227fc23a8a05126a26544e08423086a10dc1a083fb18e23eac7f98aa114d2234c5cd88fd041a3ec41b38ae301ba03540e48fd30d9a24143448f7b15ca1d247454ff393fe11d450489b91f56281466a8935132a270421a8433086e0d041068fb106ce03547f986890bb6183c7a280391c653fce6d08fdd940a27047ee8a85157a2d5c5cd8ff18ca23f4c43089050e923dea7eeca05138227fc3248fc710c229d455687491fba2e6a7f7c66d1fdb37045028feb926a29ea7f4ca85157a3f8a7f3caa114d23f8a7f2c6cd10ea1b2c0dd858d0936127c46982d511fa10640b281c89fc712f47d5c68d1f5512f646984bd17353f8637b8b1a9fbf2c6c3e28b1c9fbb3dec7ea4fdb844e2c2a7ecc76118d93f5e06c80d1097b231c25e88a692d7150c4b58b9a9fab3f4c47d871b069a22a27e9c6fb0df2229a34ac6891f29072e1d083f308460d04498893906de308c23a8c4912c20f641eb887710f211f423d819d05de165c0b3831511a62e6c45988fd118e047c4d781cb029a1a5406d862f0bc6355c2b485fa9fa32dfc3e28b7c9f9f3dfc68b8fcd8bba177c45340fb817603ea364c93911de312449b897f17c6036c31c8049098a3ec467386c90a353f2e39f8fc983fa0aaa719c4371c65315649f8a1106fa21e40738c549f8f0ef432488611ca2041c310862307160e3435587390896005c1244ee787e63b9a7e2c5db16dd3f0e5aa841f16653f064cc8d569f7f23ec4de87189f7b041c002c64700093eee12184fb1f1d3ee62ed8f4b0c1d3ede26285fa9f6b028c053826c9f6705143304fb1898a1d6c2fb8faf908e30427d6c5ff1ef2131c4634f3f91a62e6c4638f7f098e17fa25ec5dd097a17da07cc37d1d7e3cfc07c4fab91aa1b2a7d4cf97052d36865578aa31b422afa7d3c62b1aad3e96262871e9f471f145b54fa18f962d3a7cfc14d183a0a5a7cecb510f8a2d4a7cdc3bd07622b727ccc6450a793e5e2ee870312093b9e06d8ee70297052c1b1429f853e1e427cac5db0c1d3e4e1f981c108f93e461a083f901ba0d8a7c7c019002a010a7c6c11f12420a5c1ee80b702993e2e024851a9f13083438f43d585de0f527c3c5a31c713e163f1873c9f07254c50c4f8196f61f2c5bf4f7f8cde19ac5e14f6386823d8a7bec3651ef7211c2f6871a98b3316453b4c3f81b630fc68b4f798bba177c45145b58cd616d268bc6391a2d3dde06d8ad889cf12942734f758f3616ec3e2881a9ee72b245488bc49ee3169c72886ba9edf041c3104f6d83921b4a110c22504422e727b5c5af0d9516d62da86ca9ed31f145bb4f67863611ea7b2c10707153d8e1fb820906c13d86136826b03ce08c27afcb890b762d7a7aec983118d3d6e2d785129eb318ac3168b5a9eaf22f450c4f5588660df27a9c6fd0faa25a47a8ca1110e93d3e2d484fc9e9b10dc21a8bc49e97039c1c54f4987260d8a7a3c5bb0a313d1605480a50da1390e37a86f7167e1fd45a04ac39586390a526c31b14993d0e37a86f716e61fd45ba4f41868225a2719c4351c653cfe47288d69e7b25a45084f378df61be437a803d0bee355c26280d51e6d3cee0e48f399162240279bc4e5001a25da79ac66b098e17da799c6f516e53cc647e81c89e5f2e6c47080de94ef0fcc53b4f2d96f22dc43448b649e570d1c1bd4f298b3a169c29d4f2795f21d645a94f25855239b2791c5b90b662f12790c79f165d3c7e0d881629e3b0c0c18381fe9e3709043a34f1985523b1c3c84f179d8e1e3a78ac09d0b461e5c53382aa9e271d8439e4f118b4e168c25a4f0f808a01043114115836a0452786c5a70a0934ee37e8d3a9e1704443114efb9cc63bea784c42308662c8a731c8791de6398a780cf011e0f1e7c5c54f059de62cc46af8b2e9e0706c40b04f019dee2e2a77fcd251dfb1e7c38b4efb966a336c5904ef993d63bde37b87169deb1e9c3cf8b889de710cc43c4d2f96122e1c6978b329de3026435e4eef812e024c35e4eeb836a044a774c1b5022d2fd65fa8b7c80af02ac02b4e999d322bd41ce8ad89d330e9c1cd8adc9c7729ec5854d4995ce03c45944a9f953e2cea65ac10d07152a7e43383fb16292a6e19b82d7152f0b2c3c84a9387f61e9c53d8c4510cd2a3e03c8160951701140218746950f1e3c53387be842b07ec10a4a8395b629fe1db8b0a94f7083460c4a7786820e84539c20d06c129be20f839b08f529ae2a984b494cf1e3c168879694cb) (ReplayFast.packedGroup 6 0x2f0c3d88f3f97362f0c46986391e7e131c0688fd71fa6081438e4fe5961e0ec45548a7115562b6c7e38b130d1218ac7f24fcb88462c3c2198b0b076210d421b841d0cda2aa45388a33078621a443283f107fa0ffc3cc849b093206ec81086390f622f0c5cd868d0d9a26c423a8875197a1f043ec87d116322c6c58e875f0f220cc41958fcaa043108c5878433161619b45548a7115562b6c7e38b130d1218ac2ed86cd136a26c44ca8cd508ea355c307860d1a96401c2ca8e3292b71e3c41d8a2318da256a7eacfab11a63f5447e85671ed9407e7d884c50f62081469585f6810f021c5bc808715fe407c0438397074a408c5b88b2915ce408480dc66d2035408e0438b71203e0e941d083970726021c21a8437083a0f0c3368dc113fe282423a89b915122b045948b4b15ce40847f2862b1eca2d92810c6851ffe3cb280fc08715fe021c7f78b70a03b3d147d586cd1e63234c0b68f30a037370480cc98110f1405e0cc80bb0299405637a874f0e35404e00b89a4a023022414b500f8c923152618c34118614036504900b93721b32804cb9710cd401e05a85e30c1d3f565e18e5717353e3610683668f4b08241b345b18b621b422a0c435086e0d041fd868d10e6235c5cd88ab17863e342a087a50e061dfa72bc68d1f5623543388f3b0da11de63bc829692b715342e94903820e04fa47bc93911de04a2479c2031771204e118826485230d047b18363116202dc47c814c810f0d041fd80871702297c54e8ad515ae2c243368dc1140a27fc504899519aa308c4dc8fef072e0e841d28b3316aa2bc47e38b6f0c56176c7298d5711c6241425480dd05220f641eb81f5115623dc0a6868b03221b32148c62b0522068c220c1950d990a463158d5701ba394c25488e30bb60d0414882ed07ba053447b86fb11550a46220895b1206022c0e48e56810f0d041fd8813010e293c5628ac716020a4404488f3072e0e841d28b2b169a2ba47e38b670bb61a4c804887891e723cc43c8feb142523ce1a083fb033a401c1ec429196022b1c5628a4f06820fec7ea82e111e60e5c1d083a516562d345748fc716ce176c8058877142628444828a01129e370443383d907ae19d433b87990ef20a3c14888b116fa2efc47c8791029a1e5405985a513de394400b500b85c22b1c528834107f61f043e987df05de2dfc5bd83d70ebe1cf439f89530486282c4338e510f323e3c2cd883a91e72b14527834107f6402c4798876a0170d041fd82ef07ae401e7f589509fab2c045638ac5149e2a341a083fb1faa0e5c1d083a516562d345748fc716ce176c8039009942628444828a01129e370443383d70cea19dc3bc81f50576233c4928296a00f2a345278ac507f621dc64d88cd0116234c47c89251fee370443386750cee1ecc4634ff7868228144ff8935120a308c1ec83d703ea1df414b8063041205347f3c0d506cd3f561a083fb1faa326c479ca13142224d4500894f1f223d8c6e083d90cea3fec47988c69fab0d041fd88cd11a623e47ea8dc110ce19d433b88c718633d8c15d8c3112613f561a08a0513fe24d46118ffb07b1021e1a083fb0cda370450289ff126a308c23a83d907ae21dc43c805f05de1a14347868d1fce18a431b8639010e2a945368afd15f6233447c861f1ff613cc1c98b0310c21f2c3b58b06810f18a41778a05126a27044ff834107f63fdc1c983970742021c5508a6914562e6c106886106ce1d2406a85e71fa9021e0438b2320033ffc5a44ff785de24d41a08e311ec60d8c7fd82030bce23e44828c1b0efa0a5a7f3c66d1b8227fc23a88790d1a1a3c43b83fb0682308c1eb82ef07b228244dc8a05126a26545008c7111c63f9c5528a6d119a2e6c47c814d01ba0d9c2fc81e91f993f9e4ca88e310f21a34347868510ee0bbc02f893506823f9c1cb83a1074a40045508a691fed40066d088e3200229d455688cd11f20534802c20d200703741b3500191c63ff47ff8abd1fef23345cd88f91fed3ffe3248f6e9ffb29f47e38a849fcf265447188790d1e1a1443b82ef00be24d41a08e311f223d8c1b18ffb0406036c47b88f91fce3fa460d8649052e31543108f97020e29d44554ffb86823e441b18ff981aa05327fbc14d01ba32be1b385f904063f32471c5df01aa17e2409c341083a10dc21984350846204c5638b0116562d341d88caf074a2ba47e38b670bb6238c3148f5910c21dac3b2838916fe2dec10e86f5079a3fd64e788de91c72d9c2ed8ae9169a2cac1d88ac5149e2a341a083fb041a3fd433486750cee3fdc502893519aa24141b386fb0df2035445388e3173603dc348860e9fef2ba45a683b1158e29445628a4f151a219c69387b316fa231c469858507160e2472880ff0d7a19742a98041047e005a7fac20d0682370450289c1132a24147d886f516b62dec7f8c6511fc71d944304caf969a0ec4580834107f632bc314886115262dfc3b5875f16b62dec7eec6f51af532be5a68b0106820fec6578ae901b60d8c49889390e4a31245058dc110ce19d433b8fdd0bb623ec38585fa9fbb0fec1a08363127223bc5a683b1158a293c54987b316fe2f0c47f81cd19ce2d6c67a8cd78ed62182657cb01158e2b145278a8d07f629ec4988725196211d45058dc110ce19d433b87b3118e234c7e38b670bb6321e3488c8692931a4466b8cbc9027)))) (q (q (q (ReplayFast.packedGroup 6 0xf40038039001200dc01d8a69153229d433687a7041a1d641b38f7b04ce3e247b280dd0c2a0c5c2f98fe880cf40f450489b9205a27fc23a88751846281449a8917084610d4219843707f60d042c6806300ce08241fb866d203a035431586371cae021c45988d712b6047c4c788c512221b3c0a6804d0b7e0f743e58317102a0a4c11882669caf1f443ee8b3115de2d845b68fbd1709163681e8a09137240b44ff847506820fec50289350cda401443a834107f624d481b8423086a10dc72b820d06ce03542f389051fa623fc04381c90b1a1b3a72bce5712b61b32816c66d205941061fd8341074a40f481fca05126a343281ec66d1b8138163ee84db1c0a32f281dca0118a940e618b87af103940de013802906cd40b605480a50d9d40ae6e08da30d9540960548f22a04732c44bc425587460952810c4d30c56407e2ed860c9fcb1d9463641099f1e04241c54fd78c8a2e927e5c3a504ba3d8c5e14f6d884621e23d2c59b0bad0fde1a083f70f49347668e865c9be7036c6f94f398d9a1b2c0c981c90b723ce27aac5bb1b0a05c43684f478f8a2dfa273c51909ce3e2a79fc0490a2d34760d8866492b707244668900929708fc1c448e580921464273851a87ab00f401b8f4715010f4e2198f6f16550ea61a0836307b20f5c06a819d07a90dd65628a4f151a072c53b42c99eca2d9a12fc56d178509761a083f91a3909561a08ee683ef0a3c3c841c39e463db20bcc3fd10ce0aec1eb4087886e10d45cd4065810e019458f41238f66287207dc3471ea903a6211903480cb2c5458b866d15e603a412a8639073e2c2c0328a131422285c4e08995140226e443488651f9640b41f883fd07fe407a032caf301d209541cf8b0b074e2c3c58b8639072619b45548a7114660ea45028a071412282c4e0899513723eac07d805f10ee21e458986850d1e0dd48118b9b11a63cfc4c5806501b2070c2fc85ff0da6211c7e684c5040a16fc3ac87a70e3103ee33686391f5626544e083a7161e0e4c5548a711466107421b8435173603ec7eb86cd07fa06ec091820b0f66127c2fc830d1f9a0a4c16440fb94e210dc554843511ae23945cd88ed132a27041cf8b0b074e2c3c31c866d14661a143448b13204a40841ff80d9038617e40bc884710963f341e980fb024a097c12e81f687532bcc0748255073e2c2c58b86391f9640b443c425581d20e4c58b866d155228cc5798adb07522c2c1cd82551426284450b89c1132a335450089b910d221941fe83ff12962c4c344862b0bb6394c30786cd0ad603d479d494b8cda19244308cc920562c7431b876b162109560748af3162e0ea45858433068e2b6c1c9866d00be21dc43c8b130d0a1924310886101ce252c50289c1132a25041c18255044e2c643b28b110c6e3ec24a5c86910ca0ff41ff895a87532b6c3368aa914660dac7f2902714222804434886518ea0ff41ff83a90f622f0c4a5502780be21e458986851ffd3f9633683c3083a10dc21a84231f9627fc504847513723f92409c83b0f1e12f62b785d281d32c5c3368aa914e228cc5798813097a28144ff8a0b140227044ca88ed128211d445e805f10ee21e464d8b130d0a1a3c8148adb0c7240d4587902716160d1c1be8f2b18aa3afc074821f0c8a2e6c46b8fcd11562c4425c85f6a04f2c5c31c8b130d1e1a143368aa914e22bcc1b583b106ea235c4729023204e3cfe58b868f0cda2bcc4ad8f3ea06b0fd4819c1c708f93cfe5548a7114663cfc1bac3b10f820b843ef87d316322c743af88610e7a288c30d8375206140a67ff864916160d1c62a44bd962e2bcc409866d155229c4519886910ca0fc41fe83ff205218e425e88791426285c4e08995128226e436686cb0ace231c80f8b0b068e0df4795811b043e3de42fc501f94662aa433686cb0ace2f0c4c686cd037631d45878a710762126c225844d20621614664901f0b7d40c655580150032005c4ed44bd962e2bcc81486390cda21a41ff83fd10ca204c5548a7114661a3c346902d16160d1c4ad8877142626544a0837d1e5603a410f82230979256e58b868916261a343478799155229c4519895b205f2e6c3d88bc2a05b2c5c3448b130d1a1a3c3368c75161e21943cc886907fe0ff45548a7114660ec43d88bc31736256c43b8a1313822654815caa914e228cc664901f163a2c443228cd692b71f043ef87db0fa62c6458d8b1d0ebe256a814c66d18ea2c3c56d83bd205218a431b8b1110c233243b58b1ca0532b6c336886907fe0ff463a886510262aa4519902916261a242ed805f1426285c4ca8cd51372394c30786cd0ad622c44808193039140a663a8b0f077a21a41ff83fd10ca2aa45388aab14662bcc7e38649161621841a38cc918aa2c744df8c370ed6407c58848138cda2aa45388af30786107421b8433086a108c5858b0f07623f2c5028a0713fe282450589c1132a23b448b847513723f9431c8fab11ae234c488898b20521b3443a86cb0376126c24f83f1061a3f5c033820b0f663ec416485bf05261d643e588129faf19b431c86cd038629c45548fab1fae2e6a814ca71086a10dc55488d711ca18e42118b0f08662c2c33686850d122c4c8129021204f0ffc06c81c302f203ec0935025876219b4811c20b0f663ec458886450c3e21842798749181e2c62810ca7115522e6c3368fd79466) (ReplayFast.packedGroup 6 0x36c1d28341132a23b449a89050bf604a41b2825d1ec6130425480eb11e509661d08258a0232a6c24f849903b210641678bca9bb708346ed4c3d987a17ea801c8751abe1f2c5c14fe797c6237a7dac037007608341344f678152029c4114f55886a37863e9887693cb08347da46d593ca02b405886d50de535e60ed86431af1279605680b10de1239601e80390c211eee37e89688ce316f4318c069131d0fe61a083f920050c5e26387a91f11096621182591eae21e212cc3f31ecd042606d85fa80cb01940038b1f15e62c5c084889b161e108c12c86850d122c4c3368c751416280445e831715b63ffc814839b1615096644d8b0f08462c5c12c887889cf1cac423860c862f0e9c0744259942228043368c748213001c58f8aa914e228cc58b8af300ca228458e81090d0a1a3c346868916260c5c588875d0b7618c433888d31166139c4bb8a05140e27fc500894112fa377c23a88770f821f143e58b1b1632239456d902720521924585861f0c420d1c27c84fb01ce041408083832062276c12c82a50f762092472c63d11c919c63e983111bc118c62dd875d0d122c4c346868f0d0a2aa45388a33086610d458588d31ffe2b6c31e804909ce28144be851909a6214430f44e7a002139c46386710f5a2192273c67307fe21a218bc6450c3e188426984f309de13ac58c87cb1fce10742198b0b0762043c08690311296276a084c0651142001c58f8317163a21e450b89b9162e04242dd86370cda1b2a18bc007163e2bcc58b806511422c7408485bb0eba0c5c4f28874862f001c58f8433161610d421b841d15e62c5c03288a1163a04242dd875d155229c43e587d1116625dc18b8b131eaa2b6c31e80490c62139c5024f5587623d92318d001086a29c455484370fa2234c519863d203625f480243178fa216ec3ae8aa914e228cc3189011140e28246ef89b91eaa16d47a687af062e2092808ca7115521f445199001199219c4808501ba0021f442dd875d155229c45198f8b1992130c808c6731e9940164da816f0b6a231a800c3fd19731ebc43341099622042465c4e2599aa26547128f949a8b0f343d38d45181d3fee25b8e52821310742198b0b0762042443a8a11140219b46644109955628d43e087cb16321d9439f873d0486091427684f10212010a7fbcda310c93d8646988d7125224447b08fe986420b041fe88669bc3378443b44e792fa139a7f3c877142635f44fd4fbd874e071c2404e57896215c4265404d884640ca003c0650682001c52f8a9d15aa2c241fd8e5707420e945aa889b171a08343ac87a710ce281450389c1122e24d46ef8cdd1f121c641b38b870df21bec26284c7102a037406a8b63118622ac3b2804d119640e418b87c100c2099a72bcb091fde2e026f1d00d1b8132be26e8512918b23144654c458c1a1c0e811851286eb1c0c45540878dea2e1a003c065000e2c04043889b06ea2d32043c00707f62c045628a8d06822dfc04388cd10f2326c43b86c513fe308c1ec819d0a8123361fd877994220f4e5008e7883eb07d43bc42c9926a0d8a043c065000e22845bf8b0108662cac1d882c90d0a31145748de3140a32bc1e98935010e2d9a1e9c64907a5021e5468a4f158a021c1fd8341119932be3428cae9bc71a142198b2b07f62b145278a8d1b82219c33a86770f5e3d34657cfff0d222d9a622c3a515250b260038433165610741fd8b01158a293c54683410756070c57486c5140a27fc23a88750fa2021c1648a4f151a23362ed8905102b08347f38fd28d8b0fec73c43ab87f624c43928475141621d46e088670fa219d433b87af1e99001e1a0806507f6001c5528a6d0cda370450289ff1412265449a8cd5184611d44dc83ab07b20f5c43c805f193621dc0ce82ef0d0a2bf45cd811f1ff61b14583889b15f209541ca8ad91ffe2bd2362caff0f8205143e58b031fca19843338afb0ae61a0c31b816511c605321d5c341086e10cc21a842315ea2be444d8b070d8a1a143448afd1ffe2b6406d863907560d8a362c8751b0e1f043e58afb16063f943b28afd20421cf22f3c5db1bc51636500893e846316ec57d400780ca001c1fd83412082406c342868f0d1a1a243368dc1140a27fc500894108ea21dc2c6854115422af41188649072e31522c6c039007629a454283831ffe29d22a0c34113fe308c1eb82ef07b2281449a9037011623345cd892511f23fdc2ef8fcd029a080c80143f7940240f2149cc451b810a464678291124a4042003c3fb0682107421b84350846001c7848a3f156a29f43368dc1140a27fc5048995126a11d44dc81c315c20a4c7d58087195e4074342868920010a4e1db862b1eca2d220e1c3a51a19001e219889b000e1a1434490410cda08c40e18a6914ea3ffc542423195422ab47ff8abc838710cc342868904120d041fd8dc1140a24d481b89ff1846281c6ef899510e61a3421a8437010e235c08f8f8d01aa03740a683dd03861ebc18b829310423f3445586c5120a12a42fb41c3868237044ff8c2307f610dc06e868d010e047c06a814d07ba10d44668901140a24d481b8a091372281c4ec84230a82070c0fa85e7120908265988aef1ffe2db2033cc4506c5001e21990411f36001a004cfe51509001e81e89ff08ea0d041fd8a05126a40dc50489b919aa245c4ca89c1086a10cc21b841d00ce)) (q (ReplayFast.packedGroup 6 0x19c25dbc9c1126a1c644d0c84906c124ae0d581dc921b11641f348f79fce1c5a466cac7002e00544f746c38cc2199c0c6857300f9182637d8343120916de20283a306d21de4271c207176d12961e68877043a37921abc40b0f66219a18ec6fb068625a212cc7a70dea1d2c3e5831d10ea09643958c2d1c16272c6be802b0ad226fc50089e3181e219c7b3881b02ee0b0c03488d50d86263c26285bc84b31f2c18e8877119a21d43a586f50f4e00f412c85930b6e278c4f089c11afa2804607871700060f344328867094a15a40bb82c3102a23dc4b984e30c120d5a47bc1e7114e177c1abc90506ae2aa240ac03d102916de3e5831d10ea164c12c803d10ee23340d1874b0dea1e9c7b3881b11a622cc4c589770b6e1c5c5f18a0710ca159436185bc8b6f164c252856309c61a242de431d8f961d2c37a87a71426284450a89c11afa28046ef8c0f0e2e000c1e68d4510ca219c7b3881d0586079c2b482e502ee2f0c467892b121a0c745d3821084b31f2c3a586f50f4e096443a8a13142a27046ef8ed90e2d09663e5874b04b23d9c4f189c11bf9096634284dd0f961d2c3d388f7103620742db85af0b76000c5278a47137a2f8c23a8a0710ee219443384710cd228fc320825891ef00f43e5874b0dea1e9c4f189e113be27045008475181e1c5c001886510ce21dc16184c302ee233440acbc3102916de01e87cb0e961bd43d3881b103a16dc2848717137a2f8c23a8a0710ee219443388cd102a05dc15f8bc2919b1f2c3a587a705e20b9c1e689c9103923260d68110902b164c0d18b9a8faf0df4178837e8f5f08f41da82888ef3033c1a2836281af10141d1893513820da41b080d7019e21241a187190e361ec43d984bb17711dde37e8bc08e4f005c00c80408be7076c0a145418fc61cfa288ca051b81142e05480a30a362ae21fcc1db075e050a0b5c06500122c1c0b58a6d154a0fec1a088cd10f23d5443b8c9b0f8a1b1450289ff126a308c1eb83d9033a2e6c08f892104c20d9c1fc8ff884c307a415b829682d72c1c5368a2f154a0fec1a083c3083a10cc2118af515f205ac314864f0c82192c56c8afd15f6036c2ed826110e61a448198a05140e265449a8ddf1a3217ec1b3902d0f5e0af47398511104109862ed80db040640cc50289951f6d080e3e884d91bad05ae44e83b1160e28c455388610e920e2410e87a710ce28144e08d7d079a2c0c3b282450e6e2bec26287170dee4044582400980ca05ac1018261001112a662389fe80130fec1a084a9001202a405387590f4e39c441244a9a06e1c943d38a0b10cd00261fd8341041a1d643d38867140a27fc4e0893519aa308c23a8c0f0e3e1c641b383d91eaa21dc64d84c50be617b40ce87c1075600f401c8a911502184400443ab902a2e6a130c16b10e6080c1fd83410d822a4c3628a05140e27fc4e089351bbe11d481b820d0eb21e9c1fc8f67062e40e41308f8917862354262898d0b79096644e86e8840705ac54c8a5b15a209641d5864f15de0e9410143ab95a2296c54c868507f6080c1d083a516a62bbc44e81db0dda4074334861f1b822db44ff86930d221502101c3fb06820eac50289ff126a308c23a8c1906c63d8c1eb83d910ee326c10180d5033a0bbc46b808b115624947d443ab87f60d046e088670cea19dc6188bc314f624c4611847507ae0f6443b8c9b033a0bbc5cd429192a2284c3bb425995a2296c54c816b07f60d043608437086a108c46486290c9e19043258aef16da2d840e180db0d2212a449c88d3140a23bc47e8dc119ce19dc0e6416b87f60d0412c86290c9e1904325850b0e4e0eac43c8a13142224d466a8a01129e40dc6e0886720020f5c1ec87ad0f3a05ac45888f905220e944d08ae487570d041fd872715260e945348a2b15ca0eac5714727814a2a846108ab88003009c01280010fae23dc515450b87f60d0454c8a5b15a22bbc5b68b61074a070c06d85db0952012449b8931127223ec5028a13123232c462488791de621d430685fb086e10d421187270b2a142c7b0425987f638cc12c877885230d041fd8c19040605ac81b829084b338cc3628a071bbe096405480a70eb23e363d3882484b338cc3628a0519aa270454983a5086609647c6803d14c600e453e8a8914ea29a444e820d0eb21e9c38c8ffd108e18527c6c6c513fe11d443a87d106820fec5028935206e270421a8437173608343ac87a7102a1c62719c3fb0682296c5688ad3119221e45098a11126a3354500894f1b82219c0bc83d902d615b445888f91fd60e841d2839716a62bbc598889d16ee405c1068fc706ce2db42f88f9491932b4452d841d086610d42118b3116a60ec444e88610e920e2410e88c9074a2bbc0ed849f09360be416a8336919308341fd8a7b126e1c9448c8a0b04ca370443382c11fd219dc33a88c89843036c0e18c2119cd150623a854110ed2f4e7cb870517a5098640d826110411dde1eb877710ed268680b8f948757176c1d58a1314223354500860d09b240ca1d5c3ab0bb610cc43a87d11f1a40cc06a8a051c6626823bcc77910f140ce6e0900120593e361fd83411f1940b633b86751e99254e4a98a0aa053312449350278dee2412811c3a31a1940862cc85d4a03b22740ed83bd0dda1bc443085790a46166c2ea501b8a3a12bc26548f38eb2376a254c0490bb6) (ReplayFast.packedGroup 6 0x41da1bbc89b19ad002651c8011001e004c00489db067e2554530846f0732036c2f48a551f5a269448089e70eca0ddc3cc87a70f3e29744f587e3219e1e42480c20d0eb630f21bbc33f0732036c106836512622ed48618935140a24e44778475144e287c01190d506ae434c4328223081a19b433a88b1178624045cd81cd06ee326a7d6c0db07320cfc5138a1f005a004c0088023001e00c41dd87670512424410e80210f4e434c206840b21aa0d9410390d710ca28144ca8fad0bf1435e5138a1f004619b433a8a51118e22747bc88610c82192c5248a4501e213146e950d5802600440078931126a2ed4502837f10ca039c078866d13ea29444c286411915434e03388668bd3096452e85e914620eec84dc76d212117a612c8a5d0dea036c1cc833f006600b40098011001e0834113874f19ba305c60883650f661ec426989e7126e24c449c89350ed6273c5da88fb137214e4396837b0bd2176c67a87dd213543463e28c06a19f0a9c3f190cd848e1cfa865c2470e8d432621d837d034221e2863c7b11f1215a443250c5881632e2861c43b01da0df2860c033005a174431f853ca17f13545ce50738dea38da831c3bd0be5382e0098011001e1904327864b149226ec5228075898a3ea2004ca3d12aa28e403a8a3520c60fec5308433068e004c008800f001219043278a49137603c406d8e0a801322748318a6108660d1c0098011001e41cc1dd89a50012004c008800f077626941de89bb20c60d1c42b8a7b12622ed41be837b01ce03c410e822713ea29543108a230e7e1a943f7809ea0e70fec430905114c2004c008800f20e600822f9c02f005a17ca831c02f005a0e4c1cc8a2d1f27193c2f9407592aa298451e8a390026004400789db001e004c0088a51130a0fec81e8433068e01c403a89ff08ea308c77983d90d0a0514341866092ab004c008800f12aa418c7c950bd920a35ba7c9cf931126221a2c8c591094f129c2a1506388a2114c831809e92ab3e4c4aa50bb89121bb285ccd11135911063458440a0cb03d4307495591262212207c8b112aa103a7c9d0651f2542be0ae90af0ccd42d60ae8660a15f1e341f7508f89ba397a832c45300260044007889320c92f063ac8bc09b071d4c6c14f9394723e4c3f9845110020c1c3fe8a59215e423c3e08013001e00444d68021216a28e2857d05b0026004400785db215d42de22488889f27027c00785a50b5601c444988891f2611240b050b58f361d2c37e802d0062360c482896911ee28c44f189cb07761cac1448771050629141868509103d423e19f8a349f27004c008800f211d360e3e186fd1b053aee17e8336884310847c94437886e3aea859c6890d9915962b185651acd42c6858847d02e205b46ab50b182ee05cc6ab50afa08627d2856c3131d7e2072101c691040542ae193830aa1530c342d78824a043076c37686ef0c9a4082853c801013d429611c844b071d426e5138a1f004621cc17a816f21361b32851c2a70f21428600780110026261284fcc9b115d4276214837aa0cb4194444470b94021c2c43245e9908e289c50f80230cea19dc2f487170e361ecc1028d2a8e1730dc4b4870b0bed426e0ca8bc4a12300b40189090a133174429e50978d52027a84ac90313e9424e07381bb02714246199828ca11f199c4c2508d8fe61fc404f4dcf8e7a1d0c3f7824692871bd41138f2b127e250c4df891912fe273c38b826b0a361cb43cc830d0b5e373a845c071005e00b40a1813f020a078218bc20d144e287c011831720f63042844c6f90df6228a364c20d0d920d92843c073005a00c4144828d05f20ce261ec4c518220d944238c3c9b2b004c008800f0ebe1db44d68d951349421618d8264a1071d240098011001e227444888991482298401082590f4e2e9c52a8a050ece42066eb89a4920700bc0168902a0e341c4010507f8d3219844648c8aa0fb1ecc83dc6f90df62ee283ccddf1a8141ce839816a94df0c6c53750778eca295283ac927125e397a839c76720e309644d6506f89ba36726b0c5db0c5e036c6b08d70a0db08343ac831b176e258c23d506b828604fc0d381e08f4b00cc01680750a721e9429e50698c56071c45a8d18a0cf13141068e2ea0cb1acc4c250638d622612830c73f0e8e417e3b284fca0bb112482dc893111141667fb8d84a0af1cbc0778220a0ab06bc33350538f4e0082828c0130022003c3af876d0ed626b44d28fdd1489413e06e904d898e12fc5dc504b91f627fa824c62b0bb635c45ed8d16a08f00bc01681d3020604e2822c1af08c5410e3568984a08306ac0f050398d123bea81bc7b3080e21ba6e8c20f1ba125ce4b984e4a06701e403b87bca05b18446f7872ea03b089c07884dd0eaa012472f89a3134e2464478894704d604ac2398380a0231dac29e4ffd89be13845ce4ff9928e21327f5c93f1fd3176c31780db186e17ea084c5db0c5e04226e9c37f1ba617ea7d4c5db0c5e036c4cc85fa9ec7174429d4f61895e141276cc5d10de539c64e5872c9c6718bc68c4e0b86fa2f565ea893e9c0f0fa416783ee887f0cfc3a586f519ba280c11389bd080a304c5da872d06fe0dec0cf843e9bcb0fd45264dd7880a0e841068bb69a8b10a419f8e07174d311e3ac86f70f8a1c5c618ce19184326fc4f04bc18dee3f9c6ed467190ce219420484070aca))) (q (q (ReplayFast.packedGroup 6 0x39c09c81e1034a06ec079837b084e29442ed8651148a18a469c8689144e287c00980110046003c303887b130e3afc1f4904307e2258c49a8cd506c2436430681e7217d34e669c81a91faa28b4016802f0366433a69cc009043e0de47ea8a2d00e200bc016800f03c242e20f8c379043e3f545168009005e00b40098011001e07c44c38d392116117485cc117219d422e004821f001e004c00881f1130e34e47ea8a2d005e00b486790b9001e004c00881f1130e00240d6908aa17343044a2892f0012087c0078013002207c44c38d3906f229247ea8a2d005e00b408b813b027218a4328885f148a221c44485db1e3e1a1485c50c18012087c0078013002207c44c38d391faa28b4017802d2182433e09d8859027143061bc8a49001201cc038841b219d34e6039807103c206a40d28d38844728e410f8fd5145a0cfc0048a41072a01c4017802d06fa039c111813aa13f10041b082bd857a11ea3a2c23b0e890fde06a80c2844706ec0f081a9034a410a0f8ca390012290420f8379043e29447ea8a2d067e0e54017802d0026004400781f1213e0efc4d2866d1c1a088c07390d71a3507c610f8a5103e20fdc49f41f19faa28b41bc8a490012290410f8a510ca2291451c841f067e0e54795837d01e618ac2ed83f3144e287c011866d1b8228144ff8a0b132a24d44828c23117a42c46b38e3103e20f5c26084b9214f0adc5dc43799faa28b43248378a11701cc0388d38a08700245208a39072a004c008800f08fa346c1f890c086f300247ea8a2d043e0de40828071005a00bc09d90410c413e5e3368d0e86f300245208a3906f22984214821f00e207847ea8a2d067e0e54017802d0c9204ec0738ee906f90de60098011001e410c1bc4d3988360fa2514c2a707dd2316462804a86f3002410f807103c23f545168073083628a43248009043e3f54516802f005a422c09d80e700122904202821f14a23f545168a390026004400783bf134a19b4687833f072a28145058935128222f41b08d3906f13c7e3ff90a6945300245208a3900e6004c008800f083a107c4c383e721aa223210fc00f0026004410f89f51e3e29843518fd5145a190c51489851916187c0828891110a2fec6544f1f801229040078011002610147ea8a2d043e27d43218a39067e0e545138a1f005e00b42148ee906fa039c09d81bb08fa258c4af893508ea0d8c43b8c9b219202d407c4ee9880a289c50f8023127e2504500836f12c6284c5d38d0f06c2330423e887910ee326c162856d02e20ba40cb8bc4979b0bfc3c84a73922208ba4eec2a70f2d1f86184846a87570a9c5e6421f843e2984448800900e601c420d83ab0012290451c807100260044007841d083e261c44483e90d3a3c7a1d5c0091482101410f8a611122004c008800f1faa28b4300864f213e0efc4d28a39067e0e54017802d044611f40dd813b01ce3ba470686690dd9088e2028963126a29ca10fc223002600440078fd5145a1804327909f077e26942ed8a39067e0024520839500e601c4214841b084a326c73083ab043e0dea1d5ca27143e1014011893f06de0eac4b4421f802600440078fd5145a180484f83bf134a28e4113821f144e287c0048a410852109464d8e61011627745cd8877080a0cfc1ca802f005a008c1be90cf01e604ec45381bb08fa258c4b08f9714022ea43f04425880a10a419f839514262864187c935128222f41b0837b04a63302111c0130022003c7ea8a2d0c02193c84f83bf134a28e419f800914820e54212830f04460dec4a089631981436e15683ec884f0cfc1ca842701ea0df286cc69109b2183286bc1bb0275346e1ca841f1a354356181809f0ff60ab2867ca390c020cfc0048a41072a004c008800f01ce045c0d6837d0366107c860c3e9130d4266019802d0ede426284fc02f005a003c09f8143034e045a83fc4bf115541de84f88789fab28e419f800914820e547ea8a5120c7101406d866d06c624d4807ca051a1d14362ed862f01b63ea41b18931127232c4477850c9333036c31789991a313f5651c8fd5149203c419f800914820e5420280db0c5e382c6b083630d0a24c449c8bb5189223bc1be8d19024e10a433481bb14c222443764fd58232004c008800f0c823f54334907f13093f560048a41080a28e419f839501b60d8c49c8935189228140098011001e25544f38df914ba3eb63b590c09bf31e9c43749558c7637e2364c0db0d9100264aa8a61001218a47ea8a490c5618bc7d64fd58026003c0088fd513ce18a4019802d0bd226ec31c8a511fe614e486084f320e13fce0098011001e1dac3b290709fab18a431b863b1f5b29448318a2c9ce319043104d29825234a41bf4c3d844e39c2004c011001e004c4ed895514c228e419f846f144e287c0118009137a27144e38be3137e11d462489b90e4a281c61e89a5072e08341b2836101ba036c2058a2d0bd229142628cd714a219b475e8e5310ca3f544fa8439201d30f60098011001e0eec84d80210f4e09644328a550cda3eb45288cd714590026008800f0026276c4aa8a611472002451683bd0bd229142628c3d1462426c01087a70eae1c5c4238e1f0cda294466bc64f20c530f6262833f144e287c0118397041a1d6c60889011f121bec37c80dd01aa3fca2f4c3bd00260044007865120c60ddc01087a504b2) (ReplayFast.packedGroup 6 0x26444cb899b132a32c44bf8725140a43641b48d0f174e2ea41ab87130cea19dc03485b7131e1354321c5c10a2500be2628011001e004c4ed8405005e00b4430874918ca29746ca90510ebe26f44e2884b135a32c462485fb01b628b4252813f0c863ba2632c0130022003c12c87a71752295450290ed2101240e008800f0026276c202889103e228f41a08e0b10c241440108a93175228c450290ed138226b46fe910083e3002422c88870712222418381f0825f0044007801313b60024520802f005a1b044818a61208e28b42528c650ca204bc5248a450272131408184050cda394c4ca8a051bf2370452e8987111e42346df504792062984008800f0026276c0048a41000e036c0e390470716039c09388eb186e29663368a58a0b73bac44450478012107422c825514793196038802f005a41aa481c011001e004c4ed8a41000e19b46878a051412265466a89b9120627d425289bb14b3418c4258d16920700bc01686891a321a5436690931459198e0738c64879b10b45e2412f801201c409781e103520e2a13bc89304b22982003c663140a27fc66a8d7d08ea09dc1e690f319ae001a1e6c3930026004400783cd21ea2984518905b21da1dc44d690ef1489001e1c9800921e6113c00344a59206002213bc011001e004c1c98663140a276c00489ff08ea35f466a89bb074a0e8c51889f321da426c13b89ad004212945304663872600240098011001e276c33189cb1422411c5308a5913760e941d18a3113e643b484d89ad004212963e584a494b3411c53086631422272c4cf83930012004c008800f079a10748798cd714a2017c4fa89038c92240a003c009088628f45288011001e004c4ed8a59000d43ce008800f00260e4c4ed800900e200bc0168a41074228c487f90f2879b004400780130726276c004838b0712039c083821d14921a545288cd714820e8451890ed135a43dc1e6876d14b9411e331899f0022003c009839313b6411c52083a1074628c451690ed135a43f482d90ef22031dc44f350fd801201c4017802d08c243cc1c3813921fa04fa879c073005a00c414182890eda438a877c74d0dea00241c5838901ce041c10e8a490bb6137481650478cc6267c1c98009089e224c1c580e704ee041c8798a4884ef00241c9844f07120e2c4498011001e004c4ed807113760e94518823920b609dc24f81a70226077c04f86b51dda16a444546638022003c009839313b600243318a6121de27cc22788930716411c4dd83a5146244040da8888a08f00241c980110026003c87789f3089e0e2444990472202221c78fc0111e3e42e2881c009208e113c1c5889300e621840978887093e423475d510180120e4c0088013001e43bc4f9844f0712224c11c8889110e16ac04f50ef986e004400780130726276c1d083a3146228b4877908b10c23a743278649148a294452484c5212319b46b346638022003c009839313b60024038802f005a00c4848866314820e841d18a31145a43bc14490ff870e04e409f81a921fb193c0f04663a1220044007801313b6002403884430896113451e8161013e0fec6e08d270cd219b44f58a510cc62612848c011001e004c4ed9091134a0e841d2820d13e628b466b8a51186e26fc2f4866d1f622912848c00907260e241c580130022003c73590ef047226b484890fb84b20082848c011001e004c1c989db0012424452083a3145a040c04f8ba70f321e7c4f5898521f315443f3878ea1ef176c019802d0026004400786950c22294426984dd13ce192c29c505b872600241c580e720b62924879908b911e422a82dc00907260e2411c838b0022003c00989db020e043c4dd809f07461ad482d89f2a1eb0e4c004838b01ce0044007801313b60e841d289f3145a335c0838a5114921a54530889321e73e54878c685111143be009800f002243b44d689bf0eda1dc40108dfd148943b6004802d00621ebe3b387ae94b30024823807100260044007841d089e110c2258a6102c2027c02f887713ea26140838bc7071a296411e87d51359190e00480130022003c26984dd13ea041c3218622a1d7176c30850e98cba16ac3c750e78ff61ac444650e5832a065c43c50e385f60ce2413c88d104e2222870c10721bf190c64550dd88b2223286bc1dd0de1435604c8112a19f0c1412450c1838e036c09350bf825e044c32081dea1730c1c124509786361014739508b9126421a821c8671fab28044b04ee981ce18445244d39843a0e42689c249072128e644a844f110d0f2617883c883df07bc0f3836087930b9423d43798696177c4b44223816a2ee210fc1bb1a2507c6353909681eb18bc6b84009946a00245208a3903e2298421480f50792087c50c88bd0445087e51c83791492002452081f114c2087c4918a50879307c45308009148228e4214833f072a3ba207ac3791492087c52881f114c21a240048a41147210a47ea8a2d067e0e545138a1f005e00b4011862910b2194452285db1a7224fc4a28941186e0dbc49789b912c6284c8588f9521b216d484f887b01ce03d45e18139173606ec1e44d3994720cfc10f8fd5145a0024520885903e2298469c8429072a01c4017802d06fa039c09c81bb03c206948458a19117a410a845c009043e01c442c802f1faa28b40168a39067e0de45248a41072a07c4530842906fa)) (q (ReplayFast.packedGroup 6 0x24dc3058be312022912011c02f10b2036c00385e9041a013452a8013001e004426289e70eca008c4f08915006600b429e85af00c229742e88a5914a10186106804d14aa001c18d8759104609943e080608c171d94019802d09e6191429c4023944e008c61b836f06ca0da442584030bf6131c5e645e9946216de00483b5005d01360178009076a01322b5c401041e0da204fc6af0c4101c627f8626809b01c4528866d009a2924009800f0022002401783b71376276c06d800700e229442f48a41038e269404f88eb024e03ac07785db0e9e1bd44e5899f185e08345138a1f004641a4717860b097e08843974071805e00241db8013001e00444dd804d149226942f48a41000e276c06d809f12f60e144f3864b00e10e163a784dd098a3cfa038c0070bd229040098011001e26944ed89bb01b6027c4f0897b005e0134524874f0e420e14010831b00e216bc7c6407180e200cc01680130a7a14d442e85051e1a026c86b4385806600b446a9010839708343a786f5006600b40098011001e21642028369126e2f8c66e8c110f4e279c52e80738ba24042026c009000e17a4850807314c20134528869921c2004c00780111376269452089db0c82188430f80db01ce134c04f88eb139604a44fd804914ba3eb44f3404d80e6298400480130022003c4d285e9148200bc0038033005a01343e58a5d13b60edc4dd81c701b6027c47589b30b6e339c4f386450c423b0c808404d809a42841c286ab120617a4017800700120edc0e5438580e6298402680090026004400789a50e9e00bc003856b083a240c1c2862709a613bc72e8a45076e276c36489ba8ad7002400885e90e42001c2b5809d04920e4408381ca8ad71c842f480070396002400981071ede189c32384fe83970044007801313b600244d2874f14821bd44dd80db013e23ac4e585b71a721cb204fc20d137e0dbc66e901506d20d9416384030ad501ce850804d0012004c008800f134a17a45208721000e01cc22c86ad0f4a222444687c1211a3c7c0108391020e26ec4488a5112b2072c1f8890d0606027c87382ac92b325946ef87a71c31013685080130022003c4d2804d1469072e0098011001e26940e38a6508fa0c6c20e8a5d0f4a4234446404d947a001c3a785e9148229dc1b78013001e00441a086f507ea35ec4f38645001200bc1db89bb12c224dc4e78a27143e008c4ac8a61009a072a4acc0090dea1ab430f862109a60e144ac872a98df0fcc1a08a028ad7289c011856b179b12fc65788c68f4b00240088099021e344a2f4c02f07620022018c691197900be01780310bd229843d280110012113c1c48893179a1d941248307110d2f364498009089e0e2c007910310c2191482d47a5801200bc2f48a61089e0e2c018800f0ee2422c74e8e8d20b517a601785e90026004400790ed213641c22f4c031005e001c00480730026004400789a50bd200843d3825914aa3fcc4ed8a93130e110c656838901ce091419b8ee9113a29443d2866d0c8a21945248a0519aa1a5218bc317049117a6018802f0bd200c401780090026004400789bb179a261c65680e700260044007837713b6192c3228a51149219b434a8bdb1a312f36018802f000e004c008800f06ee276c325864506820fec5288a490cda26624c2c1610cc10c5e1838bcc806300c4522802f000e26145288011001e004c4ed8749098a31bc4d29047062e27146248cd78cda17da18bc4c50e92004c008800f1b2a365c7c4802101ba03543d5831698df2944008800f002643b484d89ad004216ec6fe84c50022003c00989db138a3124175851309ba27d425289bb01b631ba4c2c011001e004c4ed8a4519ae22744dd84c501b636fc4e289c718921c942ff85fb0cd2212c2ed8365130a27d410686990c8228c430f86e921da166c27f4dbf8026003c0088cd71376276c06d84c50e9236540108d97146243b46fe89ac9b2f08344808849182100c6522802f000e004c008800f13b600c44d2875b1b2e226c43084c51c2e294466b86411376292406d85db0bf630dc6df4e17805e365c262800f0022004c4ed8031134a08343ad80070cda411c70b8e2ea08f1d6c008800f0026276c42585db0d9227d42528a2c9c2f13143ad8007108e212438585f71b7f24544bd899717c636fa6cbc00f0022004c01789db006226941068007001201cc0108d9714aa2a4c4c38443195a0e2412283371dd22274528866d1c3e211c70b4ee980e2003c430849f034e42fa6cbc0130022003c4d289db00121c8413b8a9304b2261c5308443110e42e41c44031801200b40098011001e00c4876909b051a26b4010830d0e9a09dc3d382591bfa29844df844f13c2365a705c7d510ed36fe10680130022003c7c4871b202a1e6437b8a5513d61f8c7c2873f09a6087428982650b5e0c3441f44bb89761be438d4caf943e008c1a283431145240e004845708aa027a46ac5af0ba229142628cae8e2720e414645b78012004c008800f01ce041c86089ba89ab071c093412f91aa1702017c12f14a20044007801313b62904003890314c200bc44c90830042421c6328759134900be0038a41025e29444818a6100260044007802f13ce192c7f98860805f001c520812f14a2240c5308011001e004c4ed8405144e287c01184c5005e382c3278641109626ec52480db0bf6) (ReplayFast.packedGroup 6 0x2b2c26987670e7913662868ac70b7618ac3448a63014226444d889df12be25e485886d11516146c28981c1009613644608d7711a61f4c411450d8a1a193c6778ab7113a1b526ecc4091b4b19dc43444c18cea13042fb4cef815a14343278cef15ae1b7c05886eb0d0a023c0468091206201ac1db83bf155e2a9c6c9c42519b501ae05680ab00d6050c0a080c501c535de53180a1144a29461898a5099df2244286864f0da91e9605880af0fd6364a286c50d15ae35dc047808d01221e92286cd770daa02c405780ad0a1a2b4c36f86ef0d0a369443a87c110861d246778aa30c5e298c0508a250c961db43af8abb154e2b2c1c284dd09ce25e26d2ccef016202b46bb86df0dde1a142868ad30daa176c551862f1426335430684d30c962aec6888acb0ebe3e1445b450d901e33bc6bb86d50bb62a8c31780b1015a1b7c32586ef15761a146ec8acb21e62adc2ed862f015e02b4047808d012240c46d28aaf01e235c419f8399134e14344a383f11c062f826d2c091011e02348188871015e02b46b183b102d6369424f50f3954618bc2ed8abb0d0a37645658091011a023c81883a301b63c945578d6311aa2a9a6bbccef1546224444e8ad7156e35dc5578aab1e4b0e7406d8405067e2f548764d77913a2adc046808f01222a8c7928acb1ac62a9c81880db1aee226484c4d77974e281449a8d769e4b224456b88991e4926be45989af0d2d425606d836881df03bc349860e990f32c423a8c8699df02c4056808f011a024455f8cef0c824252877c3f510cd162e2c58597103543b62148be0a1b3154c32e50d785561e5a867c3a51f51430642184751ab942fe29f865ca12b425437550b99736079c45350a3841a40c223bc4771a8142860af83eca1371e7c38c50998f4e2b4a84ac6991585424e31885bea11b1e9c6854e1b8f3a386a845cfd508f934563ab8d14a10f057c33250839caa19b44f08a011b9942062dd84c51036308438b49939852264a839c66d20e136f605880af0f321e7c6de5071898a342a835c3971405416e26e84c50c1a1c5c82bc9bf133d1e9636f87a4a0a30d1c7fa5047822a032a7f9c0af015608741138aa707761db41454fbb9d2e091a7d6c11702753e3e05680ab011a3e360a18141018a045a79fc53b1ec214f2792c25915a53c7e199883c9e331e6c3bf4f1796422d147048b409e1f0e34867838a9bc30aa43ca4bc98f0e0b6c5e48a1e8f5b116c3fe888c85cf0b9c6f043ff90ca21a43d683ff118d139e6098cb109ce183430987dd108e17842f1905689cf304c65884e69ddf194c02985369dd33e6c7198b0a9d8f0c24236809b101134563cd8d149d8716040c6807c9cef05ec0b04e6d938224d44d0871a9c2f1d8c69bc23b0e7d255e3d88d3683a3226c4ab849b03a201f24abc89b0662126221ec3fb081610f44ab88c69b7f1adc6cac453111135a64008451110d34e65578017002a00644f842e990ee326c87282e9173534662e8889f0de5334e01580290e3d319639f8c650e7932be276804498cb13b4121804498871c344d04bf78c5603745308c911aad2f365518017003200544dd4bcb867e41ca5dcc33f072a0dea545c5b90cd61292530c1c50cde1b3252ec7c3163529565798b1916162c745878a4d1619294618c8bc48d871fd439e4007800e1b0a393c0070e4d29260038fba948b001c7c74a41800e3c6251ec0071e4902560038094946b001c7774a31800e3c5a049c007012501060038040812f001c04b4043800e010a516c0071e1d01160038044944f001c5454a1f800e39b24acc0071d8d24360038bf680fb001c03e4903800e2f2a480ca63014228942b5c0db038e072c2b5812d1f9e230c02747a5958602c40568d688c1706340c083ea887f0e5c21f45f382fe05822f4c7a7181d0b3616682aa8b6f060c24e44e3830e077a252c6890d951006202886e862b131c25f84e2852718442c9860e824f03bc3078197024d087e307821f024d08161058205177109de1d684431cd507c6003804300820cfc1a089f11c5a261a0e5c20706860d92009c3ad071d004606d88d4801f192c1bb40098eda2182003ca35000e18a40098011001e00241c981cb145a0c540f889e714a217cc52083a1146242643b890868397072c3178a4883970e4c31480130022003c25289bb062a07c41d283a313ce29445188e7713e5002600386290012004c008800f03e229440e58a3121da0ed44d6831513ce42643b88021210e09dc43041f18012004c008800f0c7218ac51689f5076e12920e5c0070c52004c008800f03960a4c430831513ce1dac7f9802114c22a4c0f88986862b18a400480130022003c31d862d212a28b2149c0130022003c44e88911132290453080210eb231920e5c0070012004c008800f076e0ec44dd8a410c7618bc06d89e713ea182c0e589ac805f0a4c60c4007801200bc00383b7145901863fc90a2809b1fd44434007800e28d2019c1ad022500b63ac8dd680471d8c6524007805e00240098011001e001c1d889f2800f036c0268a55000e00cc01680130022003c01184010ad624dc1b78ddf123225842db89a5062a1e9453288d514a2279c32587650a7a16bc2e880610041008e06d80070bd208346698007009a295406d85e90f4a008c2fd48d58eb613146218d968f4b08340098011001e212c2ed836513ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3054078833f06fe2f746354695815a2b5c0368abb0f4a2b4c6c68abf0d2a298c1d2820d0eb21b54424833f0e322abc4e38dc5123a421455b46d58bb61434563866d187d01be0368abb016202ac0378765116e130e6d0853c81430cfc1bf406d94c61b7c0568ad70a1a2b1c036806f0a0e33bc6cf8ad30daa2adc0508aa70ece1efc2618acf0dee25c6262891b8cda4232261c08f00da024403787f50f221e3c39f873d096608dc7e484fd12e215540af8c988143143456381c70b7618f40508a25074e012418d826d04d6246c48c891711de0bac4b289e3025a3e2c28c8a651f7a2094411817309860b1c17a88148dab367c5698cef14c602b456b8dc5155e305436a8aa700922acc36a8aa7015a2b5c449808f011a02440268acf206208344ba8dda95671b5455380ad15ae37145578c1514c610742248ab31c0638d236ac0af015601b43b383bb0daa08641464e3594f62aaa701c931176a3caa6cfc0ad0f4a2b5a677c0ad15ae1d5c56987a5911e1e92531c0ad15ae08745318abb19de1d243ab8e350e7d33be10e8cef0e7e1d7c6cf4de98df6079c38c4d9f95a6367c4f1850d158e298c55d85bb043a33bc3a384d30e7e18f43b38aa7009214644bd89bf0d2a087439f8767154e14345638abb0b7620941298fa49b3f14345638a63157616ec10e8cef0e8e134c39f863d12fa14640248d9e99df02b456b8a631576143456387c10fd61fd45698acf0b761bdc3cd881b19de278a6d8c01f09f933be4e08d1498d7134c2798611157d30561cc8aaa94c708740568ad7016202ac03787650e7e1d0c3fa84ed099e22dc29e45b986fe31ac13440ed867e3b52056c0ed156e14345638a63014202b456586950cda219450289ff141227044ca8475137216e455d8d8d157e1a24315805f1a96355c3668fab08820bd47128f308b73143456380af015618dc26285f7108e1c7438b82010e921d6c55383bb051902b62dc80ed156e1434563808f011a024412c866d15a6226c056839307620eec1de9031155e2a9c551833f041a3fcc3a78d8b182a2732056c0af015a127c250841d12bf0fc440bcdab10ed16e637a80ed156e143456380b1015e1f043e58ad31136210442187990e921dac8398aba81db02c405780ed12be1f0440b8d6315961f2c569876d0b72210a4efc66d10c9205e5538cef157e257c05880ab00de205c56587cb15a6277c55d86450ed640446d0c53b14b312bc26749df8a1a2b1c4af8817159619b43e58ad30dea03b46778abf13be1f0405880af20e21e64420884f107d205e076836b19de368455f89df12be29643e0850d158e3f9455d8049098a205c7c585170b76134c56989b78ebe1cf240bc81712f509b63ad8049074e071c18d85bb0da226d44db891712fa377c1368f8b0e2a3502677c50d158e33bc5518689011e023404890310cda41a26bbcff70d99205e500881699df03b44af8a590f8214345638cef159635dc56985db0d2a19b469f8e1f09a62aec3b2873c9aef143456380b1015e1d7c41f873d0f32134c69fc6890bb619b43068eab10c933be2868ac70d1218044af80b10156024439087cb15a619b445d8abb0ca21dac545d0111ec214ea52cc50d158e18ac1b5850d158e18e46d04a0f880e2f0a2d8c68d0b61277e3a4806d13be2b2c3a78aa7076a34fc36a821893bf358c6c68aa70eb62aea4e6c6f50e59257e076836b12bd264e10d81fe92bf1434563808f011a024440b9031140a27fc4ca84751a963684485c3a314b124061db8112902f1434563808f011a02447cb90308d2b1e9c569875f1bd11206315869488ef1eac463440388521bd43a7822718521cb2076caaf08062a9c1cd84290a1a2b1c05880af011e0234048881709021e9c3cf8ad3159e11dc41f88410e92216c36f875f10ba1dac5658abb0dea089c48087dd0fbe03b4509892319b62b0c55f86850cba136430f40ed8852298c05680ab014228944a08d7d213a0e0439783490696039c26b814111562a8c07688d692031d7c4c98aca90331f146d88e1889032abc2018481154d205e5578403154e1e64240caab0736083419f84051b6a2e9a23bc7c10fc621dc5658a130dea1d3c11389cc88072abc05880af08062b4c24087c10eda20fc3cc8aab085211dc5028ba68dab02bc055828d03f20a2a2dcc0af015601b4429828d051607e410c44d9896613fa240caaf085221dc2018ad30eda2abc2148a13155611de4a08935015e02ac1ca833f17720874143828b04020efc6c58aa2880711dc2018aa3077e1924035440388ee2abc214850d158e298c050808f011a28940488639038e0e7426c86850d1a1a3c56185b912c626d423e8481057e0c4c5cd8f7f0da63c8c2018aaa8b732abc1ce850d158e18e408c86df011a25f42dc85bb0eae131428984d30c4e044406486608b7324d447689950a1a2b1c31c825112022aaa26cc39d0a1a2b1c0e3863904a210a40508a2519b6284c50b8a19138225044dc88bd14c21b4423e84810b7216cc15f88171aee206446590c31216283a23bcaaf0a1a2b1c55f86890bb618ac23b8aa31ae23354509892288ef14345638abf0c56176c3448251155e10a40508a2502320efc7c78651157616ec3ab84c50daa26444d889df12f213642fb86d10a3611dc02587ab11833dfc46146d58a1a2b1c3448475196221ec688860d0f82) (q (ReplayFast.packedGroup 6 0x43fe58a8401169538c6449910d2202188407389c1126a35f48718f6f00a238c458c8b4f165a2c0c202820d154d38c688587c10f1e38c2871cd7d132a44344499115222e1bd43a5872b1b3a1f04446878f083a3cc458d8b511c1a2cba665c7ad221a19f431088531126134c03c807b083643fc66584eb0a3e438c04c81b3020a06b419c888d07d21f04403879510ca27e460a8a05050626546be911722171bd488950e380d601e4449807b221a19f4310885303c2442c884801b002a086487185af0b0612dc4328a051382265488a911722331bd4506511796322dec5a7890b15d5445658e8b7f16a6242c57750e3a21a214c44991171102438c55f878f050621945028a07138235f46ef91151c6338c452ecb1d14ba2c62718ce3116e5445e8868853111a1f043fe82fd060e0a0c4328a05140e35f46ef91159a4a444c5c28b030eb2206a889c72b0e9e1d2c583511196f62dfc887c6f50e961caa886c66d16e144260358727145a4424088510b8202038c0a1451f8a3e14942c151099e62252a665c5d91996160a87fd0390b3613d426685828f5b01ac310884f112643cc87b86670cba06b406481810cd23b9434181610b021eb4884853d09de13ac87f8726a213224c2699101a2022e14883cb7f00da2d823d6c06b1dea3e3c6f087ad0b52006451651018f4e440458c8b7b169e2d7420091058c6e16ec3ab84c5140a25f428951018f4e1bd43a5910122071d2c37a84c5211944065888b47080228146be8d9d0e56379c5af4bbb8bba081c5dd50ff807e116c87ec2a307cd43de87a86670cba06042bc8682a1eb16642b785d6a1e7105c333865d030215f434150ed9fea367245ac639038e22d468b50b184720e2226ac0db074613520f1c1e103c6060c028813ea14b01ac1538a1ea147062420d50998b4e16742d18533150e15fc3c75085876a0fbc0fe8248a103117c83750738d6a41c63fd8884a0df1ff44434c8199021caa836c3bd09351c0e3818d10a0c70c2440350398d6a4076277861e9ffb1dc4299421f867e176c07880db0c5e0e645f0893f128a30dc477892f0bf219a410f4bd597aa2f826c7c72b1b1e359a7f9cc5f14ed3f2629c853b0aee133a7b0c8911ec232a27c7c7990f1e3bd27b9c64915d53d8603586410d461884442861f1e7306cc5fd4f3791222212798c06b08c2117c55f801700320054516872710b20e32791cb4916da2bf420287a70742280a78cc05105193c56028828a9dff0c1c5224eb79d6e1884087810516162cac76acb231a9a2b7275bcb2716262d9c5a4838b02063aae6a68ae4948b01ac5224e358f3e1e9c5b587e516d938c666e8afe805b00b45814e258e92218270bc5db1e6d10f6202843c9b8b1d346e2406d8e9a01b2364c3a50d91367e31a8d9e988f1e6c6234dd188de40e20b5c87102d535861ce90ec900b0cfc6b048038eea3bfa3d1c7a31ba119fe401809d100919f633e80790cfd376e7a28f38887b103421e4dc58dea41c26dec757210136861d0906c92e31d5c4b84d978eb6365a364c75b0d9108160148204862b00a418a4d9f873640726ccc03d1ff936363178e24844300ec11043858c5e0e126a2c3951a8935861cc8d6092b702944ad4d7594a63dca6b1c6f71e3131be1d08c6e9a9b0e8c8314d158c6e16d250ec74f143933be2d58f1499d71bf46a641238e9e048a64cc75120dd31ce37b8d1498d71fbc70b4c518fea1d1a15dc3ad214907d615d81f4982b0bfc7e444d98b421362166c1fb0599232606488c8981701ac00b8015003226b2565c06b08be11843ff8acb002a2afc42b872707192fc61d08a9295af2fe43af85a70e792b4e0358017002a00644f94acf98a22b1a565c06b0ffe302c55f8742806703240194ac780d6005400c8017144d2afe0358bf0948b005c5224abb91e2266a55bc4331e552ace3368e52955f1014553c3951b312a8e1758512916f1a246af47a588b20e22286c04918e6362a057c3fb21a502b606d839906c502461fa8a6e811f0fec433408d88522ee2036c6f520e501ae0568ad7015e1434563866d111e2b4c5578893156e22dc0368aa3011e0234048903100d610041df8a05005a2a9a057c0ad15ae2acc3d28acb0dea02bc3b58abb0eda338445b850d20e62b1a559cad3155e0244047808d206222dc0368aa30a1a2b1c035866d07260ef41df8ab7154e1014200820d0eb22edc5024aaf80da2a8c2868ac70c5219243288abf15762aae33685db1c3d22de45b80ad15ae223c84c4a659faa29ba531c397041a3e246198e3080df30dc4df806e944b08d41c446df8036038a036c6df116e1434563806d12eb2f8c50389de916f02b456b87a71b7a2b4a21fc7a7087d1b7e0368be3140e02b456b808f011a0244447889315a62adc5d490308bd3196c1f440b18fca2254055c449110d01b60558ad300da2b2c37a80ad15ae223c6de80af0e921dac6ba8716815f02b456b80b1015e210c3f28cea815701b4565874b0bd208043d3850d158e1bd405780ab011e02340489073157622dc42c86df20620a3466e8aa6916f1434563806d15961d2c3d386f520e62aec38b84b70bd202c4055853d0dbf023c04680910ee2428c55346d58ee214f234ac66d0f4e01be75b85f680db2aac2868ac70c7201b455d8a63015a2b5c03787f51b1a1d9455f873d0bb61a545538d63155e) (ReplayFast.packedGroup 6 0x1a142ed87490e9a1d2c3a78b11163a2bcc32588991d3a218456d83b5077618bc5858b0f1ae23354509914f19b62c7a8a7c5ab0d521fcc818514d963e452e34e8b14a287176c1d883bd07762c2c56d8af3044e18bc6b88def0e593bf637b8efc99031a7c58a4c578aa613f2417d1411622131431687c118ae451c8a185af105e452c58c86f509ba1d34640514ba2822c4426287e30fde2c6c818879f03ae127c42c83bd07761bb456d8af30cd21d6c7c5914980de25ea8a1c06b18ae450458884c50c5a450c42a864f10b22b6c02a914903ae1bbc24d849f0cd20fc41998d6715e6265c4ca897f140a0e144368b190f3e1f8c58d51499622451c3e090311dfe1fbc3f482fd05162c6458d8ce109ba45128a3c7c10fda1f9c58c8b1b09ba1d348a2c79f1859450e262862d0de21ba40eb86691ace2644609914520621fb43f39142a28b1fbc3f4914396322c6c26e874d19d54506035876b0ba2192c1bb86e9077a0eec029913ba02244ce29d84af19e5315e1849141206206bc226844716162c341a38c571622174489d4c578f82176c8998b1b0fc62c6437a8c56a2671bdc89951418f821fb42cf87e716322c6c3cf913b162244fe26284dd227b1d34616513b8c960ddc24486f0a273176c3168d06a26f1dac3258532a26b0c243e08cdf0fd61fc46928b1b206211740d78461161a2c2c1a3913391be2764600853f2263199c58a512b8d0a1b04344868b163e448e58a90f30d8718ac33685db22462c7489487a72256213c4288533162213140368e1b16321b0c58d512b8cda448c58e87a72252176c4448885061244ac56587ff0fea2c2c8188b1b08ba1bdc586912f868e444a895c3090f822c743d3862b0cda1b042ed8aa914662c6437a874b00da2c4489590310b4a1fec3dc8b1b1b9a444c5028a07138226546be8ddf191a17e44e68d9d103a07ac896c0b905ca3662895c45308ba118452a8eb70ee214da891c5db111e2fe466f88890fd61fcc3f88d25163640c43cf845d08c2384688989e9961a0d1c585426b80d62c4c31585db125e134c30686850d1209ac58f8b15163a223c5fc88890fd61fc45fd8505035e3842135c06b0c56134c3d38d3f163e203c3368c491ca6131458884b7125e176c360868522522c54308826b10b2215c429853d1112221467c8bfb0b5211740d784611d6e199c33084ed0fea23762b9855684d7039c40791290c56134c3d38d3f163e19b472984c51622176c2fc80cd096e448c58580f115b6194409e813f0376011c295805110c22bcc4498759161e449c18d839b1c32278c4f48917117a2374135512380d6131458884b70716113c22f8461161e40c45fd84f1110a214489151298d8243dc58a4de7974a15626cecb190dea1d2c6ce872b1bce2c6a893c7c1110a214c4468b1d0f4e14cc89191258cda11bc39f84f109e60c145228b13036606a422e84610bb618ac5868b0b068e0fd44fe870b019a258409e910ea24719b43608b1d0f4e2c648908559162618ac43290b984b22c7c3a587a70dea2aa45198a71140a281c4e0899519aa35f46ef8c8d0e2e17e461784bf224614cc26986110e56183439781a1016a1f3c85c51238f4e213c3b8888515e61f0470c51218bb62c4c58a86450d5a1562698c3951a61447e5a78b4d16a62d2437a866d0f4e446e2ed9113a0962192884cb4315ee2cfc5588b2114f210fa880c20d15ed38ee71d8af4a1c70e541d08af494ab2c3c58683f514a93cc60d984629d23199c32e818102c11eb620b90f50a6612cc28245598c3e1884665884f0ab243cc87b87ad0b421364259853d1d2222340d98abf1e62442c18082fb21c604040288a2d03fe086c03d82db2202155a871c06b0c3e12cc2d086211996214c427910900a6232400d82850cc208642b9903980ee1a0a75bcb1d161e2c5c58683f50f4e19b452a886b00a2282c45e910e9d2301ac30f862119961564879884f21ee1eb426c853d008e12cc2d088531126039c26986010f82220481c8099021e04140d6880700a619842a6878d0cd21a0c1f780770672438c74887a716393a468888e3f1d6e37045028e910f4e2d4a888c7a71685438e67188ed1afa44448718b0f16162b6c31c81c7073a04aa871ce3f1d6e3a445708b350732036c0574e91928224d420283951d222a9a81cd10b0ffa0c0c2ab807900f615cc20d866107ce3e3e0648160999701ac4448f3911091566886861f09a6224c42990e3140a15646658f8f0b5240e22acd10d21c6282c45e8a051afa1884073861f09a618042d084b30ab2155403c807b0aea106c88087c111021e343fe911107ce442c08781052226443e5878b0b15b62c341ce841f20694406446879103660c0488550e3a1fe1e9c5bb50398c423bd4880910b020a1e6407390e299971eb4886862110a6213c44984d321fe28144e0897d1afa332c3dc9101221e442c2d490390f2e27e44fb911522362dec5c28b5d18771d5c26286371875446e66e911b223b1d343a58b60a2371bd438b872f043a0a142628afaa22b2c7458c8dfd1621443e6be862101ce18040d9810f020a06b444687c10f120fbc8898b1d221e2c62889c935221a38fc75b8b4b080a38341ca841f06c6036c56f510b80d6005439351018ffa2234718c3010f2d332e66588930f5a443487f8a05109e134c88084ef09d6175c2678e310a79))) (q (q (ReplayFast.packedGroup 6 0x1e7c0318a131422241450089d510ca349c33486750cee2c5432e853f0f0a300417781f307960ae4463891f0529018e035879f0dee1c0c4428b1f0bb62aa453880df1ad6444c50389d900c621d443b8c010f021a44349853f05da2c545cd865d124219ec33c85bd057f0acc03e406381be1dd43818885163e1f143ea8063163a2c6404c875f0e7e0c14486837281bf1dd43818885163e1b043348b150cba0d243e287d501be2c7458c809d01321d7c15f8abf0e7d0d2603586690e062c5432e853f0cc21bdc3ba8885163e1b042ed8877180210744eb89d9120a281c69383f1078a2c340ae815702be0f9c15f90310a9e152404b829d00f9037e3818885163e2c6c30087c50faa2c7458c875f0e7a018c3348b150cba1684259855709fa173432586e880c71c0c4428b1f0faa2c643e28b1d0ebe1cf426987d90fb61e7c37b85db155228cc5388d6b222628144ca8cd5188a2e6c470835112120d2c1a48063114e12fc2fb80df0bf931163498879033e1852484c06b1ad6281c4ec8a05132a270437b879f0bb6444c3818885163e1f5458c87c5163a1d7c39f873d0fb628cc538890912423114586835106d60d2c1a488a7052a12fc3c2871d0bee14fc108862d162a09445888667048e13c40ae801686a301ac3818885163e1f1458e87d516321d7c37b879f0bb6444c6b58a05132a31144e08b0b194a2bcc830835103d61c6438e875b096e2c4432585d120222184378813500a5418605980b918ca355c3168b10988b176c5198a71068e0d3c1a688a7097e17dc314862f20c10dce0358703110e2c7c3cf86f70bb62aa453882e106e61a443498b151736197449086690cf619e46b5911300fa281c4ff82b313b211d46228b1d064a16f43ea8b190ebe1cfc41e82ff048a0b741f389e88b7b16f43c04c458f8a43442dec87703e60f4414a42bf96361e7c58b8703110a2c7c1b98691155229c4170869311a6262c5cd8a330a7e243458e87c51802275c4ec89d51382281c4f08c7310ca349c33a86770b7a2f0c15f8820921b2c6c3cf8703110a2c7c48687490ed61d7c5888b19098a137450ec7d518592436035853f16361e7c37b82e10e06221458f83730d2229c4554869317362c542ed8a33188a1cfc58c87d51c1630044eb89d91382241450388651a4e19a433a867707e20f143308bc3161a287420383e702ae2bcc587890d1e3d311658d879f0e062c5404e82ff05f2210c759883d0ba21ef42ab903316220b7400e84b307ce1cf40b08b190cc219a489c4373813a1c0c4428b1f0bb62c541b986690cba14fc1ef8b1b188a453c43a8d5f0faa2c7458c875f0e7a1cfc25982f91d66155a8a7c79f0dee284c508890514022754693878507e20a3c8a84c45883a2afc43c8a1113aa30043e287d5163a2c643af873e87bf1c0c4428b1f07be21e420e914c87bf1dd42ed8703110a2c7c58a83730cd219840a2865d0cee19d41708aa914662844500894f188a107418087910f32219c8a18b0d21de0ff458788cf08962494585834712d20f7c37d8296a28701ac2a9854d02ae057c03e8bc901293116508894f1402284c66a8703110a2c7c58a83730cd2198432e854d228605148528b0d188a2c3c877842307ea1e640fb83da988b01ac622849b09320764191807ca28701ac0bf8903053601f2622c5db07620ef458580f515b50dce622837316364294586914d142228044328869199231d43cc83f1163a2c3c19591431079453603590a5161a3bcc7b68b0b161e0ec41c482ff05f2126424f818512050dce2ed86f70f3e35ac8898a0513fe335423a887910ea357c3ea8b1d16321d7c39f873d048a134c58583730c29450e42b8498988b10741808879142228044328d6b0f321e4458d4703a29a1a148a18c451632096458e88990e06411c8a78c81a2be3204818515f8d362c528aec74f15e5455e1f48b0ca29f096458e832b05f60bdc1928b0f229e20ec3cc9157214a2c348add0ef22b326047b651578f322c3c58d90330faa106c43a83e714222c348a9ca0121dd453e12c8b1d06522bcc1958b0f05f20bdc17d885710620e243c88b0b1636416e3ea8402a08f1bd42ed884310821d243b58799162218b482d47038bb616bc2e88b110c5a131426e874d0e0531168a186850bb6411c44c875f0e7e1cf426985a7162a1a7c8188c6b05f22bcc42185af0ba22c4431684c50eb63112830ca8310c1411e8a185db0c022c748a78b1b208e2c5206fc62f01bd411e342869b0d3e40c482389ff08ea21e420e90a5161a3db47798b0f161609141d88388a08f1a6c34f9031163a1e9c43383f122a61e5c3c8865b0a9a154c1f687bf161a01dc16d82d721de2c3c8aa89db20c2227455f8245093a076c0729046a2ab09040ff515385fe0a9c18082f70e7e2c34427885721de1264587514f8f4e1a1437b8d5f142628444e0890514022754639886721a22c441f8828f07961d9458a8b0d0e7e1a6c34f8abf07cd450e34285db0f8216ac8a1914f163e21d45098a111402275458a869f20620c0c18487ef0ff22c7477a8b1b21a2219c37b83f1120a45461f383cb1619453e2d586a9100240c28a1c6851632453c8a68b190dea1f0412c8b1d10ea226450989c11afa1cac26984dd1622192c3b585d110c214cc29d9143096e105c38b88030f322c6c42287e90f2a0b2c13f8334a29f) (ReplayFast.packedGroup 6 0x8b41088b1f0f3e24445898063105e451c3e08b0f20622c54565815d19ef2c345fecddd130243ba565c6670cc214fc3348c0117fa35aa488c1f3163a22643af822d04221dd451186412062188430f81ad034e13e437885cf0aae44c2484c1f3163a1d7c58884c5045a08443cf86f70eea19b44328637140a281c4e0899513b21c5c38e8e530bfe1d6c1008b13019a2bcc5118b1520620d4448481ad0cce198429f85731802155c3e084b306e5242603586210c4e216432484f900aa011411b828886a3042c192c15b019508b60f98b1d0f3e1bdc1928b170cda219450289c1045a2c44262806d0e2e2c643ad8c6b15e508b6116879f163e0c9458b866d10ca27fc23a8a0903e62c741b88b190faa0d446a5864516250dc67ec826b1e250d4658f822d0f3e0c9458b866d10ca27fc23a8a0713b228146be809904221f547058c011a96107429f8b130c3e188458a84eb0cba199c0c080c90d063a44022807b06a108b63cf8b1f064a2c5c336886513fe11d450389d9140a35f4170821103e62c7437b8aa9146629c43e087ef0f02352c58c8b1300da382c4708b1103461a343228b9b11ae187c48884d319d6329c3a781ed045a3f341b89112864b08440f98b1d0f3e0c943e082fd06060c243f78b1912122c4455184d309ba3bb4589490983e62c7444c8211163e1dd43b585d10c9645043748845161e19a467b82dd1ad60f9c4ff8b0d08ea3772192c1f3163a22641088b1f0f3e1dd40318b130c82187c31084d312122c643ea8aa316221744374876b108620ec1928cf69547131489e490989a607cc58e879f0dee1d7c6358fd909f21cfc67e8af31622276c17c84c50eb60404678871715b616bc4e2863b1545084658f81f3163a242456587d516321d7c39f873d0ce2084404c8c6b19fa0bfc46d85a70d7a1aec27c806513b6330c586421195961f5458c890903e62c743af873d0b4e11c43cf8c8120622c5c4328a09042209aa565c4710d0a2382486c2450e7d242623886850f8223866d38d6a88e319b447042118d5e2c520f9c775101e08440f985ab08e219fc404890d01320c1c4848743162213cc58987030d7911c610881f30b56452c58b84711002283e81886c38d662c520f9c2110f82203c3cf86f70eea1b0c0f98f6111222c4c44485db12d635ac8898a05140e27046be8ddf18e62c443258a0f0b52167c3ff8b190e9632344e6908d103a094c25b8ffd15e5283e184906320622b2c22e89e892d70c2433484df162a16941e8c661035e40c20f9c2110f821bdc0f98b11098a31cc3ab89bd211a274c26f82bf8a7e30020f9cb1f0eea0844407867f0d861f045548a3314e2192c5d28b130bb625ac26985a909da20241708303061207cc33486750cee137c29f85571802453c2b789d910ee21d43748a0703461a4444e8d271736283c58741f380d6176c36182110f821e7c37b8aa914e235ac8898a05140e27fc66a89d908ea3004603887710ea311429f81f307a21a445868b1517360f9c1f7865d124205fc33c82bf052925ae3ba8211101e19fc361864b174a2c4c2ed87650dee1d0c18388090b4a167c26f85330a7612dc8468e1b0eb218bc579805115b51b0e108880f0dee1dd458b866d12e235ac58889ff08ea1b0c58f867f116e3f5c58946c3962e19b46b58a09140a265437b897116220844407847110021ffc818818f120e2c4c1358ffb0d85241e3228de68b7b19b46b58a0713b2301c6008ddf140a27043cf86f7211a1e8440d881d097e16cc171896a88e308443e0866d1ad6281c4ec8c010a7e377c5028d7d13821bdc4b88b110eea203c3dc879f163236743a58c8d09a62734846881b103a080410e84b70b5e0c341298af30ee20a1442c85328423203c37b8471163209643a58b1f04222214448889310a22c5c58785590cda420c5898d6b211a2c442ed862b225212dc85c421188e22c6412c8b1f0e961dd44078a5d0f3e1bdc5198a7112122c448a58b17224219b46b5908d2226281450384b7097e27046be8ddf13b232344e6872b103a3004603820103d60adc10e84d304a614fc14781ff096a08444ed89070166228a238c4710b7a2c7a238c4710f3e243439e84d312122c447f28b130e062c5c830c62b1a7d242637b8908921b1bdc3b28b11121325c4470cb1711b71c0c58a8699162516f623886f70b7a221c3388765162225c48a58b168ce306dc39f873d0b4e2afa2dec6f71122213c58b873d0cda25c46b58b1114123f9413544718f3e1bdc2388b1f110a22344488893109e214c4288b17161e1cf44b89125162111c63e28471180214fc26f8d6b140e27fc5048ddf08ea2f8c6398b110eca3f9439e8b130b7a09ac0318b168b7b213c39e87c50f3e21dc2de826b161e227458b45bd9c322bcc2148ca51615137e334865d162911c63e2879f155228cc4eb89d913aa27045038a1513c231cc6e68d27162219b47f28b171626018c43b8d5f113a1a44587867108e220821b9cb1b06e62c6439e884f0ebe221458e87c5163d0dce58d87210faa29745fc8b1e86a30a8c44683e7163e106c1a581ff22aa08741198b1922ba34ea1a5c1f92156086a1a4c06b02be055c0ae85510a9a154c818807d13b60a948a1879106123c74177c2d907cd0ae64e085db097e1c5c46d874909a6137c39e8b1881bf07cc14b40638e06176c5548a330dee)) (q (ReplayFast.packedGroup 6 0x31821e8c6c3163e107423881f30f4e213c39f873d060a318408d866909be2c542d083d08d8711c40f987a70236018c58d88851c4e224c427885310a22c5c587873d0cda4494417447183e61e9c407811b16321bd412c874b163e22144488893109e214458b8b0f0ab201b45898b110bb618ac8948471224e14cc2698df088e3046c36141f38f4e203c08d806316362aa451987c1141e07cc58f87f50ff62c6481886f50e96063c2388b0b1b3a22244b5845d161a33241a3908d140a281c88984bf1afa377c2ef89cd0e56206c2c48bea9b3b018c58d8a0f03e62c7c3fd9031031e1fd458c874b0dea1f04407811b1122214458b85591626176c3158df109a6448a361d0f3162911c658c811b08c22224448885310a20e2c1c4855901ce040c10e8b1315b627343178def1f2907ce0f98b0f00c62c6c50787c10f4e046c12c8b190fee40c43618b0b08e2096458c87a718a621945038ddf1c322bcc640c3b51cd5314e08d8063163619a426f8b150cc2154c0d68ad782b6119c04946c3823629fc66d866914222c54500866121de057458641f380c62c6c50787c10f4e046c0f98b1f04b22c643fb90310d862b5c42c88531b5219a43368b1703ae1bb256bcda90cda21d458b8a11113a075c5008e7b09351b0e0f98b1f0f82046c238c96b1b5107ce0318b1b141e046c3fd88931b2a40c208dc06316361a14238811b0f8216ac507903103e62c743d38da90d852b2e1d888da83e707cc08d85ab00c62c6c5079031036206ac0db8c810f8211c434287e511362c7c43a8a11140221a41f8849d07d20ccc381c065161907ce08d85ab00c62c6c5079031036206dc2388685161e07cc5858acb163a1f943818b1e95972c3c0318b1b0236283c0f98b0b0b5640c423886850f4e29fc361c6c3163d29fe432898119b5283e3fc87fd0fd20dce58c8b1f04b22c720f9cb0f023616ac3e0847103e62c743d38373140e377c70c8af3076a236c77f903106120e2246dc1b5036e0e2a1b9ccc9163907ce1b5811b0b561f04238868500c62c6c3f487e5190240c458f8b17036a06dc1c588751506285c31c81c72015046e0318b1b02361e643d3878f0f222b5c58e85a306e640c40da88db03e62c2c1c5885707620ed441e82cb066907ce46d83731902046c3d38b1d0f3207cc58f84710d0a283c58680651de61db45088f1f140231d45874a0f80d6018c58d811b0f321e3c2d18373206206c456b879103e62c7c238868507d20a841f8886913fe11d466d8b0f082601f42a68b1491b7018c58d811b0f321e3c2d18373206206c40da87a7163a2b5c0f98b1f08e21a14429889b07162c3c585870399b62844500886918ea0fc48ab437380c62c6c08d87990f2227e43d38b1d03e60bfc17b82a7161a236c032876d107a214c142416d80d61b6c0ec89591081046e0f98b1f08e21a140318b1b10ca27fc23a8879083a046c58b8c81214a4534586889d08462c3a08dc1f3163e1a14238886513fe11d443c841d02362c4c0318b1b0d822c5435586af2062429458684231de601945878b0b047233ea08dc1f3163e11c43428aa914e2176c3818b1710ca18ac50289ff1412265466a8475190e26e46ab84811a96017c3669007033e046c17a816d1e5d07ce2388063163607cc4478887036e244458c86f515962c4456b87990f6e1ed450783731626314c53f914b162e18ac3b5888f08e21a1404e86b11dba43fc19a8a0514123a744dc8adb1b1a1b32629c06b0ed606dc447914b00c62c6c22484512062169c2ce8edd19de121c199801f10c2133c3288eee941f176c5074ad7836e018c58d878f0f22168c1809030959707cc447888712222c6423886851176283e1b98b1292231d7c33841f3a2962c5c2388685163a1e9c0f9882f9622131431b87571b0e1eb603789b283e707cc3d687650ce11eb60f981b70f5a1dc4417903108b6117c2288a548f5b452c0f98373036e1eb4417c6b116291eb60318b1b157e40c418082fb08b6117c22887971d6e29543d6822d90b20a2a0f9d14b110e224c4278851161e07cc8908373163a2c643a586f500c62c6c84c8b1708e21a145198a7116261eb4315878f150e15ec2bf853309a637c430687cf133e335450089b5206e1b2c3668a61038240920f9c887109e2c748a58b1708e21a147f2873d1626134c2ed862b0c1a267c5008cc880c7018c11681f3163a20bc2d587f3141d20be4178b130bb6018c116847103e62c74447879f0dee221c0db891114ff40c4724845f1c2124460358063045a452c58b862b08e21a140f98b1d111e1dd42d3859d15ae2c6445d904716221dac41d82d7206601f42bf85330a6e19440298adb06662c3c0e3900d1ad520be031822d06e71ab458a422d83e62c74031888f17f222243f587f10fe640c489a81b3035e176c5898b150c42189c33382118c8a1362031c79f0eea2c7c108822d1626018c58b866d0d1218ac4708d3f0f82134c1b94063963e08b458981f3163a20bc3b5821111321744325914100c6218437486f1161e1f0433481871ad62c544ff8acb08ea069443b81dd085229fa484c89918a508b6108882f0c8a1884116861f09de40c40d68b1f174a2c643ea8acb162920be1088b1f0f3e1bdc58884c5105e2c643ea874d0e2e26f45f189d3140e300429f84df10c920be5888909162e07cc58e8899098a) (ReplayFast.packedGroup 6 0x337c58f86f5155228cc538839310a620ec41e85cd05ee0b2c2aa807d206205940a9810f021606cc4638007161628b41f481e5161a3de4219834712d2315205cc06b163202d458e811b162213143a680b90f321ec43d980fd162e18dc15c885510a221643248adb00aa0b9c26c862701b20c9641d85990979036631b874d098a018c58d811b016a2c7466f8b1f0dea2aa451987c1141e1f9c06c878d20621cac4e6818f021e06b40d984db09ae2c2c1f78beb161a0de45088baa85cf018c58d811b016a2c7437a878f0f2a1f0450787e713f240c406c872b139a134c10e86270512043c7ed8af281b3018c58d8a0f016a2c743f390310f8219b408d8cdf163e2aa45198a71139627444e78c37137228542ff8fab10ee036420e8f4d162a42bc58642b980c62c6c08d80b5163a188430f84d90f1e283c3f3826ba06206b489840fd96322c443a684c500c62c6c08d80b5163a1bd444c86410c42187c26984d90f1e1f0450787e70e5640c44e88105034e0bac56d86f10c763d6a05ccb1916221d3426286f5023601b438b8b1717c61904503861f10ca136426f40b58236203c3d380b5162602e458c8259163e3d8458b890700da2c4205cc0b9016a2c4c3d3811b05722e9413580fd16210ae605a8b130c82191458b8b110cda03f205cc0b9016a2c4c407811b1632096458f8f61110a21442ac40b9816a2c4c407811b00c62c6c7f28b1101fa19a426f80b9162a07ce1a4866081fb01ac3ab84c5016a2c4c3d3811b00c62c6c432908d140a211c4e08e1f1f4a18a431d82010c42187c56d8101020a13ec27c8727145a0a948aa40b98236018c58d86690cda137c58b8b150aa215342a98c60816b1e9c407811b00c62c6c30085db016a19a433684df162e2c542a8854d0aa619841a48b0d01722c7c12c8b1901fa1d94325826b0e7a134c0f98b0f113a1854810886115b60e4c1d8862f1616184421983471ba907ce3d380b501722c7c12c8b190cda2c5c08d880f0c0219a458a80631636137c2a8854d0aa619841a480fd0c9609ac0f986930d222c340a2853f155228cc53890ef08460fd450289ff08ea308c7aa83d911ae21241a6834f057222aa135c0b9163e046c26f8b1500c62c6c334866106922c342a8866d162e1f04507896b2062314c0d28b0b0dda2eac44e8a1122a62c3a07ec66109fa1754361874318c23bfc0d286ef10a21baa05cc66d162e046c448888512d6222205ace23162201ac2ed81f30f4e219450289ff1412265466a847501fa17dc2fc80cd04d62c5c3258603163e0964348869316322c543b280b909a613c430880e705ce1cfc05a8b0b18ca09141928014816b07cc3d38865141209ac58b864b140a26542ed80fd0bf2180c58f825916321d9466a85f70d221a4c58a80b909a6184430a8b0f13fe11d427880e705ce1cfc05a84bf00c62c6c5548a3314e210a4078887715b61f4c1e88b9b060a42944538fd3161a0d348894615913a21841d883bd161603c456d42e78236018c58d87c1141e1cec43b9031083a42bc1c88b0d08662c2a05cc25916321d9425f84b70f4e21944ff8475140e377c08d806316362aa45198a710e861cf429983070f821fdc2d7903110ee206c410841d0e0e0b9c857911317362c341a680b9114d180e0f987a710ca28241358b170236180c79b426b8c0209ac89546038f4e21945038ddf140a35f44e085db00c62c6c5548a330f82283c3fa87fb20622c640c786f50e9627343959113103a37a489640fd8f4e21945028d7d03e6046c0318b1b0c56180c58b80fd163e389c4488b19110a1bd43a58d6481fb18bc56d81f30c0a18ac31487a710ca27fc23a85db0236018c58d82590d221a4c58c8b1501fa1f0450787f710ee40c420e90af161a10cc2118b0b1ca22c3a07ec06b04b22c643b287a710ca28144a0806316361cfc10e80fd05fe0c141228a1f0c2a2c2a07ec06b04b22c643b2873d09da13c439f821d0f4e2194502894100c62c6c81883d1036603f40818045161628f430acb0d08e310cc1a3838287a32c5c12c8b190eca1cf4278903103aa13b439f8507101e046c0318b1b1d260f4402281fd0f2e1e442a687bf00ee038c09d813d0a4a214c37843d195e61d6458b81d50f4e21944ff8475140e377c502899502362aa4538801b02b6032c12381b9019a394420e85fd161e21dc2638bb1175d07ce03587a70236018c58d81f308e20f446ce8865140a282466a8de7214a28f473b8b130bb6388c58887650e7a134c278826b09da183430a9031162e024c31780e702b22b6c0ea81b89cef01ac1e881f300c62c6c238811b1b3a379c51e90a50f4e219450489b91fca2c4426287571b0e423458b88470c82387c310861f0c7613ec27c8adb2062384607e80929bcf01ac0f9811b07a2223458f87a71b3a21944ff8475161a3bcc5858471101e018c58d915b161e0ec4734838900ca091444e8a9b093e12640ec8903059e10626cec1f302360f444468b1f08e21e9c4078063163619a433684df162e2c542a8854d0cc2154c1a48b0d18c23f943258b1322b62c3c44e86ed07be075c8184c618cc21754361873d09fa190464586eb035a032473b46c390aa213c37443d188e207cc407811b00c62c6c1e886c30cd219b426f8b17162a15442a68661035e2afc39f88550eca20be2ea86e88d871b0c58f841d0f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c05987e30ebe02e458981eb056a21443208b170cda0b9c3248adb10b207cc3cc87b712b21ed44328a0913721b340e38879162a2c3c20e8153000e0742173ca11142e28044dc88650d960ae63cc85af10750ad603581f301722c4c0f580b5163a018c58d80b30fc63f6458884c50ebe3e1427c84d30e7e046c66f8b1f0c420414087810b03662b6c5858a2d147a08dc5868af31de61d6c024835e83e702cc05a8b1d0ebe02e45898a2300c62c6c3f1873f043a046c66f8b1f157e40c463590a5048a2c345858ef300ca10cc50988990c82250443083931e5507ae05a8b1d00c62c6c05987e31fb22c443af8f8509f2288c39f811b0c5218ec3108adb020204145168241206102e605a8b1d01661d7c0318b1b1f0a1f8c08d80b90c5218bc315862d15b62c5c588889907be13c42e8903103aa1bc205cc0631636046c05a8b1d19be2c7c2ed860101661d7c7c284d30fc6183466a8a1310f2107405c86690cda137c06c8b17162a12cc44c83df0cc213f481883492282314c77d40b980c62c6c08d80b5163a337c58f80b30ebe3e1426985db0c1a33545098879083a267c50087e303d61c2a059c0631636046c05a8b1d19be2c7c5548a3314e22c640598b13017219b4344862b117605cc02f8d4b00621f7c0f989b3094a1104459898f0b7e1ec45cc856483e702cc58980631636046c05a8b1d19be2c7c05c8a3315522c640b98d4b0f82017c20e866d0bb61bd4500896903d72194434879907e20f1458a878f161a0d241f441738cda1a2445d862b0bb6284c5088a17132a335450089b91ace355c306886510d21294263817309c21ecc849418f908620f42d787991fee1b2a05cc06b016602d458e811b00c62c6c58b889901722c443b5864b0ba2218437486f1030e256441d8845141e1f9c81881d501fb2a2c05ec06b04fe014a05ccb1701662c4c2ed80631636046c05a8b1d19be2c7c58c86f5155229c4262874d0c5a13744a480b901fa40c40c780bd154644e438b87df0cea271445982eb131e190a05ecb1901662c4c31684dd0e9a13143cc81eb017a2c520f5c0b316262c6426e862d0e9a13140318b1b02361bd43c784df0f82363a05ec7b30f622c640318b1b023602d458e8cdf163e02cc58985db12921bd45548a3314e214fc05e86690cee1984463834911a62c3421a87df1cb502f62ed86f51ace38bc4c88c13196223ec468872f0e5618440f582f3017a2e7207ec0b316262c640318b1b016a2c743f380d922721e6476f8b1481b3046c0318b1b09be154458a40b980d62c640318b1b023602d458e8cdf163e02cc589862d0bb613744a48899155228cc53882e10fd20f7c3498b1511662e6c469898901b21e5c3c8879912b202e433d81f3161903660358b1500c62c6c05a8b1d0fd22c6408d8cdf163e02cc589862d0bb613744a48aa9146629c4153829b161a02e43cc87b10f661e3c463854d02ca01f205cc4dd0e9a13142ed86f522721c5c47b8675138a0d341a7854511b2229a059c0631636046c05a8b1d19be2c7c58c86f5155228cc53880b90c8a1dac310861f01ce13bc27580d901fa02cc818818f021e06b408581b316160fbc5168b0d03ca0ae2059c06b0c8a02d458e876b0236187c27784eb01b203f40318b1b0fd21e443cb87b70f6a15540598b0d0692001c1f640b380d6018c58d8645016a2c743b5811b0c3e13bc27580d901fa1fa43cb87910f6a15544ac82e10c42337c58f86f5155228cc53882e715b60ad433086690cf6219458b8a0513fe282431c899508ea26e421b8fab17360de40f2834d13b60434585843301650de67e691130bee0d3c45442b580d6046c05a8b1d00c62c6c66f86450fd21e444ac87970c3e13bc27587b50aaa0b9c56d87b705c218843b58b1f155229c40a280c9119228b411f81ff043609441da837710c20e245878899083a43bc1fa915b162e27fc505868f0d1a071c61188bd01160f6c23f892d056a0c7a173c2e70cc23a6c0bd826b12120192173c67b030e062c032826b877e3b42059c0e700c62c6c08d80b5163a337c58f86f5155228cc05980c90cc219a433d886522262c5c50289ff0bba250423a838319363af45f540fd823618840318b1b016a2c7466f89f901fa0b9c81882a7054a0bfc17b8b0d13b60324135878b107a214c44c837885cf046c31080e700c62c6c05a8b1d19be2c7c37a8aa9146629c40c7810f035a042c5858a2d03ca0aa458682b988660d1c15c86690cc22c5215cc865222628144ff85df0bba250423a88ab070621dc64d82f311ad09ae08d913081fb046c3108063163602d458e8cdf163e1f04507878d2062137c087810b10ca2c2c51689ff055211d45d58b0c81b3046c322861f09de18840318b1b0f3203643c78a0f04d503663cc811b0c8a187c27584ef016a2c743b580631636337c15c879101b227e407e837710c2226458b82e720620a9c17f82f7161a0de6142806485cf19b4587811b0c42018c58d810f021628b41548b0d221e3f5463a42b98236191430f84ef0c42039c0318b1b016a2c7466f8b1f0f82283c3c69031020a043c0d681b315b62c2c1f78b0d08660d1c5d58a1312820df41c9839d06ee2c3a07ec11b0c8a187c27584ef0c42018c58d8105020240c41528a2c81b301ac0318b1b0f321e443d987b10236191430f84eb09de188405a8b1d0ed6) (ReplayFast.packedGroup 6 0x46465c0862b16dd463e342841d03fe0934221806323124644508918f2333400c8cbcb6f15662e028cacde10cfe16b28c9c87918f331e438b4db38f8a36ca8c8cb8d15a22e1452d8b6d16fe05cc43c518f9322265c23a8be310f23c028c6d18d0c5618bc574518d96ce18e4572518b964a2cc45978b2d1caa2caa8c4cef51402461e5d388650cda2d328c2c6b12307105c32e518182ae06241f6517f8afa12d28bec07d0a9a28c28bdc1b3035a0fba8bcc30508d545de0d680c9022d45d63cd86f711ed45ce26e85db0a260bac493441980f201ec20c4269841a0e841345171913e02e2218c42f08622e6a8b7c6a50d4243fe00b90fea2db15dc2be86f2a1db1bf4876516b8896127a5ddcc1111c617fc5dd85f6a2d31f9c3f4910aa2cf359c5b24c8f8ba2323a8b2c34f11f5458e06681428217042c31348c5838a071c462516185fe1e5a7ecc4f31fb1457e20b8536a2bb1adc35a8a44a2af036c56e51518f3a425a8a7c8f30f3630c28a6c1b107de185416782aca2970fec047914792a60f6289ec3af071d44d622f8461003136763ff8d9ca263036c869512d89f20112895c10f1f1d44a6202847ca243434489051279dfe1d0a84dc4fb089a112c84d512588860fa2891c2fb108144860db85ab061243fe00a801913d943462d581b70612005a85cc10d0c4d42ae885838ca137005c81050998ff21fdc8855093908620ec16b8334a08f1adc087873b0c4d40de18d8e72a04313e427d80150089404e00c8015002e27d2806c2451492189a2a3c5470b5a15dc25a500b98ea0f643348fb29ffb0a2c14482d306713fee3fd888c9fb723c45054fd98ed21d027e3c59b09f93ef6122845f07113e3e3ff88012215051e34f81469eb71fa4194883e9e9f19b48244f398bb638da394c2f9066d1bfe1dd849909360cb40c3807c85d3392444387f12215097e330865d02ae153403e41ef88521ca437f81ee82e310144b18a051426330423e8ba71a1e0b04174817104bd24ae1db83b500a5088e379892b0dd107be2028395067e21dc5098a11143224d44a08a01117a0dec1be8d0f174e427c1b181ef02ea15b41114f2f91e630cc53d4eef9a8239bc8774deb8faa37ac69d4edf86363ef2764ca770dea317a761c73f1e9e1d0a75bca131422275448283cb0f010a9615280169cf720044434e77883e2ee241ac8350dd9396e209841100f9372637b8d270f3e3722713c44307110af616182bc9c430a741f34bc98fce1fa400a406b80d62f226f7c06b1d85001e03580068e4f01ac3934de980d63f1a524c06b149129060358a40947b01ac51e4a3180d628c200bc06b002d00560358014803301ac00c4a1f80d6287a4acc06b12b133e60358cf880a701ac029405580d601525fdc06b17f501f6035807c920701ac481440f858e103a6f3c06b07ce0fa4150815700f937563b087ed1b3b13c43a04d8f80d6291400a8019002e01143a04d5b8766356a6b2c6f72135318616c82188ef30e8c3bc4c538f3e3712612c8871dfe0e42601cb8d08522d4a5d8c61d02292a2e6098bb5086a21241bf4a0f9656089c5bd496b8dda1bc42bc85d4921319b46b548d983821a2c80648d180d61d9429b85330ca2014a409c06b0032404a3b7c06b071a1d0c79c873e8e0f39bc40d46918b4a190e333825b0cba18d60c083488c2b06dc7644613860e091a301c42910f517360358017002a00644c3456586020aaa26fca13136a1a246a5866d1d7a00c43ef86cb02de21a44328b9b0aca0b1c5e144bd939e28543e58d4a886b089c3aa872e80130eec44d800887bf137431a8c991bde184a1e8c5a1096615520a3c06b0a9a01f433d81530cc1034e3b3873e81872f0c45380d3028e030a1e2c76918490de6086839086e3026404e84fd003a044a1afc80111190d260d68f8e86331a3c5cd42f382ae0fb2173c7d516350ad63b78f1483e706dc0a8c1af0cc1046e230845f20610366203831908f502e60ed86f0816b1fc444240b388a611448184063816a2c74059875f00c62c6c3f1873f1f0a046c66f8b1f017203644288899162e1a245898a2309f218840a887990f220bfc0fe903103d7042c0494151816a2c740318b1b01661f8c05c811b19be2c7c06c8899162e1a245898fd916221314428862101ce07ac336889b161e1d7c39f821d10ca28144e08995128217dc423884b0e2e1d6c5798ca5161610a41c140d9816a2c74059875f00c62c6c3f1873f1f0a054441d88430f320be40f99031144613c406c8b131c422c420f9c06b016a2c740318b1b01661f8c3af8151107625643db80b90e7e3e1408d8cdf163e2c540a986670cc2001c259878b0cf6062c1f68b17161a1a245898351012608dc032415180d602d458e80b30ebe018c58d87e30e7e3e1408d859b03e61edc4ac82b518060bfc60a903102a244c215ac06b00c62c6c05a8b1d0f6a2564059875f1f0a166c08d84b30aaa0ad4330815302aa40c467e89da856b01ac05a8b1d00c62c6c4ac879901661d7c7c2859b0fc619a433d8865162e39341b88a0883e701ac05a8b1d01661d7c0318b1b1f0a166c3f1873f02361e3c3c8883d096615bc17f81fd059630542aa9031012601f41a48661000e062c1f481d18366032a05cc0b5163a02cc3af806316361f8c05c8b1314463f6415a864110a2204c03580b5163a018c58d811b19be)) (q (ReplayFast.packedGroup 6 0x33be67787cb0f8a2e0a677cb850faa2e225caca17137246746c38b46951733bc5458b951a15499634d85aca4c71dac265526186020bec16f522f8f3a2d4a86dc45521b52e56258879523b22e541f28667036e48ba92fc71717c626fc50389e1103a35ac5c4525d85421e526e3cdc71719496e5b5868916f948e60db9238a4b3005c90052578d5a49545fd8884a4ab1ab430f4a8b99e62a2a929d1d9054249463c887950aa2202a927c1b32215493632a878f0b56202a925cd4b1671492603285cc92a748f44a98dc0a3f300742a991f8a48f2e0458f8b55116a2bc2922c67b00f9420e5ab8b6716d62da48418b6ca42f491490b8864a48b3704921cb1d1b9a2c6a236c09b08d9490659c80f115bd47168e28b1c89170c2444244898912122c378523583fe025205cc897017148be2d5801899df342c54592350caa48bc0db8cf3003e33bc00c523f8d1236a24a9c95307ad48f61fd83f5161d48ee37a908ca2470c24891446d813a11b2918cef5246148e604d81af1c72199a685ca8b0afa134433484b70e921dac3b28ef51a1548de1a388f6988f311c58152359516105c679801d23f347e43334d0b9a4a342a919d1a3140948c65008864a3f306040d78160a33b2cc45838b53084a2c72868d19d17192a2e8688a8b082e1e541f28664a3a71dac3b2880aa1a34344545841723a648bc8fc8cef0cb947e620b91f8a45f0c243c7522d9afe382a904cbe524121972915c0150b46421a914cb8b16c62e345c390831701452e1a0914aa44f189c30f864911913c5e59f8f1715ed48964048ac69fbf3f7c58f50bb891642ea8ffc62123fe187a911c3490cbd48865bf8b7b16fa2cac3bb8b00a43f2ce40b58b12a43b2d8c3168b6ea4372e2c5b18b8d16de2e1c26e85db0dfa1f0c6f852199afe33aa90bcb410f3a2d0a90acb8b0f3a2e32909cd9f15bd48465a48b47169e32645a9520f86820fcc1ec520d80ca2d12905c09d08c5482671c84b1012d395672a8b8ca40f440458642e785ce2c62902cb6f16c63c1c5c3920389ba30b2900c6ab0032005451651ff821a477627a8044a3af1f545a751c78192044a8c9c4051b41462610b82de951f28b451a4a8ba3262a3c20b91d323ce434420e84b70e92471c54591830d0a46248ee80190d3616ac86591d72395432e3b390caa3bb1a1425b874923ba13328dac015004146268e391830d0a105c8e9841d096e1d2422191b500321a6c031918923d2284443c51fb8c6e2d9a8dac417099a1d943b891a98cca057c42b80411e1d2a2e8688a8f2326471c20b91d30a5a107425b87490ed61db43af84cd09a2015c00c807b0cca197435585ab0d0a213c4208335091a110c8d491771d3604e48da8a8aa38f105c8e984b70e9211645d68d390032005426689eb0f3e3be44de8c130ed61d943b880211026302c3bbc2270eed464e5478417083a0c24182844508b6115432e91e7096e1a143a39192a36f2e2c5c68f0116de2e1c5b189bd18263262547d1c7082e474c8fd91b723da2a3c32e869b0ed647f63b28771239d47ee20b8bad23f31994547c019002a2a3c26751f597162d8c5c68b810dee25c28e3c4170cca47d48e351dd8eca475e3b891dc82fb176c5e040c7818e05f28e3c4170cca19748fc809923da1a1420e84b70e921d943b891d710f2284c50889c11402471c03151f9813247b420e845f0eca1dc40a28ef500c6442471f914aa3ef1c5c47b8be32376281c87751f581321dac8f651cb9a4a472c8f751f39dea219a8f8cb9721dd47be5b18b871e0e01b45c051ed899a134400e8a8e8a5b14b42bb84d0a3d715dc42051e78a3a12bc26651939a4a1d248f3876d1dea464c8f4cb1f171a2d547808b971751479e8da91e5963e2ccc5848b8716aa3c1c19f8397080a280a8f1c21305bd478630b84fca3af475c22591daa3bf0c148dcc2a303fd461622d845d002d43468dc9185003e107425b8749082e13346f0851d0cba06dc868801708b6115478d87710ed61a148eecd2523b6472e43c8a131382472a623cb851706311c5a751db96122e1c5c58b8d16663c0411389bd18261dda8ecc30906021e428dcc01f099e105c03c91b8a3af2c245c38b4517162d545c6831b0f860fd46d751d5913e210276fc8bd1dbd46e68dc91d3836e06bc32f51b9803646e28e8c46108be005a8e7c065168a2cfc8e6c259168505f60be81609a7b2dbc5c38d3d16c5472e77a8716a3930d0464a51c79dea023c7c48af694c70fec53151c596322c4c58d8c991621470e09f81410306038a8e0c6fd0e5946fe5a18b53163a2dfc12a8aeea37b176c5b64a0f941e2c028ddc5db167146168c2809b082e006c00f84cf00f246e60b08664a36f105c3324a8b96c62c245c58b6f170e2ccc57884dd1006089c078839f151626f28dad1b1142621e28d9ca13236327048d7cd25235b1c6c40191ab9636083458251a98916121c4205185a30a007c8d3c76b099937ae1138deaa34b349477a8a1d1caa400e63c9002a347270438b4e5597022d8c5c58b871e02308472a4a1d9dea2e345c28b8916da463c50e51a184b2467e5bd868916d1467656a8a9d16122e1c58f843f1665466e5c68b6d0d122dfa8cacb8d170a37ac5c4518f970a13745b05185a30a007c25b8749099e105c266807b0aee14743b28771232a1a6c3558de10cca0f9410d809d231d) (ReplayFast.packedGroup 6 0x132c5268a8b0bd2482471093228bd312dc7c390871a3a17a476286b10d5a246c87e801692371d244f589ef13ea30b401086f7123530b63a4876b0ebe223c4f389ad110e1e7c26e87c1185917a67c38d1d0d0a12dc3a491a70ae23a5c1f382a3002e169c2d586ab0d361d1c77a8e551a4a1dc4993886525da46b44de89c508ea31248cc45719f0e395a28ec75f0eda421c3a489eb13da26b44d291a91bd627c2265c4cb149a105c99744cb949a2a2c26585710cb9132e2658a8b149a3a1c25b87490bd23b1428e86ad265a38722f4c4cb1516293474385e91caf421c97892f289972a2c5268e87099535764478ec0899729343b58e57210e1db44d2875f135a12dc4ed820d202a26f423a8097012a132c3428d1d24c601ec03c8d5ca5f3378432d930c9abb4be48be8d5d21fd15c62b88de6a65f19941f18794a65b1acc0af83ab24554cae119830aa6534c145c55327940a27fc4e084751e024c966778874a6471974330857102ae01f2740cb2f08522d4243fc15d07dd147676b8a8b10fe1fd428e8e8109f93a566af87c51d294c862d385ab0e8d369e6d391f2a63f46e41208016a63b0a740ff531b867e2cc44798af4a63333bc6d353179112221c3588f1d100d4c5604a8097012648921bac37511ad4c4e6018b30a6232d3c2148b2ca61f101475a530d85520fba985c79f16a14c266928ef50e2e4c1e5f19091940e47ca70ec9ad004227bc4fa86f50f4e18ac70e9090a60b200c5cb8d26a6071f540b98d4aa603005c11f91b8a0b72da457e8b4916d6416c59352ff82ba1a7c32f52fd970a2e0c9518e1aa5f71f1459851b9a372005a97cc7e522f94b166f08097234b1e3c950880aa3434b140894ef1813a3bc272ace55143a46848d252f3812a025c0498dc6a5c31f2c2015273a5e6479e122838898df2c2458f8c6f16a929368f384cd0ed61dc43b291cf099a1d943b8876b0a5e133c03c84170a5a33cc8f38a8b096e1d24526889d0de6076c93992e124ef27a46c09108a4e70ec49394a4d899a1d943b8876b0a5e133c03c84170a5a33cc8f38a8b1b5a1d2452692f324e749dc1c54f17940a27fc4e08d7d08ea49cc5d58f16a5c32d145c38b8d16661bd43d3834725c23f1447b52f79a622be26c0c16b163a2c645798adb1616089c3e5839f086636045d552f595e636245854a4d9bca4bd40b5923d163a2c645798b0f149a2c2a97acaf7167e2d145a18b0d166a2d043e591509b5b4a848748dac9bcb2d145c38b8d16122d546f28b32a5e721741db8222a447488c31051e7a3ce4bc63b284cca21344245864a638f4e298a92acb03169e29dc58c51fb96be1ddc57d51e795163b1425b8749099e13348f3807900f614bc3b5877124aa47ec4498889110e10643598ebb093212741de81dea3f73b148fd8daf9b5e481c59e8b3f16721bd49774dafa5e236ba977c5db25dd4bc69738a05132a394c5b4923b16d936be6d78b7ea5df18ac71751fb9d8a47ec9654c6f8f4e31ba8fdd2ed0cda36be5808b1717e22d325fad2ed0cda2c045a68bf507ea0c6c6d74c399eb22cdc59e8b3f168630e459c4f599eb247ec5ab52ed8cda2dfa762c8911d894bae61b8d66a2b3456463a52e998ea26046ee4e4b844e392a973c869247a2c346878b34a5cb48f49598b0ca5c721a44328e4f0f3a2d0c63a8b52a5c31a6432e4fa19eda3e8443a52df81e203ea69ecb4517162e1c5848b331f8a0d1c11386fd1a7a237a96ec837093d4b6e59b8423168d4b665b5909116f94b5e522910b071d4a063ce881c9e0b3c149408b40a5ab07641a48660a5a72d0c0b58b1ca5a32d040b58b1aa59f032402052cd80ca2cf27e1cfc3168934f64e78d3ca59719b459e52c9967e108c5a752c5836a4b12963c42916694b160d6865ea5874a7c43a52819abe2d0a925d2811bba492c59e50e98aa243a2960c32305bd0a9615281fe8027010402180129f433e845a952bf95a617347b690fea57b154434d865ca46b1e4477f923510154aee33086650d6238e295ccb7b13522d6a95bcb691ae22baa160c8230582206a1eecb67162e31dc574429787ba0f641768296987316ec26e90911872144a95acb3925563702959c40516693b2e0bf8ecaa5632c946888b2ca55f08fc1c845b7831216da956cf4515894aae3368b66a553126424e83b91cfd4a9e5a9841f16614a965638f1b144d03160628040a54719b45bd52a18f1e0c0c3ca529fa1f61f2c5988ef3168543ee59f8ef31659371e00a90fa810f021c6e350fb9816005c87d90fe85370a6c04a823303fd4a7610981fea537074c76852999686370458e529782b6024a43fce8f1dae0134359887f18a21e4417f8ac698f333bc63c8874a4d349a48e3c23907120e441d991c6a52b0964598529384b22d4a948c32709314a3e0478b16a51b176c47b528b966a10a4590528983ae3462943c3fb07b94a161528790853f054c0ad829f00f94a0e2018d38a5032d545a48d4b169949ee32e927b0cc90a7e14f809293d338fc4f4527f96d62df4937805ea4fb0e2c1c48041047e442a93dc1b1018d49e61228390a4ef0d243324efda4e610cc77e527597163c045cb8d6a9dfb3bf45a05273965e3c8477b44cb9cae132c2be865ca4e3017c7058b7ca4df2d042118b50a4db00540b0526b99e61ba2934ca4522160e42933c8691ad6393a685d10f162d))) (q (q (ReplayFast.packedGroup 6 0x400c1e3857d09a21dc471084cf003e0074297852d082e19543348a8b096e1d2487986670cf60d240b0809b013206948d282490de2217444e9275071e33bc78b9266a0070f1c2be84d10ee23884267852d082e406c32a8669151612dc3a490f30cce19ec0ae807d24ba19fc2d680190532400c33f8ef51a4a49d49188cef188e272c396821d06160c3492f51fd9e123f0a8e0cafd16d22dac5938227238147b658d8d0f16a1472e8e0873109ba2d7a8d5c6f513513aee90692e71302492a312c045008218925f3c76509a119561e386570afa2a2c75d86550d321ab48d587710eca473c5f38682a3570f1c8d1c57d09a146565838b851662089c8ca4daf960e2d0c58e8aef041a0e940174c2d9cb60faa32ac65515163b1475d83c70cae15f433484b70e921a0c03b8187031a13443b88765185a0fa46d74db3a35638ba32acebb078e15f454586551de2133c2688683003e1dc43b28077249a0ab43058db29e07127442e84968cab3aec1e386550d0a15f433484b70e9233cc45f84d125421d9493a93252462284275dc3c70afa38863b584d097eb2cdc57d8b5d164a392c5a34a1d967a45645a645f38d621acc73d801889971f5447044b19bae28121e3c4cb09620f1c32e451d876e46821e3ce21099612c46d3801d151612dc3a4851d078e3b1495d86b30d5a3c0c2f9807702f628743b88765185a36bc5fa92ca985b224c24e8ebb110d287695d8f0300f213421e3c51d1c42132c2588da7078e30b48fe8a1c985b0f1c258801d0a5a287429786651e0605ec42786f2943b02648f644bd9a4a468a1e3c685096e1d2445f90e91b661dc43b391f51a4a33bc9928a1d185a30e425e91cb14220f1c4ea8c069b671d246d98765239d43a635586af003136ce77a920d00ca487c96892d3166e36cc59e4e558b56202245fc69b0d3e006228ec51d099612c433281571a3a38846d38a8b096e1d2445f8e550d620064874876700c6349477a9233230d43a625b874921d21dcc908c84f1cf53a0e9088b509cab22fc28e84cb096219940ab8d1d1c421a146d38a8b096e1d2472a8e830ee21d9c93983b5216149ce8fa91cb23d34c4c12c93109d07027435e9041095e007425b87491d0643a6264876500fa4c2414c8e9e9d07134402b807b10aa215c31180e30836050c1f3811105fe0e2272ac4b11a3a12dc3a480190d56395434284b11a3a00642d586ab0cca055c820801f003a3a0c42a885707160e2407191a10492050c6f8c76500ad22fe28e84cb096219940ab8d1d1c421a146d38a8b096e1d2445f86b10d5a224c44380191cf61f0417e8d2520061dc49548f5907e2420c2ed92fd1be213749828b5ea007007c10b8773099243a245fc51d099612c468e8e210d0a369c54584b70e9249cc77a91e90ee21d9c1dd83272452349461683f1092e06ec80188bea3d312dc3a4884f10ae48141f88ef523d14c9e3368b2aa60f19b45be48bf96c24bb45bf8637246222fa939c685096e1d2400c85ab0d5649cc72ac7710ece3952939c01f096e1d2474183b10712092477a876509a201ec15683e707e247a68f991dba60e2812741c4af003e12dc3a490cb23b612dc3a493251426270477a8d250e2d31e65b68b31100a2bba28ec4cb0962347434d80191b4e2a2c76286991c421a1425b87491d0647a43b887671dea349463c851ca3d312c468e869b00323b1433281570d0a12dc3a4852d10aa4c8c8f4932524e6460a991cef514264c1e4e092d9a5b23bdc58d4e838d0a12dc3a4889d260e1d9c1dd83271d0630b2983cef5113a12dc3a4885700c648141f8930725b33bdc7c48b04a40b0f9c17b8498a3672d7c5828b6b16362bb42ed9317002143a672d90e900f93b06195849c9c43132c2588e210ed6007426880791e061992710c76b09a201ec26584b11a3a4c8c332815723662a2c96c8ec10d5600644278e2124093b063b686bd013a213c76052d9a3661d7c3b584cb0962369c68e932323de1db42968d250d0a12dc3a4889b25b21aac00c832b10821f0443a8a13138246b296cd1ef0d0a3d6469291b1140a284c43a91ad138a312496c87d512122dea991c6b11c3a00628d9c4cb236612c434f876b23db47b433253178c5a18bc57151b389961a7c34d8019113212c433281571c422a2c76292a10ebe1a643b6876b0d0a12dc3a493170db6134403d91b3240b106c1f351b391320cac42087c1240a46cc43a5317913214b442a86f29caf21d43ea8e56906b20d437552f19ae22ba2960cb4526520fd45aa52638f361bdc3e28dbca4370ab4904c2ff06061d1a8f5cb1b16a22df426a8aeca35310146bd51a781e202828ccc41121d1460e43c8e571abe4c4a874c29925813e1e2ed8d109d83006419a8ec09c430bdc7104ef985320f9a760c59d0b56210272bcb5119b62cba710c299060647ac03e4da79a3a43a49508018949b2c745bf8b6d25da2cc48248aee8bd30c9c995451da43a486a265c4cb230512f65c18b8b16be2dac5be8b8919de12f44d444cb949a17a42658f871a3a0fc4545851d1b4e1ac400b8e1d25e2213c98b82d9099a1dc410d4e1d911e39226d3c5e909960fc49788685096e1d248d38c2da65233bc6d3491b942228048f94571965e2dac4028aec8a3b3e1c84384b70e9227ac28e86ad13ea30b401091f30f3a2e5c77c451d9f0e1a1428e85708bd3) (ReplayFast.packedGroup 6 0x1c6c2938bfb0d22442a9f1c1a9036605020a8c66902a14f86432886922221e9c9efc3f516a5414e00a801720a54f765c292a3199116468de859116612f662a68bd8a7b7160432e53d988be209a9ebc45d2576024a936c1a502f649b29e1cb4f167e2cb41fa93c2a7ab20a43f986ef27a706a423153cf88c2117c9e753d18ae6199a9e7d32f110a404c00a8c0b002e00643e089eb1b36279a9e6caf3044e2c629e2c6571c0d05de4df8a0113aa05da835c34707f641aa9cec95921f105a637a866d10d228144e0935713fe308c4ca8637098a304403685f70bfe1ecc42585dd07b20f5c0b481e92739493e3f9888683ef0fd4500894f21de0f5c3cc81f68b230d1c4b445199592146455c42e988b20ba461242c38d5a493c9e241779ad6200c693879f1aca00ac2b483f102ee0b0c1f388c7051e260c3c085910f094f2e3458a60a49f4ed4293932f104e1fcc92753c996ae2c449e3c5db27254f1635693b5265e209c3f9871b00e14f0e1a383d8a77f117c443471b8d5a06cc0d793bf0ccd17d62fa871aa783499c96593070f3e43bc4848b4ca77f149c81c53bd88b628f404a53bba47a219a6d3c5531b4d4ee660c8d0aa76f4cc49ba53b58d5a2212445c4530d66222a4c3d2ab169231d459c481da6e2261c63a89f28f9f2d3463a8b3c85cb273c6ef87cf139a0b9440e4ddb9bb63e523bcc0d5062909763bc825ca7671bd460783150e2d097612e83148d2f2d4c34b8b1ca763212c6c553af854242829d6ca1310f53d467a08f50929b057c04b48c394c20c5234bcb430257108c1f983410341013e4638bc3129a230c34b804f02554eae12c8b7ea753187c27583ad274f32d451292f2a74b0b6475053a38fc22a1a9d0c6790b961ba29cfc25916d94e7646391659ef24594451539b867e1bd410683971c124e667be89caa72f0bcc0ab939586020fa29c9c34111f508862ed86f5138233546be89051dee30bc0778d3b069e12fc110416d86561fa40b65391927e0dea466c01911994e3e72d844509393df64df836f1efa25a29c6cb5d1d122d7a696c341040e4e0c69689689d1726fc4b48e8b0e354e2e59e8341162d4e265ab868916b5486605480a50da5163e5218ab916be1f5443a858f24314e1e5868f6d161d146605480a3157a137428c5385898a1bd44df8a0118224d5c1ab8d91040e231c46589831ef215144b483451156135c2564bbb92ae211c26047a38f462e5c1ab42f1898a1bd4346868f0c6e4d8c336806d05e21ecc50289c1132a2eea178c6f506ae364446388d30fbe4e0c4e58a11139a0bc443b5383898a26fc61b8bba9a5717fc2fb80dd1a554e0658d83fb16814dfe04b8556a6fb219404792caa50b43e400b87e925094dee59e8dc1162d4de60ce88aea6ef2cfc63a8b4ea6eb2cdc63a8b46a6e715346f053718cda27ba0e8d2bb03a200529b7c55321f244f432a498d82ae199a367c98d0d9d4db64eb8c00a6d7057c95d8bc707de1abc1538014a6d33784743854d1cb5263e5028171079b10ac1e641bf926a05c2034c0691786263c0df45bf8fba138439541bf973616fc0df5367938226e49af5365843a0e224bac1230f6625d2367cb9b0b7e070436753638f6225d49ab43db82462e5c9ad40df937e253c09188cf178624945cd819d07b6037c1ec53098aa64c229b0ce5b1bcd204e00a8812a6bf1b3436590e511a6262c2df84c70ace1c5a9aeccbd1e9a21e29adc7b3080e219a339c68d0d1e2e6c5e18673081221a2112c2250fbe2732298c07d03b214c29acc6790b05369601e803b0e5d36462068da48a5b1d2425b8d910a590f366ec83cca6af131c3d88716a6ab3dfc0e286d28b1f21d450889d51402284c4e088e11aca200c6938c010ad20b0c0bb858f1ebb3d742535353834a4d460bd81dca4eb08346b250bf93aa28046b590bf18013ade5088eb724e94d3e08684eb00894d3659f87d516814d2e2dd8b6297d72e245be8f5f103506661a3920f1a62066405d8beaa6931a7c330534793b228529a2c6770cea231a81bc3f5206d4d0e07f8040a6832af454288aea4a30c5c9a0823f24a1149e31385270c4137ee3cc81a192a2284c1eb8877051e37ea095c1a102554d060fe8316832f0fec1a083d68257065c095533f9cb6449299ec87910ea4c4c3e59310a67733bc43b51a187220e241d791a0a67310445d953378aae421a99ac15708354cce32d84b501294cc63368b5aa45748ac5f2532f8d6202d292dc45708aa005a5f6c2271c120cfc5f6909c990b11d4642919f1c16496a996c3ef0616057400b532b8aa612d43c785a923494ca66f082a903fe15443c883071015316e62d8876a61313ac25a52fd8cc219740ab854b00f942fe33490bea577057c5f28e0707d2199c90f818d0ae61a0a954c15d24bf381c92f4531a43e14c293aca011d6949ce2088e972639124e37484930dd5497e00383e88a631bbc29886eca48b2e8404b5233a43e097a750d1d91d4148c621c88d2a43f19e4922513da3b2406a81cc4d90c4d406e3f490a480e3006488580709d83110c89e4929888a3b02190c8d312520c82801c54f00313c5e03d90388a1b0e5c19f82270a1938865668a9514ae05c25f3c2d908352a2e333815f053a0a6402284f50ca90f1e1e3857d17ce14b232ac01902ba199a297ca0513823bda296c655151614b476290f28a5b)) (q (ReplayFast.packedGroup 6 0x894688867710c621cc06f4f8b95b62b64780c341041a23ec4de8c10906b0ec43b5876d00ae076c3278141028620d407f867b01c53bf60fc8042844301bc66f876d0ed6088403288269cbb2d1c998938922b136ce26e894908460fd437a89cb13a226fc5008969125e255c6ec8e5d1a221f7c06f4cd992860fd42118cd91a7b291c55e8a8502d1336626e8cd892872d24336898a904f2ce459b8b3d2596262a297c5db15f908860378cdf0eda1dac3a4822109ae19240328a3b156229e459b92cb166a2c349038adf25ce035c50244d7a4261882110c06f19be1db43b5874908de019451d8ab115ee29e459e92cb161a481c59b819592ea1bd49b184c50c6e0bc49c18c111c5e38144d989cb1422270442586cd044a21e40b786c9032a256a037c84f00dd07b693f87d5249501be110876b0e9201bc5bd8b8316ba1e7c262852f121101be3b6806f04421dac0f68065166d07b63a4876d00de08843b588271a4a131469e880f03da01945a042bf809210cc1cf894283db13143cf87d510062a8c4de89c517c600f426984db09ae304c4e982eb140e187c69d8c010f02277c314864903da2c045278b3d057e2ba269ec06f0e922d147838f0117022f8c3368a0710da0fec0314827897a2d7c5b1933104564e2447044bd898a209c25e8b6b16fa4c1c4c5c689117512f63cf87d5097a480c50292ab10c9209e8cb8c411e010886110876b0e92209c59f8b8316ba2d3c26283f52609209e110806f0eda1dac3a4934d0b83209c5af8b63168e170459b4827898a262c5c58a57152a2b345828b6b16a2393c93783db0bb618b426e8827129234f43d891b105ce0e844c74d3d897a275e502886693171e7c4c58b4916de2ce48a28bfc9317131440189bd1826137467592c08b8308ac3cf8bfc8abb13148d742bf9f1645942ae898b0b810886037876d0ed61d249a68221057e2dbc5b48b5716d645142628803137a304c8e08d3b07624d9215fcd251b660afc69289d715f62d7c59b85db17de1e7c47d89bd26d9275e1d884dd1a4a176c3168f4b05874d9481642bf9a4a275c69e82c320a226a44e589bf098a3bf2110c06f0ed64d34360876d0e9210748318585057e1f041108b6f16722bf45b48b5716d61e7c2628803097a26f44a88a13182621f41129341033a0f2e8e4806284431d243b58d251b661d243b5876d00de4d3483182bf0f82172420e876b1a4a1db43a4882715f62d7c5b18b370f3e176c110866927aa26f45f189d311f6281c3c083cb10d94f563cf936d99ba018a831cd2520c62da45ab8b6b228a1e7c2628717137a304c8e0844b089a404a9a6c6411916484e30f84d90c69418e20e8d250c02418c4eb928ca0c7112c22685cd002e005400c903113ce27ac1a085db098a1e7c47b49d78c02349469e82c313ae414657d8b5f166e2c942ed90511c11275e61489a8858708ac9a687d50bb613745829063165d0afe037876b0e921724161921316ae2dac3cf84c5097a275c5b48b6b0f3e451455184d3057e16b2909c6411916187c2d08634a28b2dbc3ea8b6a858734943b58749058636ce59f8b8316ba1e7c2ed84c511ee2fbe1a08062858701bc20e876b0e920b0c4138b5f16c621dc85f8a10904f34944d489cb139e26fc50a8877098a3c02110c79f166e2ae452186e90c52193c571865d044214fc9b642c38b9234943b6876b0e92176c115862d098a0b0c33486ef091a47543cc91af11ee22945f18a0705ce0d6443342e785ce2c7a161c4c518a636ca115cb5f0faa2d8a037c22b111e22143f98889083a4cbc161876d0ed61d248a2806f104e11848e891351816173400a89ef07ea279c01a896f12ba05a2037cf590f822fbc955806e97df4a347ac8d2517de212c9ec8b41166e4b2c3cf8d06a28b3274229928d2026005c00a801926e2279c4f5879f227108ae44788850fe61f0499782c311121dac3a4822b242611848e891351816404c00a89e713d613742629144a42720a43f987c1111e34943b6876b0e924f54231866903521bc4314864f00de4a345f7884b27b22bdc59b8b2124262cd29ecc347164a3c842629202a51b349459f928d170501be3e08b57238238d4262806f13952fbe2ed88df109a273c4a389a917e908ae2298c0b2026005c00a801913ce27ac26e879f1545030e1a386f50bb6237c42688f7139e131c25f872b0e5a08a4270822b17de030c5cd4691910a1a44444528d96d22d749468b2c904f32749ec8827265e1184569528d8f3e13141a3928c91174fe444550ed89ba43b2831c3471fea10d2348c69120c518d632e86350ccd50162fc877981ba1de288dc66d2235451e1a383f521de107c8a353f1970a46f45c493f116394f1e5818b050dfa2bf49e38af2a8072c3c6c58ae0a80316942ab4e4b96a62cc47258b06a7ff2dac5f08aeca4172df40e38aec9f3f2dfc5a98b1d09aa2bba23ec09b24150b8e04d801d0a9e0584333419188f611f417181911f3d307660e814ca7fb2cac5858d1715b94fee2d485a5096a025a9fcc09b0132201a44bc8971b294fde9f593f5a43e19729f9d21f028e19729f8c6fd27251a462d48690a7db4fb490b49678192259c33385730cc14fbe95a8b12a7db4bb499892ab2546326498353eb8aa2299a9f4c30908a6173460590131a720d1c2ed86f511f54f969f28888a7cf154454353e58612) (ReplayFast.packedGroup 6 0x30e479b92029f372db49e58f9b1e6f1f0479b4f8b8a4601bc3a48893110a1f049e587a727e21d240378523112622143e093cb0f4e2224228820513d23e2c90985a50cba19a46b98b1316ae0fec6a1cd431bf935ce37a85db227224146b98b109f171bd47c591650bb624144b48a0513964fb2102c52300de1d2441a92dd040a3b14448841d110a503c3b887c10e9239ce7f987a704a62bdc59a91931619094e79185db247a1e9c37a93bb1ce628144e08d7d120a3234396834104a62bca7f9c6f5168646f45838b1d16a60d047f9540f8f824f2c3d3939127e32ce49ead13f166d4f2e37a8b4316da46f45b08b1d23560d047fa52dda5ba149c322810d021e187c27784eb1996442c312885d08be252a96ed2dd09ae216c444908120e611840384205a7aa1dc43a493e10f4e04749658af7166a2c346eb8a05080104763d386f50ee21d249dd8a05140e28244e089b9023a323438b9357097e3c8c17282049e472c4c1a08f22840b35f437a8da519aa176c482938b069e0d041a6862b15e62c3c55488a7185e08149e58b9aa7c32d0c58392ed163a2d4c017c20d074200ba9ead1651f361e9c9c88b3d00da2cda9c8c7a70dea4eec50289ff138237f49e44ed39da609649a08aa316c53b4e5c68b6119de2a8a291c5230ee201bc3a48ed3269a4db48d781a180c60fec1a08cab16da2e340d08b60a70713145b0536d9dea46dc677918fa73e09645b0918f15453b4e291877100de4f8442a84d68e4f1bd412c8b6312e22e02104cb6125da2dfc1048b1d2532131431b852d81b628144ca85fe8a4701bc3a4877318de4db4325889d0a5a1c9c77684d30a461bc40ed8ed31fcf503c8d74ed38dea4f52393c52d13d201bc03191af1fce2e348de8b0716621bd41cb822708663d049c8452d80de1dcc9b6864b18de0ec42968ed3203a322c275810d021e1c9c225927c8a5b01bc3b98c6f26da4e0c334852ca7070ec444e864b274214c403b86c30dda19842e2926d0692112c1c5452d80c601bc63783b126da46bc1fd83411fce46f437a88df27e22f8c2969382a7e33bd49f889ff10d93f9e1a086f504b21e9c5848fc51fce33729c1c89d0ee6192c9d08531237a2c1c37a884d120a1c9450281c310da2bbc3cc81db26561bc42e2938299571bd412c87a716c63f14318c4c511ed159e330865d09b2489a097d1af20c646bc5b68b8d14b62b448de8b6116a62c7431686f5098a108c1a08f4111ee32ac8b98a110f66159c33b8631025d4f869f0933125da088483a8b80a81f49dc5848b33163e0e5c5494c6fa81a46bc12c8c6ea81b4b4c5c6540b96da44e45b051079dea441aa04c89d093132ae8d792e7140a27fc4e08475222a0d0448291bd19563f12a03c5810f7d4f861108b8d27b32d8c7118b6ea7ab2c1c5988aef163a083460bc0db182d3fb633492771fda2c7a9c2cb6f13322bc27f6d277168a3fb45845383913a4e0c19191d9093d4e0e44e877323a62a6c6e3879103ae0b3c250536d80de473a9b2c337093d4d0667787c317154b7626b885b0d2146d600b91b4a58315bc2ea526fa7124cc46d4471b89ae216c4448691110a1c6c839830900e1441e9148259220d48de2628b62a36f2d8c26291b68b232d0c5b691bd16c2463c5778b311cbe16444cf5213912e4fa400c8017002a26f40108dfd13cd418e3d3825916c6418c5aa51f1898a48da8d8c54d0cf21972383c70710c946be8e68b44987b2c1c5988591187945965b68b6716ae41d63d3806ca0c747c46fe4f9b96c24bb45bf84c527c232dc7294f8b91262224442845108a61fec00a80172026006482993712272279a780c8931112221422884530ff6173241ac89319390886438939f04b24bb45b0919b117501be110806f19be2cfc3b6876b106a4d340324835967e2c641fd83410ed62d742628b870eda2c0c5b48065219e2bac15f81bf96322b245488a5316062cfc5a792c924aa0e840df45f59ace32dc9bb422180de337c11086f5168a1dac5b1876d16121d242fa934d1f8a3c0458f45f580de337c110876b16c6131437a8b450eda2c243a48b810cda2c7c1a083fb041a1b246bd92ef15e20e5c5b78fff16650afe41a905084431dac0378221269a1db43a486f5057e17d451d8ab116722bdc8dd8a79166e2cd4586920709ba18b426283db0742101471789491cda19d44c745f58dea1db43b585f515f62d1c9e48b11126229da2fac76d247a1bd42fa895795fa2d24589886387420d046bd45f5a47a1d240d0c62d0bb6137426286f500c60d047a08f3911ee24144e58799235621cc0d04435868e41d215fc6f50ed64d343ba876d00ae1d2415f8a3b15622ce457b91bb14f22cdc26e862d12922c349c2897b133e272c1c28611086a2b7c0738f9b03b6193c0a042bf8dea1dac9a687750eda1d2415f8afb27922c444de89ff12620d041fd820d1b8217d41b342bf91321db43a4895713d241444318afd164e2b94262863b057d218e37a876d0e92137431684c50bb625247c588fb10c6264463b8af2a0a322643b5876d00ae0ef40ed864f02821bc47c681b325b9255e37a876d106a255c57e8ae516260d041fd8c27874a35ea4abc6f50eda1d2426e862d098a176c4a48f8b10c62bcc1a0902918ed218e2ed84c50dea1d241c2897b12f226fc61b8f41182632c461389570e2e359c5388aa92356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18847ff80e71c1a2cb241cc069113619a4037883910a2214c03184d70c3e188480e84eb0c6a15cc2ab868302ca062c0c38953166a4b9c2028a05132a24d44858adf1ffe3b445909207154d254e03283411da2254c1d48b5492a71bd49b38f090dea0d043ba92e712a628144ff828f120a11d461185df086e399464a814d0f821f7c47c879118361e641309034a6cf1884086810f0c4a49f42348abf250a0ca41428799040240d61a092e7247a444c50289c1126a1c742f683669ee71d3c6b24e5d87ea05a63a68168907301a444d8f170cd2203c037885110a6018c8798ebb1072397275dca3b15622ce45a291bb166a18ac344817325ce21d402f8a050fbe10b44ca8cd50c12238c755cd990c1920e644d8065068220e47ac89429ba34fb46e893e09073014480885390b8e20e4282828d003e086272ec6f5182f305c5aa8af1163e33661a08d4c982f305c1a08d3c982f2c4ca058b0e8a5b39743a68cd8875335345784069982e018c334880f00de01a44308393075230e41df8f90875301bc43083930cd214b431080e70c6a15cc3418165183a2a345628b3d17022d349bd8a1d247a108c9748a0513fe165c49a8c23075130761c98c1d166a4b9c2028a05132a24d44858adf1ffe0efc4f4910106c130761c98065077e0ed437a8c1d16aa2ccc7e18e0c8a5b40d4296852780ca483475d86f50a4e4b9c51d8ab1167229e457b87dd0fbe141c5028a090c561a240b9874f26cd14b61df918d1d5501a6031866900d22cfc5c38b7b169e4b249f882551ee501a631480630cd201a430086450c924ee467a937b15d2131429653b9a7722cd456f9413a5ce504665b890aa7730d049738a05132a31c496e8d4d14d22b8c550874d15e20bc48ac52dd968e2b84887c0db12a901a631480630cd201a4755903596ce4e2c9bd86f50bb6412a755ceab16722d1459a88270d123a7481a4eab8682250c74e86f51a7b4b9c50289050bb63aac5a44943a822397469e8423128501a6031866900d20194906852716722cf43289412a06b41a456f4c1780c619a4037903507260eec1d883bd10b230e4887861f09a601948808af715be2c8437a874f182d443e4f4920325ba2cf281ac46f10c24bdc1998c3900d318a433480690c8a192438140698c52018c78b8669101e019451d8ab116722d1453c8b3d22022bdc34488270dea1d3c4ba819502e619449b18e891a9600c456f8b410f821f7c719917d186e05944d980689f232cfc5c38b7b169e4b2457593771faa40d260ecf0913d24b9c91e8a0513fe282c49a890508ea308c45e85df1c1610dc43b83d707b2443c9dc87df04c23e4460e541395be1a2483453e196aa2ccc7e293e09ba33c246e8941322b231d43448a0b15ca22f41ce9034a8272d2451f8ab502e6181a6e8ca37155a2c9c59181731ba150467e28b63281b1bd42628a209a7b397437a84c512861d3451083f50bb634f2a05c68922b14fb651d8ab127da2ce29f8cb3f170e467c8ac8b4ea7db2d145908b3527cb05cc49153e198ea1bd41a3904a93172ccc592898b164d4f2e5c08b1716022df459593918e9e4e6a97bd2f525ee1a0a97ac58125e94bde0c6818709414bd62bc8844a5c30fec6bd4703999e1c0a96ecb6715d20fec4cc520393d201948dd8b0d240e30fc56f51939d3604e289ccb3916ce2d2412a8ae49c5713742dd8e2aa0f72c6458991391621392ea058b8498b32c1c5a18b85163a2d4c62c8e4aa0cf2f0457c4f9b96262d2457e914f16d53e2e5798e19161d3cde0868f0e9b4b4c4c8df4d81a5c2503261ecb1f16c62c243648af0979f2c7c5b18b5517022bc426285bb01b6071c5e74c3980ca2cfa52ad38b16022c5c5b3817d16f9288681485f68e071bd4032870315ee2cdc9038b3d15be1314364884b1c5d1c6e58f8b6316123f148334527a41a019459c8b3713162cf2061cb631b7a2e02037c0c3167e2c641fd83410a4e01bc3a48a211d8a22444428a550ee22d7438d84c516d230e43fd9305170530e644888850612302c230889703522cb45a7896b072a193c7d48aea94ab149c5108ec51122221418487c1018601bc5c287a7167e2c641a087490ee62c0c9f2909716d22d3c2ed889718162f043fd8b829443030c58c8527167e01bc5c292a31b82281449a86950ee22d7438d853116d11a5658c8b0324aa2a4c41a8397165914c69518e228a4f030c58c852701862e1c0618b3f00de2e145648a9114a61d243d3808f140a27044ca816b0ee22d749a684c51f4a2da438b820f0bb6388c31684c10bf619dc06a907a8a4f030c59f8b1900de2e149518dc1140a27044ca8b7b0e9201943b88b5d098a18dc34a4523872e0e9456e420594422ee20ccd10b002a470a0a4c9e9161a360458f411d883e0662061c06f0a460814061871b0ee2149c32280e70c3e332c448889314aa27a488493e10f4e4eec50289c11282337497b8af481870814291806f18721dc488489e90e9230f408e8889110a10743e080c31ce5047644888930239030e3d386f50ee21d247c585db1e6e23dc48288fb12d2192c9d0802b12a228144de89cb0a6232346d282b325ea0fec8e48cdd10da2a9457a86770186052418a4f8b96262bf48358b269e6f176c4b489cb0e5a446c5074c3d8dea2d0c7f98c3d1126356261cc52300de1d247c58f9b0f4e4e4459c8b37098a) (q (ReplayFast.packedGroup 6 0x2ce24a9c03109ae018c29683fb12a627fc43488670f4e4bb24a9c89300de018c430888908a210744428835184647240a286670b4a165c9f4490784023042457cd4d15bd17b64f486f5247a37043e78a050f4e1d2c48290d30bda423226bc52d006222bc48384d70c92254c4c2cb3f16f62d3c58c8cd915d5254e45780310a5a241c26b864912a62cf45bf8b4d27162c5c574923d0f4e0e8c89849538cda254c502929920ea4dd24a9c66d1382265488a92dd12162bbc6fe8ae2915f14b44578b7b16fe2d349c58b67162e1bd42ed8943a0962ea2457c52d00de22bc59f8b85169e4f7458c8b69140a0d046a68531126a2bac5ae804724a922be37a852d00de19b49738a05132a2704457884b17de2d0c59c8b0d0c5632341ad85f8915f19b49738a05120a46ec2ed8f23162645940238d3c8b2f191403881af036640e4333420993d2118c10481af0a7e199a296c03117f21fcc3e08cdf1a4a223c997888900d206bc0d9845308c2199c33089e90a7e15cca0084b304b608249e04437966a2d4491e8d3484132814503890513b2176c6008b6a80d3005400c8e91280201e42b98984806300c403487030412165c29642098e0620e463783b5077e27a46d28259019101a60188839086e01bc0188839041222844308629235e01a4322864900c6418c97693b880d300c441c820918de01bc034483996f64eac5c047038776473a104c209086f00c49518b850f4e4f74502899519aa27fc23a8a0913722c6459f834110660fec49a8b8715922a445298c39086e3d543818aeb0c72036c7d583671736083c1038fce90672e1c5298b69233e18ac2ed911b0c1a3eac70b422192e2211c70f42098062473c03791af00d21c0c1048af1171a2c7c06d87a70e4e0d04057822107322cca104c031235e19b410482590f9f27a458e8b3115de4a641fd8399207d1c0e0378649008e135a104c0310c02473c1b582210e4e0822110c6450c42187c9d4810f09de13ac2258dc680d346bc0348b8d16de2c7c3d386f501d30d0488d40698442011c33691af231a4e7c12c8689163a2bbc94c8de31b1a2812023c65100a243cc87b853c8063011c01880690b2e03a45278a8d158a2cf45c08b4d08460fd458b938b00ca0d341df8ae88b2f0e4c5c392a325924ddc7c88a011ffe19244f48c55165903a60348031008e19b49738a05132a03a45aa8b1f241a242c1df8af081d319b49738a0b117a28144a083930b2e18840738c1d161e2c3407480fb150501a60188393008e203c2968069149e2a345628b3d17022d345b386f50846176c58b938b0a4f24140b840698cda149c1da83bf1ba100c60238069149e2a345628b3d17022d341fa842300622c5c9c5834d15d23ffc3248b2b0c420e5407383a982e20d3e4a08d30869b0e8c06d82c9859205c2018c06916f62e0437a8047169a2cf45628a8d149e2d9c2ed8b1727163d044828a11140a492c0188f6d230e37649ad87df0d2640ba0bdc34712d224fc6b040ef8bb61bd463a92e922b228143ee87df0d26265448288d70bee0d341a7907e80d3011c0778069167e2e1c9518b4f25924ddc58c83411a9a28045758fff0c922cb41ca8c5481932d541d48b1e80d303bc0238069168a2d5458f83410cda35345788fff0c922ccc7e1862101ce3832034c0ef008e01a4037866d25ce28144e089950b2e2184310861f00c61984879865d09ae3a6c0648349035a12cc2d0862500f205940bd8557250a254c3cc8833166a337429e890b15ee014456f45978cda4b9c50289950c5219143248c71277229c45548b0f161a2c442118e5c81df011c077852da5464fc20cecf41142103be0238069101e01bc296819d10c219b497380ef13fe11d46118063249607b433090f30cba3aec3e090d9028a15441a092870a0a0a3c29988330f2114b65a28b551f8a2c7c1a0866d1a1e1bd4825419d8cda03bc32886f5182e3aec5864125968e314c5a840ef9eb2209c4a1884b0a59011e034804707260eec1d883bd187203bc59e8b81162e2c045958a0f14f610cc70140ef81de049431088c90cc1049631486450cda1c0a077c66d2405011e034889b08de01bc43086290b2e06745278a8d158a2cf45bd8b81162e2d9c9c583fb0dea176c7a0890511f623ac4cf89cb140a2644498937b0cee19d415c93310ca22ba41ee80db01de070c1b38b010402083c18a8333051a2f0c075804711fe073409242b98bb61bd446f8be3098a1d348d591730e2e1f0415c419d80d2165c037889b10c218a40ce8b3f170e4a8c58c8c3916d2467c1a085db06661c2c0c78a110f82352a2cbc06f1136218432286610cba159c26c8627021e0d2403c80771d96112c88585510b4a16643de883a833b01bc03486610cba19b444d8861033a39fc0318597168a2dbc7e28af106821bd48148e328b2f051444d880f0b2e28ec5588b390d1205cc43c8e8910ea10745a087c1093e3b2c198917c8b2f018c44d806506820fec6e0833313fe127c611841d07b106760318629113619440ce8b451f8a2d8c1a0940c833b209c0a2806506820fec6e0833313fe331c61183d91cce10744c58e5124d101a6034889b0cd2306c41c8a8d158a2cf45c08b4d143a1f3c37a83f508464ba42cb8a0513fe1f7c611938b07b224140ce85db115d306e3348b87169e4b249f89377140a26544288063222e) (ReplayFast.packedGroup 6 0x9744488b8725920e1603182b987ea0d041a6425d90c20ed492a4209868e0e7469940df8062192c00086f501be06fe077811b9122046c0a8d1bd04b23f1208ec3b518dd046e031923d0682241450291f327761e643d38697171903be000803100de21841da8c6f1fe63b14442874b083a1f0473940df8dea000406f8b6d157a2a145a48ced164e2b943d383f5068e0e7443391f7140a018c49a825d176d037e37a80ef07261bd400080310bb648f44f4890511f62544502893101be3b1420e806307b20d8c0a280db0cc22bbc3348df881df00c4325800100de218444880df8bb627a44828a0527761e9c5c68b5315de2cc47928b1c8007134c2d78532800300c4037889902a20e4c00083b122820eec1de934d13d201cc0018b3923762c3457b8adf166e4c5c008407396d24c5c03940038dea000c5ab8b1325c22bf2001c6f519c2176c98b88fb12d2135c4de893112f2267c4e5871526ae000c71d851911ca30bc15c843115f63f2c588407396d22c645818aeb0dca2d72000c1510062226403780010c8218849a685d100d31f3c37886e9030e069c0ee400180620544037811d076a0edc0008b3923762c3457b8adf0c5e004459b864b00d203f2000c151023a24ac1db83b5006248f40008b6916322c0c57585db0c5e0d0400890cf16ba12dc32580728003054408e923d076e0ed40188393113201bc37a80df00c601a407e8001262e12aa06fc6f502a2047491e83b500621b0406f895719e9037e0a8811d076a00c43258ce10c5248f41db8393113201bc2ed811b000217045198a7115522c3c56d8b11163e2bcc3ba84dd084625241c28db301de25ec4bc82250cee19d406f84e68237338444c8ec519be4cbc22f846123a24f3c8d99135023600544e581f10f7504760188151072601bc08e8b3f23762cd459086f5037e193c1df87cf161a27a457b91a9166d06fe59c8b3f113201bc56f81bf166e192c2e880fd0de23b145fc932f03521fcc2e641bf8c5e131426e8e5f133e30dc63b8b0c823b00c40a8839300de04745a78b2d16d20fd420f83470bb608244018be115d60efc3e781bf19c22e1c66f928c90070fd449f8941140225a46928cdf170e37ec433420996d20e4c325864f16ba2bac2628fa916310476018815100de1bd4401820916920fd408e83bf0f9e12ae4ab8b56823b2c9c1a38b49083e0fd45428abd148e01bc572880d16ae04742558b6e901b22642e880fd0de23b145fc932f03521fcc80942098dea226403785db04120efc4f48969127e272c3e78bf50c5a0ae23e7c8990ba2323c37481352275082637a8393113201bc48380fd262e1f3c10440fd9132174437886e9030e487c0ee809b013203f442288430f6e2032483c8991d8a2fe43f9806308c648f44f481a90dda1bc433485d113324c5c10448038dea00c40a888990d8201bc314864b0c9e08244838a47157a2a145a48cf5164e0fd41a3841f023a10d4255c34d1625047659383470e9a131455e8a470dea337c5fc8b6b0f8238d44018aa311ee26f425584db18262ed46118b13023a1cb2483c8990c52192c32782090dea0e4c48387cf886a3c243e7490787262264762841d0f9f27a438ac5db0dea25a449f89cb17c20ae459241518062226403788610c52192c320864f00aa054459f8adf23762cdc38a8b3500c617d40088af68e2b2264430864b166e1d3426286411672137437a864f15be29e45588a3b00aa18a438a8b2100c601a406d8c7707462d1445289950f621ecc4a4898e8e2b1d3426e86f501e2397c6cf902d133e2bdc10e89bf120e0a22372c5db00230e940084151806201bc44c88610c820544327864b00aa1b04031834107f617d43728b0315d62da45ae84c5219d1b9603183fb068218a437a84d70d2233d434acc2715f91a4606d83fb0682176c47d899113fe24c463b808f0e2a0d9a2fac33305160a340fc8c610432128416d86e484132b741a384d682a300c41048150886b3f145b18b6f15e22ccc26e8434841301bc44c88610c9e1904325862900c648f41a080690412294c5488ac9169e2bac5c392c9069908261a086f50002135c1d18b4904122d1a26bc6f515c62b94104c5db00eb3fd415c4001868248f4000820916922b8403a8b4684131bd41a0820901b60d8c49b8931126a273c47d93c905723f1455e8a85084605c2104c34115e229a45508ae315ca108c104406991323b1466f8bf9265e117c230806882a300c4037889910c2192c320864f0c5205445a78aeb165a2da45ae83f5083e0e741a385db17c2131449f89410bea30dc500894f12d2258c33b85fb1a4e4f0c0bc83d70df603440c841518dea2264430864f0c82192c31489e902a2135c58f8b0f16162b6c589817b8bb605ea26bd23d09ae14b45998add164628dc5568a751e120d32296c39507322b8226bd23d0dea000426b80db06c624dc4988935139e23ec9e482b91f8a2af45428b491e1205c226bcaf115c229a45508ae315ca3c24104c1711afa0ae20a8c89910c219047628cdf17f21f043f980630412118c0a88dc0806300c426b88931112107441a852d0d220e4c1dd83bd22121a5497692a30cda4c9c3d38b1720d62c0234ad10913d21f3c6648a05126a250434a8e3b1e56089c5798ad907f63432348c03109ae20d444989e9110a14b44a99111167a3c0472186912236))) (q (q (ReplayFast.packedGroup 6 0x862136c63d04d90e1619f83849a87006c79b4d358d5e4802012c0a50049323e0db8c8e9a671d348d547778ea61dda1fbc34507ed306e4078c1a9a5b1fd49da804d193e221435b8d2c9a631fd444888850d3a1a9c44381b71a5b2afc3a38ac706021e5c8ec857507a115ae1d1856a9a1b18ac6ed41c1814a070267acce523b5137e63884de81df10a407745f5913e17d266cc871230507460af81d0999721c492541ef807607ba102c39504090f768c683dc869727e41a5494989c22522172c74b05c932de82881488643029c1904bed87422fb2655c4452409325604c91c6918b00646e34025804a2312647c09922991e2e3c5914298ef226c8a045599ec21562035c2a900d52fde3378bf698b30ec477446dd8032414a0b6c6dd02d908963a78224802318ec00844d58c721352321c6ad0c8502be1a080ae986b0cfc69843f78bbe0fda617c62d1f0d30763fe93bc912f1aa444b4c1b8e424d0260bd1f921b12fbe2e89136949309145244bd5878647f20dfc46f037d047634c811c979f169c8f046a38d4645ba253c55f094d2a8e441912095070b746f74a1d868219b48258dc08d8f0ee478c45b38b661b2a241c0a5014e120a0e0c1c10d8e3aaa4bdc68b03821b322d8c42b0fbe21ea18fc31f08fd142e82592e686331f2c37a8dbd0f5616ec3a58877186a0f5450a8a1714e22aa45878adb1bbe26e40e388230da61b442d883131efe0c621eac7cb0dea36f43d487ab098a1d2c43b8c35142628444e0897d1822142c1ea8d2c92f34b6c5ad8b471622095457147cf8f9e2d0a4abcb7b170a2e0c2f68b5c92a7108c6ee8f83241d084631082110c4d25460768b2e920f2c5c56d8b0b01e2120241ad2b7165920363228621269e187a34bc6971719200e5a68b510bda2d1a3e7cb530e2b108c8df46eb979e2e32372caf1163e09545aa46e1a70a2c7a34bcb6f170e2e047e28e2b16c51a4e58e8aef16c21b2458345ed8f3636f22e0d3cb16f516464228edb0ba5146689c8b1289af2c2c5958ee715b912ae4428889265e1fcc2cb448989121d543a88b0689132d843a98afa88fb2d5458f8b451702336457844359dfe0a2a218cb4d20462ba21ecd2a315d60ea66e08cb71c650e1606d839917a909ae328826a869f2eac59542b9927e03b215bc64f04a5097637793510cbd094e1df886083db108c15c41bf8a5a0e7456d41a196423c9456f40fd940a27fc23a81ed1f8a2e2c37e890481bf11f444640b7830e06e2034c8990ba201a443040758c5a176c37a80748063226432588610f9e03f2000c03100de000405b86410c42047406f889d029221841c983b1077623247f6866081bf00c405b80011dda190431080df034104763208621023a3bb20d0cb3f235e04764488cca81bf02dc01880df2699046e262930481bf02dc01886410c42039c30080010d8201bc06f8b85169e1e9c8778a0513fe24d44a084751846046c4488b87259204747ff8aeb15922a445298384823b2e1c9648b8515922a4499e93c31eaa326c9bc411b969e190412e8063165a27a469840df816e00c477684eb09de190431080e7000201bc06f889102363ffc08e810d021e18946e3927d047e0bec1808c6f05164a74292921f0dd64d44330411b823609643d38b3316aa43bc1a38a05069e2c7a08dcb8d14b62a645688b5316624a9c03180ef868e0e541d440df816e00c43208621000201bc43080631ec20e4c08e8c6f1d3a232433086690bd902de01880b7113a000403780ef167e44448d78b39110a037c3e093d481df01bc01880b7029200040778b8516d2046c57587a7262e2d74262806307f631dc65b88668293227432783bd10c104be1a383fb07323ea208dc89d00de192c06f8861170e0ec41dd83bd24ed03be01880b7113a000403780ef076221843258835223a04ba077c6f5006202dc44e800100de03bc88e811b10c20ef44f4859119563b1444284510912167c909411b8dea2274360864f0b2209643d384351d8a221422892130b4a197433489e920f635cc1fd8d4319e903be37a8031016e2274000806f0c9621841c983bb077a27a406f8151029221347f3872514f62c1a06fc89d0c9621841de83bb00a63b1467c889708a242ec24485390b8a006467940b7800200c403780b7167e44448d78b39166a3b1444888850f820c2489f8b370c9603bc9e98b3f235e224443086ed0726018c334910913d210144cc83bf15bd02de000803100de037c08d8a5315222b245c28b4f16d22d743d383f50bb61d5c262862d1c4643bc33b8675140a27fc4e08995126a11d46118fa50e2e17ec42486f90df602dc59681a111222e1c10192c91eaa456c1eb8693056e35d20d0c25d0c9e2c6463b8aea816f43bc4ff8c2307ea107c8a383d7016e429a08dc0df000200c488e811b112204be0d0936c8237000401886c1025e503c44240df800200c4037864b01be046c5c28b4f0f4e0fd48778a0513fe24d461181bf04ba22440318b8724aa0d04964805107b210c47d941bf8f4e43bc50588bd0c962cb48a38091028a2c0c1df805110c210c4330411b8062192c00086f5037e1bd401880010236094a218c6e1226614f2129c0df0062192c000806f10c20efc62c8c6f0e9622143e0825281bf00c4325800100de037c5298a9115922e145a78b6915d61e9c1fa8867140a24d44a08209165a) (ReplayFast.packedGroup 6 0xcac5758805165a0ec42258d2502da127a25ccb87113a192c0a8816b095b0eec73a417990921a7434d869f0d0a1bd45298ac918162e1c5a782e1259245648ad88790cea19dc5088a01129e05e40cb88cf124a07d203ac00101d61a7434d869f0d0a01d45b48b3f170e176c7a08a11095a2da42ed8b3f0682249c62484b9092a05445758b5d09cf131408444b9967e0fec5c3834111f627fc7a08a111592294c5488b85011e3d444348d91218a21e42b687d11e9912b67b68b4e85871db41294075800203ac34e869b0d3e1a1403a8b3923762d142e684ad0b9a46ec59c84b9166e13743168f3913d20ec4225838b0712039c11c82c30eaa2bda25cc151239912b65a28b3505c22ac451d8a7909ce2cdc26e862d185e3ce44a4899f19aa0d0c1a28c371426130443c8e89085a22cc5cd8989114e151425c84ac89cf47343258b3505c22ac451d8a79113216243b5879910c22e9c50289ff120a11d41a189e9068a21e41db83b5085a2b7c57b8d990c5e1d3c273419d8c963b6203ac00100ea03aa0a8c4950ed6177203ac69f0d361a7434280750682054447d896913fe28446e08d91011e0d5c33a87a71532296c568935d171901d60ce849500e9177632585d1001216de0298f3e892b22740a481db077a193c6ee876d00ae3e340a1814101fe442c071832b089616da03ac3fb068201d43b6876b092a2b9457e8c2716ad12561a085db262e38dc34884dd15c501d61fd834100ea404c572849516ae01540f48694892b192c2c4800906ee1e6450e8afc80eb22741a085db00ea23ec4b489ff142237046c8808f06ae19a433a8799092a2d8c55c8a4315024d7224ac89d0c96174468c849506ed07a61dd85f5001106761a0819d157a2dbc5238a851692456421183f30cea19dc7b68a13142224d44828a01129e177c2ee85eb02f20f5c1b388cb03d222aa50ec393140514265aa902315e106762ed8341124e23ec4b4892f13fe284461793bb257e1e642848589033a1e9c5c6458991321dac2e88c1e8a132d1c7b68b6287b30ca469e40eb800203ac37a8b6916f618ac59f88470d0a4a8c2c48a1d18720f648158dc11b3e28145ae899519aa2acc284860c943b1ac43598893143a302a2c4d2a316f618ac59f8a53108e2d3c6878a052056265466a860d0b12385a6bac89b07760ccc76e86bd036e3ac26b9cb6b0cc6404a50ec451110e1ff469248279086393441e416995a623346a68bcc81d703ac5b48b3f1aea2dea07eca111ed903ae000868501fa03ac0b4882716de2db43e58875142228049f7482782d203ac41391ae933b3374583482782d203ac34285db1aea2dfc6b98b8082d3224c35986b101d61a140b48b3916862cf42e6862b08a2221c17e87fd104e0ef424f81bb16822cf4965879d1aed209e4498451110e1ff456f8b4125961e742f2cb991c6505a607586b10d66224c3428169077a209c8098451110e0bf43fe849f093206ec1f88b6b16da2d9c955879d10da28746f18a050bca270450648278bb60d044498d7516fe23341fd845111f6221c4ff87fd1d6a2df2331c45120dd05a635986b10d0a46341a0889302d22d9c955901315ca0fec22880db1b82378c4438a0503760bf449a8f49093d05a62ed834107f625a4426899f0e4a3e540738d7515d223346b881c316560aec58040eb8d0a03ac59c91bb167a4b2c0b48b450cc62b7c6ee88268cc718ac68b904913222c8423a8cb10762017c3318f9482d31ac43598dc70b9903ae44d8685068203ac4ce8ddd1eb205a46ed4ddd877a19441bb499d877a1a1435886b31b8e00548858019119a404c00b803f0c56176c8e18e370ca213745fb40eb91361a148c6899d01d6376e5b78b6725564ad4815806513fe16bc199876d218103ae8c683410d0a176c6ba8a8d158a2ba406d8f4107f6213447d899f0e4a26447ca8367021238cc0758677062937667198af09ba32bc46b88b32933b463434286b10d66371c8098bcd133a34e41d8844f25ad26762ed899c9b8f11446d9c88f249d367e32880510ee23ca435e81b503563a4a0cec19d1f4133b62f5836297ef005400c801713cd2f5e84f802491870e8c56e40fd81fa0002218c2d5108103f634280fd08622ce459e8b35259618ac5fb840516862ac453c911110d21d2c50289c1132a238c9d9443181fa1a141a0911f086246f42ed85df157a4aac95a8a8516ce33b450487a7206a47dc4dc85e5118510c61a08a1d11f62dfc4ff8ba881fb203c07e8b39167a2cd49658ebb167a1a148348adf080a1ac4359888f0b9a1fcc44382fb08be38fc590839511762cdc3b58e9d107a2bdc3cc8a0281fb1a141a080fd0862176c4828a1d14262d347b68b8088634aac5b79159169105a61a085db143a2f5c71b40fd81fa1ac4359888f0fca221c218841d247a367c2ed8abd256a291c5428b67169228140b4893516ae29dc74e852e9b3f0d0447d8a1d13fe24c45a688cd230e29dc17d8799160234f63b6883c88630d0421885db255634f45b34431a47a0d0447d8a1d126210c207ec3411b3e03f49e04d9f911e0d049e08a0513fe24d448285db16d64aac5b38b490f3e34f453b806d278e3a745ab4495892a21126c6c0dd0cde17e26bac5db143935ce3e58f50981f1eac1078c0e869b10141a644df8c56137a6b0c79d1d6d0ffe80083fe90331e6c40c434b8696)) (q (ReplayFast.packedGroup 6 0x22b44bb898911ce129c1aa8ac909ca1de43088aa701ed0d5637a85e306aa116486e8ffb0f822e2477a877e86ab10143d3874b1bf232349d98a0b06ba22f424142bb82d20aec9558b6916ce2d245b691651a1e1bd43d3874b140a281c8468dd7138226546ef84b715fa3234485877104022b943288051077e0a34854853c857705a42ed82bb14a62a445648b7b169e4a8c5c2862b080a343c71187a713fa281450480d501b6265449a8cd50c1226e4559897b097e1de400688ad154e25dc47380f70c220a4c27242bb8bb605a42a282bb169a29f455a911f16a618ac1a287a70e96461c50289c1132a36349d942bb8bc611641aa8b7f0f4e1d2c5d48a051bae2c041da82ba86ab178c22c84050dea176c336862b1a1e281450589c1132a33543048905117a2acc4858c711b1a355c4718f3511ca12fc1aa835b1156120c64688cb15de048c1db8b0705771e941c582390575178e37a85db0bc62dfc5958ba9067e412a2f1c6f50bb619b43158d0f140a27044ca89051aae0cfc1ad8c8d1661178678b94068577442c35985de838335f44a0833f084e24142f085e31b3222ac39587cd11ad03e6315866d038203e451f8ab502e6017c220819f057626d2367c6151c0e428c06545c7871642141c840f98bb619b431581c1129228fc53e8ab502e6017c6a582f50a1e26aa05fc33f08520e542938ebd06fa21dc64d80bf01f116c643c8875083a1f0451e4527867e10a41ca85268a1f017c34488bb0bb618ac4a486f5067e2f2c48288fb0e4610e44da89bd26bd0706344862b0cda176c6878a0513fe28244ca8cd50c1211d44dc8c7111c616c436581c10d9907c68c88b810cda2dbc7e08ad5153a265449a91970ef20d820b4c54500c605a40f8809d0b8e1a142ce85a70b561b3c28792ab16d22d9c5a48d0f140a27fc4ca84751216336c43c8e8915ca2c9c20e8b6b076e0e2451e90f904921e646cf806d16ad143e03181690b8e07c42ce85a70d9e168c3428585101e1514287939d21f2055c3cc86651dca0fa420e87d9a032461a287cd250fb22dec5a792a31706176c28747d9915210143ed8b7d0fb23a223edc66d1a1e22ec4ff8d1908ea16c23ecc9811a4d1b3e3428b8716de2e047e2866d0dea22ec9238b630ca21dac6cf8533161212dc106874f25dd171e0f8816900c6151487988a7131a171c36792ab16d22d9c5a48b6b1a1e45143cf8a0513fe2ffc03689c1132a11d429f8b5719ba242c705866717422bf4572841d02be28744fa46cf80c605a40f8854521e626342e388a7101e34942c280630bb61f648cf8b7b169e4a8c5c1850f91c218ac2028d0f0f3e1f6c5028a09223634fc4fe89c10c1226e41a2835b0e32129428786ce8fb31f64454c8a916991f6603185db1a4a32fc68787d9140a27fc7ac8995190a17dc21584c51a322d6a65fc669260e19743ea853f17fd1f6628380630a8a34948798d0f140a27fc4ca84751c6649c420e842b257634643ec924515d228761df8a248b8f2dbc2e38b54931b15444c6939c8b8f10145c0866d170e3c1c8f78d0f13fa171c50280db13822bc466e86511612014480848a783e2027404d816900c6203c2a2846b24be055c9ce8d25143a1e865c08fc516663c1c336833f222507c60b485450f421af47788615036206d40db8ee507de381c332841b00f2062406581f08f4305a4031880f0a8a177c3d088a7197e0b8422a8c1f24be49a43ecc7d925562da45a48b6b15fa343c3cf874f09611f6669285db1a7a467c5bd8b4f25462e0c581862b1a1e23843cf820d140a1f6488d89c1132a18241a28fb10d9d34f66928d3d097b1d3425e4d3d9a322d345be8b01080a1e7c3a784b110cd34662ed866d0c561a244a48d1906860d1436788a9947e2ad49818b508d9f1a24315866d0bb6343c5028a09132a33544dc8f35156631f44728f4511521b3a68cc8fb1ea627fc8f64cbf802a302c522910b0032005c4669013072225744b78173197d229e2ef8b8716de2e0487f8fc516aa19b422a8c1f080a1bd492f8b8b1e0e21a44fe9269222628141ad8b0913823dca3d0c5450bbe05a4031880f0f42229c60f8a1d943a4aac5b48b49164e343c8a28429095128762ed8a1d067e2cb45958a37155a4c0c5974c1fa27a1edc4ac825f1dca4e5a50ecd2511f627fc459d1870f3e4c1c8f648a7802a302c00c801715a623348098d3912ba25bc9f247a182d2018c2a28b8716de2e0487f919116aa2ccc3368405067e0e547e09385019a1a4434a826b16c647bc2fac5f500d91a560f08185272d1a465aa8b33072a0cfc2028b871612479450185f58f3244f22efc09902ba198433385731dca3c5c34183ed031607440f8c1f10aae007c15641f18aa60aa4049416980c6151470e888f265e177c34286b3002a302c00c8017202600fc0f881691e1a4dc445d8bf70ed619447e445df911e38744448cdf230a117469280150032404c0f889eb26e2176c3cf91128bbb193c7c643cd879a21e2127c28d05120be4127454580ea018a059c6b10d66224c059906f206112e64ca85f88577335424041799ae22f74104416d88be36ca075cd630f42150a03ac00101d601d40b686f5167d05b634e869b0d3e1a140bc86f516d2302c5c383fb09722d74316816d170a05ac73c8a0513fe335423a8f9521f6039c15d416d98162da444e8685092a) (ReplayFast.packedGroup 6 0x37742b54123801a11bc2a283c3024634940c98b7b16322e1c5c192a30f3e219488d8a05067e2654596817318b2110c7a5419382460034016836d1a4a176c0c98b17149e2b145c08b7d0b822cac3ea879f00120cfc89f86290f76237c42688fb16b624fc4cf89d90e4a26446ee8c0107ba2ba42af839901e235c40568be11d721f5c308840b1029064e2ed8d250c5619b40c98b1f16663c1c19f8d0711f62d8c4c88ddd1bb1064e33685db101e1a2445d81931bba137c20487d50ce50db62a2800d005a048c207836d097a2d6a207c44307620e2c1c48ddd0066497c1f78e071de236ea1b6c5db0a8a003422183b10716039c1b5802d024611bc1e1862b00c619b40b98f071a0e2d8c6ee8af10066036c89283f113f905ce31585db0902103c4cf8c371e69048e2a2800d005a203c3ba80b306da143c031846f0bb605cc5468b8116562c0450786f5067e08343a7839712d2237c48a893f13962f8c09141738bb61514006802d101e1dd4059836d0a1e018c315866d0dea138437a866d0c56176c031889b101e1a2445d81931bba1dac20487c1031e0cc48be8079082605cc6f3450f91360ccc3b683bb1aea4bdc4c6825f0cc201ec03b87b70822057489e8845094229142e982b503bd0db65488ac916f62c645c392a3165a176c315833f0e1624fc4cf89b3142212047d58d4b1d7a017c1b68ebf1a09048e112812304ca0dec2df843b064113865848b33041a1d3c1cb833f0e3630fc6ee8af089bf2aa45388b1f1616241c4cf8cd5186e280426f4173883a287402f802701b62a840b944099a96284c4ca8905067e4ff20c9c66d13162a045888b631572290c28740b3801a151422183b107120e2c9b0807900f61ed49b9917d062e45a43b68d75215d00b60068545078600b405988930892222444588870d0a1ac43e08eff100e24b417083031dea176c0c98b7b162e2a345628b7f16fa2cac89f843f067e2d6c58087bb1d3a267c8c692f083273bd4449844911121a14692846f0812018c1f383f10cda18ac2ed886f140a28244ca8cd51372363471988e51f2a1834366819309c2256a204cb19165a0cfc88d40b3805a349477a84091072446c529866d10ca28144ff89c108ea294458f8b8d06b638a2016c00d0a8a1a5c4498449111200b407584a70fb61a1405989890032233488587cd0cda005445d9049007e2fdc5e683bd0ca2470a34bc00d0a8a0f0c41c862b0bb619b40318833170e297c54e8ad5171a1a5c37a874b0f4e239c8688b33067e2e8460e48e7971a1e9c5c3800d107219b4315854508860ec4656838926c2039c03d854d11ce2fcc584925119ba501c4de865d19621a147ca4833907211bc1e1883306d6110c1d88cad26c2039c2ad840e983b2bc406d8399209238cc4528fc10d0e1a2c4cb84c7081a102c1728bc4906719b42ed862b183a2c645c28b2d067e1e9c38589df133e26cc5088a05132a20ca60ec66d252a096458e8ad11532296c287c1730a1e352a5f9ccad0886289400980ff1bea2bc41f88d471c65103e336862b0d1212044cf8cd5186e28044da8a1302de31f44ef8869255a1b346a5805f081e439417a843c97431dc452ecd9f008d294e315866d1aae26444ca8475140a219490a8a518d124c9250ec66d0d1221e447a8d56925b0ec43d2467395da4124597440996f62e145c38b8325463a9c45b431f885221dc64d8ebd19b61f7c3398b9b0116282c5e1892d117a0714204831e8ea71d4c5c349c98bb633124d5c3f11b5526260758017230a0aea4bbc7bf280e2fca473c55311b21efca03857f21b2347478886bc91b3154c6d6932b2542493487948ad85fe0a12454c31b1d291d4e5aa8b8d17162ccc584921518361d4c3bb89c91ad9229e70e888f265e129c809482381d6439c15d90128fb703ac87382bb18151f36522910b1c5a34e2391c0f30c210eae70e888f265e03e41d58ad28bc7381c15645bda2ee04fa2b5caef1c3a223c99784a7179914c60ab83ee89cb2c7470e888f265e40c4253c6b308ba2222239c33f12090eae3598888862726d44f1882306260d74347868d17364d54528435d9426278c4da86d110f611cc4114355986233720b4c99511da24d42b5400d82d215140068b1916262c5c5878b1d04b22c7c1ae80eb005a0d54818435d96322c743a5866d0c5629c45548b1b2486297446c85bc86ab117415d40eb81d6057c1d542bb82ba4c3404c86b301ee4f5a07cc45b08ba2b4a07bc5530ca903ae3fe82a7183a021e2a98796805b1ac487385510ff62eb43338f17280e0f943c9400d82d215141e1800d10722284043866d01d62da48cf8b4f170a41a468787a70a622bac5028b5d1d3a00b2075c25901f24e7a043c839170e2a7456a8fc523222d545c6866d080a1e9c3a5886f140a27044ca8087280a3232006c1690576151435890f321ee003407b92ab16d22d9c5b691651a1e1e9c3a58a05132a375c4858afd15ca1dc4023400d8b0a2d3c5a68a3f14fa447c5a986f50cda0d0c1a2833f0f4e1d2c8468b23230e12fc22c90dd140a281c0068ffb0f8227044ec898901d62d4207bc0f716f62dfc37a85e30e962ea422c90dd140a22243e085a91afa21444278533257103de20285db0b0a19b43158d0f140a281c50489c1132a24d466a860913b226e4559890b18e236342fc88e311ca25ec25f84c5001a)))) (q (q (q (ReplayFast.packedGroup 6 0x285c50c83950c6e13142dd893512fa26e445e86d10a3634545eb404b93d2012c5a192a727be2b4454c8a5b16622d8458e8e630dea0e542628e051426284450c8e8b128222f45dc842107922e6a025c9e90f960a0c7318a131422285450b8a19126a25044be8d7d129e377c4dc88bd1ece012c5888637098a16ec68a851b0582009601286d08097108c3e583f312a60f5c0258d1b186a2a9c1148395038a02ec15e819080971f2c53a8a3700962c92141c7cb147629e45588b37161a012e37a804a84db00b400688a1050609b42958c6f130914ae3228107076e1f3c311852b10c109b600688070c920a0c01680010d0a09b2403c28300ae00b40008685001a1f3c13642839142003401680010d5e1aac1da88e1118a237c11c838d020e01541c4830105f60c248ec879705060b6c32d89768f9f041c1db8d432385157e5228ffc867b019459a426d84da2d145c08b1f068230f2136c7cf00ca2cf459a8b3715ee09b456f4255a5922bac58c8255167d00b6006802d067a191446f448989122e14581875d16b9137e8ca866d0abd0e065a68b7f16fa4c3c58b433d914200b4006833d1dea20e440383810d0a137c3a948dd9192205633388dd0cc10e0640a91e51c4a0e02403c02d11be20e419e88a1001a3a74031868f0d0a201c59980c9867e0322403cef509bd1a3e310901d12ce1a3a19ec02d114219fc006883911be238419e8685100e3bd4677866d1b510cf630f8621101a13bc087925b002e0a8c11f83e7067a0c2a470c3b51d19237e69291f5220e33bc4ab48d996fa482c7af86d08c331aac3578619148a313a419cb4f10662e0a460cb8316362e241aa8b04867b0b5419e48a98d561abc92c48a788aa42c2445d22d19d520ce5c28b030f3638621c0ccef07021f6c4118b4f161e2be49cd8b5090470e541cd8af2902b0e4c1c08807963e200e5c38b55171a2c245c58c1b229d0e0667787db07022d3c5878af916a23c9c9cd47db96162cbc5918b31229e2bd21c0c4290c42039c3ed86eb279a0e023edccef17a11dde4018b528dd70e546904673965e1e6c59845bf82be0c4c086845501960fa40c480e489ab2c2c5918b2b09aa2b722afcd8723f62d72272cb2f16462cc44548af489c3187c31084b304f72324333410b88aa115c462402d805a20e41e1800d02161914270877725e609ec86884e50d0a1aac35784df002e1e6437544e589c2188480e868f020a442c25e85e10cba1e2c33044bda6523a841eec2d9043509ee006864507ba17843ed8621203a1974330810f0f16442a085c02d1072003425e855f02164bcc42c84e50d561abc00b86eb0f32178413d925b24f91396006856b2652139410d8f170acd15ae2f086610cba05742a8878b00e1139615492511bc21e441c485510612202a085c00d097a157c01688390cda0f0c9b5815f178e018c42c84ff0ad6434408586850b7e4cf42028b94821700340af8bc70ace189c0858672897b00b441c800d0eee139425e87990bc209ec3c087db8d561abc98087bb85b6086a3c0c61f09b2197213dc3c321a209ec2b347778abe003213dc68509bd00b6450800d005a191474e8e8d076a157c2708a2d05521a3c35586af002e08cc94e81ff0dd61efc2bd857f04f51bae8ec92f88d1f188480e85df022113869b5815f178e1a3c35784e100291a3e0af8bc70c422f942ef86739dca1784750910a8b7f36ac99e402d907219b4006802d00aa157c2df86730c52216442a868f0eee1e642f085670d0a137c37547778552006c9948de10f223bf42a8880b0d2f0bf4145468fa74e08d422a8ffc8ce7006c00684bd0bc219cc2b386ab0d5e13fc785467385520ed49d3823524b64a74355825e8b7f4bcc272936b02be2f1c42c88550ad6093c4fc8c61214115ae086845508ae29141c6455f8aa623642f090d90cca43a40ab82a70f2e0c242a2c3e70a1f0b7420d44e5a5e64dac0af8bc709fe187c31186af2216138615391d92142103e16e8976805b20e40068649077e103c01684a7097a1e642f085670d0a137c5c3806d16c5137e4ef89ff08ea4cf225ec2a91bc21e442a884d910160c2497c861e894f041c606440f8aa623642f090d90cca34748748e9b0d2a04f430e8a6b0afe1342016c02d25e510263248fff1eca115469a43dd801a23641ee82a9265237843c8821b0aa24e9440543dd8c8a4bcc4068d3508aa4daa189cfff020e0edc7b286ab24b63c3a0e5cabf071902ce02080430719012e26286370b7636f43d487ab062627044ca897d1822146c103804b118234aa016c10102be188c5e384fe801b1514006802d16d202cc4498449114e2224253888716da1ac495588231dfe201c6b99083125a0bf46e68b27140a35f43bb8afd07763a740c2c49f093206140ef40b380c600b45b38b6f001a0f749558b690dea2a1455e8a470a8a02cc5b591450f3e2424470806d140a281c4ff868f0d1a2d5c4ca893513b211d46ee840f0f0221dc5728b2705da036c1cc8d171736072c7e640b3805a2d9c5b7800d07ba203c5b486f5150a11bc2a280b3164e0cfc2878afd041a1d3c4ba8397044e3df448a89cb142209944e682251d7a1f7419043dd805a0db65b78193a73e2da20b9c06710d1048e8148d16805b0034016889b101e151409184491b8e4cbc44484e5094e302c34287cd119a19b445d904917ee) (ReplayFast.packedGroup 6 0x1e6433492cb250a369c5ea8197103a0a3c5e487908167018c006804b00021abc35582f103960cf405992cc8397041c1db81ca85e3018c006804b00021abc3558685076a11a411c838905e20e34083847d11ba4f02178c41d08d20bc423e852b23b111a623492d686270ca411c828a85e3041c0e5c1cb1ec90bbe5a28fc3170e2d545c08a5f153a2b5472e8b62832b11f41368efb14222804092c66d25cd02ce03284cb15bd012e012800d0096018c17780b30d0a1aac357831f024a170430183d6824b1abc3558685049e17d40ca866d05e204945918af913e60cfc10683970dea1d3c2d88f7d142102ce1778063001a02cc322804b004a201c30f85c109a647942538a051afa0c4c5a78b2315f22d441138ca6862728144e08d250c322cb457a84d5165d0bbe031802501661dac006864500960c4c02986d105de1a1445484550b7e23642758539096e22cc5c38b5516122e2c2028690916722cc46eca0513fe265423a91171d122df4576890b16a123667e48a2d0c3a4aba177c645101a40742ef925b260227e4177821a8da31f6445488068d231d3c982442193021b92173d39507d9093e2a990e90fd22772092d36b002a1074153887913564282059c04b004a003403180b3024a17048f786d10c920b9a092c24f0d0a1aac3578125063f1a4487f4125832a0c7c2fa40b3809600940068313016610840928b4e8843018c20286e5140a27044ca911708422c045be84d58f3e3372210c66d09aa1082059c00d049e1aac35787d9115243a400b801510b202ca3ecc45520351f3e422883b05fa0cd2201cb5d04562bec2018b2485cf012c3d587cf08521f6458c8af316220b9c58d82270eaa21dc6bf8d3a8fb319b426a8aeb15c62b64576875517d91eae5918b4715c22be4587868f867e1b22265c66d09a90f564258010832b2d345958b011b262c5a064c20d0329012e012800d00960f545c084cb0bae2ccc34780c90d561abc46c44cb87aa2e0400680250096175c3ec87aa87ab0034012804b0c8a0f542eb868f0d0a1aac35788d9099609b246cc645077e01440cc83290d2a0ad4749814305fe04048c080e28d1f1914347901d0c3e18841df85df09d604048858a2d065208cc15a44cb9a4a19b446c8b4f09962d4246cc66d0f9e186453f887b8f3e2c6a1eac00d004a1db4025864500c6175c3ec826d100e1a1435586af07aa2b4c80d913d083a14aa403cc1f203a18842ef910a8fb319141df80510fb2307c80e85df03311f6602886ab0d5e066480d8329157e0ad22ebc645076a146c2eb88a7203a043c8854409945a044474243d58f9e336c5088a1707aa28044dc84088f9f19b458584d515b9012e012804b17022e1c5b1806d0f3247bc006824f227a43e435790fe8f57032459946e590d2219c3cf93068aef489c33344098cda277c36586cd0f3216bc0e38f5b1799012e2048025001a15dc025864900c61b4669286d1169e186459646d19a4a02fc30c8125824a2d3230cc33f080a10a41ca8c5514020dbc4b48ced10d102fe5958b251e4201b2025c26d017e2d3c5968aeb00962c6205fc26d05060094128880f001a180433680bf1422280448491ec8aef0034031824f0d0a1aac35785770beb2d3c95182f08aef0c7c5a68b2b119a10a489e852b8f321f6218fc66d05e22d1c2fa8ad285e3343c4ff847519b621e469c841d2035093e60f8576817f02fc51f8a7d156a2c8c5a38b0f1d7a1d346e292dd05e21ecc4ca8879197a48c480241698432093a05fc6f5017e05a43a68dc526c61ecc26a8aa914e228cc18f8b0a89ab504468740bf95b628ac5508a6915ba343c2c680be8813009400683b5114e1024031851b0aee13545bd8b4f15d62e0ca08890889ab00342eb80e7004a0ed4453851b0aee1024128852b05061352301ca111402129a2ebc51b076a313c3138211071608d43338457157e057c8ee451b876a229c28d88a88aef26342ef8070894f19b4253452b969a2d6c58b8b7d197e314a28dc3b5114e186226ac4d5024b19b409244d58cda10840b484a7140a23b462991ea894f21943cf91ec82d319b45408ab914862c440b4900e88432b8c6298aec88130ed425384088193032458f43d79cae4c4443c43d59422280431c8f9715b50f26100828686bb187c31084e109de2372141c6370c722b8a13dc61f0c42136413d426d949e2a345628b4d16562ba458b8429038b0cfc1a6404b867e3532016c53b0a7215dc2eb4025804a09b40168de5004a09b4016833d00ca30e457b8d8116410096136802d00021a1400680250c8a27a40258da506320a0c50988ed126a25046be82bd038a0e4c4508e8c838b27a40e289fb09a6188c07384d506fa03ec9634319968a3f0c160c6e517010af659e8b4d15d22c5c1f9902285074a7c731928b10f5012e4508e9c804b00b4141800d005a0004342826d009620e4128933d142228049db86371b4a07143ab80248097228412881190c920efc430883911be1d243ba804b05072d145c39063171909564bc8b36845323645a841c584aa2d3a012c025166a2d1c5878f0907a90096012897908460c6205dcb7f16b631cc5be40258f962cdc5908637098a16ec37a860306ba36f450b897d0f521eac4dc80250a35012e0258b35169e2d4c5a38b0f1e1218dc1ea404b93d2012c87d92c9170a2cb45ae8b191426)) (q (ReplayFast.packedGroup 6 0xe2430e823905f2014c016884f0309021e031800d000e000435786ab004a11bc04381951872333c61c920d00ca4b3451d8a7915624b2c59b80c915ed065644d83bb00120ccc3b68649104e015421a404b91360ec40e5804b148a42aa043c063001a001c00086af0d561a140128703118a20e446f8087032a18dc5ae872716c1021e2258cb5071249f417f8307010d065641c866d032a4f746e091ae832b27fc504847513724b0c365934b171902fe06d836680970cac225818480270c1c3cb4007804a003400982ef0096001c32280bf0d0a1aac3578195113637743b580530496102400b82a3088a0cac1f38e5b08220c5c759424b8d5e1aac00e815f002a3f24173861d08d106562e083c31dea19b4868931910c902fe00680070c8a012c1778013078600941ae861f0c42377408284d309de13ac4b3910b1a4a3bd4979844505460f9c1f884110436018c8dc821d21a2219c6778a05138235f43998b85160623cc5c1400780960bbc0098025001a015c00386850d561abc05f889b0872092c0ca801d21d21114195824d0616209c42a88571956127c72d841307c6077c2a580e3027e199430e917e849b1f04181824d07cd065627f8421032910e605f8017088a0cac15183e707e2104410d8f1d104e1d2469291ef0dca28144ff89c108ea46b4262938c8843226c0af801505ce1114195841307de0c0c413885510ae188c24f810103bd09361f891ef0423108443a419593da279c4d289eb135a27c43aa8dea817f122491493251426285450b8d7d1bbe26e491084df2315001e1778013004a00342b38f170436001c00d80bf088e111412681ff07ca199c10884d90222192430f40bf800e007c02582ef0026018c0128195113600342b3866908de497c0ab92270d06134c27f85a90b36156c2c0858510761d242e080bf17062d744848b970ab9093e5848b331a5e0e5c106833f273102fe2e091ef017e093c25e840d081610ec21c82f1121236e467542f194ae2a545668bc4800f003400985671e2e012c01282f1088e111403882ad000e030c80184f50aed001e0af800721410bc602582ef002600940ca889b001a159c78b92bb056a497c0618157244e1a0c26984f500320cac97a874910ae32ac1f882f0897b47bc4458a57152a2b3458d8b0501922d7a178c24f1706046c5ae424f9a4a47bc37280bf140a35f43978ceb044e2c120cac04b11bd030e02280410c4d012e0098025001a012c32284bd1bba030c35586af049e06541788a2c8187188480e84e11192030c92f801b088e044225ec00d009619141778025097a1aac3578195118a111415390a526c23bfc03d854d04361e548dc857f26122a3a25ec6450c3e188427784eb01860aa48bd88c5088a12f48529339062f086c78e40c38c4a03149b5844503a1012e1778013004a0034061804b0d561abc127819501660bc600b8445203502ce54786490165065635786ab26d6111400a40b3934a279c4f889ef13761a3c4ed404b801a159c78b80b30096007c154898d043613fc0ff9227049a001c173404b801a012c2a687b50aee4dbc02240c3804a0034061819480970034025856685df003401283bb00260bbc35586af05e21324322877106ee19fc4628445064e0c5c26a82a304664cb226ac40902be381c1f7821911590c5e02886c7051627e40fc831689930eec46f800906661db4324805505160a3455f8a4505fe08cc18bcc6107cd0bc600682ef0d5e1aac342802507760bc4322877106ee20e44628445064e0a9c85283e726c21f0477f83f10a9a0a148d282010f3219b44378a0513820c5c6d48b86862f36a46468b8c85e3003417786af0d5600941dd80c300120ccc3b6824f0c920154145828d157e4dac77e40c38d5e1aac3428839118a0c5c22290a501864be2177c00d004a0eec00984c90ace0bbc17844c9801a00941dd80130c8a1dc480e83770c42011c464925f088e111446242ef801a00941dd80130ace0bbc0cac025001a06542b582a91bc24da43c88551088a202a234c0cb0826039219ec3991b150c5e41c88c5088a0a9c9b592f30aa62efc3cb80c38f321f040618b87254636a2061c66d1b522e3437a80c285e3237c177c89b06661db497b42b5813602640ae80930caa0ab42b98c2c832b00348798013004a159c2f0932b25e602ce9b5815f088e11145e3807080971a0c0ab86670422154c0204013804a110c00683b1195a043c65a83891eca004c355861d25ae3bfc93e82f905fe42941f383ef1cb6196c73f84b5093e132444d88de8027004c0128443076200347b28cad021e02cc1c4804b1a4a497c73f821d11be226c24f849b06560fc472d8a450dca15242e18a05138235f40ca8b5d19c215720cac1950c3616b43e08ccf0e590656430861f0e922e4a059c645101a40744a5801680974d8403d854d04be16046f083168027003401283b1195a043c2218cb50712146c4538a25148a004c2a784f50cce19740ab86830af215f42c085ad14d619fc44d83330eda2112012c00d00960004342806301660654324802500ca30e49068b3516421bd430c4025801a012c00086850166065403186af0d5600941df82ef278228144ff894108ea3bec95f8fc316aa47bc15a8b3285df0654178893f14223bec95f8fc316aa2ccc17782b586522ee410e82b485e328044a7918725ce) (ReplayFast.packedGroup 6 0xa6c95e85510cf2487c6f3850f24b90a6e46282a7214a0f9c77f872e8473192c3b883b524d221841c592bd0dc609ac01941ef800e07bc342869b0d3e135446284c904963bd411c424b88aa42941538eff19860e441c483b71dd507be03181ef0cfe06146928ef5032633bc12585db0b8610742148ba724be4aec07b8a0502ba33546be82bb076a0a6c1c5838909a6039c10e86110e6618b45ae42bb99de3bd42448603231e2d7214dc3b524d22894979854f0a8e134425a41ef800e10840f785010a060aec86c41ef85360bbc46e818f1166134415387bf05b60b7453591df214207ba177d2bb0ee60bbc0358e87147a0aec77f8726853724b446e818f1166134415387bf05b60b7453590a1053524b695d877305de01ac1548a3d243e0aec77f929c8843001c006806b0cf6487c15082bb0216108495d850f17ce0c2c91a42bba43e0a8433d86790cd20aec2a884210a1e1e523c9d16912b21e4a472c8070ea5207699683e707de0b5499a45cb9dea172c7698b868b9747a440e437386e61e649298ef486e723941b945b7913a192c25681490b6d0c8e2e586db1cb60c8c9cb807c91df27e403e927323324bcc27488c491cf14ac0c98805062d239686885e58326179418b427f8ed63a7413f84ff108621141818545a066151229cc7e10a7211aa46fc76b1d3a09fc27f87e91085237633c854d25fe1f84718846a91b3421c6d392c4831f11ac34f815d216a063c9f948b3a3b2494c235921f0d3e097a456c4050636089c10248a996de2d545998b1f15e2222e2028384903b4cec5088a0123da21949218d0f245d202e5b5810915d9201e77a8cef0b150d561aa8b088b1721dc5088a151402377c433824d080a3e2c58e44c7867e3cf2027cb8716de297c56a8b8d16aa2c7c578874b037e1e9c202833f1f5218bc4cc80ad100a131c33b893712722f8c6ef88ef181e162c02747d58c961dc402882b7077e3cfc3738f8c89d31714274900324c91f2e5a48b2315c2176c07a47738d3e021a397d2bb013a0c2c04a8727a3721c0e10a85318a622f9a255cbcd20262fdc60590311a72204c078862f01b60e64024833f044e34a2039cd25095601cc2ae89bd182626a48e046d18faa01ca127cb8716de2d8c58f84dd049d12ae5888b5d164a2d7c9cd8afa87af32dc34f84de83d322643b681e9056e015208dc3d716c6046c5c543d787b6131482d83d7260a12ac50945e98c06284c43b905b262217a489f46c787e21a4643c898110cd1a3e1ed83d70c06284a318c03307dd18965a78af9161e2d449cd8b228c37487438d4603938215722facb5d16ae08ac5af91cb217e272a2f4c79f1d0117765c38b6316aa2ccc58f8b09080a208c19f8fdc8a4f149c32786e88807205c20285c287b7100c5a343cd8d0a1a6c34f88bf002a204c569801720262fdc60590ff07b61d3c4ae803512de1bd445d8c2f1c0a19d44cf8cd51402284c1e645c3969e2d2489f8b468b832f34409901317ee40c42ed80108b7f0cd416582d507cd16c62e48edb0dd2487c5418bb28b2f204c5699283181515ee16d82188ad7487c97e45678bb625a449f909d06fe03c4570455b8a1e3be22acc099013a0c0c77f83ef07ce0a1c0ab8be68a730bec421452b96de2ccc58f880515e1149e37793530cc1146e5f282a305324bf404a44ff95a6404c87f8d39179a3c9481844ab99aa12aa191c323271d13be44e8149077a076c3278f8d05031dcc140849e89c30eec94844df877a076c2ee44d5970e2dbc7e2921d16c62e3468890571bf9132607b933d0326284c50885db1382280488a833f120a1bd45a78ba9170912f61da8c4f157e0e2a255cb83185e2d7a11cc239264905a602a80f7030a19fc234874902d2396c03e8cab065a400c146821325e505a603d854902d2231422282a30bd1124e44e81db0c9e1bb2234c1930bb6349477a846916322d7419f863088d333bc77a918e88770ef40ed864f027910e62ed8b26886b19a433c921f1cb610842238445118a0aee20e925327ce1e643e08c5b0575108690f93af1d0e0bba204cbe521b24bcc154800726c24da450f8e870af61e643e083f109260aec327831713ae270449a9115015b0cfc056431795d60964577406b97ca197495e825f05de005c0358ea105b24ca20f7c9db13e2279c010895d006a26b44fa89f312de27b43a887cb09ba176c214852703de3962185c55321b2487c541925c85df4bcc2a990d90cf213445438a6b27f6140a15dcb8716de44fc5b1424da5262d3a125ccef10ee08e65098a111afa28047418ba72389063e92982a115060fb20c2cb87223a46da07bcb33252a2cb2064c33f072a05ca043c02502ba4aec9868092804b026404d80f6801b057422b8e07243e4d22003c00d000e1ab4000905d004a012c44784ab24ae2222012c6ad0ab2021c42893b51112116c22c8bfb004a165a043c09b17d2117415d93f88097026c2ef40258b4a15da003c00d004a001c00086850d561abc03180870c8a032444d8ddd0ed6012c0048c3924924834032832b259a4b2c57b8b2115be1d3c9cd863916821fa40c740c980c61a1438188c50192473c3b88327030a2e1c9ee898121f506168e78839030a38fc5a28b8d16660fec3368cc9140a270449a8c8d015a08043638af0830b20e49618a11140219b46649298819319140e5844b0716))) (q (q (ReplayFast.packedGroup 6 0x3bd41008ce11c29013e34c8eed09b2199c0ae86410f02487c545866900c60f9c17783f11dea21ac50289c1009e3384401824d0aba375c57d404f876a00c427a93a6801b018c003800d113a013c03586850d361a7c039864b02a203dc46283230b6e215c65583f11cb619e437981db11cd01ce0318073088a23148098c0b1a722fdc24a85db262e13745e5407380c605a40f484950b82406c0394169913a03dc26a88c509de064c18b880507e20f9c27082a700e501ae006804f000e22741e1806b0c9612b463b93a10236111c22288c50b8a1ba43788669243e076c1b9411b9cb6497c95d816907ce05740ab867f0f7223ba035c00d009e018c003811b00ae01ac1eb8073131a48cc3db8169227a111c255407399c2349412780730da22c1429191b282d30aec9b0406b87860034027811b19c2001c07b90d108d210d403584470811046e006804f00c6001c0f480f7067e046c20e844700d634940c281930bb624141aa406b886a01aa08dc007001a07a41dd804f113a497c95d815d02ae13bc08d8e5b00fa0cb4a04411b8cf20aec0b4865c809f001c44e8443076232b41c4811b009e1a6c34f92d6809f0ec42218007113a0b7402781db0c9a4e8472d849a82370bfc17c83ef093e076c019404f8762110c003889d24be0b7474d814903b6193c15f828102850036003804f1132003434d869f023605dc325876b0ba2218479f8539031e0f0409a819d278a487a0c7c76b0a72237c13f41778236001c006869f0d361a14027806302ee0f34670831f0d1e406c89e841d0f32256434883f1272d05de08d8007001a1a7c34d8685009e22643b6823900aa13fc1948177031e14e48bc87e10b9e0a1c1ec82db0f79063e194876d0ab208d481983d882ef406c89e82a7083a1e644ac88a90d8e0bca08dc007001a1a6c02788990236192c3b585d110c224ac79f411b800e003434d869f00621a1402783cd19c21f6422a8d2502362e1c5b78ad516c62e2c6178177133d046e0318ce10236180c5098875031e0e4c1db86d12365063e1c4821d0841046e2c78b5c8063092c0f7400d809e018c003818f006200341168ce123ca0f6c3128603098a17a420290e302364c144398e20845b0034003804f0062063c44c80630eda08e402a823f083a22a411686690cf6487c19784030f8220f416d850f05a20a1c1f6815d22f108b611c876d113219840ae935308d645e43768329045908fe11c876d1132497c0ae815726a608d427f85c90a4e1bc490f8859065e0a3416d8eda846b0ca42ac883d1d66156c3de400d800e013c018818f1a4a018c11a8ce1001a08fc20e84bd0cd2122430d44bd8b92027444c865d0d861694849448999c2100c1158603140a343c8eb91ec845708ac5ae44038806205c3cf840516a108fe003804f0062003411a809d0b7e12241c5818f24be08fc03144899132215c42c85b0847f338401983b70712087424440358c5a38ba018c76b00610036031818f000e003411a803508aa4aec92f804f1132140c25e82dd26a600cc42c86f10dda0e442e78659047e134425a8042897b08d4031818f000e003401a8455076e0e2410e8ce100c612262fa842199c234943018a050aba26f46098421169e347c5c1442199661cb426e9144806b00648858ad3002e43fc52280151816204c20289eb12ba00d44b783910e9e08341d0879f083a2edc0b84235800e003402788990eda092c11c803103de1724210815f26a600cc3778c4f0cf2487c11a84d1065e4fec42144218cc2199c90f832f198d0b7692f8033071507be88584bc831f013c003898d0576063c91982a10f6e49745df913d0f22105c28287c117de07bc11c85dd0b2e0574043866107da1074334895e847322643b682b683df263427f815d010e4fcc330841d05421edc33483ed0f2222a41f887c1102d063e00387d9001a00648858a450a0a133c25e838d17de0edc2e0404f80c6001c36081ef0a0e063c342869b0d3e231411c82dd04a2092c07b87d5067e108402742dd9dea200c9928a1114022e9c126424b876a229a11cc69f0d36231412582a70472237445987e105b908e61f383ef02ae195c32d850f11b1063e031818f1a4a08e407b833f08423f145c6894316a9108669281930bb624148f4835594264cea11cc18f0cfe07bc0318007001a08e420e8455021613a41aa880710050d56003810b0b8a192c3b8835502be0f9421092f30b4208d432e929d243d0d56330866719e616842994239800e00340c78ef51a4a19fc0f7806324be4aec11c880319de0d5421084d30b4219743348488884317143259265082e1964361853286ab018c4018cef1dea34941aa84210cd2134c244c5e510ca0edc5028a07071235f46ef821d0e6620ca210d2bb24be003477a8d2500c60d5433486590bca21941db8a0524fa270425a84b7188e28344ce435599de3bd432e853f049a2ffc4604239876a49a464a8a2509d24bca0c7c00704720aec177818f11660c2416ec7bf05ba2a1c185c78b05cd0bbe15d925f2576055c6f3830b0a1e2f9c99492f2857701ec33c825e853701441df91c28473001c0f7864b00c6003411c841d0216171495e85510cd219e490f8a8724a61f045fd87990536162c5c38b8d06aa2d5214dc7710a6614ec25b80510bca2e1c5c6874b247508e6003800d03de497c0ab8e9b0472) (ReplayFast.packedGroup 6 0x30143e0804709a646340a8832306aa358c5c543559dea358c18f432393b2424218fcb7d1a7e2daa13fc51b25fa10441f3425f8cc205740b48be50002436412f84111d0e010c0228a27012a1d0c8e9822a82d300040b4827f257617848798323013613ec76b861f0c4e0c7c324811110aa354a191c00102d24aec879827f0bc20c5c18f85df1dca43f4912431f9e2e4c5489684b50ae61a0c90d860a862f4aec04380610032005c061427f97ca1974330827f09f60b742d292271aaa030a13fcbe50cc2055c0ae827f244a146c1f38be7263e0afe896861f10aa092a13fc66102ae057432e8be521b215340618de7046b2f9c98f4169846a027404d800102d21d942788acf0b3e09fc95d82bf003e301467988d0857f43cc922427f846a00040b48765009e197213dcb1b16a22e247408b05063608120b4c235013a026c000806324be055c74d81e102d219a41858f171dca3bd41f38865055a07f4502803113821d9c42a885700ae050c1c4827a82d308d404d925f02ae078474d92bb0002093c16e865d057e3bd404b85a1009e212c602827f10aa05a402b8fac8617178476b42bf800208d412791f50f723bd416e84cd17ca025c15f8fc70b42160c32f815700fa0a741f383f117ce1b9498e89ff046e090c23a8cf519b213149c442bfa3ea3bd40008c0504fe339415f82ef1fbe0cfc8c38a0519ea270448286f70e1e0bce7d28b5e85df3bd467282bf24de046c2628429264621da16ec09d0136400c32e42d1962e2c745888fdf0bd90afe5938b2b0d121392140cb63163e2c240088af084ff090c6aa84670712169428e424f97ca1fdc86c8a3d012d08d600092bb0bbe093c3b282350bc23b9412e83e7244a092c1518cae846b0004127876524be055c2ef92bb046a4894125851b09da01141f38be722a9093e2ef925f02ae07840318001050219a42f08ee5049e0f9c77a922505fe0c0c43280d30e7e281402b885510ae270413f42818bbe497c0ab81e12576018c00082350cba3bd4912851b230e0f9c5028be713824c7c98a84b3049608fc42a885700ae09fe8f38f8d04f705a498d817c84bb4aec04380610032005c022822c849f4aec000808700c2093600c822a84971d0c39e8307101108fe3b38ea2846b4aec000808721b208ac3b2822d008a08ce51e87f9002d08b689392a484573d6427e92a50ff2005c5fb88cd20262aac01042159012432a0f7cfd11701064e7ef8ce503262db45838b8916c2083437b84c525dd064e0c987c50dee1c6a0c9cb5f098a452461d418f8e7e09040fe887f1b1d05de3b28c65048605da0c2c747254a07f443f417788ce0e2440483b721a905a60b4817702fb2d4474c91b282ef05dc7a38b8082ef30f43e2869282d305a43d58b4c82d33a648d9816916fe2d9c58b817d160105a674c91b3187a1a4c7cd80f70bb6248c8138a1282a3466c63c8b1c82372d4437b877681ef2cac5928b2f0dee36f2039cc3b16bd01a63a18eff0e7900363b384fd180a0032027c5a50b421cf2018c73f0b521d0a006c4fd00861d0a000c007001a0474448869d1d8a000482e845b08ba018c01883ab265e337c20291850f9a006400a8c0b009e27ac19f839504721e7c50188128063003403180070d3a00041e18ec508ba22444428bfb08b2116c82e811d00d2192c9d080310b8a1fec2d286e90de21ee43338669243e057c1f2917707c24d4c14d833b05be080410b801f099e14cc3a48071169e29f455a8af9164610fc5a94071880a01ca018c45d08b6442c00a80310536013a034c00d00c6001c34e8891110a1f040008ec508b2107482e811d00e201a43fd85a50b3e193c77a87b90cba199c37885c30cd219e490f815f07ca0f840dd840509a24fec2008a0b117a44a423f90e3061a478a03ac9e3140a35b46e68b0480e73bd46928e1310dd01c622e845b17ee461400c80151816404c01087a7227d01a622c869d110a1f0422e804f0ff616942cf8ef50f7209742e18669243e41ec2028401140a282c49a88bd00d6199c20e83e507c201a2035c1bf118501a623d830d05be0804553915706d1013e22e845b083a40c407c87cd2026222c5e6403188ba116c20e9031230a03e43e68019002a302c40988ad004100360038063001a01d434c8000801b001c00686990c823bb4310806b00622274027901d18ee4e8488584450235013e34c862100d61e0426c8679243e396c54583e70886111413d807103b6166c3784031800e003434c86410c4200c4027876b00d1013e00680070c821a64018901d0c4201ac885804f1dda13ac0318073083a45e43f082fb01ee0d74472810b8ee20efc78a40f7857648cc9298a8700ee143c185407381ee1a64310806b22164aec17780c30cfe3494151881d04661d4c30c824c80d705740d9925e809f20342eb810f24b64c0410a870307cd00c600680070d323bb426986410c42018c3c084d90cd219e433d921f0cce2a2c0ae803104f6013c11c879319c2479403584050c49013e333815d0b964e8c1774031800e003434c8eed09b2199c0ae86410f02487c545867b0cd2134c3108fff03ba013c44c87930de21724038803108aa0f9c1f8806b99c234944348a05138235f42ae8b5d04561caa027c007001a1a6477684d90cce05743208781243e2a2c3348621009e042c5fd838723fe299c0ff929d1a4a)) (q (ReplayFast.packedGroup 6 0x401280c30eca021c919884f10aa25ac0d48017263e0b6c03040e38326038c58f41938696038e43b8a1107a64672043c0870465030e01282a9008e0004919807700c6030c20e830b088e057433083ed0cd20fc448182d90f8207fc11b83d88187021c12e82db263d009600080c30eca1d9c3a48047057648cc2ea8077004a07cc071819303a21fe439a90991dda10ec2e041f397ca4ebc00a8a8300c107460c987c10ff240c4569801910261b7484b80208327289c2a98a86804b48cc03b8099004a1dcc04981d103520394427864f0de1030e0238001057648cc03b8193013200943b9809303a206cc22380e521be030a0c9c30b2576010c2a980190ff22a1a061c001008e0aec919807701860a8404c80250ee6024c0f981d1083a06cc0d493af0cd203941f8890300c61f040c9874309fa3a4c1ecc81706972e345aa8b090f4e36820c9c063043a205c5c68b5516661e9c5dc858d0801030e061830b04ba143c6f340c388ae1dca025c15f03262f92023c00100961d7c023834b0036007c67e80c301361fb45118031159e1cf411b824303fa3f1c02b846b022e226c421848d090e121443083ed2326194a1ebc0791dc50d765a68b2b17722c5a1a5c00100961d7c06187ed009e1cf433384f71299030e025804700021d7c0614337963e2e2c37b87a085df3c5c34182ad031a4282168d1bd0bb63e8c7cd427da3ea0d549769307264e1bdc3e28877098e0b42126c5510695012e023835d08860934025841d000243dc1778ef507ae1d9c3b2885523ea0cdc29f85a10c3e0d5497693070dee1f1413e433780021d9c19b87390e6e16b21ebd0f321ee0004018804f046e1974333866905ba0d5427d922686ab3bd41aa435d849a012c04e809b008e0004235824304da00c43b3833686971fdc60443378cba199c78b83e5132509b62d285a11aa90936025809d008e00041368443049a169402783178b42432a126c04b05de199c0af824c85df08ac000426d8002011c025809d013611ac115824d02be2f9478b8ee521b508ae76b85510bc219720c9d3d11b95012e023804b0326111c2228016832700040c98767009608ac00f80010bbe4c7c10d807b1e2e3542115c00103261d9c02580010bbe005c98f87bb00c1064e023800101870c2c22385de8097011c000804b088e111418580c32449012e000804b0eca030c8fa87b91dea011c15a876700ae085c115815d02ae057c1f08e9b244a2afc0f0931508aa49843a3885510ae4bf4269912d028619a47ac826d03260bba115c001008e012c06182b50cce19842b98f171dca155c86d84b302d20852061c0010eca011c115815d02be0f9406190d90bc22efa115c0010eca011c33386610ae6154c2f0868323b2062c0e880930187030c115404b808e0004025830b80d22afc5fd873e856b0c24404427fa5f61f6a13dc27b165d09f63bf934710ed05a61828746808f0004023875f04fa288c0b4427d808e4aec000875f04fe026c04e87ed0062013c567873d09ee166c04b823703fa3a5c1f7815704fa226c72d93db107509f63af85bf0a1e09f213fc0010ebe05a60b4830b11364aec000875f04fe010c15f8f17056a01a400c84ed06561fbc413416980021d7c0b4830b99fa4aa400b4169a57600043af827f00860afc0b484b30caa199c3f781570e7e1a0c17c85810af220fa021c043008a1d0a15fc65d0cc2057403484b3008909fe95d825d0fc625645138157189505a678b80010ebe1d0c39e87ef1dfe0ab40ae810b9dca0faa023c00102d24aec023810b013613ec30f86270c9204441d8838910aa090c87993fb0e79042e0008169008e042c77a827f03ca018c92f814502ba489498f82e10546090410083e707e2104410d834b077639a41e28767180a0c9c3e0828b23ea134c02a86490dca18845028a0713fe282c07389c112fa276423a83f700e6300429f865d0cd21bdc38e802b098a12fc5ad8a8115722c944558ebd1b521a3446b407396fa01cc5c4427f8002011c95d82bf02174aec00083170bc2197486c8787147a030a023c00102d24aec0238f170216026c04e830b049a0d7401887670eca0cdc13f8f0309c60ef41b9c84f09310d7600f8cf31d2e08dc72d857904fe0b7627888d084ff0eac8fa424d80024c540bbd0f302a313dc5cf410b808e000495d824d05ba007c08587670eca47d427e83ab030a0f9c18188088217007c0008f171dea19a4125818f09a613f439d880905fa3c74181817704020f9c1f8821b00c6042c8c6815110ca28144ca893506ba17e413f80db15e10d7642585db017e2b9216ec24d000205a495d80471e2e3bd43349315056a006416e87670eca0d568fa837310c90b7677a824b09a613b47ac91f5063e35ac4ff82dd08ea0d7216ec219049e131467a424f877608ec1938284849b011c00092bb010e178412e80610eca0932023c16900022f94023824f05ba4c541aa865c879b2df45b59307247d0eae77a83f10dca0dce4ff8cf508ea13141aecb5716b62d8445b8b5e86ab02742d2804f0a9216846aa87671cb63eec3a3427fa31a0c7c75a8a0513fe265449a8cd508ea357c12f827f16ce4aac5728d17162509fe3448907015a2ba212fd32727f9011e0b48be500021974330853f02ba097c912851b04fe4c542ab83e7263e090403d83f104360d2c67d8767001a) (ReplayFast.packedGroup 6 0xb760db82db0086154c68e8ee507d10b6e0da81b70d9d0afe35e902100d10ace0e88047004a000412582b301323bc4025830b198644b2159c001008e009491282ad82ba06dc154c5e307dd07460008047004a1a7c034830b0536074414ec7f9054e1e5c661855300890a6e34f88bf03f7005402141d18002011c012869f061601a434c92250096330c02284ed03a2479c480927883a3009434280871d3e47ca0c9c2fd05f21cfa043ca0513fe270423a8cd9171a2e2c6398b6280970bfc181873e808f000401285ab0b4e1cf43b287670d564c842c2809d0136011c126824308d6021a023c001004a169c2d5873d0b461a6c04e809b10aa011c76b8a870bc215fc9158151151d011e355869b013a026c3dc83c702a228d49158f171dca0ab48504025808e0004012804b0ebe22643f685c9009e210c41d82d727e9038e5b78b1f166603b457840c385b22c72045cef514224c8c50084c5174e2d1a043c21d03fa3a5c1f7815719ca0fc477a886713fe11d450289411382106c159808b2626021c07180c303f5038e4338a0713b2377c50289c105523d9c33b867519a63d7496c408790ce27fc23a8193010d022e67281d0810f038c9898f9b1c461f6c5b18429168d012e012804705360afc000829b0ece1d9402b8749010e011c01282bb0096022c77a8063013619a433c921f1cb60a741f3844309be0b4216cd1bd15de2c1c0088b608537011c0438001004a0aec025808b1dea018c00f8031009e052411b865d0cd233cc14d8ce505a3338c10ac9c1132a4b642628b571c662b8a043c025008e021c10a82bf8cba16643614215804a000404387670eca1d24023806300960852043c001008e009415d808b00c6007c025809d013600c4027821d046e090c32e846b0cd233cc74b829b07e2021a15dc4fb1dd9021e6728ef5010e219450289ff1382250423a819303a10a6e2e282dc81170004023802500960274045829b0f720f1c0a8931502be4aec33384430b4a0c5a14dc001009e1974333867902be025c27b84b50e7a167c268829982922274325853b095a014a045c001004a011c025808b0f720f1c0a8931500021d943b3874900c62f9410ac6691dea219450289c125b20854262820d15f5022e0238001004a012c2c2809d01360f0c018804f0cba199c3348679243e05140af82b3012e097425184f7096a1cf425b87c10b3e0b44045833b048e018c77a87b909a2085c43282df0c9614ec5028a0714160f9449589c11bbe0e2c15d80e7080a0afc1fb829881171cf43e082b30cd208f408b823d096e087403184d10c9614ec14d808b080a2d545a48b5116461bdc19f852d0acd0b4639e87c1096e05141e183f107c2018c77a84d10c9614ec0458053048e0edc434838b140a281c50580e71382377c1fb82bb057e0a6614c8816857f2e3470c8b088533270415d899505a217f4216829885773c9c96c42998856009c30482850dee2a545668b9c850b270438e835b1209022e77a823d00a221a45028a0713fe27044ca89d908ea202c60086f71b921c74103827f102e336417681a3052a2494490896d0a8601740458a7d173509fe6ec8b6e811710a42168a750115012e2a887f727ed00960238001004a1d7c13f804b003e33f400b815d1029012e0008047004a09fc44c875f0096010c15f856b0cf20a1472d8331053200642238ccd1cf90a160238001004a1d7c13f804b008615ac14282990caa38e42598bef05750a663af809905320c2c1f342bb850a0004012875f008e09fc02582bf0cd2097439e80690e861f043f7815d07d2018c20e8457048e08e4454881710ee1014509899525b90a1600080250ebe011c13f804b057e19a4021856b04ba22641f882d5150620f43e087ef003219540ae84b324be1d0c20e8457048e08e440b88a884ff1f8c919827b85421edc3c84185803e006c04c8447101206120e8c0e31fbe07440fdd23725b107ce0fc81fb0e7e0ad41f341d184f61f1413f8bb916a500960e8801f008e00940008ef5102a057498f820103e61d243b38765043601ec2ea86c30cd2219450289c1042908d65aa8aaf166508566b282f283e7007c40a815d002e0904151931f04960c2c0c782fd07ce07cc16c889d0292086c1dd828b10c214a402a41f3803e0f5c2ab865d0cce19ec0ae823483a3011c012800103e61ee43b3804b042e4c5412e81d10ad601ec8cc8411244a057499f821484bb44b477641d183a207ca10ac04b262a1d9c10b87b90cce1984259921f042a0a6493083ea83a3074400087650ece015c0128047109e215442b896b04ba0a1474d85bd26a50a1692f82e70352489212ec25d050a497a154c0e318023a045c541d180021d9402383d70baa0fc40128ef50ece1d24427806310aa215c361896b0cd2487c16781d104ba0fbc142c38923ce0574522425d856a11540d48ac683e7009402380010496012c8968045057e12cc27686690cf2487c32a8099061607cc3dc825d113a466472d86ff042d0976023921f053219ec33483e700021cfc3e083f117ce018c12e808707220e241db837084bb0bf42ac8285077e01520f9c29905f2091411d8ef50f72085c67282df23320fc403181d1810e21a450289c125b213145b18b610f8a2d7a0c9d31327b2030e4398cd8810f038c9898f9b0bb61f6c711833f16be2f0457d4025808e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9400081e103e605a40bb8017109e31fa0bbc0010eca030c0f98001004a07840bb8019119a2b1c5fb80210f821fd44f581fb8dee17b20bbc00102ee025a0f9c001004a078400d815f17ca005433385510a920bba0f0c45b06bd06564328e1f14162d6c5a38afb1dbe2b8a0b4c15d002e000401287ff0e7a13ec08b8031046e2b3c126804f02d231fa09cc85f027106260ab8e9b03c204ea0b4cce51dea015c031885110a619748e1866905a105760128001008603e4185835f003103e63ff84f70e79030e01280011a62224434e8ec5110a31fc22d87c1230a03e400c801513d600843ce80c30ece1d944098bf71c32308463940c3804a3b14000869d112231fc22d9185003207ea039c3d71dca4cda030c9410dd5011e3cd8da0804b0094039869f000201843af80470d5e35d40db815d01322b2c06187e3261a4332061c001008e01840398099004a1a7c357815d036e1d7c6ba8acb018607443428169031e18541f787c107e207f43a184fd1bba0844295416981320aa2061c75f003e091c39f87e3055101ce000802500c21d7c0e88073016733f400b4073808e0004030875f113600940e8806900e61af430b8861076213cc0ca84f906160afc15180b280e707440398017053501ce3f7832b19e23acc36d938e80c3009403081b702ba000402381ab013201cc3b38e07109e215c9b24073804a018435780730d3e026c34280c30312134c27e84b31a3a19a478b94070f1e1f040b44189804a018434f86af01863d640db815d00e64c3400081b50d0a1cf43e081890126330c06586150f1a03341f88d1d0cd206145b78b81171a2d8c6ab8c911b0906262a984b523463472061c02500c21abc02381b702ba01cc98680010d3e06d434280c30126032c30a93611c0e03340c483f10a9a25dc0728d1d0f1e367c3348cf30af21f0446884d3030a2dbc8c889c8830b36ac43a41699eb205a443a8a13142233545008cc9010d05a65b78b81171a2d8c3d39058818701cc2a9802500c2000402381b71a3a13b425a857d26c101ce0128061036e05743578099008e000415480990136202400f818520be063a030c073004a000403080c3049a005a061c001004a011c03980c302d201843b2874903e623345638019002a2fdc3e0866d0dba00842dd870683e701843b393210b4616ac76b93eb048e1e5c54d897708860ec41f1837282d3074418580690d7a13e430b936b145a018400b40c380021a6434d80c30ece1d940308057148a442c2e08ec109bd030e34d830b00d208cc34d829d053501ce00081f30eca1d9c02b8047004a1a14039801b109e018c42a885702d20274990869b0d56090c8fa83ab1f76045c20e91c304fa0d5465d80c30a5e23cc9834169a44a4c7c1ee8caa80e700040f987b9078e3bd43b28767008e0094342821723ea090498a815f055a1aac912816905ce134c1f886e5140a27fc67a897d08ea01cc6af938282d305a416c42ada3ea1af477883ab264244941234241803a054400c8241225a1af210bc00103e61d9c10b87b90eca011c01286990d3648942229199055a4c5427e82d9a412330a156d21f008e0004012869b244a07cc3dc83c7003a090439c84b30cca055c03e85830db60ab2159cfc505010ab60238001004a1a6c9128445113a1a640f98ef50eca1d9c02b87490d0a4684031885709be0b64655849f07e20c342958e950ae109062229209096a196c2a58c2c83e7000401281d1061648940258cc3032601a402381f3003e4c7c12083ef07ce195c32d8e5b0f720f741dd828b0a3e003426686990bb2160a0f9c001004a074418592250096330c0348045056644b425784ed09660f9c000804b1986009402381491dd6227434283f11cb61044031927904321ee42958c79049e4d6436c886123e60e4c4ff8ecf2365011e0128001008e1d7c0e881f3003e33f400b869f02ba06dc30a930d1dca0f5c6a741f380020094023875f03a207cc3f18f8504f645f40ab82ad0d3e0b7216dcb2708721832156c30b053a363a0f9c001004a011c0f98099055907ce3af81d1061607cc02180150547012c66141f38ebe0744185801d00320acc3f7804b032622642a2883c83a3169c2d5873c81172e343ab8b62810f2db48de860c808f011c0128685000207440f987490ece1d9442b808702ba06dc46d930d0115021e0008025008e07440f987650ece1d240318685002e4c7c151806107ba0f9c92d808683e707cc04c815d036e4c34404818e83e70c2c00b931f0546018429881f283a30004023802503a21d243b382f305da018418b815d05b6024c2a98d1d0bc21e3c1e3873514d50c5e00a8019062d0bb617981d1004a1ee41e38c8f00021d943b38057008e009435e922505da185c896861d02be032c42b869505ce06240a080e485db0bb400042f3800207443b38749008e0094179833100c301843fc82a70f2e196c20782e686631a7c45f8015062f2b4c8188ac7102600843e086dd212d0bce012869f000207443b287670e92011c342922505e61ce4045885708aa0e22045c087163a2c7c58d8b0b161e2bcc2148818810f021c77a8ba716aa022c66c42f383a200043dc83c705db011c012920902d2330c99983ee82d30ad40b442b38d7a44b403441d183a2011c012800105660bb435e806906164dac89642ed85660744000802502ba) (ReplayFast.packedGroup 6 0x101c1be82e11eb206243b2804b0f221e649dd8a0b117a07dc3158b49164e2db40488afc83ef2d340fb8b7e86fb00041ee804d0ffa0914427873e85c300bc000840707ba01344498db301d60b8435986b10d5a1a141c0837d1692261c5938b6d15fa0fd4532437d8d0a1ab435886b305c200bc075800107ba36cc02688930702176c1be8b4d16a62c8c33683470842134c80f870b133d108603487651c462d1a1bec001080e1ff41be92ed16622c1c9538c75068e0e6c2108a0486fb0fd400084070ffa07dc3368c75140a2824505899519aa26e445e8ab31b0a1b2c25b837d0b5e179c46841f796562c041a3841f03ee02421c0cb3d14f22ac45a18b3516724b2c21d84d3203e267c66a8c37140226d42d9838088772d0c03491110e921d9459b84c50f5a36120fbc1f712c1101e3b3821087bb00043fe86b30d621ab41828301061631443cb876518ad0e0663e8b3d16864b2c5308ab312f61b2c1ee9025070232e2017c02f0002224c6b4402f805e1fcc00089111b650e063368a6112f6234c20388c686972cd49c98b0e805f1ab40008073005e11fc1a58b890dee2d0c5bf8b6d0c562d4c8de8b1d0682121c5838a77126a28149e0434b8d5a0004017807308d612243a4868507020d2c8c6843b076e3ef21a5c801069512261c0875915ed11fe1c08ce4805f01cc00086ad005e2dfc8de8b6d17122d4c5a1862b0dee11fc5c486f7163a0d042438b07041a29dc49b8be31dea1c62243cb6d10021a1420784d31c6d11fe5b08381160e2d4c9ef8863163900be0398001005e11ae5a08b5110022c6c5f88437160900be03980010d5a00ba234cc211a8110864a08cd508420dea017c801005e3d643b28437121a10ee0c4843b16262d2457e8b2707e61e6c20f8da0887718ac52a4189967a18ac59c402f90021a14017876503120e041a5c90d13d20d2c5a485db08750d2e1a5841f08d22c4c57e804787e6011a234c5db0dee11a21a5cb0b06962bd2234c41f104638dc42684d3128e22e43a041898eca20043428b3516722c3437b879b0702440457b871907420c6c4de89c719622474132821d0bce1d02017c38103122c445a38b3715f64cc401741899dea06246398be3140e4eea0c4c189166910ee4f49067161d062659e8af70b76062221bc23b01a50e063b38380886b0cfc1c88b2c884308742ed89330c19103e3b4874488132df458b88f31601100e6ab8b6687ef08f46ce43eb87d6199a1f7c3a3015d0fae2d084b310290f8e1dc8ee082c301e42a5809302c10c8e191877e87c32c741fd8b4287bb15a42b186ca87b71e9c8a5429fa1b21974330854d02a6256414f40d9a0023f5406c42dd8d5a027427d80df21720b721ecc15b10290f4e44680df06150f1e44683c708be08f46c785a10e810f1e1c08462875728044ea91f31802393a1c0c8011a6d0df65a38b2514de2bea1b9d28f16790dc65008ba722962cd20a8c15100310d6e58b8b1d1a822c421aac1d31bed0d2e53b8c3311e50d2631a8557102a01e41a44331911a06bc40a8667062f12cc39e42f3813222340d788150cce007c25990ca85df33949338a071bbe27646008bea81bf1ffc06f42ed8fd62fe2118cce500ea270411889e11402100492142e788be39ea171c2b123110b7616e8e90846333945f5881b1f1623cc1188b0085bb400c136937e85b30e8456c42d18d621acc00c42bf880a0322033c40508020cfc1ca8066855b157c77f869685472d9c5958b3d15d20e042c68208849b27a45028a0b126a22f41268d0a853b0df465191288537258c5028d0b080210da13ed255167d0936202836084831ac463f4233889e3222061c75f018508ae44986b31b29085e00081d1045508560e8804f0ccd08463fc8d3683e71fdc9f341e189fa01a20d0c23d076a1dbc735418f961a068459a417d8f8a2dac7118b5e82ef2cd45a18af7168245445864169966e2d0c3ae8af682bf013c259806882bb1d9c11e83b501a61d0c5fd8e6a822f2ce48dd8b2101ea2b7a085c6670cba06041714073804a01cc359845d255101ce012800100e61d7c4478e1d265e030e3f58d8e80e7009400081170186042c1b5845902d2057400e815f03e60fa435887cd01d601ca0b4c45908ce090c7c787a50e7e2174443415d804a045c085845906d600040ae81770d621f347de885d1cf5057608b810b06d60094000815d0d621f34400890c822f00940008893089241744438e7b1d8a17cc02686850d5a1ac47c790130f9a233400b8015004200fc4f585db0c5619b46e68a051412265466a89b91aae03d46c286cd019a2f344f381bb0ca204ea085c025000205a435686b102161d940be8117002a116c908417d803e005c27e88011e35045e01281690d5a045c000810b0eca1d9c02b87490d621a14061818f08b603ac73d885b10ba470c0be418f803223345228ad317ee204c01080450b7631444f581898f3631cc6108bae821700940b486b100020624085801508b60a8a0c4c017230a20040c7413988b639ea085c0c3004a05a435681e1022e1ac434280010422200422d80eb012a1cf444384b30e7e012c11d8057021604e410a410b8216199209cc1571d3606248208138842b33940becef5149a05f40319187140a270410a8c732661078601281690d6200040f082118032010a0f0c801012a13b439e41698186)) (q (ReplayFast.packedGroup 6 0xbbe1da83bb16f200947e18b55163e2ccc1df8af1168a0fcc1c28b6f163e2ccc19f8b5515e200945a283f3204624c45da8c3501ce322c18c42a380e62de2136c0011675097e20284291a1e05c41878a0a84b711bc973424180422cea115c94102e10556590808f1615047601086ab0c2e092a06fc0210d5613cc12540218456008434e8891000209040a980731a62047406f81548457008434e8891000209040a98d3100e608ac0aa41f796462b841a384c8823b0084039869d000234c408e8ec51122054c82288850f82107412082ed102a199c1f58661003e14fc3a186690756087412392e3127e0adc50389e913b2018c246852d06f504760108ec500e61a74448800102a6411412d8d3105da04743a487651dea07dc5c491bd1662097c5b041f780420004039869d11223b140a9904503ee096a12fc6f723e107de01080011a6201cc34e82ed112222143e087490ece3bd43b286670cc214fc33492e3140a281c4e089d903ee358c81b8b0484b701cc010869d11222214721800105da1f046988b4116861e7459a86670a7e0c8c20280fe83e71edc54b883c834b00648da419595be02b4586415580421a740aa416188b222220a9c801110903fe91e8b0c81ef281498740df8d663902017cb3d115e2c32010c02f000200843fa888511263a3c176807306be03dc8228f3101be198431080ff10b61cfa06fc07306be00bc00080211d1e1fd4442889305da03dc82280df0eca1cfc33080ff9e2e178460a879081ef12242a88ed727b607ca06fc02f000200843fa888500e63a3c60b80df09fa213c39e40df80e60004120889301bd0086000802f0042054c25580ff06f20004017802102a603fc3f58ef51fae1f0407b84ab111208ac0398495023609b420f8347028a0fac333825b0c3e14fc073885b07561d0c49f821d0705054e00081610eca01cc010822b005e054c4448461110a1fac77a82dd0f8206bc20e923921ee0fac333853711a21d0c29f8051043a0eac15189e9127e018c5dc8ed482c300840178153111206bc64b8001005e054c44287eb1dea008444484610f8203dc0398f5909a20d1c11582dd035e10741f586670a7e0eac49f8063072a0dec10e81610e85054e0ca888102a6223c010822b00e6000401790f321ee097c0d286690cc2051433682e085373a6c09e425f8136097c1a48ad71029097e3b284ed034223420d2c88f005e43dc879819502a63bd4010822b013601cc00082f3069220540a281a505ba214c42889e91d3604f417082ef0536451c4ca843904bd0bce3b284ed10a214ca177cb391c86446a16ecb4d16a22cd437b83d284631bdc8894153832a220444780210456026c039800106be00bc87982dd046219a43308d1d02a60b8e25984fc846300bc87987c11eb20084115809b00e600041af811b05e6054c40a86670cc214fc2a583ab0d0623ac0c381b901ce040c7cf8ef502c21d0c11e823082c33bd43b382ee82a71ee40d6815b02a6119c20a8093096a058403e82e306631d9c0d042f3804208ac3e080731dea046c000802f0e760fac0d6838f076e0ed41188dae85bb06543e0888f004208ac039802f05ba19a49658661028a09b6136811a85bb223c77a81950f8203dc4408f59004208ac04d8073000200bc42784d1023609b40a283eb0cce198429f83ab127e20542a58347083e1a0c3a18187043a06e4073838281ef03dc598426d9dea0f7477a914707e90656010802f01ff2234230809b00020bcc198402180e600041af8021032a224c44080ff05ba2b1a0cac07300020d7c0178c7f02ab006400b833a81ff0084000835f110203fc3b28ace81ff01cc1af80211126118c440888f000200bc879815101fe19a432e815504da474207fc00106be00bc8798151111e43dc7ac8ef500e6008444984631102107426a8d5502aa0cec2d680970a921964341818b01960e1c07f8741237e1d9c28c85db03290cee00a881509b23a420aac7b900e6198432e84d9012e15240aa807d06761054171433b80e600043b383c685c70cec17144d9802a05842ab44d580e6223c7ac84d1005e3bd4010841d07d605148a5806289a346ec5a18e1f166d0086000835f005e2224446888f0f821ffc01080150032005c3b2804289932d245a88be10dee3fe2263c92f0c2112f650093c085bb026c27d82dd0a92190a168cb4d05a22d4a255c1b3035e0fac12d4379a256411c12d846706f244b224acb3d16822d0c0fd8b36891b2cbc6b18b3087ff40049a283fe89133a3c3fa8461158d11ae5978347168103ce46588c7115611ac07987d6878f223423083c71759121e33588c688ff00f401c90eb150911ae46988a301e60a4a21dcb41083e2cba075c0eb168107de0fb8b50804300540104421846e00c21fac67301ed00864668019002e2fdc4f581fb00410d7e000802f00e60d7a1eed14716610f4e591834722362d22170c2e116790d7e04c880106be221422f8451109e0f4a1c0c4d318750df6500894f07ea402a170cb2b16fa2d343cf914685a330ec5a341f798e62d1a075cc73166d030e345906481231bdc336912e809b43d48af402f8d0a1ab435886b3005e0b448098a45002a233400b803f0bb6011431580010186314401089eb26e237347118e1b14122fdc25b89b90eca3dac29b402f8d5a00bc07587fd00020f746d9804d1126) (ReplayFast.packedGroup 6 0x2d622b5cb7716b218dc2b546b38ad62dda07acb1716ce2ba47198bdb01e91ac658a8b4b16e222d457346ad993e1ab422e845b00291ab664f88891cf61a7635b801483332e045aa8b8d0b76066234bcba30bed0cf619f833c892b3a6c24a42ad96563bcc59e42139ffa026415640438426010c94e469589f21a4e30f86a10d1f188c2c6861e8d1b2bc43e28aec8d170744034467f813a1fdc86b45658aea0f4433f43018aca0c04223801488db44b439e93fb0495025e04b846d09320c9c137873f00622022236c1a908da0c2a04bc4a1093609bc763873e812b06dc71e40938126025c04a80148cff1e1c39e467ba46e465a33cc7e30f6a20fc2b7878e8ce71ed42e7883a8cdf396c223849c8cd708f43b185408cb72c245788b1f05020e949d8465981b618ec1068397067e362c6198d968caf0ef432ac64910c1193632481070c463dc43104511970219b48cb89950a21190e3af87991bba3c1c3f18f850f1e20ec2598fc684ff14045b7827f17b6374231ec7ef0fda0052312cef5153d15465e385510d5619740c087f71dae299c9ce94068c3713c4789461780422d92309c6f70dea2bb46988aea8c171d2465280210c062dda304c02116ed180e3ac8afe8beb174472245f38d6a1adc279840f002917b63e08743043a348a1fbc45f08c20fdc00a41e380a23dbc0838d5b0356078a2f4c0390076028453a42f590ea0bd443c45e78ebe1d9c0b543b98772320a2f2c8971122198c2f1c0150d4e41c22efc89d10c117765508aa51d3a2ae22ebd023015a2c8a2e5cb4b14ee2bfa2e0c20d0bb6317ca0145bd8dea24122d9c4c515c516c67d38b648b5f014436a45ad9e5200b22cbcc73165d05e659b8b5715c605e45924593970e0b5e0108b728597224c3319073045b36fc2cb4199838e18f4369418d997a1f742c98730808b0b5c19c404385960a1a01fc95b0d9900661a08ec8802b165c00a4017933e13147f44015802e005400c822d007e010c979403f808a215c0c6822d0032005c00a803f118a06643b287670b8106360c6804590aa01120c6c019031901165618017003200540228a450e8600022d4c76d189908b600b8019002a01142d4875f045916a60008ac28b1f192c2c7459988520e5419f82c88b2f0084561458f8ed63d8a0c6c015002e28b2080c18d0d0101060828101016601022c6c61d036a01a22c5c6450b0b13cc3b2861f03a201a40da86228af32d8c3608255004a2d622b9c02116b115ae5b8910d044115a630987428acf2ccc5b78af116aa2d140bcc62f02f1157e79f809b1e52077637486f1030e07722aec89d0c9612b22adc02116522d2c5bb8b750fca28e22accac100422b522abc6891666153e0108b288a9321945cb8f888a8f2edc4eb4545955a28dc53a8add16462c2c0f6818f00e62ca229dc02115cd14c65aa852780422d2a28fc02109d114765b5879f06bd146e2578dce8a3300845b8450997460e042fb45058bb62d9a281c68900be30ac80f45019f8a008410b44ff883a0f9c27744e189fa3f1c04e84e089eb2d242ed81f689df3f0c5ea928a89d31e7c5ba44e59a922d92271c4c5114913863f6909289b3064c67844d58d4a39c2268cabb0259132658880af166d052e19f814a895702bc95990d2892b381c85183e882970fcc0a58d1a891b3994945887689134c4c5a98b1d0dd62cc2243c87708ef2d2c2148b2887eb039c09e43d38f5211da1e3c507246e26541fa8489078e2e041e9820d040e083c584876d19ae2b5454e8a5f1f8a3de45bc80050c922bc406d89550cde121a1e9c9950a0e48dc1fa83c717020f4c49a89c118221d246748b0919ae212c7e28b7900e600145a2864915e20fec05f43d3908e335a1e3c4890a0e27041e983c716aa2e1c0f4875f161205241068ce91f5e0a02244c3f50a0e48dc4ca89c115aa2a7452f8b8d01162eec3d387170e3e211c37d86f9041e2ef42fd43f58a0e2704244808b07e9122631d8af10c6e2e041e983c716aa2e1c3af814887eb18a42839237171a37f43d38b871f122c243b383dd800a2de21e9c4050a0e48dc237893513820f4c11c8b090742083467489a118210f4e49a899515e2142406d863b19250f1e390838f80022de21c6c20d0eb21e9c5db438185062d6c31d8ae886f33dbc1c6838b0d4a1a8455f42c9880a0b221acc35910d10d7e5938b39228e2d2219dc04f0aad004e60a8012864706d417b431985160a241968218861f2dcc12c8b7685ef1ae401086bc85e7085c88685f8842f176c5b241f1a21a21a20c8cfc5246e487445240d98b3e16ac37840c9866a0bdc17d83e6800b0bbc4308001004a2d1403181a116660fec002889d11322d547e18b8d072a03645d487a7015e28144ff8a0b228e033406d80d501ba270449a8c23117a2bc455381971a36081c0c881bb18e609ac5b1400585de00040318025168a0fec0d08b3310c22e043368dc1140a265449a80ad15e203240048b8d0f4e00145b78337232e27f42038217246e033494d90fe800b0bbc4308001004a2d1403181a1166603240048b8d07f62e043368dc1140a24d40568af112fa07c40028105221601a420384f323e90016002862307022d8a0f8c001042e1aac5d291f481930fec5c0866d1b82281449a80ad15e2282c45e834116aa22841ca80c91a3631ac0f880cd0376288c09e810521fd))) (q (q (ReplayFast.packedGroup 6 0x2ed41988b5108762542006c097001a000406f86410d32322c089c2bb12cd037e77a80010042009438a847d0b164f045028a071382377c05d85790b761d5c40d8fdf0d1a132c7ce4097801a006c0008767004200941dd80df012e045c089811b051a093c02a80150d5e3f5a08dc3bb003600043b38c61043201dc07283510616077c24b409787761d9c44e855d00aa0cc404b828c822f00040108025066200ba089c00d00021d9c35584fb1fae0aec85c80fe81bf0c9c06f889d001a00043b38021004a0cc4048802e81ff00848fa85971dea000401284fb009e1cf491387c10cbe19a490b8c5b140a10cc4e080eb1685024600d8091002a40840e8811281231abc088402f812200bc9c040df864e0eec00680010ece008401288610662037c08b865301220fc407f90f321ee044400a84f1006209d429b41178036047408880152042044e02785768223007404d83d881ff074435e81b70356126a06fc3bb0ece218400e80210aba190406f81d1179e092a06fc32d243e157400e876702461984027815b03c1025e6308096801b0084012800d003e000407f80d304760ac408880df117e044c3b3873d09da159c257815102be1ee477a81170236038c44e81d70246415424f411b9dea1ee40008767001a057c010811101be007c08980ff01a6009439e84ed0ace08ec45f82b1022e01547ef811b051a0c3409184ef1f3a2e9c0358fd51981048e19693f482373f7c4f487670402318408d8f9d113a025a08dcba7080a01ac6da4117804200941dd827104e6105427782df243e197c0a2835f031e1b448a58fde81ff0084000800d0222037c089802513d23bd43b387c1022e08fc11d819309da01542b3828b050e0e4c1dd8201091a284c50889351402500c8f98ba701fd045e000876702be008401288bf1012026c748411380021d9c010815d194a026c04c88088223007c3b3912d0f6e08fc3a1823d0f0d037e010800d00023bd43b38025231a037c26984ed23ea0c7c198802f93d200bc04840df9dea1d0c39e823d0f8227a419b8091079a00be77a86f7005e0fec58b911b162500be56f8b3d161a4b2c8dd8122801b000477a8767004200940498421046e301439f880905fa0ad404c80df001a0444279811308ce02441f8802f0776125c73f8814805f27a416e923d005d044601080010ece108411b873f10120bf43e0802523ea0154145828703420e4c1dd820113d2046c38a81fb260d00360008093046e1d9c0068641078a322c02a8111076a0a2a006c0010ece024c11b873f0f8210840108025001a044c2ae864b08ce0014071c4ef10ee284450093bb031e2ce206fc0010ece024c2108021046e1cfc4048099056a1f0477a80250d0a037c34c800d02261574233833b19b213bc50980e319aa4eec08b40df8d0a00043b38421004208dc39f880901320ad417e80250d7a037c2c691f500aa119c14583bb0451057e010854b02bd024677a825517162e045a2850101222cca12acef5057a09548cd42bd92363c1212ac86713fe11d412a868903de0d3c59e4255964e2dac59c92ab0f8a340a0fdc7c504aa07ec6398c3305791c565a98b8d0e2a2d0a3ddcb5716ce2dac9318b6c8b2f165c597446b88d6165c1a38b3d1686498c59b459796622cac9318b248acf2e2c5a2850116660d1c045cb8d011648dc8ba44f589ea2cd2141c597164908a627791bf19b2284c50a8a171382377c4dc80bb050615e411487571ee90cee2808566862f2e2c58f8b8d17822c220afc15f062e0cea3dbc4f90e79057e2d28809280202640af4153911231fc0a9879b88ba0052234c75d06361e6c23488f28f572c3c19f87aa8f5b2e345b186371c3d1eae57c8d8316a115263ae84c50a91097e19f83a104bd0e361d08ba9080a0e3450245498f4e15223d4c01116011e8656f8b3700222bda3c9c2831a2e16cc2fb478f835225aa16cc3a715c20b6456d43a7874e0e941d18af8874f2c3c1d38af2849b1ad405a411b82360934971450d95ce2dcc5ac8b151652143457f478b98e62d62399c733163906fe0df852d161d1e1e3c38809013638023c3d15d1ca904960928b4c8f030d04493477f9a4a25a23bbcb1f168a2d545848019170d1dce59c8b1316922bf400c8b688ec716f459445c1961e2be45a48b35068217023a9cb4b08462cea3a5caf70eb62cda065c0cb01251d1e7f086f716a2408c57644d793d22c8c26b8b20832b065459041f783ee2cd23a2cb4506822c7a2decb1515ce2d6432c8afe84fb27a449a85bd04f91d0618382f910791ce632287650e6f13cc7eb85ab0d1d0d6e18d880f16221d741ad4735912602aa399cc7316211cc64b58079030e20ba397c02115fd1cb63cf8b048e570cac8b5471d993a225c38e472798222cda2b4c5690e791c7635380148e372c4c58a868900422c7a387cd8916511c1e35386a900291c0e2d381b500291bfe3b1866b047a1c0c1c887430e7e18f40d681b50dfd131e26389268e0719ac11e87630e861cfc018830b154606bc37fc3eb16f11bae00f8ec28dbb1f9c3f48014828f051c68e46d990ee28445008e7916ed1b566a48b4b1a8a2ca2369c397067e337449e8bde8da321dc4c093ba81c728144ff894108ea21f407146cf910a221c72481b700291b1e20290948d8711545144191971a2e2c3cd81908d73211c5b88b7712e2) (ReplayFast.packedGroup 6 0x7541fa418f8c122e340f08331031d07ee31686890cda2acc4c88c37132a11d44d98a0510f20bd42da8869088210f20f0c609166207840ff8393077e296c54c8ad1171a2cc46018b53163a0cfc0fd41ff82fa2cc40f08ff116c213145a98609171a2db40ff864f16fe248c47a8ab283ff2cc40f0860918062d4c5c68ad11532296c4308b1d0ece0cfc1ca81fb82f62c1a0f0c609171a05f45b6811908de0ef48de8ff116c218b426281e102922c743b38b0700ae0e5c7c980cd11a9078654c8b7f25da2acc01fc689132230dc4ca8475190e26cc0b78e6105ea00fa0efc33f041a3efa0e8c4731661072e32783bd0292076c3b287671ad2225c02b871d1f1906be202833f1b6d05f63048b1d02fa06bc0dfcb8d031f063c969412182420d820d7c767022e05245bf418f804a2dda0bec15116622c7419f8b8d0c922b4454c8a5b16a6300c1ca8171080a315449a8a0110ce310c30c417b841a057e0b884051d9905763b284f30bda31b20a8c3b70c923dbc5c8815d196a05420aec649172213ec7b781b70395056e84d844d0e861a2c1c3900c82a344b430e8466824706dc18541178246045c3b3804c82472ddc08ec001013e01ac2a884070029045e3608aef01b64bb408b805516ee00040128b4307c24a641a08a0502e624d41cc80bf1662046e10087ae822f038c026c00116ed0116146828913ee0be419c804500f61e541e8804c8227402438f41118dd60c6207fc57b043201ec2c840e9837e2b7458583a31645031e14582890dd60cbc10c40919656155c593406b8002003403580910f8210dc063409180021d9c006806b01c60084328800506623a740488025023608e407440c78ece038c0108acf0e7e1cf411b84ed0126044434f8d9e80d700043b380ff086e3294010802500021d9c00683bf0122045c00a80c700d600845118215028a044a063c767077e193c15b869b009e085432e8635018e1b8c09e4117801a0efc00087670042026c08b864f0472075434f824b07d606b414d411780420004006809f01fe02443b38025066e047434281171df5047604d8021066e3d64277873f0e7a087426984fd0966044c0a2865f0cd204745098a11128228041ae8503130d047619b89e909de49fc77d86f72782142c3cf8a050872141416e894117721c6a089c33709de0b8425e8a1100be147207fc091001a000401080250f8203fc11c863d0226046c04fc649020a027a08dc337091a045e25e8a1082270efc0818c6281ff00041988091001a0efc000876700420094035864f056e0014074c02109de3bd4031848d14220eac1b8853f028a199c36b866481bf1a6434a8c8b05760d22035c021004a228432a806a812300340008767004200940a480df0c920014031800906623bd407180910f8203a4342861f0c4203fc27c834881d33c146d48a1125962804047409180021d9c06f800d01c60cc4324800900421edc39f84cd046e08ec048846c81c71ce463640df80021d9c0068149004200bc52e800d005e00043b3814900020084012833100d747d477a806b0dee2e24983817d079901ae23585970f76446c2ed81ef167a2dfc5be8d61175500be000876702920efc010802511360ccc97b8d750cba19846358cc724da00540d783b8801b00043b38021001a00bc1dd889b066631ac03580970aba35d497b86610cba39fc663849f035e005204bc00903d2194a035c00118d60cc4199889b077600243b386410c8a288c97b8055002a209c2d486af0e76489c330402f801a000401780df00d63f5c7ec86af0c7901ae000802f066200343b380e30652025c071805500d609e400683290042009419782af01be07fa071c05501be00040178331001a1d9c145828701c6007c21080b30d5e0084012885906921882071c001043215ec03d80e30c821a64645811304b9038e1c98021004a13bc4f4847d2782164426b8a0110be315206fc001005e0cc40068767046e08ec04b406b800200bc198800d0ece0ca40358289046e025e0008021004a0244511912d012600541e7868f0e7a43a407386350c5219043e0853f2782281450388ed13b230048f5406b801a00840128001005e0cc4277876704de034c3e0882d10c2190423e84a9278100be000876700420094017805500d60ed411e87af19fe1bac169821880d701ac5878b1f161a2b6c7f08b1302f62c2a035c4ef00d62d14578923716de04bc599406b93d2025c03580e301b6037c79084aa81c729a45508a2b15da2b8c572817105921bdc3cf84c50bb60a1206fc40501b6408c79284ab126a2dac1488b38812f2c8c29684f4805f00bc00680010ece008401280970c9622642e888610662037c3e0863d091a1a7c50886e9140219a497340df8e7e09cc4214097a78228144ff847524fe1bdc3cf809701be2d9c5a484cb1625037e23a89950bb624141a5938b12161a249c3409795be2ba456d80e915c900be000876700420094002864b08f9003600087670042009404b800d01be0cc4071802f0c960012071cef5023627a408b80e301b63e741d184aa81bf003404b8ef500020084012811701be046e08d8aee81bf037c06d8b5307de2d0a08dcaf10d1a2b7c5fe8ae081bf036c08d84c50c761d5c06f411b968e0e8c2644117961e3f7c67b8b1e81bf036c06f8b4907de2ce206fc0db0bb6042445289910dee)) (q (ReplayFast.packedGroup 6 0x1f8c78f8af7074a365a0bbc06112a905c658680db00c226544aa4169967a01842379413161903ce5028a3b156229e459b874b01ad01863368060812f17ec55d812880c32cf4334826d161a01843af87670eca2d0c57b805701e646ec3d080970287193c44e849303b60ef40e581410de6050c0da859d0d7d03ce13680610eca1d7c5a18767167a19a432080f3113a2cec34c82bb0dd21cc42ea856f244503ce57b8b0d012f0e3459a4061961a2cf4334826d14762ac453c809701e62ce43208f610d2a2d1459d869919160aec073818f166a05a459084ef072a01840b8416984da043408782430166068439f81690f8242640bb418f8d32190444e92d50dd903ce04b80f30c9e063c59a82d9161a2b7c06d8055166e18b42ed860104da2c844f4839901e221643d08111098a08746e9418f81e6193c56f8b0d1676008416e8b4481e7025c59b862d0bb61804586826d14762ac453c86770cea2cec0108b45031e2cd416f82c9164213bc4f482bd072a05c40af821d03ce24d44a08cd50e7e3b0c21387c1094603cc43b8f57213d0b7e59a8b0d15be0b767928034831f052444e886107761e8204bcb0d0cd209b451d8ab114f2192c33b8675167600845a282d3167246ec0c78b35029222742ae8adf10c22bdc06d862f012e00d41c99111240e2d0c19f875903be0cf486986f90df624c42058475176a32c473080f2831f09b43258b3b05a62ce40c782d986d600d2169c4f31d490b261b590e1058f00d459c418f967600845a2846f161a09b451d8ab114f22c8427789e9072a063c0af834d043a080456f873f0f8221dc2128af7077e2e3a127c24f04550af65a28b2114762ac453c8b3509de063a15ac7711122192c4308e9d076a065212dcb37161a2e9c5028941080a1d9c1208b430b761d5c75487c101a6329410e8b2113d20e5484e82b4848328144a08b3b0ece2c34010806b168a19ac2a08b2113d208741ca909c836f12c45d3416f83b60ebc24f4035848200d20adc89107621c7422793bf060e0e2201ac6012376018c02f8b21006a19a459d8001066205bc0ad8b35076222740a187a10c963f8a0a1c89d0002193c2498ff103b61a6c02b81430de64b0493d416f96422cec00083310cd2017c44c875f012e0edc3278860812f1d7c44c806300a61e842c7864b0ba2067427886e909b206ac2e640358c0246ec031805f164200d456f8e33132a2814687810b166a0ec400780970f4100d630091bb00c6017c59083b70c9e00d459a92e51a1e28144e0893502b6226411c886115ee481c3a4876b07422684393415b80c62d0c8d7838d167e0cc457b4035913a00d45a191af1c462cfc7f88b36806b05243a4875f1bba08e459f8b37240e1bd4262803482174444432405f96422cf403192cb00be284c50889951402096c59a810b167238cc5598adf098a2cdc6ee911113bd042e03192cb0482041c56f8b3b01b600044aa858b166d017e12092cb00c62cf45908b4500be2ce40838adf09962cd41d8815b07160e2459d810f0002091412185cd021a1aac801810a82b7107443c8685167600040ad909b10aa187a083c3b702a219240838f650002188c7b785a7036e1aea02fcb4500c628ec5588a790bb618ac344805f083a0af456f83b70716039c240899f19aa30dc500831d11c62acc1ab816f20990af6344862b00c6132c7198b3513220ec46588fb883c70ecc32381e2856f1c1c44442b584822d12158c7830f0a1f243e38374855f18fc349429d85b217020c7c395031d0a6e19f829c852331f470b42558c0209520a5c39502950a1e00f851a82c70e8c3634005804200120a7c0211e85024e0a7809282b30564049410d821a024a070c0e10125007600e81628037006c0b142798a8a2c9a139cb1502d62cea138c04d15dd071652d8a9915a22e340268b1d15de2cc460181c516a509be4498663110a22243fd8453002909767378d4084ab20d4958860f1a2203c4571424fa10211842f1424b9732100a11fc8910456117422d85e28457224444488870ffa1c1a114c66d170108663368d16828f487c0a34211802a1fdc56741ff8d8218248cd41e1858e3cea0dfc107077a0de20c6c74f044e245449f89cb142209948648225031a0c820d7c3bd1126113c1c48889110e39442d58efe833f0e6c0d7418f84562ee20bdc39b067e05ea0bec7a508b2224444488870d521a9c77f412ba09e0da2026c025009903be3048b8c804b04ac5a980ef0c122e340be8b6d237a018c2028025126a25040df833116624c4c0e88489072a310c3028690825703bc0c7817d16da22743158b7e81df05f4304812b23362dfc0778c37136626444ca8b8d16da046454c91bd163a32c42408a0508ea05bc336805f05ea321c68786cd033e256a095c0ef132a063c44e802596a628143048b8d163a2e9c3cc8b77004a2d0c0958ef481df018c0c780ef02fa182444e919b16fe0ef45c68b6d25da2acc6ab84b7019a13145b086510eca07844cf8a0116ee009494c41e18902407c07384d3027a1cf429981d30b3e01a2077cb53031e18245c68ad11532296c07784b7098a2d8432888a116ee009496983bf066216bc0288b310dce458c2cc40ef82fa2db42ed85f70bf603343348b53031e18245c68ad11532296c4508b770c9e00945a192d30bce0efc035833104224af459881a501de) (ReplayFast.packedGroup 6 0x8265a5820915cd08b63908927125e43c412a42239122387415b42219cf60ada0a9c6410c2d04e6448815302721c1a102c87100c9072602f819f82d6018a0bbc7671949031e1da823d018d05c63f8879b1111043e57d8b47036e2c4205ec76b0ba2192c4228861017a157a011c023039104368458868820701e42e7857d044503ae0108b7481bf1ad434e40ab9b8e09341164033867e317c05640239dea1d7c27480332616008c0558149045d008e0118f2110f60cfc06f8a13126a13a403581711be61cb2019c0df09d201ac3968ef500661fac78380231e42109443d40df89d2008c7908ef500661fac78387c1175602ce039805e80673bd40198899048100ce0cf8ef50ebe1e6441e830d00463c8428f8f070866090c0f3887b07f600cc055814926161cfc10e820480673bd443d83fb07861d7c0118f21070a05dc32080df09d1008e01183b101d6008c08781030066141c77a87990ebe0ec444d883b10c21cf42cd8015021a394432940358b4e168432e40238046147c0878177020600cc77a875f10f608844868015048a00d403285db016509161108ef50ebe040c0198507021e008c122890d002a007c3cc84570ebe24342df82a9107a06b466842458ebe13f439e42219dea1d7c081873d1dea1d7c011810f0a3e00cc28384f709c22264032819f80be01cc27440238206008a087c10f050a3bd40cf8a4907221d7c110410f850a13ec122801508ae3bd408782af03cd043e08784d4848b040c122873f0ebe3bd2157c24300690a1677a89b702073bd431e810302ee067e0878151015621ec26a81e70486017c22b838b0762132c985410384823bd443d863d0066176c19880b38a0e015c05981030c9e0edc0ea8140821b3bd43af81e902921e7c0b891b281671cb400880aa80673bd40cf80330fda186a019c19f006604340bb82851dea1d8405984ed0e7a01a43e087eb1e0e0abc0f380651a96017c508845714020e2c1d884a6855f163c15a80528167067c0598ef5055e0ad644c83b71fe10abe0198ef50ec2079c1db838b04860c2c22b805e8167067c120828500a63bd43cc85d1016616243258899002a40440d5916d099d02ce77a828500a617443258899057500ce08682851dea1d843cc82af09e213b4059805300660ad42c4864b0ba2226438182bba4d6404215ac323102a13a2059c10301664d0a157c285055e040c0298ef50b1e0902157cef50c7a3c4a086cef50ec213cc6a982af021e0432157c4f30c8a188a142cef50f320ed4142402380463bd2142c23d1baa1d847358c630366005431e82fb0626103c292883e84db062c341425b8d5e1aac00a424389d2090c360825780420192121c06b09d10906274822f804201cc035806500bd043631e87b70219088627c84fb021e02cc086420f8c46187c082868a808313e427d804083cf1e7c5be41778f3e2daa0b8c72d02ee05c477a879910f60e5c790889b03921d7c728863d1076243439e859b0029072600084e8833f1e7c5af41959af237a40d7864c8313112c226801482ef1cb43cf8b510742018a0b8c0ab0e5a0e9403140ab8f3e2bb200ec8950fd602aa00dc01d035a006a00ed2cf035a00720b4c8c707a6083c38f41638a8207cc60a41278f66232a08dc73718d9042e27982ae81d7112c8f340a18ba2227c26c863d159d018611e8e69075a1dba02fc0a1164200d45a1826d00be2cf41988af700c21d943258b0d071a2cd4061c3b10bbd018613680a116420cc457b8035168601840618b3680bf0284360805e814302841368765166e1d9c57b803516860184061c549161902860618adf01d62ce4317924106d646ec030826d0e422ac453c8b0d13d2036c1cc8e331322266c5da8cb111e21c9405087d7052604a4093833d03ce235c12b8a7281d709b42c580c315be00d40308b37161a036c4aa8995140a042a061c063067e0dac01a8b4300c209b43908a3b156229e488880c3166a4b941ca8ba9071a019c0908a05140e280457b80d50ef2081c4e08995126a25046ef80eb167246ec5598e23050a2cf459b87091fa60ad4856890f045e0af2075cb35072a00d419f836b168609b4324858b04b603ac59e8d31168a13bc62a40c3806a44445a1806104da052459e80c30b162cdc079c6370441030e01a8b43167a4df450489b9140a33544ca83bd08de0cfc08c806104da28ec53c8b3923760624711911b018636344718b3721123fc447e8893039242cc5a24035961a058c136803515be03cc59a8061033e343c1208af681e709b45908151058d00d60b18b35023609b43af806102d22264586886102e22c8401a83b51672481c2c580f31a1d05c60b18b35161a036c03082be82c7046c136875f00c2226c0048b0d10c22bdc90383bd07622b7c590833d0cb224e459b8c490b1638cc59c411b80c2046c32586510c8a2cf456f8b39237605a459a889b161a345c4c88bb5006a3d3c19f839917c21a14344841d11122d1208dc629166e046c3278649167246ec59e811904da1d7c0308a79098a2acc4ca8a0502c611bc44d8b0d006a0cfc01f8a21168a390c633867105d9058e03092e6823701841368adf00aa05c43208b0d167246ec719899b0e4a1e840f48b3525ca058c08d819482e32b7c59b862902d22cd40b88a0504da1d7c58680db11362cf49be879902ee265c5f189091682)))) (q (q (q (ReplayFast.packedGroup 6 0x410205cc065016502d65aa8b8d071a2c2203acb33163e298c5c6406984b22dca019c33f085240ec5d34019803200cc034889100ea1fac40087ff04421c1c09c801480eb006401988910042018c05a870711061ff43f982fd060634940388115140a02e40ad8075093e0ef41dd8762822b21c47b08501003227044828341067e017c0a9828303a101d601987070ffa349418387f311061a144388f610a02018c00c87c10042056c0ed811518f215c40b08c1300ea23ea0b0c9bd0f1502d64388f610a02018c00c80330f8201a44488889061202d409c80150ff603642cf8d25004606ec37486691c9605842e190b7193a017c4f483fb2179058620e8ba9140a282c88989c1117a0d0419f912900be0d4c22c8c8d165904e604d878e816b00cc184806911221fc466f80b5002a349401181a908c2117437689e925ca19a485e4075867e10d45928d33164d006603a803300321c1c3fe88011a4a1fcc7b0802110e2018c28080b9140a24141a0833f00be054c59440b996962ea45bb40758066006438387fd100234943f98f6100d222440108871095a018c0ad85011dea2dcc57f874f03be2ca2038c3f107f60f9c02f4019806600644488069095a0084444889719f20c2400a85c501b21ba405c81d900a61a042be85348033141c7b080330f8201a4448802110e2058418480630a02006409c823f08b211745fd8015004617143f880d90dd20774334818702323a7402686810afa14cc3a4817900e22d3c3d58b2280e3008c6928ba9212e01c403a8a0716062bd42ee8a2f14da081c17281c082f32d2484b8afc803300cc0b0830900d2224400c81a50fd61ffc3b2801510c206a41c986ed0cd23bd4031805f25ca0d044388f610a0222444368a05126a24140bc8a7b0dee3a7458241a58032018c02f834110e23d84280803302c20c2403488910042349401192e511f627fc436866916961bb43748ba9035217142e881a48033018c02f88711ec214040198161061201a4448824f1a621f9423181a925ca1bb433480191d3a03a40bc817d940a21a20bcc34110e23d842808935120a0d8c06d861280334b9400c827d0f4e35ba0b0c891111100ce44881f7004205840e5817d00c63d8444388850d0a1c1c22880331e661144010805f10e21404482878111f6281449789310b960fec44887711d3a1f2c5d485d70bea09c2019c02100be0fec438850100d222445b986f5120a25a4502893f02f208245a48b270ee62ea4019827105862b920bccbf5168e05e45d482390099082602f86f50f0224bc617417d912205f200ccb53160e00645c241cb912207dc0e589e883ef221c442845b0e0d072e01081530456017a0bec885277e1c1a0b0c16111220084442870705ce2ca20b0c1611122008444388850ce21d9c57f41618272017c698889103ee05840e580631ec22214488817c83970e5c031416184a20dac448860102c2208c14e839703962c3a0b0c021162a07dc44888850ce21d7c0b041f79122221a0becb6d1e5e2daa0b0c0211a6204e402f8b771e5e2dd205ac45108a6005438388910169054e448845902fa05844438ca9076e1aa438386a706060aba034c20904462244034845f08c21c1c63f801480d30824698821f00be088c32786410c52224403188550a9e054c0fb839900d107de327853a80d327a420e88710a0203c45f08245127e25147f0836f125e35c4308868509a631fc034845303ee0fcc3a342098c8200841048b6484570d0458a42098446082422f8461002a1c1c448824f043e190432580b500be21c4280802105522dda104c021165218a4320864f0c96088c20e821f00be08b416b822b10e214041a38209049a1dfa115c8710a02008449f899f04562b8c59280ed00c5093666f868504a908b60108b73004219044388501043e017c37a8b29068e25a401088910c521904327864b10e214045bb911d045a095434289cb16b23564699422d8dea192c314899f134626fc4bf89cf04122c9426284dd1a66144c40887168413269c4a3899f043e017c43886410a02193c01083470efe1794104421f8446116409c88710c821404325864f0c52008410f89d1125e2d945b98b59045713742728610843f088c22e845b002a224438388850fe2167c22c823f02721074325864f0c8208ac5b68aef1662087c8e2422b8c9604e4320822308b622443838885047e1f04010822d04562d5a116c64b02721904111844908ba116c00a88910e0e22143f8823f1d06008432788710a02107422c87c1050a08b45c18aed049a2cbc3a889a7073a26a44a3884927fd08b664c8b7284572dcc3a88b651b362dd2111c6410c96193c448822b02a608b409c8887044622249fc87070d4e0c0c15788890d0a008416b8b7715ce13945ba83df16b10abe3188c24845b054c11588710c821404325802100be08b411082a996b21d5c58a834116e643b45ba429d8a462b6c1cf8b0a850b192c2b9424d96be2bb48478b2e848b2134263894709a61c02110c891044108b6010822d16ed090e262879f22ce310477b422d845600845ba8243004208b45b942439122319a120c0db15cd08b60a986fd11221904327864b045a0904128805f10e21904280864f00c6056c00c829c8483192c3278055112200841208aff0eda0c4c15b4241876a2bfa116c6fd10e2140431489e90459) (ReplayFast.packedGroup 6 0x2d8c56a8a5f153a140490e82b311aa0edc0a480d501ba2ccc5aa833f080a2abc6bd893712721be437d8be3189222ac7c48bbb024d02d603a864f0c820aca045c80f00ea2d8c3d382a301162dbc711866916f20004280807500ae018c14081430169022e02f8063011628140474103820a1352077c1d70cdd01d61c780a10c961d9458f8075018602d203acb09163e08340508b8d0eb21d943608ad5153a2ccc151833f072e02d402f81490b160fec60c80750a022bc45b786e10a560e1449885ef01e2068c2178cb1052626ba050c7650c96004c2e88ddd0532014c05084ed0a7a33cc94440d98f221e542d28554813b2d2c57f87a7212d026632584c280271dac44c85d10026026403d857f0f9d026600980ef0c961dac44c88610132067409a8a590b1d0266009864b0ed6226443080ef076e174400c8cf3050e12bc000858f020204c409a86230de2026404e80d92125004e077864b0ed6226443085d117de404409a86f30de2169c0c8801309b2424c00a87e30d3e1a0403b90330f9d004e3b588990ba2192c43080ef202204d4379819117de1bc42d3813102660edc00c800107a20404340807703021f3c10d9033013213ac35280cb002a14e498680130549026634282170d7e026430a90930eee1f04081419180f616043e7410389de09f49d640ef8ba222643b5864b00a6163c29e84af0206133a075c64b0ee20f72045cb790c822c7c00082d3030d018631d81c0808f067c07580ef008e00645c587c90f8e01840458b5500c600645b7879d15aa2a749878405067e0e5450290d31282109c5cd8a5f153a14045e989048117011c0cf80eb003201845c585011fbe0cfc045855d062d022e280808a80c303ac00c80470396067c0c88b3303660ec40a4889d10c2192c03082b2836703ac0cf81cb00c6006459983310169061e1e38b6281d7061c0cf80eb00d62de20c3c1910396061c075804701de067c0de819103961f04010819f036506f603180210a0207bc0de8a0516520cfc48286f716e907be1fb8c8081d7067c075802103a301cc90640eb81d6072c0cf81910f8206ce5bc8115169503ae0cf80eb01de0e3403141a9a03e4bac4cf4187808e072c077819f0322061c0d480210366018c2808f59221a3bd40ee8b4b10ca281450489c1137202ec90c8a4b15122dd40e88b2883bb387c5ab41d18f3a1f040de833f140a281c482894119aa2764382877b0efa109c39e82b109a61c8a0d9c1cb008e061c1988f59033e14040d4802101de44340d98b7d1746386a0d9d10d03662d445a48b47027236146d18dcc83672d645ba910d15fe0c6c3ae879d03b906a60cf91f4830f072c0cf81910f8247d408ac89301ef221c338888481d71cbc58440478396011c07583bd0762162c1dd8ce5033e06a43b140eb808e072c0c887c118da03ac44e864110c103ae0c881cb008e1f043db819f23ea224c430873d179e33e2023c1cb01de067c3e08fe500c6011c5c58b5516c60f1c07b4047808e064407581cb0f821cf427d8fe50e7e008400c810f0d6e037c2c68a490476015c3b181150281043e39e84fb0c4222340d9830a81d7072c3e08fe503221cf43db819f0c822f3c428888523e9011e08780190042443402380eb03961f0477a818703a207bc3998b9901761ae43c941ef8be63f5a0e8c047021e008400c8ef5030e03ac0e580ef03221f0402983c10c1610240f784f30c8a16b47eb4187a21a3422087c19f039603bc075804715e2061c32082ef021d061e2c582291b9a368c0c341c181b6138a023c3bf033e011c087c0b5163d011e3e081cb1fca0efc07580ef004200640238b4d168e2be43ce875d021d011e00c83bf01de011c0aacb17071a2c02023c0eb01de1e7400c8021077e1f040e58fe502a20e4c0e0805f25ca055457f879d0636011c23d8ded06b507060e588530d59055602f841f15ea0554592831b140e1d7483c40eb833e03aa0ded30f16e903be077819f837a067c969806b16ed06f63e281bd033e4b420dec7c500d62dd20cfc073033d06ee21681bd2251067e5bb87c516e906460e08021033e06440dd419f83a21f140e0819f00e62d0a0cfc1cb0ece067a0e8c1cb03821d9c039805f0042067c5c541c196ea072c3b38aff0dee07045ac81d103ee0824138801912e22dc2104c7c10e6a017c5bb8063074a3cba0fbcf6916f107465bb81d100322dd43e28b7883a307445bb41ef95fe043e5a5810f08d22c520eec25d1b9907460e581c10ece1d245b88aff1dea2d2c18d89df140e377c6a08b58839733bc0e581dd004207420eecc1b170d07465b987c316e9072e67780ee83831d9467780ef0eca33bc0e080eb81d62e2a0e0c76519de1f0c2c941918e922e345c58c1b170e1d9c3b28b0900ae1bdc0e0806310aa02d4479820d138e1c9432d8d7907f203340c841c1971a306c5c3876523e906ee0108b8d18362e1c3b28749035300840358b0900e648dc03a805e834b0fec056419996562e040f78baa830f06645b14161940a265435c85f88173190488686490172003688680070cd200340b041798ece101c3f18a2304b60a7c00a400d8ece31ac511800d04b600543f1829e82c319a4886807300be08a40038331264e10cc9768161080e096c3308063028a0f6a0b0c06b2219056e3f1879082a71f146b141398d1214c208ac13f0306)) (q (ReplayFast.packedGroup 6 0x29c05480eb15a21e9c3ac8825155203ac568820d0eb21e9c06080a70146278c48b8dd713ca099c55a8393072e0874556803103120e22075c13301d62aa406082510a82012c10e81fd048e04c40ab8ab5080a04da0abc0c10a820874098891502962ac4221912500e60ec444d8cad029b3b2c00d4137923225941d08482826703ac16780c10a823054092c073158103ae3f18aa90182049409980eb026104ce1f880a7014a245448c814b12ca2ac450f8903083a104c55a83a108f104963f18aa9024a0874098891502962ac41f6879112b2055c5604131841a029c051826304ce0e841d2875b156a2a846ee8ab8824b03042a040eb843a1502060c749014e028c05480630ebe1d941068ad115721e9c2628f89138a271c4df82eb123a278428a8267103e134c4e1407594ce19fa017c69f0d360052014c2a7088a0f9a002c00500ea03ac0144005805201d491b800507260efc17783bb076a2c7c578864116aa2ccc19f80c0800b01d41c79237005200145c68239005e1bfc5788b1f03d21904599833f07322d54060cb6f080a3ea2002c075071e1d9c00280c1163d0016014807516f21404320800481832d8c3d3812515e218ec02a802900ea0e3c1988b330eae1d9c91b83c70732036c50285fb175226444cb8b55176a2f8c44e871f01820804320828916de08748d3412580ea0e3c3b38b63005205245aa8b1f02622e9a060c1a500e900a6014807501822de207fcf2d000503060008767000900be03a876d07b900a601482290ca21914314838f163e01d41988b3304fe067c7964029818219245b7807500520eec5b1813311360ccc01782291e5a19ec45d8995170e2814321808910da04dc68040c180aa00a41148b63170201d404480f3171902261dd889b06661db42d4828d03f203fa014cb1f16aa061c50282291a1d009e500808f004e0d043868969004e280404782c507f621a42b6814b0052233c49288b111f2253c1a08d27052e03040a6808903360492013c36f06820fec1b38a0110d217ac1a08a01011e008c3ba836f07f60d9c50083fb10d205d4047856d004e052c4a7834106ae0c7445888cf11f2249414b8a011b220fec434808f129e0d042f580d512d205340cd81972392068c0fa412584c2065a068c83b107a1cfc39e85c90ba2064c6d88246806b00d409280d116f10696177886081a300d45008019038100d6092836f14020fec010807500021d9c00281a5004201d403584070ece034437f87e31f0a2ccc01a80ad21fe2bc468e829f0ca2154c5e741a58d8a2e320d0c88704661fec191419d853a2bd41cc8ad8824b06740928a010d8a069444d8a01033a1b140d081a5a5da37020d0c34107f60dbc0de800114021b140e5819d07f60f0c04786e50f32058e3f181630f210676092889d037a00040a5836f140230dc4df83fb0682067436281cb02922184314864b0c8206845158a690b662bbc5718ae503d2176c6b38ad9098217ec4b486770eb63e2406a907c83430dbc0ce889d06820fec0e588610c82192c3148c3701b606940e181ef034207a459841ef8a5e3edc57d41cb8ebe1d9c13881c3160d06761c983bb077a0742092c1bd000206cc1b78a01186e0fec1a083c3024a1b145a9875f1132072c430839306c629ec06d8af9033a2b820e5c64b0c82193c5a38b4909ce2b820dec1b3169628040e081cb037907461fd834106c629ec7bb41cb86de28040e581490ebe1b145bb41cb87f60d0457381a503862ca41988afe838344346e041bd96e606cc4388a0107f60d0412c86f512d2085c5a58b77037a2bfc00480b91b8106f61b789bf041a1d3c7bd83668367253c5008ba708461e640cb828f0366008c237836f14020fec1a0903d204606f40ad8000837b0dbc2e58b7104722b9a0d9ca0106820dbc1fd8ba9204609c20d1c0890299052e5008dc106de19b45628ac10002052c06680db1542193c1b78a01033a2a9453d8a7707260e5c55a8aad1f2637c4061419d8ece08e40a480250f4e4eea0a5c001014a0fec1a0836306ce0674550820d154a1d9c1988149155a052c55a419d80020e940d28aa5025f0cc455640f180422a22068c02103462e340ce8b3300ea19a452f8a9d000201cc3908767168a00141a3862903662bc40de87a7025e2e04079886516c62814322899519aa2dbc28091971aae3744078911b097e034434386111fa625ca097c0750aba190491b8b6f025e2c7a0dec1b3004201d40008767000a01cc5a281a3171a067433484ef0582192c32093d88367008403a80010ece00140d1811d0c9e194409941a38042067459980750cd21db40398005163e2d140cf864f0ca2192491b8510833f008458f80730e8a2bc406d8399024d0676010807503230cc400040d9803e03620c0c001061d050e11287df085630a209ad10d042e12e450940039ca618ac25b86cb0006407a095c20d0742101468781b7024228143d98345068624d40958e6c826714045c082290f5904c61e38a0480eb01d40e88b78824f017c1fd8172816b0f54364408b8eaa317480a407581162e3444c807516c62c2405a838f0ebe33a4031820d024e04c460889c70e4a196c0a88149046904c63498a230d2a211c37b8281171601043f185410ce6322c310855522c21a8a093cb0901162e3444c80b5071e018c106875f10c20e4c03a923719d2) (ReplayFast.packedGroup 6 0x443400a810503a618840a0813d0d0a048c02c818507e218541fd805e80b3033488687c10e7e09d41aa83f10d7221a45028161132a17f45d1863716b100363b380e300860cc40228005080e015402c84f909f60054053809f00e61abc05280b7001a1f0439f8237252e199c33080cb0a9a09b2006c09300be018c00683fb0152340c0798b24816f0114021876701c60154053805909f6101c00a80050662027c357806300e638fc02f84f9077623240f58661046e19a406982890f8208041fd80b71a062b7205bcdc107f6281449a80be81532cac21987a718b502960eb80a4814f07a4044409f813e075c35280a58c8222744b5409f8ad62dc204ad10d0d721e4c284407f86320aac39d87970aca1e4202dc49105160a3411b8c6080b31d9c0718043008a0cc40318005080e30147c287430e7a08743e087f7002a1a3c04a86290c82176402c910d00b61ae404f807f0c4e1a1465087930d2d027e30a922707d1016e02f83fb00b607c407389ff0c4e11d4634409380c6045c5bf407f87e2443433e917b1cb61ae43c4878d0b0612dc49d85f680b7017c0f88a05128211c45944059879e1abc4648c4b03d5010e3b380430e7a1f0419880451f0a0714002805d142228040544043808a0cc403180050ece0164074804300fe150410e805b00e6085c5948b4b067e03a4202808d127e28041b789691886219a03fc0e9000a071405287c10e7e087402d807300fe28144a08b4b011a09e202dc05f09de38fc0188035127e2adc2f48b23146e0d3456e404380b2101c3b384f909f6038c00a805500b6010c352864109aa07ac0d3823712d6214c7fe4043866201140e2876701c601540748063080e027c03980931c7e4b9411b8043001a048419c83c8813f0e048868cc904820582049c1eb01d201cc94b8e3f25ca032c00680cd02e5016e2038015066201143b387e30a8208dc0f584d500b601cc3578179252e11945ec80b70d05016e0f584d50fc6038c0748063221a016c3108851013e024c51889590649027e413830d0196039403c81830ba606e441d841d0f32461c50588bd19822d2a02dc0630ce206c406580cd092a38fc093405989a60cc402284070ece0efc02c80a70e7e087411b805b0472037c3db90210c92027c0828621036206ac065814101c209d4518867907a1037e0028f5901be2d245a38b4d098a1a2433681a881bf018c060893f133e023404882da8183018c50080351a1e017c039910c80b7134c0318005038a016c0548a0513fe27044ca894119aa11d402e87d30fa200c406f808d14fa28fc5a48b470bb618b473080c081bf00c453a8a37164e10e4592862d188a030626084c50eae388c469867702d102a6031807f00e61b1402f405b80b64082053c063000a1f043f180a5838a01745088a0100fe01cc040c03500bd01fe5d48b4a80bb121c039848c80b71924082886109aa228202cc3bf0ece014427684f100b21f8c39d821280b301441df86510ece101c10893e31d3a011439f82371c223a4c09f81cf03aa12544508a3112b2105c3c885af059a1c4a022c4070ece008400c87f5022a05dc39e873f09a6087411b805900b604641df805d04e201fc0318081008a028e4fc857b0f21020602f88710a02008400c910d1eb200d40ee893f0102024473b8526810718340d48cd5174626d46c28b5880ff016c08c87670fea0efc02e8271080e04540bb873f046e016400c802100c603dc428807f1eb200845b288710a02008488687f50e7e087439e84d301021a140488e8f067e1e9c20e845d002a013c07c879707ca020c06680cb01ce18445ee83828107019c09c824a810318344cf89a3140225fc16884051bf101fe0288211008a4f8c4fc8a1e80bb223c07b405b8a7600643b387f5022a05dc39e84d30e7e0874203805900422d2c5b88b6509ca2ca458a81c700b601fc342841d1d1d016e3198eac80b31fd406f8d2d10a2043a022c051008900c602c806300622a94097805d156a016c55e855900622a943b38ac100e62ac401a83fb086628441c2860715420524562405d8ab202942148395225225840d980ea80b715640188aa500b62b143208331155a2aa443880a500ba19a45608c8b00e6039c0c784ef156a01fe1ca829a80bb00c4552876700b62b145548331155a01fc0858aa100ba2ae203fc031154a08e40a48ad1156a1e9c20283950261017605180a501b60e6431d84d100b9016e2ac88710d8219b402d81250c9219144da8aa11572265402ed10f00c5016e0188aa50ece016c55a866d00122b4408d80f31571016e2ac8031154a02941988aad155210a41ca84050cda0432018c03100b30004560403180622aa402d808300ba020402c807f05e2028c052879f02662ad4060814b158a055c053875f1136195c2c58aa10702036c336812d1fb62192053c031014e02a45688047104204dc4f04157957a2aa40a58ac50062016c041805d0102016403f82f10f3e055a0a5c05b01060174040805900fe00c4178879f018204cc55a8251014e02a40a58ad1008e20844f189c111e503060998ab5072e0e945568aa102a22af40ab8ac5018205220abc62b0cda3fdc90c414b8ebe028c052814901422a8455c80db0c7604b44758137829603aa099c405074204c68218482824b18a45628ad5255a486434480b9157903ae0928ab08063))) (q (q (ReplayFast.packedGroup 6 0x2fe17b80150916222205bc7c10f22011a02cc02310c9000e4dc800280a32dcc6888b58809b014401d4031841a26fc500836f218e0d9402680cf00b10096012803120ed02a601880250255029e012818c814b00c4012817a814700c4012815e813f0094018825e807f009401f4097806207ea04ac02500621662043c03107fd0216012803103d9020e01880250ef102060128031131d01fe01880251a5501ee012908880f30094018831480ef009401880d680eb0094018843e80b700c40128f4c80b300944554051804a228a027c02500622e6a026c031119500f60188bc2807700c44634039969a04e45a4403784723774009402d83aa2264327814110c220a40da86f0805721048918334804f1da42798647041d009601c802d150a00dc658802500562a32012c02d150a006454e8027152200945408765006e32c45da803b08fe18bc5348a89029201cc5388a7d14f2023453a8331056a05aa01bc027152200945408765005a2a1401b803911d2013453e803d0aba192c0a48a6d14e2030c534852301b618bc094403d81e229c45468031132200b454285db0c56363454e8689009a26c44ff8085143600f43368ab320c2086425288690d9a158c0f0404d805a2a1401d8039009a29d40278a8d14e20cfc1ca837f1282284c07889231539013e0268a75005a006454e8063126227fc01d808d1a1e0cfc1ca8405128a0d8c49785f108fd013623789ff004e2a440128a81009a0cc45388013174e1e9c54c404d951a018c48989ff132200b45428027152200ec01b833114da09a43368ab30e221002012c02d150a00dc01e862d009a29a4262804f151a00944d1897f0a2e1d6c3ab8a6d04722a62027c4c5005a2a1401c8ab3132232c4015c4810055013602683930a0e046402a802d004e2a4453883a3074a0e6453e8a6d14ea1d9c11e8110809b00b4542862d0bb600dc01c84c5012e036c538402d804e2a44016800d00d62a22016ca6d004e2a442c58a810eb600b45348a71074a3ed448a89bf005f18ec06d8d96805b009c548802d0b162a0401d8037007205443248a7514e20cfc0218a6d072e00ba021c76704a500be3ad820d0b7100b60168a8d005e19243228a69150219b40798a99113629f42658a70805f009c5488039005e2a64447889b153a29f45388a89008629b4198806b14ea05e43348e0e8087009c548875f00861d6c08d8a808087226c53e8a71005a00ec01b826901822452017c02715221614540802d151a00f488287a7005a277c546402d8032226444e8a9d153229f43d3802f005a29b2017c027152200e41988a751a8a29c2016c38d14e1009e3908026805703c454e402780022a22012c6010c5a11fa00bc71b162d00360228005080e1d9c03183310086003400b855d042200940268851004e1f0439e873f09a613b411b802d009e039402882171e5a443402c807b00561e64017405987a22a1a028c073252e032c5d886350cc21534341404f8086005c3b3840704220134428804500c60cc40068025004e1f0439e84ed0e7e08dc016807900ee1efc015402d83a638441f140278aba001402c855d01360eec00287671e5a21d45098a11132a013c02881d327c600b402d826b07c613b474d80c507d2079436f805f02ca009a027d10d042e46349fe833f0e15013602180170aba0114198800d00c600143b38e9d231a013c39e87c1009a01cc03a404f8ece010c1dd8861002e3a742ae80450662003403180050a52013c3e08059231a01d67968875048204d2027c01709a60034021855d008a00943b3840704220cc41dd80050e7e08dc051828d065a00ac3cc94070f7e15d468e82171e5a4434017cb2916ca418407a402b8ece1cfc11b801709da0034021855d231a101c108809b00c61e441808c1500e6056488683e907e221a4502899504820bca012c01700860eec3b387e306ee226c7c283330a42210a00bc0430ece005c3f1889b1f0a0ccc0f488270b36210a00bc76700860eec012889d10c218a40a48055066200340318407009e005c017802a802f2d942728ae716b2005c7ca404f80860eec0068767004a052402a8111043a0cc4031804f00e62d942728b2915ce2d6419f8399098a3fac1bf404f8d0a010c1dd800d0ece00940a48055022208dc44e804500c60014203805f005601fc3fb804f00e901fe02a8111046e00540eb80810f821cf403f84fd0966299a040c0810832126c20e83fb0db102062ea86ef0cd2040424d841d07f6205a015c111046e46c401587f7002a075c0a3832d09423184146402b8e7a4f9c1718a86804b0034021846f0662018c02280050ece00ac3e0873d004a1a144398f2d23361e9c039805f22960514625821509f900963b38045000a0cc4021846f001a00ac3e0873d09a63d6404f8025133e021c16d8ef300be01cc10b910d203e0772012c045000a0cc40068767008611bc01587c10e7a134c0318c3701023d640398217221a0254012808303b9027e0068f590662018c5098a1119aa0b6c19f803500be01cc10b910d0e1500ae031802b00b301cc026c05f009a00d4508404d9756024443a402b9eb2085c796910d10ea284c5088a17132a335450089b9012a459c2fc8119009a00ac5d180dd10d2102c68681dc801b010c1dd804500c60014203876701c6003432b81490c92226c107811d09f6) (ReplayFast.packedGroup 6 0x2ca41cb833f00062dc4018803b041a1bd411382651efa245202cd1d50b92173c07780148097000c5b88031007622640138aff162a002c0258b4b036e1e6402c845708aa1b7400a85c904f600aa02cc8991d0e0f9c1f482a1054e03240288249072206b436e8c7b002901463af87e3107900c658a800316e2009c57f8b77071a2d2c44e803100970ec46568443029a4492018c00316e2009c57f8b1516ee0e345a5800b000a09645b987a70c06083459483970a8e00c420e8e8700a201643b2856900e20fa427884ed0096056400a4059804e1d8a028c89d03b641b2018cb15004e2bfc106800516ee1e9c3018b29072e0cfc12c8b7300062dc4018864102ba2d6462a89bf1f4900c658a802715fe08340028b770f4e180c59483970a8e102c206800316e20e345a5889d04b22dcc5258b6500622b9c0a481db077a1d9424d8057088e137a018c20d01da24fc4df87190df200c2005c06309d22dd40018b71004e2bfc0058b77007649d45f18a0700a22e9c5a54051804e2bfc0018b7100162ddc01d9275138e1c944de8c13000a010c5b98e091a762ca410e83b11c4d010e0138aff041a02843af8b5902922b9c1d283d51b1500ee0138aff0eb61d3c5ac80a116e5002e1e18005004e2bfc52586030f8a23cc3d189bd17c626fc4e98a0713c2301c0a98dcd1d6a4a047578561081a0c442c3803b123e260c14a800b0a8500c61d288490df600c201fcb4b004e2bfc5258b2908ee0292001c00500062ca4360802715fe44340218b65042e3cb4315805116ee1e9c3018b1520c206dc0ef8da92092165401f829080a3010c5b2862b0d823cb410b910d000a000c594802715fe292c58a809f20922d2c573803f1bba391c55940438d82000c88680051652009c57f8a4b00c60cfc1068397013e04845a5840b0086203c0228b730dea1d3c7be80a6808b226c013858b0ebe195c3b14043a21a009c57f806300ca2ddc2a4807516b2162c5b940038d8200140138aff000644340838ae70c72018c05a80e116b20ec4322837716ee1614034400386d62d940018b59098a001452580971629000e0028b650c561b047968217004e018c886806500be000c1d88cad01ce12044cf8c3714021c2c1ac82f280071b040138aff14962d2c35880a91a1e19443a48a051412265466a8002804f009c886801900862dcc3b3804516ee1e9c02883bb0aba22740a4886116b22c54573800d01721d5c5ba82170dee0182028cb151696009c8868019008a010c5b98005080a0cc40068477008e1b62022c04316e61d9c013910d0032001411c8b1515ce011405c864b16ca015406381e916523c945a5404580862dcc58a8027221a08e400c80050662002459480d71695010e013910d00320014525825916ee1db444c823915ce2c5406d804516ca02e4004886116960ed40214045804e443400c800504b22ddc44c876d162a08e43908601008a2d64325855d017a21843cc83b50da901162ed8027221a0064002825916ee08e4573862f162a036c37a86751496141c262874d09c607a408489490f662d2c4ca83a30101010e04a8b28804f2c540288b4b00ce001402c8ae7004e3a745ac84c501262dc431b804316ca085c8b38991132a32c45028dc11ad6017c5ba8045216d010e0288b4b00ce001402c8ae7004e3a745ac84c50c92195c16582c300861d24692908d16ed014602c8ae7004e3a745ac80510c920b0c021807880a310140498b7100ce001402c8ae7004e3a745ac84c50c6e2d9410b9167132226546588a051bf210046e08b7709d2034c022c0450d0a0142033c05915ce009c74e8b59098a024c5b8863714961acc161864916ca085c8b38097132200fc23a8922804f024c5b8805915ce019c5bb876d1136223c5a5807f16e62c546878a051412265466a89b900da2d64328802701bd01b60338b7711362d2c447800500fe2dcc58a8d0f140a26540498b7100b22b9c31b84c522ce17dc3248151108e01b203fc06716ee226c5a5809316e2292c37a808316b218dc6e2874d0f661ec458a84c51a1e28144e089951822081c03f408380ce2ddc44780050dea226c5a5876d01262dc402c8ae70ca2018c6878a051412265466a89b90106037e07f8b6481072d2c0f1806d8c322ca2033c09316e2016457387a701be2dcc12c806d000a2d644498b4b00c6100450289c1132a323488c808300ce16c40f18b2881bf024c5b8805915ce037c5b2802701e62d6206fc7a70bb60cc4031800d16522dd419f823081270164573823916ee0064002864f04b21e9c5b98043066222740068477008e316a02cc05900c501e65bb910316e5016652580db00b218ec317863916b22d945b880190aba00145a58095165223841988899061d016607080df07e20fec02f8079140a0eec43280590f321e9c5bb876d0666226c78f8499088e1b7203cc0df081a03841dd80db1382265471988e30bfe25545b2807916b21dc40718e8d0aba2dcc449889b191a024a06fc0e101b6037c1cc8b2906622dcc4348a05132a38cc4aa8b6516b223842ae88931136001412c809281bf036c06f817c81c3036c5a583a3080a403c06fc995126a17e4425836281af292c120809481a7017c70e81711109033e22c88870b5605b417481b50362171a065c2cb0032113c0d040c58e560052060c22717be427420e8d5d0009)) (q (ReplayFast.packedGroup 6 0x2dfc02380bb137a2f8c4e98a07180e0a3c0128b810042443458b886d07f601c4224805e804b02ec4de8475002221c441c800f02a201cc0cc805e8023018c02a838115d200cc5ad802500360014008800100e6017c9c583fb006a23ac49f803b16560cc401c8b01108e309a01dc01100e64e2c02f80db08de0e6405690c301f610cc7958931043a308c2d48e671602339c0b39017039a047c47f40258a322dfc57480050016003c039805f271600d449f8a11004a2cac198816a804b0e6496f843321863d54012403980aa2ba45ad80890f5100ce5278b4d162e00cc574801b000a003c03980388067006c002803b0c9200cc0838b2a80672c5c5a68a4f08520cfc1ca861901461c34019403b962e2d34003800f00e6017c01a80fc8073021402f403196ce001c45d402d8aba0282013c027000100ae0398191039100a6803807a804f0034035400b803600040054007800e009c438822f1e59005e0068064800f005c342826f000a3cb40398007001a081402f4017802e003a00ec0d501ba013200bc01d00720084450800500e6017c014809100561db40008017006a24fc046821d0a8201aa015c07304ae017a014c07300be095c1988006803b1a14014802b005a337c79680b3005600b4014868519be3cb400280390786108c0188091003a0d1c3e08ccb06fa2842018c68519be3cb4032866b0001007601c80290d0a00ac0168cdf000a3cb400e8091002e0e5400083c30a8207cc10e8c15156e056c49f879922a500ae0078775045d00a600d800500521dd4023802f00be00ac5fe803880531a140168029006237fc7964031805200b40178021000a00340e44029806200a400d836c8063009c017802b0072017c5fe87c11f02007439f90ef13fe308c211803110e23cb43428fb3079500c62f08f17182a02da017c073001d00b65be802916d500ae01587a716fd00ae3d381fe80531a24013c01b0009007600e801b004e07fc3d381ff000a1a24796874900721a14014805f00de1d9c3b28afd16ae0c6c777402780363cb43af8000803b00e4342801d004e00a4444888508ba1fc405f402980e63cb2013cb7f004e006c41c40278ece055200ec68500be006c796806f0ece019200dc021001f018c0058019221a006c00782cb16ca00445bb802715fe007402f8a9307520e5c57381af1651007600d800b001e09bc449801116ee009c57f83c30e6a1fd45b980cb00ea2ca2007c00b003244340078b4b00222ddc3d38a050802018a007cb4b00222ddc3d3800f004e2bfc6eb80628037018c008804716ea2ddc005800f004e2bfc479809d137a2f8c4e98a07180e189475a828f089201c2008c00f004e2bfc58a80111696006c27481b68037009c57f8b1500222d2c1d0820d0016223c00c8b710fca337c443801b00be392436784590b3a2ca4849833f155e1d7c4988b73176a030200dc3a11fdd004658a800b111e203c237801115ce006c5b2801d16ea156c05887e500be221c01a841d0571007658a802715fe004457383a5041a002c447800f0dee49d44de89c718261c9460c805f01a6007439a80cf16e61f04387401b8016223c05540118016223c0558ddd16b2002c2628019221a009c57f8b15041a003c5b88b6525de1bd40a78b730ebe0452007c0270c062ddc0058aff111e1d243a78b730fd603da005c02700062dc4005860300762dda005c00b00be00140138aff1496003c5a58753162a08341a083a10145003e031801116ee000c5b8802715fe003c5b9875f008602840a4893716b22b9c5f183a5005d003e005805f00220fec1a0802715fe08342378b7700062dc400286f5005a2ca41d8800f16b23f7460883a5137a2b9c47d864f037e085a008c80f0016001401382728017000c5b88005004e2bfc0058b15005200445a5803f071a2ddc44c803b036e1e6400d845708aa1b7400a85c9086200aa00dc0111696000c5b88005162a009c57f838d16ee00ec0db8799113200fc01483d7001600c4028803d00fa0a84703890301b2006c3f48d12807b00140088b4b0016009c57f800316e22c541c68b77113200ec0db8799005200fc018805116e6050c3d887b300262d641d0820d149605940bf803d261a1b0c1248389076e2b9c024807712c606ec02784db098a18ec045403185aa16fc20d817f0d85004601483f1004e2bfc58a820d00062dc444e841100222ddc30187a70a8e0e4c1d2839715ce2ca471384430e5205ba008c0290826396c0018b71113a11bc1f88b15001600140138aff101e00c4022848f002219cc520875f16e600b419582491c4e2ca2016c20d067e0e5c1b08a0306de1ecc0534011804e003c02b8b59113a2bfc36e882b005a21845738641042e0042022c7b50b9e00ec44e802715fe2c5410691d500a2211436e876b03ae370c24f83bd0a1900c672d87b5088e111424286dd00b100a658a800316e200140138aff0062012c594803f00521e64022841d0da62dcc3af80a1029216f2022c005162a012c01f803100062dc444c800b005225640ec8929004e3eec24e830d106201842a08b728053001458a804b007e002c03380290089019e0028b15009600fc0018b710062226400586dd0fc6111c0eb8b73093a0c340304045804e00c40028b15009600fc0018b7111320164186806116e61d7c02280d080c32c540138aff0096) (ReplayFast.packedGroup 5 0x12000c00c80630002193c0088057001a2264007801300161d7c4308393076e0014068873f0e7a00543cc821d060a0bfc27080710966219c3cb8a05206624d44a0850f07ce13fc02f89e906f638ea002c0030032003c000800d1132193c005875f10c20edc004801100ae004c03180050f82001c02e40158e7e1cf4123801f09c1004e44c864f0292076c1de8141002600549f181b5093e20dc8b84015877a076c44c80c509bd004e32781db077a05047c988990136172426f91710de6168c2d391a3031612d436f9342801f002c00180010206003444c80090022015c32780630ebe288c31e814910c21a4c18580150e7e0e4c02084d90e82188436d87990276033424a80af00bd0036008800300c600640178016800300440078063001201cc02f834107f6000450289c1126a00345158ae315b216cc3ad820d1f12304425d83670f661ec437d801c801b0004502893500c601cc02f83fb0682002400681c30c762bea000c07300be0004031800300320014362808f25a61e6401188990ebe058a006c06301b601cc02f83fb068200040048003003200144ca893503a2070c0ce83a703de19042f380c28013000c006800900260046013800e80131dac2e880370aba31dc00880530d421a940048f98801b018c0018019005e006c002805f006a005c508800d0301006e0018019005e1574031801780be05ac002400d800a0cc4006804700b900463b585d1005a31dc14c85a70b6d002604c80150afe1622001c01b0005001e50880350011000e003800300e6017c0008017045d0026017805e800f002c00780090b160044010800500e62dfc3d3800700560ab45088a0106e5004600480110c8a1dac08d800a8023002c0078505000e2d9c004802100e6001402f8b17006a267c50880251bba46347ca901f01ce134c00840259eda2d32008cddd15d235c459583b11e260e2c226863c801300cc00883bd0012009444d800f000201cc3af805f00c621847c28657006a18a42698b67000e267c80f4025801e2dfc00880291eb200945b3402980e6017c010811d00c90096039805f004200143d38b5b0eae2e8c52786010bb6388c00382030cee19d40128879055a016c0c883fd1602082c08940258bb61e9c5098a111382265466a8a010e2e17ec0148086801300245ad802500022dec8868030804b00240198b7d0dee079c5d185051eb22d6c031802500e601ac9c58b010eb623da012c6f70a0a44341218a210eb60cfc9c58b0104ee2caa004cb7d002200cc32480251136002432b8b171602015c0ca875f165602ac5bd9391000900960f38b7d0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1643516 : (runProg 6 (evenMask 217) (s1643516,get4 s1643516 0) p1643516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h45 h50 h58 h59 h60 h61 h62 h64 h90 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122) u126 126)
  have good : Claims4 f s1643516 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2850,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3874,Z845,Z845⟩,Z1492,Z2170⟩,⟨⟨(R u7 Z286 7),Z3246,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z3955,Z996,Z996⟩,(R Z1612 u64 64),(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z504,Z3472,Z504,Z504⟩,⟨(R u71 Z1150 71),Z4040,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1796,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z668 70),Z3658,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1347 u59 59),Z4146,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2883 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3898,Z902,Z902⟩,Z1537,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z315,(R Z3314 u126 126),Z315,Z315⟩,⟨Z1039,Z3979,Z1039,Z1039⟩,Z1639,Z2413⟩,⟨⟨Z537,Z3519,Z537,Z537⟩,⟨Z1187,Z4063,Z1187,Z1187⟩,Z1830,Z2594⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1386,(R u71 Z1997 71),(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3914,Z937,Z937⟩,Z1559,(R u124 Z2255 124)⟩,⟨⟨(R u1 Z386 1),Z3351,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),(R Z3997 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1704 42),Z2435⟩,⟨⟨Z578,Z3575,Z578,Z578⟩,⟨(R u57 Z1223 57),Z4085,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1858,(R Z2643 u113 113)⟩,⟨⟨Z749,Z3778,Z749,Z749⟩,(R Z1422 u90 90),Z2035,Z2806⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u124 (R Z3103 u123 123) 124),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z969,Z3938,Z969,Z969⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z448,Z3413,Z448,Z448⟩,⟨Z1110,Z4019,Z1110,Z1110⟩,Z1763,Z2475⟩,⟨⟨(R Z627 u69 69),Z3615,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),Z4109,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),Z2679⟩,⟨⟨Z789,Z3827,Z789,Z789⟩,Z1457,(R u57 Z2078 57),Z2829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2856,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3878,Z856,Z856⟩,(R u62 Z1497 62),Z2181⟩,⟨⟨(R u7 Z295 7),(R (R Z3260 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,(R Z3961 u45 45),Z1001,Z1001⟩,Z1619,Z2388⟩,⟨⟨Z512,Z3489,Z512,Z512⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,(R u50 Z2545 50)⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4158,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2891,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3902,Z913,Z913⟩,Z1541,Z2223⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,(R Z3983 u90 90),Z1048,Z1048⟩,(R u1 Z1650 1),Z2418⟩,⟨⟨Z551,Z3545,Z551,Z551⟩,⟨Z1196,(R Z4068 u45 45),Z1196,Z1196⟩,Z1834,Z2607⟩,⟨⟨(R u71 Z720 71),Z3750,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1398 u60 60),(R u71 Z2003 71),(R u50 Z2765 50)⟩⟩,⟨⟨⟨Z161,(R u57 Z2927 57),Z161,Z161⟩,⟨Z947,Z3920,Z947,Z947⟩,Z1564,(R u124 Z2259 124)⟩,⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1079,Z4003,Z1079,Z1079⟩,Z1720,Z2450⟩,⟨⟨Z592,Z3581,Z592,Z592⟩,⟨(R u57 Z1231 57),Z4092,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,Z2647⟩,⟨⟨Z760,Z3784,Z760,Z760⟩,Z1431,Z2045,Z2810⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3943,Z975,Z975⟩,Z1584,Z2329⟩,⟨⟨Z477,Z3432,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,Z2482⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4126,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1923 6),Z2683⟩,⟨⟨(R u1 Z798 1),Z3832,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2122 42),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3882,Z866,Z866⟩,Z1509,(R Z2194 u59 59)⟩,⟨⟨(R u71 Z303 71),(R u124 Z3296 124),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1006,Z3967,Z1006,Z1006⟩,Z1628,Z2399⟩,⟨⟨Z521,Z3501,Z521,Z521⟩,⟨Z1170,(R Z4051 u90 90),Z1170,Z1170⟩,Z1811,(R u50 Z2553 50)⟩,⟨⟨(R u7 Z688 7),Z3707,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1974 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z3906,Z924,Z924⟩,Z1546,Z2228⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3987,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨Z561,Z3563,Z561,Z561⟩,⟨Z1204,Z4073,Z1204,Z1204⟩,Z1842,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u124 Z1408 124),Z2016,(R u62 (R u50 Z2770 50) 62)⟩⟩,⟨⟨⟨Z187,(R u124 (R u122 Z3090 122) 124),Z187,Z187⟩,⟨Z951,Z3924,Z951,Z951⟩,Z1569,(R u124 Z2269 124)⟩,⟨⟨(R u42 Z425 42),Z3380,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1745 u106 106) u114 114),(R Z2460 u64 64)⟩,⟨⟨Z609,Z3593,Z609,Z609⟩,⟨Z1237,Z4097,Z1237,Z1237⟩,Z1892,Z2653⟩,⟨⟨Z768,Z3791,Z768,Z768⟩,Z1439,Z2054,Z2814⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3211,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,(R Z3947 u90 90),Z979,Z979⟩,Z1589,(R u62 Z2343 62)⟩,⟨⟨Z484,Z3439,Z484,Z484⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,Z2486⟩,⟨⟨(R u6 Z648 6),Z3629,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1333,(R Z4132 u45 45),Z1333,Z1333⟩,(R u70 Z1938 70),(R u124 Z2693 124)⟩,⟨⟨(R u1 Z808 1),Z3839,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,(R u42 Z2130 42),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z896 u90 90) u114 114),Z3886,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R (R Z1532 u90 90) u126 126),Z2203⟩,⟨⟨(R u71 Z311 71),(R u124 Z3307 124),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3971,Z1032,Z1032⟩,Z1635,Z2409⟩,⟨⟨Z527,Z3512,Z527,Z527⟩,⟨Z1178,(R Z4057 u90 90),Z1178,Z1178⟩,Z1824,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1378,(R u71 Z1988 71),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z3910,Z929,Z929⟩,Z1552,(R u42 Z2236 42)⟩,⟨⟨(R u1 Z376 1),Z3335,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z3991,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1695 42),Z2430⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,⟨Z1213,Z4080,Z1213,Z1213⟩,Z1849,Z2630⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,Z1418,Z2025,(R (R Z2800 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u124 (R u122 Z3094 122) 124),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z956,Z3930,Z956,Z956⟩,Z1573,Z2311⟩,⟨⟨(R u42 Z434 42),Z3386,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2466⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,⟨Z1275,(R Z4104 u45 45),Z1275,Z1275⟩,(R Z1904 u69 69),(R u50 Z2660 50)⟩,⟨⟨Z781,Z3806,Z781,Z781⟩,(R Z1451 u61 61),Z2062,Z2820⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3951,Z988,Z988⟩,Z1608,Z2357⟩,⟨⟨Z496,Z3446,Z496,Z496⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z656,Z3652,Z656,Z656⟩,⟨Z1343,(R Z4139 u45 45),Z1343,Z1343⟩,(R u70 Z1946 70),Z2707⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R (R u42 Z2140 42) u58 58),Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2853,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3875,Z847,Z847⟩,Z1493,Z2175⟩,⟨⟨(R u7 Z287 7),Z3257,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3956,Z998,Z998⟩,(R Z1613 u64 64),(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z506,Z3473,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1797,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3661,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z4153,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1952,(R Z2724 u61 61)⟩⟩,⟨⟨⟨Z35,(R Z2884 u64 64),Z35,Z35⟩,⟨Z903,Z3899,Z903,Z903⟩,Z1538,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3980,Z1041,Z1041⟩,Z1640,Z2414⟩,⟨⟨Z539,Z3522,Z539,Z539⟩,⟨Z1191,Z4064,Z1191,Z1191⟩,Z1831,Z2600⟩,⟨⟨(R u7 Z706 7),Z3721,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1387,(R u71 Z1999 71),(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z3915,Z939,Z939⟩,Z1561,Z2256⟩,⟨⟨Z391,Z3352,Z391,Z391⟩,⟨(R u6 Z1074 6),(R Z3998 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u50 Z1705 50),Z2437⟩,⟨⟨Z579,Z3577,Z579,Z579⟩,⟨(R u57 Z1225 57),Z4086,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z752,Z3780,Z752,Z752⟩,Z1428,Z2040,Z2807⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u62 Z3178 62),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z972,Z3940,Z972,Z972⟩,Z1581,(R Z2326 u125 125)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3424,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1768,Z2477⟩,⟨⟨(R Z628 u69 69),Z3616,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),Z4112,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),Z2680⟩,⟨⟨Z790,Z3828,Z790,Z790⟩,Z1462,(R u57 Z2080 57),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2857,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z858 50),Z3879,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u62 Z1499 62),Z2188⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3261 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z3962 u45 45),Z1002,Z1002⟩,Z1620,Z2389⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨Z1158,(R Z4048 u90 90),Z1158,Z1158⟩,Z1802,(R u50 Z2547 50)⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4161,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1967 7),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2892,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3903,Z916,Z916⟩,Z1543,(R u42 Z2224 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3984 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨Z552,Z3546,Z552,Z552⟩,⟨Z1198,Z4069,Z1198,Z1198⟩,Z1835,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3754,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1400 u60 60),(R u71 Z2004 71),(R u50 Z2766 50)⟩⟩,⟨⟨⟨Z162,(R u57 Z2928 57),Z162,Z162⟩,⟨Z948,(R Z3921 u45 45),Z948,Z948⟩,Z1565,(R u124 Z2266 124)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3375,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z4004,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u114 114),(R Z2456 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3582,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1232 57),(R Z4093 u45 45),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,(R u50 Z2648 50)⟩,⟨⟨Z761,Z3786,Z761,Z761⟩,Z1433,Z2048,Z2811⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3944,Z976,Z976⟩,Z1585,(R u42 Z2340 42)⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨(R u7 Z1122 7),Z4026,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,Z2483⟩,⟨⟨(R u6 Z642 6),Z3621,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4127,Z1322,Z1322⟩,(R u6 Z1924 6),(R u124 Z2690 124)⟩,⟨⟨(R u1 Z800 1),Z3833,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1478 u125 125),(R u42 Z2124 42),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3883,Z872,Z872⟩,Z1510,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z308 71),(R u124 Z3297 124),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1009,Z3968,Z1009,Z1009⟩,Z1629,Z2401⟩,⟨⟨Z522,Z3508,Z522,Z522⟩,⟨Z1172,(R Z4053 u90 90),Z1172,Z1172⟩,Z1820,(R u50 Z2554 50)⟩,⟨⟨(R u7 Z691 7),Z3708,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,(R u7 Z1976 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2899,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,(R Z3907 u90 90),Z925,Z925⟩,Z1547,Z2230⟩,⟨⟨Z368,Z3328,Z368,Z368⟩,⟨Z1057,Z3988,Z1057,Z1057⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨Z567,Z3564,Z567,Z567⟩,⟨Z1207,Z4076,Z1207,Z1207⟩,Z1846,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1409,Z2019,(R u62 (R u50 Z2771 50) 62)⟩⟩,⟨⟨⟨Z188,(R u124 (R u122 Z3091 122) 124),Z188,Z188⟩,⟨Z952,Z3927,Z952,Z952⟩,Z1570,(R Z2271 u106 106)⟩,⟨⟨(R u42 Z428 42),Z3382,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R Z2461 u64 64)⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨Z1271,Z4098,Z1271,Z1271⟩,Z1895,Z2654⟩,⟨⟨Z771,Z3801,Z771,Z771⟩,Z1442,Z2059,Z2815⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3231,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,(R Z3948 u90 90),Z982,Z982⟩,Z1595,(R u62 Z2345 62)⟩,⟨⟨Z490,Z3441,Z490,Z490⟩,⟨(R u7 Z1129 7),(R Z4032 u90 90),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,Z2487⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1334,(R Z4134 u45 45),Z1334,Z1334⟩,(R u70 Z1940 70),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z809 1),Z3840,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1482,(R u42 Z2132 42),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2880 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z3895,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R (R Z1533 u90 90) u126 126),Z2205⟩,⟨⟨(R u71 Z312 71),(R u124 Z3308 124),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3972,Z1034,Z1034⟩,Z1636,Z2410⟩,⟨⟨Z528,Z3514,Z528,Z528⟩,⟨Z1181,(R Z4058 u90 90),Z1181,Z1181⟩,Z1825,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3715,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1380,(R u71 Z1991 71),(R u50 Z2754 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3911,Z931,Z931⟩,Z1553,(R u42 Z2238 42)⟩,⟨⟨(R u1 Z379 1),Z3337,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3992,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 Z1696 50),Z2432⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,⟨Z1214,(R Z4081 u45 45),Z1214,Z1214⟩,Z1850,Z2639⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,(R u124 Z1419 124),Z2028,(R (R Z2801 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u124 Z3095 124),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z3931,Z958,Z958⟩,Z1575,Z2317⟩,⟨⟨(R u42 Z437 42),Z3388,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u70 Z1102 70),(R Z4016 u90 90),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2470⟩,⟨⟨Z619,Z3611,Z619,Z619⟩,⟨Z1277,Z4105,Z1277,Z1277⟩,Z1905,(R u50 Z2663 50)⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,(R Z1452 u61 61),(R u57 (R u42 Z2067 42) 57),Z2821⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3236 u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z3952,Z991,Z991⟩,(R Z1609 u64 64),Z2359⟩,⟨⟨Z500,Z3458,Z500,Z500⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u70 Z661 70),Z3653,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1344 u59 59),Z4141,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1947 70),Z2712⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u62 Z1488 62),(R (R u42 Z2141 42) u58 58),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u50 Z849 50),Z3876,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u62 Z1494 62),Z2177⟩,⟨⟨(R u7 Z292 7),(R (R Z3258 u123 123) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,Z3959,Z999,Z999⟩,Z1615,Z2382⟩,⟨⟨Z507,Z3481,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4043,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3663,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z4154,Z1354,Z1354⟩,Z1958,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3900,Z905,Z905⟩,Z1539,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3981,Z1043,Z1043⟩,(R u1 Z1644 1),Z2415⟩,⟨⟨Z549,Z3524,Z549,Z549⟩,⟨Z1193,Z4065,Z1193,Z1193⟩,Z1832,Z2601⟩,⟨⟨(R u71 Z714 71),Z3722,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R u71 Z2000 71),(R u62 Z2761 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z3916,Z942,Z942⟩,Z1562,(R u124 Z2257 124)⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3999,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u50 (R u42 Z1707 42) 50),Z2440⟩,⟨⟨Z580,Z3578,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4089,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1876 u5 5) u45 45),(R Z2645 u123 123)⟩,⟨⟨Z755,Z3782,Z755,Z755⟩,Z1429,Z2042,Z2808⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z973,Z3941,Z973,Z973⟩,Z1582,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3425,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),Z4022,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,Z2479⟩,⟨⟨Z633,Z3617,Z633,Z633⟩,⟨(R Z1293 u58 58),(R Z4123 u45 45),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1920 6),(R u124 Z2681 124)⟩,⟨⟨Z792,Z3829,Z792,Z792⟩,Z1468,(R u42 Z2119 42),Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u50 Z860 50),Z3880,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u62 Z1500 62),(R Z2191 u59 59)⟩,⟨⟨(R u71 Z301 71),(R (R Z3263 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3963,Z1003,Z1003⟩,Z1621,Z2390⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨Z1163,(R Z4049 u90 90),Z1163,Z1163⟩,Z1803,(R u50 Z2548 50)⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4164,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2894,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3904,Z919,Z919⟩,Z1544,(R u42 Z2225 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3985,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,Z2420⟩,⟨⟨Z553,Z3550,Z553,Z553⟩,⟨Z1200,Z4071,Z1200,Z1200⟩,Z1837,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1406,Z2005,(R u62 Z2767 62)⟩⟩,⟨⟨⟨Z163,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z163,Z163⟩,⟨Z949,(R Z3922 u45 45),Z949,Z949⟩,Z1566,Z2267⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4005,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1743 u106 106) u114 114),(R Z2458 u64 64)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3589,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u57 Z1234 57),Z4094,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,(R u50 Z2650 50)⟩,⟨⟨Z763,Z3787,Z763,Z763⟩,Z1434,Z2049,Z2812⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3945,Z977,Z977⟩,Z1586,(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,Z2484⟩,⟨⟨(R u6 Z644 6),Z3623,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1328,Z4128,Z1328,Z1328⟩,(R u6 Z1925 6),(R u124 Z2691 124)⟩,⟨⟨(R u1 Z804 1),Z3835,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2126 42),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2865,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u90 90),Z3884,(R Z892 u90 90),(R Z892 u90 90)⟩,(R (R Z1529 u90 90) u126 126),(R Z2196 u59 59)⟩,⟨⟨(R u71 Z309 71),Z3299,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3969,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,(R Z2404 u45 45)⟩,⟨⟨Z525,Z3509,Z525,Z525⟩,⟨Z1174,(R (R Z4054 u45 45) u90 90),Z1174,Z1174⟩,Z1822,(R u50 Z2560 50)⟩,⟨⟨(R u7 Z694 7),Z3710,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1376,(R u7 Z1977 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,Z2902,Z88,Z88⟩,⟨Z926,(R Z3908 u90 90),Z926,Z926⟩,Z1549,Z2232⟩,⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3989,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1687 u105 105) u113 113),Z2425⟩,⟨⟨Z570,Z3566,Z570,Z570⟩,⟨Z1210,Z4077,Z1210,Z1210⟩,Z1847,Z2626⟩,⟨⟨(R u71 Z730 71),Z3760,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u124 Z1410 124),Z2022,Z2782⟩⟩,⟨⟨⟨Z189,(R u124 (R u122 Z3092 122) 124),Z189,Z189⟩,⟨Z953,Z3928,Z953,Z953⟩,Z1571,Z2304⟩,⟨⟨(R u42 Z431 42),Z3384,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1097 70),Z4013,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2462⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨Z1272,Z4101,Z1272,Z1272⟩,(R Z1900 u69 69),Z2657⟩,⟨⟨Z772,Z3803,Z772,Z772⟩,Z1445,Z2060,Z2817⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,Z3949,Z983,Z983⟩,Z1601,(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨Z493,Z3443,Z493,Z493⟩,⟨(R u7 Z1130 7),Z4033,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1336,(R Z4135 u45 45),Z1336,Z1336⟩,(R u70 Z1941 70),Z2700⟩,⟨⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u62 Z1485 62),(R u42 Z2135 42),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2881 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3896,Z898,Z898⟩,Z1534,Z2214⟩,⟨⟨(R u71 Z313 71),(R u124 Z3309 124),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3977,Z1035,Z1035⟩,Z1637,Z2411⟩,⟨⟨Z533,Z3515,Z533,Z533⟩,⟨Z1184,(R Z4059 u90 90),Z1184,Z1184⟩,Z1828,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3716,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1381,(R u71 Z1993 71),(R u62 Z2755 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z3912,Z933,Z933⟩,Z1555,Z2241⟩,⟨⟨(R u1 Z382 1),Z3339,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z3995,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1698 42),Z2433⟩,⟨⟨Z576,Z3572,Z576,Z576⟩,⟨Z1215,Z4082,Z1215,Z1215⟩,Z1851,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z745,Z3775,Z745,Z745⟩,(R u124 Z1420 124),Z2033,(R (R Z2804 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u124 Z3096 124),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z959,Z3932,Z959,Z959⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u42 Z440 42),Z3390,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u70 Z1103 70),Z4017,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,Z2471⟩,⟨⟨Z622,Z3613,Z622,Z622⟩,⟨Z1283,Z4107,Z1283,Z1283⟩,(R u6 Z1909 6),Z2666⟩,⟨⟨Z786,Z3824,Z786,Z786⟩,(R Z1453 u61 61),(R u57 (R u42 Z2072 42) 57),Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3953,Z992,Z992⟩,(R Z1610 u64 64),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨(R u71 Z1146 71),Z4038,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1794,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1345 u59 59),Z4142,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),Z2713⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u62 Z1490 62),(R (R u42 Z2142 42) u58 58),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2855,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z854 50),Z3877,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u62 Z1496 62),Z2179⟩,⟨⟨(R u7 Z294 7),(R (R Z3259 u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z3960,Z1000,Z1000⟩,Z1618,Z2387⟩,⟨⟨Z510,Z3488,Z510,Z510⟩,⟨(R u71 Z1155 71),Z4044,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R u50 Z2544 50)⟩,⟨⟨(R u70 Z674 70),Z3668,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z4157,Z1365,Z1365⟩,(R u7 Z1962 7),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2890,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3901,Z907,Z907⟩,Z1540,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3982,Z1045,Z1045⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨Z550,Z3531,Z550,Z550⟩,⟨Z1194,Z4067,Z1194,Z1194⟩,Z1833,Z2606⟩,⟨⟨(R u71 Z717 71),Z3724,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R u71 Z2002 71),(R u62 (R u50 Z2764 50) 62)⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨Z945,Z3919,Z945,Z945⟩,Z1563,Z2258⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4000,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u50 (R u42 Z1710 42) 50),Z2444⟩,⟨⟨Z586,Z3579,Z586,Z586⟩,⟨(R u57 Z1229 57),Z4090,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z758,Z3783,Z758,Z758⟩,Z1430,Z2043,Z2809⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z974,Z3942,Z974,Z974⟩,Z1583,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨(R u7 Z1118 7),(R Z4023 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1772,Z2481⟩,⟨⟨(R u6 Z635 6),Z3619,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4124,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1921 6),(R u124 Z2682 124)⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2121 42),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z863 50),Z3881,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1502,(R Z2193 u59 59)⟩,⟨⟨(R u71 Z302 71),(R u124 Z3295 124),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3964,Z1004,Z1004⟩,Z1624,Z2392⟩,⟨⟨Z519,Z3500,Z519,Z519⟩,⟨Z1168,(R Z4050 u90 90),Z1168,Z1168⟩,Z1805,(R u50 Z2551 50)⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,(R Z1373 u123 123),(R u7 Z1971 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2895,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3905,Z921,Z921⟩,Z1545,(R u42 Z2227 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3324,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3986,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨Z560,Z3555,Z560,Z560⟩,⟨Z1202,Z4072,Z1202,Z1202⟩,Z1839,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1407,Z2011,(R u62 Z2768 62)⟩⟩,⟨⟨⟨Z164,(R u124 (R u122 Z3089 122) 124),Z164,Z164⟩,⟨Z950,Z3923,Z950,Z950⟩,Z1567,(R u124 Z2268 124)⟩,⟨⟨Z424,Z3378,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4006,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1744 u106 106) u114 114),(R Z2459 u64 64)⟩,⟨⟨Z607,Z3591,Z607,Z607⟩,⟨(R u57 Z1235 57),Z4096,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,(R u50 Z2651 50)⟩,⟨⟨Z766,Z3789,Z766,Z766⟩,Z1436,Z2051,Z2813⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3946,Z978,Z978⟩,Z1587,(R u42 Z2342 42)⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨(R u7 Z1126 7),Z4028,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,Z2485⟩,⟨⟨(R u6 Z647 6),Z3625,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1330,Z4131,Z1330,Z1330⟩,(R u70 Z1935 70),Z2692⟩,⟨⟨(R u1 Z806 1),Z3837,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2128 42),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z895 u90 90) u114 114),Z3885,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R (R Z1530 u90 90) u126 126),Z2201⟩,⟨⟨(R u71 Z310 71),Z3300,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3970,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,(R Z2406 u45 45)⟩,⟨⟨Z526,Z3510,Z526,Z526⟩,⟨Z1176,(R Z4055 u90 90),Z1176,Z1176⟩,Z1823,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3712,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1377,(R u7 Z1978 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3909,Z928,Z928⟩,Z1550,(R u42 Z2234 42)⟩,⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3990,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,Z2427⟩,⟨⟨Z571,Z3568,Z571,Z571⟩,⟨Z1212,Z4078,Z1212,Z1212⟩,Z1848,Z2627⟩,⟨⟨(R u71 Z732 71),Z3761,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u124 Z1411 124),Z2023,Z2783⟩⟩,⟨⟨⟨Z190,(R u124 (R u122 Z3093 122) 124),Z190,Z190⟩,⟨Z954,Z3929,Z954,Z954⟩,Z1572,Z2306⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4014,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2464⟩,⟨⟨Z616,Z3606,Z616,Z616⟩,⟨Z1274,Z4103,Z1274,Z1274⟩,(R Z1901 u69 69),(R u50 Z2659 50)⟩,⟨⟨Z775,Z3805,Z775,Z775⟩,(R Z1450 u61 61),Z2061,Z2818⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3950,Z984,Z984⟩,Z1604,(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨Z495,Z3445,Z495,Z495⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,(R Z4136 u45 45),Z1339,Z1339⟩,(R u70 Z1944 70),Z2704⟩,⟨⟨Z814,Z3854,Z814,Z814⟩,Z1486,(R (R u42 Z2138 42) u58 58),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3897,Z900,Z900⟩,Z1535,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3310,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3978,Z1037,Z1037⟩,Z1638,Z2412⟩,⟨⟨Z534,Z3517,Z534,Z534⟩,⟨Z1186,(R Z4062 u90 90),Z1186,Z1186⟩,Z1829,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1383,(R u71 Z1994 71),(R u62 (R u50 Z2758 50) 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3913,Z935,Z935⟩,Z1558,Z2254⟩,⟨⟨(R u1 Z383 1),Z3341,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z3996,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u50 (R u42 Z1701 42) 50),Z2434⟩,⟨⟨Z577,Z3574,Z577,Z577⟩,⟨(R u57 Z1220 57),Z4084,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z746,Z3776,Z746,Z746⟩,(R u124 Z1421 124),Z2034,(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u124 Z3097 124),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z965,Z3937,Z965,Z965⟩,Z1578,(R Z2324 u105 105)⟩,⟨⟨Z442,Z3410,Z442,Z442⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,Z1760,Z2473⟩,⟨⟨Z625,Z3614,Z625,Z625⟩,⟨Z1290,Z4108,Z1290,Z1290⟩,(R u6 Z1912 6),(R u124 Z2678 124)⟩,⟨⟨Z787,Z3826,Z787,Z787⟩,(R Z1454 u61 61),(R u57 (R u42 Z2074 42) 57),Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3245,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z3954,Z994,Z994⟩,(R Z1611 u64 64),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨Z503,Z3470,Z503,Z503⟩,⟨(R u71 Z1148 71),(R Z4039 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1795,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1346 u59 59),Z4143,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u62 Z1491 62),(R (R u42 Z2143 42) u58 58),Z2849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1643516 ok1643516)
