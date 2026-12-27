import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2313024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2040037) (lf 286725) (lf 286725)) (node (lf 774711505958748292) (lf 128653061865496) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691372703) (lf 9150593986187843240088)) (node (node (lf 9961593105864873607174) (lf 3211535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 14363033686) (lf 102816082649251) (lf 102816082649251)) (lf 125907840344261) (lf 436900846807679008)) (node (node (lf 7896026205551489900678) (lf 3293535) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 450611) (lf 129206509478091) (lf 62129454243913)) (node (node (lf 2080595991) (lf 13422878792) (lf 2080595991) (lf 2080595991)) (lf 864792845495894168) (lf 132505178579145) (lf 7584194637))) (node (node (node (lf 73733) (lf 753724) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 136350717116456) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260897) (lf 1567305453124812828)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 119309428007063) (lf 1187973) (lf 119309428007063) (lf 119309428007063)) (lf 30789681315860) (lf 7315529805) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 16107233392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103366643761306) (lf 14295802005) (lf 1080994217999302828))) (node (node (node (lf 1630343) (lf 141304358904033) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 109963645616186) (lf 57727649128487) (lf 57727649128487)) (lf 141300197695649) (lf 69825364418591)) (node (node (lf 84672462880915) (lf 3211583) (lf 84672462880915) (lf 84672462880915)) (node (lf 3154468903) (lf 131956697071716) (lf 3154468903) (lf 3154468903)) (lf 8486466157489704943750) (lf 486445941139456068)) (node (node (lf 102814874558611) (lf 14362386518) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 5436465227) (lf 136905372803241)) (node (node (lf 106113677893785) (lf 13422960712) (lf 106113677893785) (lf 106113677893785)) (lf 499741) (lf 118761685827734) (lf 17114652847))) (node (node (node (lf 1286289) (lf 3260675) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 125357211287616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 47832446984211) (lf 3195211) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446953) (lf 119310502125705) (lf 57181517660230)) (node (node (lf 6241624093) (lf 17046741118) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 1712209) (lf 15906726091)) (node (node (lf 11208532131) (lf 16107315312) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 119311441764505) (lf 17248952553)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 100066832859176) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 1302663) (lf 3326223) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 15436775526) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412634141899923931268) (lf 123710025179297)) (node (node (lf 13745439023113) (lf 3342701) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 120410416439491) (lf 57731273269289)) (node (node (lf 6375596055) (lf 14362402902) (lf 6375596055) (lf 6375596055)) (lf 1116998273120665752) (lf 8855378520966094717072) (lf 110016382146554406048989228))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 109963377180726) (lf 127005875314855) (lf 127005875314855)) (lf 292766964886405152) (lf 121510733455565)) (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 15705260138) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 11275378728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680295) (lf 14027432139) (lf 136905372803303)) (node (node (lf 53330676293663) (lf 17046757502) (lf 53330676293663) (lf 53330676293663)) (lf 4362575931) (lf 52232641470535) (lf 16175161519))) (node (node (node (lf 79791760533807327459983364) (lf 141303956250817) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750308872) (lf 123157785346106) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9445602264933595545760) (lf 140202833862875)) (node (node (lf 10182728842672787832836) (lf 3350935) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (lf 44535120453641) (lf 486445941139210276)) (node (node (lf 120407194820755) (lf 15033475168) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 6375989323) (lf 9150666052579048063144)) (node (node (lf 7084274890716363292816) (lf 14362484822) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105565801365676) (lf 53332287348809) (lf 1144046262452601006))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 136352327729216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530236715075) (lf 9371954918370892693662)) (node (node (lf 100615582834835) (lf 3211601) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 128106595131529) (lf 56631426072614)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 53331750395977) (lf 129758144315562)) (node (node (lf 1351717) (lf 17046839422) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 136903762043081) (lf 17248952497)))) (node (node (node (node (lf 1204359) (lf 16712016089) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 14228455464) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 17047388286) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 123709890896033)) (node (node (lf 3246879172297385738248) (lf 3219847) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959840787) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 12819112095) (lf 15033491552) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 1105927) (lf 8523595838) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744817) (lf 1008927826794610844)) (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 125359358771296) (lf 15906250925) (lf 15906250925)) (lf 127008023060679) (lf 6913024035)) (node (node (lf 7969822190145161576584) (lf 12483338298) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252231819058266134) (lf 14027432133) (lf 136904835915945)) (node (node (lf 53330676293657) (lf 11275477032) (lf 53330676293657) (lf 53330676293657)) (lf 4094124077) (lf 423386749323591702) (lf 17114734799))) (node (node (node (lf 7379382255801213173892) (lf 1157564758855909568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 131953878499386) (lf 97318121824393) (lf 97318121824393)) (lf 1597507) (lf 123710025162911)) (node (node (lf 702645114753925252) (lf 3260741) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (lf 3837319124235667931144) (lf 15638241445)) (node (node (lf 981871590655615122) (lf 15436128358) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 14966989007) (lf 9150666052578913616040)) (node (node (lf 1335331) (lf 15033573472) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 48934106505241) (lf 62129655578704))) (node (node (node (lf 1679533) (lf 3260681) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 14631370824) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953940561512800755716) (lf 53332690051153)) (node (node (lf 118209782161559) (lf 3277139) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607919) (lf 8560226109437932765320) (lf 15503777959)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 136902151184567) (lf 101553310987325458780586000) (lf 62129722712141)) (node (node (lf 55528357437477) (lf 105563317338136) (lf 55528357437477) (lf 55528357437477)) (lf 96111964126363120197550110) (lf 136904298930389) (lf 141303419314385)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 125355600674856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751483038) (lf 122060489179290)) (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 9445746397716005191888)) (node (node (lf 101715094462613) (lf 1106053) (lf 101715094462613) (lf 101715094462613)) (lf 4094107669) (lf 6241755211) (lf 66528037642281)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 14564368581) (lf 1080994218402152652))) (node (node (node (lf 581639) (lf 140754602934462) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728441) (lf 53332690001951)) (node (node (lf 3025491222364862709779) (lf 3211569) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8707709976289488486564) (lf 136354475212896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 59930430972003)) (node (node (lf 1270031589472165906) (lf 13422862408) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 104465954168998) (lf 15906480325) (lf 132506789388457)) (node (node (lf 106113677910173) (lf 12483436602) (lf 106113677910173) (lf 106113677910173)) (lf 532541) (lf 122610110881943) (lf 15772475567))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 14228652096) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 140202699612375)) (node (node (lf 30238247673875) (lf 3211591) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564847) (lf 139654620758136) (lf 1564847) (lf 1564847)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 4362543145) (lf 1695947) (lf 59380809351210)) (node (node (lf 2886000675) (lf 15436226662) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 66526963769369) (lf 508966138500743216))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 128656283091016) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 53332555800657)) (node (node (lf 118209782210711) (lf 3277149) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607913) (lf 1663051) (lf 66527500755045)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 123709085573321) (lf 7315742765)) (node (node (lf 95119098552483) (lf 14630977560) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 136904298930377) (lf 811091))))) (node (node (node (node (node (lf 548869) (lf 2040021) (lf 548869) (lf 548869)) (node (lf 1026913085091496068) (lf 131951596797976) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200686117047) (lf 9150562459341049888920)) (node (node (lf 1302673) (lf 3244303) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 1786068) (lf 129204361715875) (lf 129204361715875)) (lf 125908377215173) (lf 436899747296051232)) (node (node (lf 7896026205551422750854) (lf 3318163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 483379) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 4228112411) (lf 1736711) (lf 4228112411) (lf 4228112411)) (lf 1116998273120780456) (lf 132506252353741) (lf 7584194605))) (node (node (node (lf 172037) (lf 7248511036) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 139649252048936) (lf 127004935774371) (lf 127004935774371)) (lf 292768064666533936) (lf 123709890978005)) (node (node (lf 1319057) (lf 3195173) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 15034171488) (lf 7315365933) (lf 7315365933)) (lf 98530627489893313900199942) (lf 9445746396616225063072)) (node (node (lf 88520954912905) (lf 10200743941) (lf 88520954912905) (lf 88520954912905)) (lf 32988704571412) (lf 6241755205) (lf 136904835916005)) (node (node (lf 1318945) (lf 16643981319) (lf 1318945) (lf 1318945)) (lf 104466155389082) (lf 990910679573102740) (lf 16175161575))) (node (node (node (lf 1122313) (lf 141304358904001) (lf 1122313) (lf 1122313)) (node (lf 3837174995301750325284) (lf 14228602938) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197630113) (lf 12913153249393488019486)) (node (node (lf 1220629) (lf 3244351) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 486445941139456036)) (node (node (lf 120407060603027) (lf 1785861) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 5436465223) (lf 132506789159081)) (node (node (lf 123705863938201) (lf 1736721) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 999917878962077846) (lf 1144046262452797646))) (node (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 126456722931776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 47832447049751) (lf 3293515) (lf 47832447049751) (lf 47832447049751)) (lf 91880723694654925561987088) (lf 128107132035269) (lf 57181517660198)) (node (node (lf 10805813403) (lf 139271) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 53331750412361) (lf 15906726059)) (node (node (lf 11476967587) (lf 16643981329) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 123709622509769) (lf 16175145169)))) (node (node (node (node (lf 1204357) (lf 17249018089) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 102265856147496) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 15705210986) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670170696942895236) (lf 141302345490593)) (node (node (lf 18143619768329) (lf 3285391) (lf 18143619768329) (lf 18143619768329)) (lf 3691405347) (lf 129206509461699) (lf 66528037642341)) (node (node (lf 6375858207) (lf 1785863) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 8855446076609906966672) (lf 132507057873125))) (node (node (node (lf 1220741) (lf 1040478) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 14228570166) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744829) (lf 121510733455517)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 16107913328) (lf 15906218155) (lf 15906218155)) (lf 127007083520195) (lf 6778806307)) (node (node (lf 7969714099905612644488) (lf 12214255621) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 13758980293) (lf 132506789404873)) (node (node (lf 35736342732825) (lf 10200743953) (lf 35736342732825) (lf 35736342732825)) (lf 4094124077) (lf 47834326425623) (lf 17114734823))) (node (node (node (lf 79791760605864921497911300) (lf 141303956119745) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 125356808634426) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 86321931657363) (lf 3178821) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 15906709733)) (node (node (lf 120409073901723) (lf 15301640197) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 6375989319) (lf 8855486620552901755048)) (node (node (lf 8264866511433774596240) (lf 1785873) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105565801365660) (lf 66526963769431) (lf 1144046262184165550))) (node (node (node (lf 1679493) (lf 3178761) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 139650862661696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505183301) (lf 9371950412022486253726)) (node (node (lf 118207768879251) (lf 3293521) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 128107668971721) (lf 15638257863)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 94300641436780481776779288) (lf 62127843418185) (lf 1941613)) (node (node (lf 2751766563) (lf 92369177608216) (lf 2751766563) (lf 2751766563)) (lf 69823216705567) (lf 119311441666201) (lf 16174948529)))) (node (node (node (node (lf 1335431) (lf 16712016057) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 117659019165736) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3277079) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 14631485526) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 141302345474209)) (node (node (lf 3246879176145877778440) (lf 57349) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4094058533) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 270248416591036442) (lf 1522263958621798418) (lf 130307900350637))) (node (node (node (lf 73735) (lf 17249067231) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 125356540198966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744801) (lf 1826911)) (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 7181459523)) (node (node (lf 7969822190145161560200) (lf 12885426181) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913847318) (lf 14832771277) (lf 128108608430249)) (node (node (lf 87045020344130017658339344) (lf 12214255633) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4094124061) (lf 396364601467912214) (lf 17114734767))) (node (node (node (lf 7379454313395251101828) (lf 1157564758855778496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 136351925076026) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 140202833862863)) (node (node (lf 954848892909928580) (lf 3293509) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1433771) (lf 139653681234026) (lf 1433771) (lf 1433771)) (lf 3837319128084159971336) (lf 128108474179749)) (node (node (lf 1286173) (lf 15704342533) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 1712335) (lf 1925227)) (node (node (lf 2617548835) (lf 15301640209) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 66526426882073) (lf 62129655578672))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 53332690051105)) (node (node (lf 100615985488019) (lf 3342675) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766697) (lf 8560262138234951729288) (lf 127558852591782)) (node (node (lf 14832345237) (lf 12214255623) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 101553901283135817486237712) (lf 7315742821)) (node (node (lf 6778331173) (lf 109961363914776) (lf 6778331173) (lf 6778331173)) (lf 96114251527134608856825886) (lf 123709622493337) (lf 141303419314353)))) (node (node (node (node (lf 1597603) (lf 7315628093) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 126455112319016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 8302034753247350751392)) (node (node (lf 88520954929289) (lf 139269) (lf 88520954929289) (lf 88520954929289)) (lf 4093943829) (lf 7315497035) (lf 62129453998121)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 14832804037) (lf 1080994218402152620))) (node (node (node (lf 1122439) (lf 141304358969585) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 136351656640566) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 69825498701903)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (lf 7896134315035445444742) (lf 57731139264549)) (node (node (lf 1270046982769180699) (lf 1736709) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 104465954168982) (lf 15906611405) (lf 136904835899561)) (node (node (lf 106113677910169) (lf 12885426193) (lf 106113677910169) (lf 106113677910169)) (lf 4362575917) (lf 122609976533143) (lf 17114685647))) (node (node (node (lf 368669) (lf 3195139) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 117660629778496) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 3227975) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 128106595147973) (lf 1892455)) (node (node (lf 6241394717) (lf 16643981317) (lf 6241394717) (lf 6241394717)) (lf 4362543129) (lf 14966972615) (lf 59380809154602)) (node (node (lf 3422871587) (lf 15704342545) (lf 3422871587) (lf 3422871587)) (lf 35738356211759) (lf 66526426767385) (lf 16175177961))) (node (node (node (lf 253959) (lf 3293453) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 131954818023496) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 53332555735073)) (node (node (lf 6715326495144419672198) (lf 3342685) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7084346957107568115856) (lf 1486230763086635074) (lf 57731273498697)) (node (node (lf 2214846487) (lf 12885426183) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 132505178595529) (lf 7584194661)) (node (node (lf 125905424130211) (lf 123155503644696) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 123709622395033) (lf 811059))))) (node (node (node (node (node (lf 286739) (lf 1876181) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 136349643374616) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200686117039) (lf 9150593986187843141784)) (node (node (lf 1433745) (lf 3260687) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 15034122336) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 123710025212065)) (node (node (lf 1253401) (lf 3178857) (lf 1253401) (lf 1253401)) (lf 417827) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 6375596059) (lf 1736839) (lf 6375596059) (lf 6375596059)) (lf 1116998273120780440) (lf 132506252353737) (lf 7315693645))) (node (node (node (lf 303109) (lf 7248511036) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 102266795671606) (lf 100617059377319) (lf 100617059377319)) (lf 292768064666533920) (lf 123709890977997)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 15302606948) (lf 11879686315) (lf 11879686315)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 101715094446217) (lf 10201636888) (lf 101715094446217) (lf 101715094446217)) (lf 32989107224596) (lf 7315497029) (lf 128108608659657)) (node (node (lf 35736342749209) (lf 16644104312) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 1761367) (lf 17114734827))) (node (node (node (lf 40134926082057) (lf 141304358772929) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174991453258285064) (lf 117660227125306) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 7121298999747529801888) (lf 123710025195735)) (node (node (lf 1677893651) (lf 3277119) (lf 1677893651) (lf 1677893651)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 468429893160960036)) (node (node (lf 120409073885339) (lf 1785989) (lf 120409073885339) (lf 120409073885339)) (lf 4362543159) (lf 6376005711) (lf 136904835670185)) (node (node (lf 123708011454621) (lf 1736849) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 122060220711062) (lf 1144046262452797614))) (node (node (node (lf 1679505) (lf 3293443) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 128655746220096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 8265145767599913156766)) (node (node (lf 84023517546408279781031942) (lf 3342667) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494582086001678942224) (lf 114912455598217) (lf 468430992672604198)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 62127843434569) (lf 130307900137643)) (node (node (lf 11476983971) (lf 16644186232) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 136904298930391) (lf 16175145137)))) (node (node (node (node (lf 1335429) (lf 17249018073) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 105564391079976) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 1695879) (lf 3195157) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 16107864176) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412670172895966150788) (lf 141302345474265)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (lf 3691405331) (lf 129207314800843) (lf 62129454227529)) (node (node (lf 10805829787) (lf 1785991) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 8855446076609906933904) (lf 132507057873101))) (node (node (node (lf 1351813) (lf 1040446) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 117659958689846) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389089) (lf 123709890928845)) (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 16644784248) (lf 11879686309) (lf 11879686309)) (lf 118211393167559) (lf 7181492323)) (node (node (lf 7969822190145161576596) (lf 12214902838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913945638) (lf 14832738507) (lf 132506789404841)) (node (node (lf 53328528777241) (lf 10201735192) (lf 53328528777241) (lf 53328528777241)) (lf 4094124061) (lf 52232641372183) (lf 16175128783))) (node (node (node (lf 110512261243017) (lf 141303419248833) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 126456320278586) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933327044768) (lf 123710025162959)) (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450159) (lf 139653412798566) (lf 1450159) (lf 1450159)) (lf 3837319128084159971396) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 15301910628) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 8265006124671624773776) (lf 1786001) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916332482716) (lf 53332287348761) (lf 1144042963649282222))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 14228717640) (lf 1400875) (lf 1400875)) (lf 11953832472922519257092) (lf 1843297)) (node (node (lf 100615985504407) (lf 3342673) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 8560262142083443769540) (lf 15638257831)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 62128917192781) (lf 62129722712165)) (node (node (lf 6778298403) (lf 100065759117336) (lf 6778298403) (lf 6778298403)) (lf 69823216672815) (lf 136903762043033) (lf 141303419347177)))) (node (node (node (node (lf 1597575) (lf 16711884985) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 14631108648) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 927837191354318982) (lf 3162395) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 123159664394326) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 123709622460577)) (node (node (lf 3246879176145877762056) (lf 1105925) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3422855189) (lf 1679437) (lf 57731139051561)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 14832836821) (lf 132507057823949))) (node (node (node (lf 188423) (lf 17249067199) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 126456051843126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557171377) (lf 53332690001999)) (node (node (lf 5570224147) (lf 3309867) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 128657893703776) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 279253416822489110) (lf 15906513101) (lf 136905372803301)) (node (node (lf 87046201075363972919820304) (lf 12215001142) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362575917) (lf 423386749323493398) (lf 17114685671))) (node (node (node (lf 237585) (lf 1157561459784024256) (lf 237585) (lf 237585)) (node (lf 101716168335497) (lf 139650460008506) (lf 101716168335497) (lf 101716168335497)) (lf 5033730115) (lf 140202833862815)) (node (node (lf 954848893111279748) (lf 3342661) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 3837319128084159954952) (lf 130307497435301)) (node (node (lf 6241361947) (lf 15704563818) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 13893198023) (lf 59930565173291)) (node (node (lf 2885984291) (lf 15302008932) (lf 2885984291) (lf 2885984291)) (lf 35738356244527) (lf 66526963769417) (lf 62129655382064))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 125357748158536) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111478853827) (lf 53332690018385)) (node (node (lf 118208171532435) (lf 3178845) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833321) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 14832607389) (lf 12214919222) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 101553901350691461298487312) (lf 59930565189677)) (node (node (lf 6778363941) (lf 14228324376) (lf 6778363941) (lf 6778363941)) (lf 96114251527134608588390430) (lf 136903762026697) (lf 132506789224625)))) (node (node (node (node (lf 873787397950718084) (lf 884828) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 128654135607336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 6510321741)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 56630151012419) (lf 9445746397716005191840)) (node (node (lf 101715631349911) (lf 1187845) (lf 101715631349911) (lf 101715631349911)) (lf 32989107339300) (lf 5436448837) (lf 66527500509225)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 121510330671253) (lf 1080994218401956012))) (node (node (node (lf 1237127) (lf 141304358969569) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 139650191573046) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728417) (lf 69825498701855)) (node (node (lf 10403094675) (lf 3277113) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 8486430125394151096454) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 1736837) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 123705863954585) (lf 12886089792) (lf 123705863954585) (lf 123705863954585)) (lf 4362575901) (lf 122060287959238) (lf 17114685615))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (node (lf 128104984289417) (lf 14631305280) (lf 128104984289417) (lf 128104984289417)) (lf 6644359235) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3342663) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 128107132035271) (lf 57731273482279)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 8120705081) (lf 1695943) (lf 486447590205374506)) (node (node (lf 6644129827) (lf 15704662122) (lf 6644129827) (lf 6644129827)) (lf 35738356211743) (lf 123709622509781) (lf 17248952557))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 136352864600136) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 436900847076180048)) (node (node (lf 7895918115861830975622) (lf 3211615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855234388183685070992) (lf 113813212455107) (lf 57731273498665)) (node (node (lf 4228128799) (lf 12886007872) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 132506252353743) (lf 62129722662989)) (node (node (lf 125905692565667) (lf 125354526933016) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 136904298930329) (lf 679987))))) (node (node (node (node (node (lf 548899) (lf 16644866260) (lf 548899) (lf 548899)) (node (lf 1026915284316102788) (lf 139648178307096) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117023) (lf 9150593986187708924056)) (node (node (lf 1695889) (lf 3293455) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 15302557796) (lf 129205167022243) (lf 129205167022243)) (lf 7822338331541218279556) (lf 141302345490649)) (node (node (lf 18143619768341) (lf 3195245) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 4228112407) (lf 14362001415) (lf 4228112407) (lf 4228112407)) (lf 1116994424628641944) (lf 8265082710607389065360) (lf 7315693613))) (node (node (node (lf 565253) (lf 7248511036) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 105565330604086) (lf 127005338443943) (lf 127005338443943)) (lf 292768064398032928) (lf 123709890977949)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 15436824678) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 101715631349897) (lf 11274616837) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 7315628109) (lf 128108608659625)) (node (node (lf 53328528793625) (lf 17046683655) (lf 53328528793625) (lf 53328528793625)) (lf 4362575931) (lf 48934106488855) (lf 16175161551))) (node (node (node (lf 79790579942186610048679940) (lf 141303956250849) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174995301750325256) (lf 14631256122) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602264933595545776) (lf 123710025195727)) (node (node (lf 1946361877) (lf 3309887) (lf 1946361877) (lf 1946361877)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 486444291670442020)) (node (node (lf 102815008776339) (lf 15033171973) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 5302214727) (lf 9150666052579048063176)) (node (node (lf 123708011454617) (lf 14362001425) (lf 123708011454617) (lf 123708011454617)) (lf 864795044787617948) (lf 1777753) (lf 1080992568866095278))) (node (node (node (lf 1286277) (lf 3326211) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 131954281152576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 87421443301523) (lf 3178833) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 128107668906181) (lf 57181517430822)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 62128917192783) (lf 15772246187)) (node (node (lf 93469629776035) (lf 17046683665) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 123709622509721) (lf 17248952529)))) (node (node (node (node (lf 1597573) (lf 17249018041) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 16644735096) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172896167501956) (lf 123709890961569)) (node (node (lf 3246879176145877778452) (lf 3187075) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3959840803) (lf 129207314768067) (lf 62129454227497)) (node (node (lf 10805829783) (lf 15033171975) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 5839151171) (lf 132507057873069))) (node (node (node (lf 1613957) (lf 8523595838) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 14631223350) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744825) (lf 123709890928797)) (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 17047437438) (lf 12685025453) (lf 12685025453)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 7969822186296669536392) (lf 12482723845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945622) (lf 15906480331) (lf 136904835915977)) (node (node (lf 53330676293661) (lf 11274616849) (lf 53330676293661) (lf 53330676293661)) (lf 499771) (lf 423386749323591750) (lf 16175128751))) (node (node (node (lf 6198790635083801870468) (lf 1157564758855909600) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 128655343566906) (lf 101716705222823) (lf 101716705222823)) (lf 9445602263833815416992) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 3227973) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 131957099724906) (lf 11745452199) (lf 11745452199)) (lf 3246987285079943315464) (lf 15638241477)) (node (node (lf 837756402579759250) (lf 15435874309) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 14027448519) (lf 9150666052579047833768)) (node (node (lf 8265006124671490523280) (lf 15033171985) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105565801250972) (lf 66526426882121) (lf 1974385))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 117661166649416) (lf 58827831861283) (lf 58827831861283)) (lf 11953940561512599404548) (lf 53332690051161)) (node (node (lf 118208171548823) (lf 3162451) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 14832378013) (lf 11274616839) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 62128917192777) (lf 7584194667)) (node (node (lf 3020234789) (lf 102264782405656) (lf 3020234789) (lf 3020234789)) (lf 69823216672799) (lf 123709622493385) (lf 132507057856721)))) (node (node (node (node (lf 1335443) (lf 141303956185273) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 123156577386536) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 120960977551514)) (node (node (lf 1187857) (lf 3244315) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 125358687682646) (lf 7315234859) (lf 7315234859)) (lf 47834058006599) (lf 141302345441441)) (node (node (lf 88520954929301) (lf 1089543) (lf 88520954929301) (lf 88520954929301)) (lf 4094107685) (lf 5167996997) (lf 66528037642313)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 121510599237781) (lf 132507057823917))) (node (node (node (lf 319495) (lf 17114587327) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 128655075131446) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557171361) (lf 69825498701911)) (node (node (lf 5570256915) (lf 3178801) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 131956428636256) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 13422362629) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 14832738501) (lf 132506789388489)) (node (node (lf 88521357631641) (lf 12482723857) (lf 88521357631641) (lf 88521357631641)) (lf 4362575901) (lf 423386199232135190) (lf 15772475599))) (node (node (node (lf 368657) (lf 3162371) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 109964048269376) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 122610245099727)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 1433767) (lf 139654083887216) (lf 1433767) (lf 1433767)) (lf 114912455614661) (lf 15369543845)) (node (node (lf 2214830101) (lf 16107044869) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 14966972619) (lf 59380809351242)) (node (node (lf 6644080675) (lf 15435874321) (lf 6644080675) (lf 6644080675)) (lf 35738356244511) (lf 53332287234073) (lf 62129386946608))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 126457259802696) (lf 102816082665643) (lf 102816082665643)) (lf 125907571876035) (lf 53332689952801)) (node (node (lf 118209782145171) (lf 3195229) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607917) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 114912858317001) (lf 7315742797)) (node (node (lf 88255274378863047984037892) (lf 117657945423896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 119311307448473) (lf 9445818463007429755056)))) (node (node (node (node (lf 1089541) (lf 884796) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 6510321693)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 119307817394327) (lf 1089553) (lf 119307817394327) (lf 119307817394327)) (lf 32989107339284) (lf 6241787981) (lf 108807456308923179341512744)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 14832803989) (lf 1067481769849749676))) (node (node (node (lf 1368199) (lf 141304358969537) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (lf 141300197695665) (lf 69825364418639)) (node (node (lf 10403111059) (lf 3162431) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 8486466157489772093574) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 14362001413) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 1695823) (lf 136905372803273)) (node (node (lf 123708011454623) (lf 13422362641) (lf 123708011454623) (lf 123708011454623)) (lf 499757) (lf 122060287959190) (lf 17114652879))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160329) (lf 123158187999296) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3162443) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446957) (lf 128107668906183) (lf 56631493189671)) (node (node (lf 6241361941) (lf 17046683653) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 1827023) (lf 58830449360938)) (node (node (lf 3615787041520735256611) (lf 16107044881) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956087) (lf 119311441764553) (lf 16175177937))) (node (node (node (lf 647215) (lf 3162383) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 139651399532616) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 436900847076180000)) (node (node (lf 7896026202252887867526) (lf 3277151) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8855301943827497287824) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 6375612447) (lf 13422362631) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 123709085556937) (lf 62129722662957)) (node (node (lf 125905692598437) (lf 126454038577176) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 136903761928345) (lf 6577340466))))))
set_option maxRecDepth 524288 in
private def p2313024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26f2648c837192132561d78824992302940518c9099271e944ee4c91984e112a647c1e5051532363d587a513b21ab44ee4c8b938a188c4e64c319862271404380830cd2188c3354c89900a2752643c80313c932161e883a5088930c66188b8b13d1320e3bd881c99030fdc4dc4c7f8d5a1b8263ec301063931ee0788bec98c717646314c7983e62d1263bc1f30d8931d63b586c098e712c44ec4c7183e60c72637c0f106de04c2636c0a301420d0c1b189ad01e204c2635c3a7072131a60f9832098cf0ee4632c1f30649318e0d8867e98c3037c2d84c5f85c21f4a62ec05f09f6237c4394c5b845e1bca62cc5130c21315e289861898ab18dc4154c538ade1f62628c49b0dc9313e05280a104520982626c46b0d81312e2c7885898931dcc40f4c4786020cc2622c6a70eda1c2c3604c438356031c087485b9222216a588cb110101310614f8299085130fe06f8330987b15bc3e84c3b8ebe1d6428d84fa9873031c18f4c37874e109261ac2090dc530ce1ae8303074e0c72618c659139930be1148340985b21cc02f4c2993ba271440289d50d4e1dcc40f83a507720ebc4de89b9185230ae1cd826d0eb130a61e883fd105a27a2613c3a5104130961d7882098471dbc40e4c2187fa112a60fc77310392bbe5778874961b275440289c490b321645864c1d87a2306e1d2844a98331a7c60bc633139a192460ac82b13d1304e24d85ae98231dac40e4c0f8772208246fc90f11bd0f2e230852b09190f261e5806d07912f0e2c18bc2981b0db4605c22904d130261b68338980f2b0c3e7870d15be12c453e4c059072101c59a4c03896e300c2e287af0f5a03e404a4c03803612dc37987af0465300629b848c97f32fe46008a0f0e1e29d2600c71b0e1a28625ffc0a3014e27244e885e50d412fe65fc8ac097fb0d7c5fdc04502292fe653d8715143d2fde5fb8a770e2a286a5fbc6fb0dfa283a5fac18f0336112a5f9c40310712fc61bc81c702612fbe2fd86a097db17842e04b3b8f5e2cea5aecb5d125d2e161a58b8497d70b5c1344be9970a24aa5f3c2cd0fed2f9625685c097c7193425685c297c30f9c5ca4bdf92a61dcc4a54bdd87be20b25edc20906792f6631b8b6497af0094011832496cb0f7c417493796ca256c1b1893697ab02041f88b7f910a242c4624b6f84121b9a49bc93701be24ac5b2895b01ae2dbc499893b16ba24bc5dc83f706da0d04493820916fe1c4c402894a97a71ab437f8b7b89361b825b7c02500460ee4192493781ae2dbc5b2895b127e2f4c4958b7b12660d8c5ae892f17720fdc1b683411276249c104893716fd2dee1b18025004600841928115084206c45bd894697a72d944ad8363170924de383871d126d2dc62a2882a926f24dc4a74889804e008438b8b7090d30204434888890c7221443188ff0c852f461d78390979f0f4419d4bcd88be12f25dac6330b892dbe5da80d7127e2d945b7895a979705341d14bc98f2a01ca5e3c2d307352dbe2ec85c716de251a5e2c4b10b812f0e3ca87f697831a943704bbf8d4a1b925dec6a517771bdc3714bb987ee0cea5dbc40d07392ed62e98bb396ca256a5d8c2d501292ebe24886e0975b18ec4154bab971616fa5d4c5e30b7d2e9e32285be974b0d5c08a4ba38c9e20e25d0c4b10b852e7e184832c912b243c44a4b9d8046008408a4b9b8cb218525ccc66101292e5e3bd86f716892e5631b882e97270be42264b918d5a1b8a5c7c3a910412e3632b850d0c312e2e319882a971308a419e4b878c6620ba5c2c02500462e0e18083209703177432785be96ff0094010824496fb196c2e24b7b927617742df86330c9e20bc4af4b7986ea0cf25bbc50f0c312dd6311861496e7252c5b5894e96e315bc26a4b6f8b7e19144a14b6b8d4a2daa5b6c7430e7a255c3bd894a96d7009c01286c496d319642e24b6789321b825b2c80312752d8e1e8834096c30b1441648ab921a22aa5afc0810a7e02525aec30316b700940118320926f24dc5acc4b116992d5e24184f696ab12843704b538ca21a825a8c4b10de52d3e48688da969b177c2e04b4b908a178c32786a096930c0c1d7831c968f1abc2c787fe968b1a943614b438f021e0c02f4b4191be243c4654b358aba2cd259fc7c10aba025259ec6a70eda1d6259dc7ad01292ce635387730ead2cde3b98afa966b0b6404a4b33828a05340a58b33003a09ec140807309fe0252599c1450296140c284807304ee0252598c50f050e0072597c6a70ebd2cb610986e2965715643084b298822103c04a4b2781c60384592c215042e2bc65788008964704f41ce4b2181860c8258fc14d0c292c7606f832e9637084c1964b198cbe197404a4b17881e0e8a58ac7bd0f760252589c87512222272588c881161f017c42ec85d10e92c3642b80089617143c3b44b098012017c42b890f10e52c16582887e85570aac1cd4b0789221192582c90f11cd2c0e2868b018cba184257fc3e710592bf63bd8afb8772207a57cc4b10b792bde2538af58a121192579c3990c292bc6040885b12222202577c85d15db22040404aeb86e604c2574c2230de52b9e11486f295cb2a2437f8a8c95c72b8c54a85d514dd2b8e2e585cf14e52b861a5835d144d2b7e56f8ac315961bdc56a4adf95be2af437f8ac095bf1be43858ac895bb2a5c2e58ab095b72a3c54085cb1509) (q (ReplayFast.packedGroup 6 0x34ee5438d0d15222a042f58d3a9a1b2a046868d43979220e2686cb0714561a94261841f10862a343bd86c303d21f4c37182db057a082468682629a831a9436187d30dc607a416d8d3f8412098269eca810e8a17a440c883f152234ee4158633199534e62c281c51a2d34de0c68163039534d624080729a6701340e385fb026134c65478a810b8e2b6c2e989f5009a2fc268ccd190dc1349636087d108ce2c4e2b084ee960f0db44e2833904522a245838a8f162634c437a8d331002206454386fb0dee29b454685f90bfe0be46924d339a620db419c822915122c1c6968a8e9a632c1c547880106da0ce41048229151234245434d2f874a207a695c77b103d2c4e1b68bb9160e2a3c19c82291512063c5898d2d089a0be46954d2d909234ae5468d078dee348a589cb1315020db45838a8f1a0e113416d82f9151a2004694ca871a4f1dec3e94d2390022a1a589c985138a24f41b68bb9067208241148a89160e2a3c112822101f2025407b801d162612cc69185b910022a0c284861108ca14dc2474d25889a111c0b681ca9a4716f4690c65715052c4e25987450bd22c4a5ddc5c70b9a17445428a6d10961d1440c4b139a4220644248801151a2eec5434b0786da0ce41108225177226144e2893d10122c1c2e38b1315022b6c2e785d314da27d4074804d19ca071c00e8133012a129c2bc84f504a6111468ec3c501a52c4e2e38985138a24f407880f901ee27d404a801d0bb212cc542864d0b792c1e5838a81130a27141b68339044a2ee407c8095127a088407b801d096603c44fa82291512202410480d7083e270c49d8d2314da01443828d1d152215642af86e70dc616f435286ad0c0e20b44158465150e2a2c336818b08f61e9c36786d7151a0d8c13582db05e61f4c3eb80730992054c0898b43162606d2691cb07150226144e2836d067208945dc80f9012a24f411080f7003a12cc1148a891a461be4543847708ca14245414d2386da0ce41148a89127a26141108b07150227141128bb901f2025407b801d096630d4690c6a50d5a2a1c54584770a16119268fc839176f157c0ce8094960f0db419c8229151208245838a6d0e0a2cc624d86e6960f2cc4548836d067208a41128bb9130a27145838ae510860be422687b1031e0252583cb3115220db419c8229151208841128209177226144e2893d1a3a06540798bb7074600741e283c300e60a2c373850508e62c1a68ec985138a2c5468dc6e30d5a2a2a68cc7f90b65344e2b084f496630db419c8229151208841128bb916621bd457286f90e0a0be45438a6d1056271449e86371a262a140e2884d0b0a345e3cd87f69a2b11dc2794b31867208244c289c5127a20ac3198a830dc61b9c35286ad09362a1c5458a6d1a2a02540a580f307462cc430c4d158a1a18640a6801d08ee2bda689c9c5127a18cc31b8a851506213422483c5078601cc2c186250d3d2f2632c8a828b5b1b8c37387fb0b5a0cc23cdc79717911e663cc80710f3534460408cd3116d343652c8843151a29b44e189830dea343450887330e7a2a2454386a50ef61b0c36086e10fa21f4c229854305320b8c687c4a3116e243c46b4d0d8dea084c54487250f6a2a1c545877b0d4e1f4c11e86c29a171b0c36486a908d9342635286e29a0f212c41f8a851a0b31545484d0384520ce2680c229181133fe3878c5e99fb0c241f3839099f72bfc4168cf987b2289a67bc22f068133d625786f299e7126c2da4cf181be16d2677c61f1042056433f4ced87de19044174ceb81be17442d9442b887210ac19c4ce98ade1c043b787d099cf1be43724ce5880203b419d4ce38d5a1ffa670ca4f0752299266fc7a50f6630a404a4bb1807e2ec266ec98d0129336e20a883899b30c0c1808a249653025459486631071335e4d2809499ab1a943538ac699a7243c43f4cd188c2144a667c303063933362068340998f08243724c978dee1b025ffc80313892d5e30d881c80cb2d5c4f28c310c3601943368bff1096325a032cb5713ca018403288030c6132d635286fd18ed2d5e5ab89c8991b177c57c4c73996a27425abcc8d186201840328c730c62331c4ec8b57100a16544ea8ccb8b7a33263528bae98e7186c63989e1109a325a646cc8d13d20294051861b10420e9441683d10896325a663cc7313c2186c40e8805195e2752662c6ad1659330e180834b065d33063d18c28997f0f444164cbd81ae1712646cc8b191932d631189c4991b31cc4f08c3100c201943188cb50f5632344ec86e1092216542de4cb9803202fc62b4cb598e627845ab87ab13b12d5e37c870513aa27042ef8b5698e727142ca8c31197227642de849118e632d265dc209181132e661889cd0b7a31cc25889c1138a201431189d513a232de3bd8c3c996b1b843528b0c996703ec658c0bf073931ce38b8c73138132be3b98cad8f462772655c04504892d5e37a870516ad31b61a58c6d13692d5e5ab89c098e7029c05086f50dfe31cc27a4b57814e02845ab4ca987b220b2653c76d194b1a9c3614ca386561b9a650c32f164e0cb264fc8830101327624d85b2993700640a68c5699231dec3604c31992226f4618861b184a26e41fe80a5014620841d288330895324630d8c9113c227146448c998772209a644c77b19113246618861b1922210c64b4c918c3630c46488c97981e) (ReplayFast.packedGroup 6 0x3504135826903d207fc104831d06420cc40ae80df01c227d406481c1111e01cc486851510ee0efc02f44a5960e28ac5908a871a9a12941d2830111ae352e547834b063a352c0f4820904d60cc40268d5181be27d246bca87109234ac54644a5950e35345d58b0714562c842d28445034635b45478d311a8209ac13481e91aa22a4410481a3098608ec4e1893b130634246b489f501be0d5c089833100961fec3fe886b0d8a16c42d9890f0c7e114c46b84a49ad334cc6bb4d5190862a346a8877b151235a43614d6d950e35344e2893d109635b469e4d4d8e862a346a68d91874a34aa6a6cb0714562c843a28a8f0b4a2eac6988743151a1ccc5448445034635446a0c043009a27d406f835702252eae5838b210b4a26145d5843b1a812eae5838a2b17560c0439e80d7164216944c28801151e0d2c198820904d2352c0268445031e04025d5cbab0876261459085a5160e35066588d4d02052eae5438bab164216946a08d9315222c846c88a8d109a35da6c8c985160e2c842d2893d0f9e1dec4278d91009a17ec0e38133088a347605d8d1c9b272a1c5838985127a2124546877b1ada3646080818f1a5e11125ddc93d177627d46b6c04d04d609a40f0820505660a9c1cd4d41950e2eac06b8b07145620fc4218a8f151a1dec6a08a891ad21b0c0f4826304d6082402689f506ae311a6b4c6a70f6a2a2a6a0cb07164216945438843151a1dec5d589850db61a946a0804d01fe04046b680171ad135de62a8a8497571d0c546873315122c1c59085a5130a1dec6a0804d01fe34bc6584b21960e28ac5408b21151212c43998bab10021bcc5478209044e0c041a58d658662035c6b24bab95022c8454484b1138a2eac6bb85c10b8a17ac2f18d8f05da34826c7c447089a0f140c981ca9aef2a045d589c5130a2c845448b07150e24f46bb8d8d85f235545464d7789621ccc223844d17d60f141e1818f01f6072c00b85e3040a16f4131864d044e02525d5ca8116422a242588bab05da35945d5843b05da2a045908a890e6612c458389851aee353a6c4c6f31b0b08241984d77930a27142f5804d01de13d404a85510b792eae5438a8116422a242588985138a2eac5f58d771b0e3624546884d1b0a34f26c5cc490f462a2a6c4c7cf109e1dec2f1881f0b860e9434584449b0f17a42e04d77938a26145408b2115122fac5838d77151a32cc2228d858f460e946c1cc49151535de4c2877b103e0e946598444976f1ccc25885e90de616f41138bb697d71ccc25885eb009a09a427a82270b8216f4077855101292eae41f880696432a045838a2b047626144e1893b1306271449e8b2117561adc39e8801151e0c041a58d7717d62a446bd844708920b6c17c82f3151a1f5c2b08d3513ea357e1a58d7d060220b41f783ed1abd35f610a86b10dc534d639e85eb009a070469a84f69af7271449e8d7a97d720e46b88661009a2ca41768bea9aef20045838a2b098635dc16d82f9151a35f46c0c7d30fae1484582ca911386260c427866d105620b45b8857103160fb45824d7d85f22a34221873d130a271449e8d670ed61dbc5458833162a17142df81a1028e12a426c801d03f61b626bbc73d160e28ac1808801151e0d2c6bb89c5127a35f46c08a8d109a34f41d283c507860c743cd807303d2120436c4d8190022a443e7884f105618cc5d44d7f8afe1a6a6bec73d10022a3c5838a2b06960c044e2893d108a34f46bdc3a5078a0f0c18e807303d212046bcc81f0ed61b625bfc08116fe0fca6bbc5eb009a04bc09880c308860c840f4826a9757271449e8a871756355454682f90e86111c6bac3a5078a0f0c0398581103e1dac3fb4d739a6e0e726b8c8390abe198c3278b2905da111c22683c5039535be3a285e910312eae5908bab100d2c1658280809adb2a1c13181e91ad71dec3614d69811e08e26b3c2db0fa535962e28d21930a271469080950cb62a0a6b1c2870735356e2af80949a7b0e7469b84449a2b12a42e04bab950217a441f8bab1521343605e839c96432c1c5158a81047626144e1893b1306271449e80d71a1a1adc39e83011a7a2a444008a8f16420d2c197833107de0fb410482151a2a27d46ad82db1abe358617c8a8c9abf1f4c3eb878316e2020444089111abb21d44518b4303ee031c1904d5b888e098c6acc3a51aaf07a418e4d158e7a03bc2f5804d01d609a413382ed03f6025400e84ad1a292c8639e8b0714560c0406b8b2113ea0d2419882091a9626146a74b218e7a17ac0268801151e0d2c1808331041209a4133844303d22c840994d3d8e7a26144e28d3d1072198c327866116520bb416b8447089a09a41e2811b039534f65838a2b06021cf406b8985107e210c547834b0662082469e8d4b1a9f32c407d8d4d832a0e726a5c3a50876353269eca8d130a2714077804d04d20b6c58a87d31a771dbc5454d0d960e28ac4e28a870d4a34f45478d0d1522352c69d89f506ae355454682f90e86353c223818f074a0f1440f81cb0ed616143fb4d558ef61f4c40f8d5385b60e942234d518ef635026a5cb0714562a1c69e8a8f1a1a2a443528a81130a34ec4fa83571a962a346598d4f8e860be45838a2b088a0e94371882d04120ca46a6c31d03d2098a659c18f087a32ca6a5ca910f9e35265e08491109e20ac2f18d478c6616f26a2c4670d89))) (q (ReplayFast.packedGroup 6 0x714370879b0d4a2a1a469ca8104762c1c51584c3094a0d0c1bd8a8f06f227d412f88c315220c044e1893b130635f469d8d4111a6178c46d8d211a4a1b84357882d06562c640d18d5f05b6112a469c9f511862a44540830111a62ed26a0c3a5103e1dec543873d1af5234e10b841f13ea230c54889c31276260c4e288d31abe0b6c58248d3938624ec35288d3178134ee5838a2b094a0d0c1bd8a8f060208ec261837913ea097c4618a910b8e176454289851a4a2a1c39e8d7b105618cc6a785be9a4b2f04690c4911a3f2a0c689c6450b79234e3bd881f0d820efc22988d291b72e2c6ae48c38602230c2e980df0662236c1974b198226043c02580c510da216e42d8008960b35cc22548d38fa61f44171851d117611b448188d291b7037c4c289c31276260c4e288390c6631842da858f0b222a0c58c87c1151235f42508009164a215c0be890f022621ac02548c39a862a0212fcb0714561294180837b06f227d41a184c3083e08ec4e189831186037c198832f058a097c54883ef105635dc31f884d01022a3443f8d1f121e1e0c3c088b7160a0b8c3eb425f894a0d0c5838a2b06f62a3c1bc89f51186169412f841f0716210c4228a8d150a180418080df065e0cc4162823b1a262a243da8d3b11b5344e18080df065e0cc416285d3150e1cf411d89c31276260c6be8d190922127c2508d2118c21644592817d1a82344c3404d219052270c49d863907e6236c46089111a41230e252837b151e0de44fa8b0714560d0c12f8a8715020c04261823b138624ec4c18d251512230c5488d69151a213454285d9105620b431e863b07da02045da887f0656243c435804b0222031459286af0dc2116c3ff4d698986107c6b44bb586621b9c06b8491176a20aa6b4ca91151e35f418089c31276260c6af882d057e347c3c18d659a420b8c48888b89a3f1f3c3e88d1f1039357619886e701ae12442e148c3883e210c4228a8d11862a12692c73d09621bcc10482271ac9230e1808985138624ec4c189c51afa230c10b88db0f061dbc5458b1502f2348448888811172020417185670fad34863c18d5c91b7270c49d88da918735f4414838b1276260c19886e3065a1b9c0c380d90d5e1244004885f121a359446182bb07e5097e252834306f62c1c515830106f227d4261823b04be037c198832f058a34945488d77109a34845464d25883e270c49d8843108a2a34542877b11b71f4c3e8881f0ada0f041df888385c6217602f885d1171097e12f84a506862c1c51583010986270c4c18a811a4a2a34421884d15222a14416882b07da0fbc319863b0102220c48688db1ad22a2425885c501ae36226b4c6a50dc21ffc22d84a29a93187422b8d3f80be11b443b88cf921a233a692c4a506f62c1c51584c316be34863e7877b0fa2320c68fc51f16092d7e1a18b0714560c0420f823b138624ec4228a850ef6207c3e987d107820efc2b6805f10ea244445c82e316430afc15e832c84bf12941bd8b0714560c041bc89f50e661d0c12f8a89151a1a9459080df16be2a445e0882b0b521ffa5afc9f5151e174c2d286a5108a180468c877b09223492590c743151a1ccc54484a506f62c1c515843906f2130c20f823b130a270c4c18a8116422a146848bc1042e12445af8d1f1a42353c2e24d1f8eda2a2c687c28507352d7e3528b450d821f4c3e881f508a60b8c2b38d0e964321146a48a90894b2c1c5158d3f1a3e27d41a483010e7a12945908801151e2d7c6a081a31af611225afc4c30476270c4c1893b1a3e27d45908d3f094a200454785d3160e28ac1a480df06021cf4198820904ce07a418e83a50892068c089804b10d6243c43f832f058a364c17c8a8d05e60bb416d8985138a35a45488d7707de06fc5af4d6993ea200454785d30b4a20e46b486890c01364e5838a2b1a7e347c4fa834916421cf42528447089a0e940d18d4d1a8220045474d418ba635026c6c3a50735347e49e84a5009a2c1c5158d3f06021cf44c289c510022a3c1a58d3305da0bcc68f8d8d038206ec0398095090215dc2ae84f09b1b11245d583a51ab3030c18f4d33888e356413548cd9222233268ec04d1a3a34ca69fca87094a36345838a2b1642364c4fa80df094a111c22683a503460c041a48bbb151e174c18e83311a8207a469f4bbb960e28ac4fa8447069211340d183a501be1d145dd8d4d0086044a6c9c4a51b02201a68fc4a5009a2c844c289c5127a347c5488d771a3b17ec0e381331a3a11226c0c7450bfe20626a5c0bd02ca034a686c1e304092eae0268128894b2c1c51584c3094a0b6c17c8a8d1a962a1c4008d81160e28ac5908bab094a352c54382ed05e610ec4008a8f0b4a34c41a5830105f22a3422182db083e0e2c4e1893b105221145428d0d13ea180406f8331065e0b146b48d41035a069c1f988c1122221d45a187d29ad3082439e826703f6364c54487b51ad1364e3eb8d190ac2124427a4d0d94560c0439e8985138a24f4026812901860c840f482671ada08e4686801908ee12ac06984f100de154c2c54d6d83ca0e6a6b4c28b0735352e25282f9151a349e16d8d269a1b343400e48d7809a17fc09844a5960e28ac59084a50e7a0c0446b83a51002352a6a6c3011aae09aa46bcb0714561294180873d17562c842d289c31276271449e8445034620045478d310696) (q (ReplayFast.packedGroup 6 0x2a44297837913ea176c5838a2b068616b41808985138a24f4028823b0cda21cc54682f9162a2a0406f833104122c141d2831d03d209943968a891653126c68c4b1590721ecc3308b2890e70c044fa841f138624ec2b787d10fae0a7459082e31172244443a8bb5168514be2d68b0714561294547824f069614bc5428ba3150221cc16d8d610fa626144e2876f15162c5432a883890e70c044c289c5127a111c22683a5038e0c744fa805103d2037c6c282608a5f16b41278a6d130a27142978a8d10e62a043d287ab1aaf2a2c5448b99893631fa439c2f9089a35c40dd88390f662e62297c24f14da12945478b0714561754336852e8b5b2c1c51584a5151e093c53685ad151a210c4268a91150a35941a1837913ea043643985d51a9e0c045e4823b138624ec4c1882d10560fb431d80811102244443a88a31aae357c41083bf00be1484292868309aa042c08683310642074c0fb48739792270c49d89831a8221cc6b3c90f10fe20b441583ed0c7602026b2cb071456129454785ad151a210c548884d150a093c53685d517920be44e1893b130620b441583ed0c760204440891110ea0c041a58d4f1a82357c41083bf00be0e94290844503461a0a6afc61d1036017c6aec2a10639355e3c2878700bd353e30f83c11041350640f881d07820efc30e805e97930fbc5afc63d105d2bbe5778b428b5b2d7c1278a6d0b5a0de44fa8b0714560c041a1841f0476270c49d898310bb20b41f683ef10ba1e0c5da8b4310e621d4487891110fe22e404082e30aca1f5a5dac0c707820c7a5bfc3ed16212d7e2528a8f049e29b42d6837913ea176c5838a2b06020d0c20f838b1386260c5488845150a15bc5af8a8101be0cbc19882c5176a18e431a8b7e976b1a042da81a7092e2dfa5afc24f14da2114542856f0b5a0de4252860713ea2c1c51583010686107c11d89c312762d7c5e487d70fa20a743b78a8b0f6a2a246ae8d7d042e35922d6cb0714561294547841f0476270c49d8983176a2a442d68a8119da20b441583ed0c7e0204440887f1222243c43a88b71a822d0c6a6c301069634a61e08cdf104134966ab86d899bf057c18f4cb1996202522d6c5ad176a2a443e784a5109e19b42d28a8f160e28ac1278a6d130a270c4c18cdf06020d2c416882b07da0fbc692868b05b61f5c2b2886390c60202692c6330ef62a1c3b589c5127a0e941e283c310420c74039861b03d21b6429586111505337e5da87cf094a213c5838d67130a34bc3454cb18d2e0e7243dc78310420c7418f81f702be229c43d8b4290bb207c3e88d4107820efc2b5885c964f017c43dc90310f516b62528bb515222a3c5838a2b049e29b420f823b138624ec4c18cb11502173c676882d10560fb431f808110fe243c45b8d410ef62a1c3938a8906020d2c24d8b470b5a2c9c68c4cb1894a2ed454887cf109e337c16d84430876097465887271a5132c62528a8f0f9e2c1c515824f0476270c49d8983127a2a243a386b71abe27d42f38bf1026632c43eb882b01a6158431981730d35337e2528bb50f9e213c5478b07145608ec4c289c312761a2c1d2834b0602207c410831d063e1dec3c1815f150e2d0c3938877151224346be88a503ed1a5e0a3801c8d1711143458697038e32cc2df4bb5894a2a3c5838a2b049e29b44228a850baa14be2978a810ade270c49d89830fa21dbc54587b51512126c37386e11a321fe435785af0c6a2c9a46dca8b0d2b1dbc40f452f960e28ac2528a8f049e29b454285d50ade08ec4c289c3127627145e487d10fae1dbc3bd87830f020b6c54587b5162a2a246be8301069614bc1d2831d063e07dc453890310f6017c30f81570d0514be22281bb031e181c2df44a5938a24f41bd8bb5094a349446d8a9119be2a3417c8447089a0f141e1807305f22a041bd8819105631543198a8515061a3c34a86110a5e1fda6a1c6950fed35063e9881f077e0b8a66fc93d138a0dec25288db152234945838a2b176a2a04127898510022064543877b18aa2a142fe89f500a20d2466f83a50fa60b6c6a64cdf9ace111a46dc4a5176a2a041bd824f14da261441c88010abe2a1c46d8a8d05f2337c69dc1930899236e41c855f138a261468f877b15121f0404a819311b534965da8a81049e29b439d8731150e2a2468fc49b178134363bd8d22976b0dec1278985138a24f42528801176a2a343a082f91032111c22685e50bda0f0c69b8ccb80a20e8c686826a976b0dec2528801150e093c536877b176a20642f28c3d15092ed64c289c5049e29b4252837b10022a1c3bd8731151232dc54285e51a5e111c22482ed037e02543268cca91b7359c22644a5849e29b4424884b151a2a142b784a49187035c19844a59a46097e3bd87d0849f12941bd8a8f06f227d45838a2b0602097c11d841f09860d0c4618a91049e037c2e9832f130624ec4e183ed07de20ac469c6370c7e0204442887f1216243c44f886b0096044408980c70369093e252837904be234c5448733049e2a3417c8985138a2c642258bb5037e2cea127c4a506862c1c515830106f2097c6a08a8111a62a2439984b1049e2ed42f18d1e849f093c37948d3950212941bc825f11a62a3417c874311b5348622d86e091b72c645da85e311b52ed64e28b049633271449e8d7491b716143fb876b1a5e271449e844b1a42) (ReplayFast.packedGroup 6 0x26144e2893d04aa10dc54787170e222a3454387ad0f5e2cec1a58301094a0e941e283c3063a1e6c03981e90fee14c436c44a5930a271449e844b037206fc3cd87f70b0e2a0c2998b32886f09541258a6d04a22a2408686f5130a271449e837b088e113440083c3150e1c345468b3b031a06ec6654255849629b41288a89021a2c1c5158985138624ec4c189c504aa2a3c38b8a8d0f561e8c59d884d15222a2c0bc8a85105a20ac1f6863b0102220448888751a82353c38f4255849629b40868d230e221c3454788491519094608687050df621ea125c4a504aa0bb417c8b0714560c041e189c5127a0f1403983a50f2a043437a8437150e20042408a8f0d2e0d2c125855d0f921e44692424b89021bcc128824b160910de12a82f9151a36442524255894a16b408686f510ba2a3c12a8a870e162c6454642558b5a1e5442e8697152212941e189c5127a0f14039810d0dea2c1c2408763086e0de44fa8a2b151e0d2c4c289c5196609542ae84b1012a32c4469857f033a1a7c3128a8284ab1204379824d04aa2c1636c853509e11d8e2d6885d089a2c14252869715222c1c5158a8f06960f0c4e2893d078a01cc2d68795021a1bd468e81bf0afe1d8c25885e309d92c162d6844d0f2a1a5c54884a5078a26144e28cb109622fac0e58d8f031e171234bc4a5074a1e543d587b50d17236c54644a5938a261408686f50f2a16b42528b050d162a3c17c8a8d0e162a1c17982ed0d2d2c1617687bf012a093c41c44a5938a26143ca85ad08962d0c08686f50d162c1c5158d0706860de44fa8bf5094a2c125a1c7c116852fd64c289c50f562cec5488bf50326234c25885c4960b16b44e28b049a0f27144c287950b5a112422382ed1686043437a868b151e0be4546870b150e0bcc34bc985138a24f434b4b438f7e02540c988388d170dec22488191b0217e46b945ad8b5a04343ca83a516862c1c5158a8f06961a2c54383010dea35ea345ca8f0e16362c54645ad8f2a1b6c261810d160e28ac34587cf108621343d18a91150a2a2c416882b07da18ec2d64cf58bc616f2659c379011e0b5c5a8876393ea28ac4c28cb28d171e545a18a8f021a2a343858a870dea26144e2893d1a0e2114252868b05da0bcc34bcd17073a0e6c34b87c90516088c67a46978ec61edc14386d9012a11dc34b44a586f227d45488b0714562a3c086834b0f2a1bd44c28bc7073a0e6c25287c9012215e42578cf504aa13d42f18cb38202234a252c37913ea1e545838a2b130a271449e87b7050e02542528199032a1714469468b908a2a445a18a8f160e28ac1a58985088a071c4fa8cb30d16234e261841f0476270c49d8983150234c406f882b0c82234c696c3ed1059345e0fd824b094a1bca683cb43151a213c3ca8985138a24f43da87c11516341c6114b43907e212c5488a85138a26143ca8b431775341e30d8a8316670e741cd8b330296356c3084bb7809a04ca3cac10d0dea271449e8a891a5a2edc1d283c5078601cc3ca8a8f15ca1be417c85811a2e2a1a3cac6f51a0e2a3417c85810fee1e543c68d359b062a1a5dbcd2d1512043437a89c5127a2edc5478ae50df20be4543844b1a722c16223837916092ede1bd8bb7088d34b65838a2b1512043437a89c5127a34b45478ae50df21f74543834b1a6a0e941e283c300e60c042408d249a6b04346968a8f15ca21344218a9115121be45438cb10fce0be4583810d0dea26144e2893d073a0e6c1698d3506f220ac3198a83029a052c07d80950aba171269ac4451a7a013469a8d3383fe09aa696ca891a5a0432658ca8517773154540485d86f635bc42e4bb785f22a340868a8915ca1bdc43d4b43976e12c46c3490582c6112243fc7170e1a21ee6918a8e90bb2a044008d8117751c7e3bc877700bd16b611d89c31276260c5e48081110221fc488890f10ea24146a087730e3d14be23b8464894b12bc2558cb0849f06641ce410d90ba2a342528a8f049e29b443d837913ea2c1c51583430a5e16b44e2893d105618cc0868a8516860e941e2843707862084039861b0b061a7a5a1cb071456093c53684a5151e14bc43d834306f227d442e8a8d05f2043454285db105a0fbc2d6844b034606fc1808985138624ec4c189c516862a2c59d8a890d5a338c37186e108b60cac24c8b2519a703140874b438f521e9c04a4aef8f1a1e3c039485d849e29b443d837913ea2c1c51583430a5e107c11d89c31276260c180885c90f716b45838a2b094a2a3c1278985138a24f45778a8510f62a3417c8447089a0e940e3805106020d2c40f831d1a6607a439c872d04c22a1c54482090d7a1b8a43dc4a5151e14bc5838a2b049e29b44e1893b130621ec16d87d70fa615941a58301105a0fb41f780811102244443a8d2916852dfe0af882090f72c1c51584a5151e0d2c1808aef150a16b4127823b130a270c49d89c5127a111c22683a5038e01446aa8d33103e2a1c43d87271afa2a22577c4a5151e14bc2d68b071456270c49d8983138a24f45778a8d05f2111c1d283c5078601cc180834b063a207c28a82a11792353c4168bad16fd2c56669808095df2c1c51584a5151e093c53685d50a5e16b44e1893b130615bc180834b0fa21f5c16d8b21089a068c340863b1792353c577452f952216b42978a85150621ce32488388a5f1294547824f14da)))) (q (q (ReplayFast.packedGroup 6 0xffc00982349bab29ac1e98a3c9ba703c45e2c5eb1789374604c809d0491373e09a86149b9b185409a83909b972dc433e42dd8fa61f4416e8d6e9b930054008803e9b8f0114123451b8eb2146c3af4dc5815a04e26e1c04509a91df63be8dc18ada1f426dfc1f3199d36f60f986c89b77155c43a4db98d5e1ac45784db786c20eae18183aa9b6b15bc2eb867c9b670f644174db193ae265c5884daf8e3a29d26d6c1b1022536ae2f08da981e216fa6d3c1b30d053696108820d15e115a62b4867c9b4732345ac855f033a199a6d0c36f1b3f03c419d43ab875607bc18e4d9d959e15bc53c4d9b8b9229b26ccc2e106b2108a6cbc1390192223c44b4d958aba12ea23ec47d08c9364e16e87d69b230fac1f48b109b1f032443088909b17035c19d4d89911e21da6c3c56f09a5361604f809b0d01360e35286a7149a1ed45274cdd939a33726c0c6a50d4e2a9c3da8aa89af70c0c3ff4d778366219c44f4d7586ba0d845064d7386c20d2c504497d874e25f26b8caaf154618dc54945518aa2156c27a4d6f8ada159c5884d69949e29941e983909acb242c62489149ac328dc3b98a329abf285c2ea8a0e9ab70da402282489aab2b143898a229a970b4c16b81e69a832b0c6248ad09a7b010401e85c09a7315442c64d378ab61302679ccf919e534c61ec83e7144d33e64178cd119f1345e68b8d2595a61dcc5624d1d8332053a68bcad319ca2b12683ccd50ee61b02679ca3f16ca2892673c9151216339635386c0980330045678773158133461f3882e9997023c3344cb3811a02243344c79833a03f2621cc4318f217542ed89fa98f329cc2ec89f298872ae450285d714f9267623f84ee932b26744ca4c058e1e1c645614c038142014a600c76f0ef62afa5fac98115852fae55885d913f926a63bd8aa4933b267454a85d313f5269607b833a93430ebc40f499d8b9617644fb4999928a172c4b8499595722a7c2e68a04932300ac01785a2931b01bc0a749898ffe1b942d5c5ab0661261651d892103ca0ce24bac1e312e926060f98b4892fb0c0c1ac8c7092f3143c2324975854e08021a6c30907a60d3458d41f183e22d1200ec959003925c64a0897c92db24f44bc4969926a25d24b3c92d12e125164a4896c924325744b4491992c2259a48ac9551229244649c8910921f2494487490d92a22432485c94d1215241e4948906920724c44814901928a240204ac921012923de49088f691e7247c479403b805200ea018c9170061232600f88c880a700a4029404f8052013a028c02900a1012604c8048808f0264023404b8132012a024c0330091011e0198046809700cc02540959232025200ac0150129004e00980948023004404a401d934200724bec989003925e64c2801c92eb25f400e497192ea00724b6c991003925a64d2801c92cf26a400e4915933a0072488c9810039243e4b6801c921b266400e490b932a0072483c9710039240e4bc801c9203263400e48f792d20072479c9670039022e045801c8113022400e40418082007201fc03f003900ee01d801c806300c400e48c9922a0072046c08d003900f601e801c80bf232402f400991920022040c90301012196481886491d7240c47548e39206238a478c903120121e6485887890cf242c433486192162182468c90b11a121c6485887090bf243442f48a5921a2292447c90d111d21be486886e91df244448348e1922223da45fc91111c122c648888b091472444451488d92222232442c90f110922be48788be910f243c457459391e2164a442c8ef0b2521f647985928103221c0404879910a020202fc87d00bd21de43b805e90cf21e402f400990ce0022432c86500112186430800890bf217c0044bcd8b9e33ca5a1c01518052c9601b8b24967f01046024857804a215a59dc6a519cd2cd61ad8c428dd31ab43744b3386fe360246bc37f11ad2c661b78ce4960f1bf463c48898baa2222582c041167d0b9e04e82e685cb027417241b3813606ca0dac09b0369032601180c885c7027417141f7804a07da072c03501c9086e01b821a843300dc10c421d806e0872251c039094511b6013846c88df009c2374571813e15c2024c0210091011e01080468aeb027c2ba4573813e15ca025c021009511c6013847091a701045e648a1805e30022c6c0a70b19130602084c08977010425d44bf808212fa25ec0410979122e017848a80a700ec0294587814e161a2c5c0a70b151626053858881a300ac06840d38056034a17ec0a505f90bee05282fa85ff029417f41c981460722027c03b009d073e05181ce80a300ec02841cb8146072a440c041166903ee01e80fa81fb00f407e4101807a040207fc03d01fd08de01f8236846700fc1194103807a040a243c02f090d035601580d4840f00b410341cd8146073211cc03f047108d601f8234891b00bc2464489805e1222247c02f091d08160168204840700b41014201805a080243fc0a31a6d21ee0158d4a90eb14ac66843cb805e0f2a42ec5e50b79215e35286af0d6200240fb8857121e22823cac5d318c11d8e0d8835b08491c7e0ba86310d2f01c41e745ad809a04c2252c69f0d32071c30144378aa61fda12ac50d0c21094602684f4821b04341fe8cbf1521092e1a48b1c821b04341258a6d04a20be443f8a8c84a3092c53682511512043437a8b071456) (q (ReplayFast.packedGroup 6 0x23e2744c77b0fb13a1e1d7881f0ef635da73ec2af05f9343673e8e81075e0d8438c8c25103e0ec473587810ede20b41d68303075e38cc7368d0c9d0b20145604e838be62a3a740ca8f075e20146958ac29cff20145474e7d875e2b541b08dbf158239ee4028a8c9cf3186c612445d88ba216273bc895016539d60e3869c9ce71c3c0f98ca69ce31db43e84e6f806600dc4c981f3048939b604f809d0fad39ae1f4882c9ba337440f989d29cd327d4732c1c706de1122618ce650146029c61886a29ccf071c2f38c6e9ccb028c05386a09cc721ac0244e61809209261248e5f848a0af41734e5d8ae2396e02f88ec9cb3179c6d4489f913e06d272bcb710a96134a72ac36106b229a2729c5c91ca3126c727c6e10ff216ba726cb151c970ec46da8c2d1bc318743c0881c9b6b187c1d988208baf15bc2eb8db50ad21a0430f8de09c93233c43b4e4799de15a461643b1876239163c1881e9c870ec440f4e418ef2207a71fc49116dd38f62f58da89c331ac410686e29c1f11842958488830306040728a23075e383c56c8e1906b229ac4248ad71c7a34ac5624e3d9446383c4008ad89c1f0d847074e3b90de21da2b6c56d0a4a1f426fdc4931c71379e3528acc926f0afc12341dd83ba24da686cb27116a0ebc1818de697eb0b8c3ec40e581ca06045fa882d07b2296442483af103e34345464de79692379c6fd4e398b1e16ba719c023004a0c8a703cdab138d35be04f8d6e9bf70e4c0f582729bd70ebc6128d4f103e18743c38c2c9bc3069c5884d9b8a9e162a5fac80301c919be719861081cb03943378a8e90a7223c064466f81ca2884337834715720d7c6fd466f951e2ae43378a2081cb039450b83611c0d03960728361142203940c08853083e0d846cd8363069635cc1a1882f07d20fac1e889eb1b3e284c2e58de081cb2fd4072882c97eb19bc5fa8dea8cdf2fd43374e37910e09ca71acad10d4e2b0a3b8c56b0ee21f42719c1990c2d38c60d98879113d38be11583389c5b059405e80d09c57177c2df4d87807200cc6c3897e9c53084c5cf4e2781920c821d6c3030759388e7118e270a3e2c3a1d6c3ad19bd389e71187d10a4e2c3a61cc303075a30e2712c3b1103e0a5c1c74e2387d60fa45764e218ac6125c26941f18f0e07c270fc521162138761d481b10849369e6e58b1519a6226c2908da69c2f172c5504181830228540c08a831006385c1b081811559385e0c08a1503022a0c1d78dbf0ddf201455241818dde288c5488e1d06c2385a059c181016604e270ec6ef1c31386e4018a909c33383c5114e1790062b6270ac18702fa044a267c563092e133a709c18b0c6a2bb2708c6a50dfa1b126f3c1831bcd383e54883af1b7e38364028ac48ddf1bbc7068a168757309440f8527075623e40aa83909c1b2a14703836110062ae2705c303075e309440f8527075638265da88f98c42219c47c4e07950a0ebc6df8e03900a2ac26ffc5270c4223ec1d5805e8ddf1bbc4164df18026241a6cdcd7306c6366c4f54dd980262482337c66f1be237644ad8b9d970a24aa337cdf1105e309431986370cde19cc6ec8b9d127e36ac4914d899b1203226f5c9c312762a3c1b08dd986060ebc6128d4f072220bc30e863d1bcd1bbe3778a111bb2200c51045698c3a15a26ecc3e714120f44072834306c627ac6ec83e707b20fa41f58de194220ebc612881f0c3a353c50489eb1b3625bc49389af1bc22c3c3c388051431366e31986371b56284a072c3e7141225bc4d783d907d20fac1e883af1b3617646128d4f103e1874072882a9b3728344b78927135e27ac1b78d9b1bb3172c6ec4d9b875e30946a7881f199e18741508cd28ddf37fc4018deb06be0d0c1ec83e7138a28ac52c89f50dde2a0470185c71b36206469186f50e7e1cbc0f98a8d15121dec5a24e05815616442d84cd3961e334c5764e038c6e0f644e1893b1bee0fa41f583af184a353c40f861d1c062c3c6f04e038f0e348a6ffcdeb06be0d846ff4e01800a03226ffca8f07ce37ee51d8a051bf620aa6fec5630d0137ee31986371b562a7a6f5cbf51bd637e640189c29aef200c6914cd38c76372c5b8861d1aee1a0249bc75504e5224e0118021126e0442072c3e907ce0fac181863b0c6e19cc43c8aed173a22644498b0f052e0e4c09c80e519a537ae1818b5b1bd637de40189829beb120c36c4df381e204ba5facbf51be30ebc4e18dbf1bdf20144e94bf586062d6c5fa8c251bd600d401989a30bb2044c6f6c673105537ae612861d1a9e0fa41f583ab161e378e5d68aec97eb0ebc5fa8de313ea36fc40289fc97eb0c0c31b8deb16b62fd26f5c039006a268c2e585b497eb1694612861d1a9e37ac56d85cb100a2fd26f5c63707b20fa41f58dea9bc70ebc6f18a811b7e201454b4de387b20f9c1e88ded1bc625ec6d089729bdb24cc6d0892a9bc730946f1866f1055379e18183ab063e219c05688990271378e1f383af1bce0fac1f483d91a9e309430e8de31bd737841d58b0e9bd32a3c4028ac29bcf28ac6df88051465379600280070b25378644e8de115d9378e1f483eb0c6618ec6d58aed151e36dc5874de196e206cc3404ddf8bda36a26eec73f1031376e31f882a9bb3367c5094dcb8c76372a6ebc6ab0d52216a072c0b301c91bbe1be85ed10322c6407885bf0b820cec19e86570dde) (ReplayFast.packedGroup 6 0x25244b685a30bbe31544a04f33805e00a42c285e309ed3c7e22e8961125a3c7c007800d001600746418f229e3f003c006800b12da3c7c007800d0016208440e8eb107821e14782c7731e0a2452798c37d1d513cbe2e38f2d805e00ac007800d0016186c795c5a312d939a61d68e689e53200c4b64ea9805600a47544f2788ba25844988aff12593c9622a84fa9e430ebc6954f19850a025278ac42d0d393bbe07185b088bb003c006800b1e2a101c048845d12e2198c41c8843003a3bbc3da8901001e00340058f19184a240c78ec14b0f2a186278cc091001e0034005861b0c2a25b40ca89910b8a177c25e4eef801e01ac78c445d925a3c5478e845c9dc3197c3084833829618523cac76707451176007800d00163b8449084070f2a249422e8eef107111760dd85a506960c042038829005600a4007800d0016211442188331292266400e8f210b6216bc06b80e1025206841bc890708ba240c0a5890088bb247c48b801f075e333c3ff8e4b03d61172790c1bb06960c040bc841f005600a4007800d001618d44808f2101ae04a40d083790296241c4988981129a20144b64f21923e245c00f8e9d1e420cba3cac00f001a002c770892106960c0420381791052107c48f8917003e174c06f8e9d065e1e5441c88451086252400e8c610c6a3c8643c8b15118a392c1f947958c661e52770c407001e0034005883f1dc13c764968f1502f23bbc2038091001e0034005883910860074790890d1e3a3c8e78d894c9e43003c03587b51e3325542898f189e3f20144a64f1d8dee1ff448b800f001a007c0058845107e2524490877b0696320c3e8861f1d621f4c5908d6e9e2b3c5478dc80512793c564968f1b0f6610143e082cd05ae003c3de806b0126144c4aa800b001a2434356801d129a1db44a6800f0016003400e8f15106625b4401801d121a253437b8029005a2cb4494826504c21d1c1bc8c83100e186c4c885ef00ce072c697844a9e3702543d8855f0ab21eec4aa800f001a002c00e8f199e26308a78bc3fd10713c566418f13801e0034005861b0c222402788c2cd05f92d7e1f58b5e9e1f17ac2df4f0d8f820252785c56f0d053c2611283ff067d3c1e6968aec9e0b247c007800d003e002c3d1882d105624341f68ead0df22f02781c00b001a003c4804ee19dc220e2780c573035a1a0a77fc00f001a002c77ec62312013bee0e3844c9de700a40168ef29df31c4c0f986c29def035c0d181289deb068c2124ef385f209aa778c7b30f620252777c00f001a002c7704eed8d521aac42c4eeb921a32d44834df3805600a46f94ee79dce0072774c72f12a13b9e262890c9dcb04cc097818f03993b8e017802900d6366e2798d9b09ed3b8632f89009dbf0ff441f88389dbb1dec00e4edb832a185276cc5570c2d3b5e0158029037603b40944417832e105a344c1cf03921a240c888389dab064c0e64ed38f0e0eec4134ca583ea32923c8c7930f2201ca768c2130d5e0cc4070885e8f3f01bc036879e9d9f1cfc27b4ecd893e12845784ecb8b0a13d2764c45f09813b1e2c286a28b9b173431a8cf09d8b0e7415483a29d87063434d42c1858207641384ec185c21c643eb4ebf877a06ac2144ebd8a3e23e272ec81f103a0ef41dd851f1cb93aee3fd831c9d7310341cd4eb78a2e11b275ac9d1002600444a24eb38c2a18640ba852d00e53ac61df8787103d3abe35583050ffd131635286f7098a1b82756c0391d5d1316415854b098a00e44168ead03161bdc352877b1cda1f4458a886911ce2374360854b08a6147425186370ae13abe5878ea2898b1bdc352877b0fa213143604ead858a2ef2755c7ff065e0cb435780d901b62c92753c84517453a960ca80fa9d47152c750c18b15d93a7619782c50661124e2c784930b653a0e0628307063d399639e8e0b809a13ca6ffcad317222b32618c61b0c661a62029c3af0302014c6ff8c311c163a0c7504e0b98622b0c1af89809863382c6184dff9bfe39fa719c013002a00f26ffce9d18630d8461283ad06060ebc719881f0cda30c42f989c31bfd30c661283af103e0d841d683031c6619b44d58dfe80a73a3c0c0838b1cca0f2442683af07ce0f446188ea31d4a36fc0298a3a9d4b3a8c7478181071639941e4884d18620ebc1f383d11466014e75280531d413a967518e0b03013a8e7518e8f03020e2c73283c9109a0f9c1e88ea5180620147534ea9838e04ca753c3c9145627d41b781c7089a04cc157817107993a96747818107160f244268585100a28ac4fa836f038e113435182af02ea0f32751ce9d03013a8650289fd1b7f0d846df4e9d875e19b41af8805138624ec612881f187237fa734c52711f139961d783d91cca395452c8dbf100a2982732c3af07b20f9c1e88e8f030221347348e651c170ebc181866d06be260471989d31c1539a642683e707a219b4402893b1d3a39a2732ce651b7e0d0c1b08449038e2812734ce6914553a7e2ed85d1153d3a761af89c31c153a6e04f809909aa26fa029c1c706de113415783cd02ea05c435181330b0a014a74cc5830d4539965308a331cca27f274bc2f708953a5605d80d09b87176c6e14e8f9a1a3a3a749c1d5052609ca748c70b1431075e0eb81f69d1f287c1d7881f0ef62864743c805142134367438d0c9d1b1c3c7444e879d0e200c5464e8b8cda))) (q (ReplayFast.packedGroup 6 0x24940158029078e04ac40a8128876f01a403381cd032230da105c00b001e00340d489031c3e3104492810900d2019c015802904160edc1e883c71dea04aa1e3c1091e8e25040348067079e3c8a1dbc92d1c3e31044928301021224d41a28067005600a419780d7078e04aa105c20b12790ed6207839a847b0ed418e82990845082e4968109126a3d1c4a08e1f1292003c006800b1242172c1a28f2b18822494180891f122e17dc49c823d07b6082c1db80050b22038419885b10b6618d424d8f31193d0ede2e5891f122e0edc4368e1315da011c2b184971bfa3884267867d0b5e108438885230b1e2244468846e876f247c48b888d084237f468883b6884306bc21080c9063d0ede44683b701923bde1dc831e876f016c1db831f0852057c78582e48417042449a892d0016003c006823d07b63d1c4a08e1f129224842e58f2b1882249448f8917005600a411d83830416384c57684971bfa3bdc2da420b821208ec1c1800b001e00340d48903047a0f4470f8c41124a01a4033802b0052082c06b81291deb073461bc18d1e81082e005800f001a08f41e8892d1e8e250470f89491242172c0848935068a0c0448b801f0662124c109820b12a2216c2c885b10c6621c641c82418f56215211ec92d1c3e2524007800d001624840848935068a3104492830100ce00ac014832f01ae090411e823b070604a41e3c1a3039a06440c68c3684830edc0d78424847b042449a83b91e8e25044968301021224d41a28e1f1292172c19780e1065a3cac620891f122e0c7c1208422835324b47a389411c3e252462089250602042449a8345123e245c007800d00160f4c1d3896d078e171c2fb8939084a06bc0d48ccf063e2e7c1978423015608f4120c241164203244458891162a21c40238e20878f0424034806707160f1c49a83a7125a0f4c7a3894118823bd44924f1f8f4a215261bc109126a24b41a2800f001a002c2128c37074a3c7a76ac067005600a42f0812b1daa16fa7a3cc41124a042449a802f0056003c006800b12da17847a2c5a31e87186c6074f41879e0e7279fc28507453cde45281f69e6b152c3704f0d8f7e3c32798c8ab04353cbe16c841a962f0a1458b4f2d8c361a7277ac345005600a47918ef50255083e107832c9c3f387c49e4f2b86020d141ee80e3065d090616d8209005200b437a824104ca24a2793c63f092e16ba61bc34507a630da791c92d0b4a0c040848935068a003c006800b01ae040c0ca832f03360f4c78fc39d12053c66354885e9c3f3104492800f001a002c2f98efd13213106007800d00163ba44908c411292387c30d896d1da625042e9892d1882252470f861b0016003c0068109126a0d141808ee9124225b4769894101be0ee4741831d176a0cbc74e833107ba074c30d8ed31282247c48b802f0056007c2d188050bde253449c81f50e22124c42d885f15da21dc24b8f369da700bc01585dd0b45387e49e8c411292003c006800b125a0c040848935068a247c48b802f0056007c48086230b460ee42e385ef0bba201449c8941129a037c4138ed3063a3a0c5da833109261e140e98b089883003c006800b1dd224844968109126a06c41808345123e245c0348067003e0ee45da83cf063a1d8c4b68c4107a20f4c1ed83dd12060e6c1ce8e1f0c3a2404587814b100a2bb478c8d649c3f06c42ec891f122e007c63188270d06151470f4dfd8c6a37f2774c80312790426006800b001e0424794895c9dc70df4007800d001617fc7988ddd003a3b8c2628ee89bbb21246ee445d8ee6339a09bcd8d103d0426496845d12c23c9c007800d0016042448381371e453c161ce8615074a04ee30d8820826f07cc389834b06020e2c20f891f003e3ac4190831d078222145878c2d10ee22e444a88cf1bda04ec06281371e6a1fe477c86c50ef6115c2368d5b16420b9a6f6c3ef065e062441748858f0a36f443ec523103904ee0f9813b06963ac4180831d078220743c28c8312b2003c006800b1e0904ee492834b03e60c04389831d07820e941908eb1083e247c48b802b0052003c006801f00163cbc40d8ef91b7a1a9c35586a912da148c48a8859161e02ac1978e9d07a2334c576839b073a252429f8285038e17cc04a819502550426496834b10123c9c1c5845d12c2107c48f8917005e00ac007800d003e002c78f861b1e5624e479689490c3a187c2ea896d100a168c4a687111d622f246168895027604244928cd30bc20fb45ca89408213247c4a4861f003e1874006800b001e25b4402894d1d62017c43b8c2d161e186c017802b0b4624e408286050b4a3cd40848005000e21f2084c301123e245c00f88850162217c22b845b099a13442b181091e7d22163fc8301063e206c3608469110a03646f6810e9e6b0c0448b801f0ffe3abc354885901b2031405c4f2d9e3e11744b0892d1e5a3cd47914f198a7e3c6279acf3512793cfe74e8aec9e6b3cac49c871106960c04014800f001a002c01685dd0be6250448780df1e6a0cc44ac820905f209943968d1f12193cf61df8e449e6b0c041a58bb50ef63ac479a4f3b87de036c1974f3788d6147c2664f358e2e247c48b801f105620b43e8818b07da15942b58b109e57186c79a8f371e553ce61bc8ea89e5700bc015800f001a002c7954f378bde24f279ac61b005e00ac007800d0016) (q (ReplayFast.packedGroup 6 0xac20f8b130212003c006800b0bea3b8c490893112060fdc19c8209177a387c4a445f58f9e0914015841f16263c6c4a68109001e0034005893112060fdc5dc8339041217d4490871303e62ef4121894905b63ccc42680fd037e11325decf1b129a1c4c48f801f03e622147588d4f04862c9c45d82e712bb0afc41645f59bba17d449e49319e3625345898980805b3c6c4a681090052003c006800b005a099c7798229041200745de890c848b091449e4569829e1852122c245001e00340058ee900560424033856918f224c41e883f70802100c0a78961105e18cc48085950c2924c663c85dd12520424033833b067203e42dc81cb12ba003c006800b1be624c44804df3889211143f9884e92bb04244ae833898f30034005800f0212264430d8c2512060fdc5dc833901f2002c4c8861b00ce20841d2839d0736054430582cf0b7a157404a49299be604222b4c02b021215a406b8ef5067515a6015892902123b5c007800d00163ba44a08245127215a44b0840306722404007800d0016248449c8c79021218cc32e8bcd012a08c44a84c798212100c4aecf1b1e1915a6249810516263c6c4a6891f122e003c006801f00162404758895d132217cc4a486371a9e16c4723856910ce1ff42c88859112207b4713495d8c4631544a44931801600340078f1b129a0e946248821122a186c308850d05ae0252494c00f001a002c4a0802b0212243c494895d01fa31e419b819512623c144804f0d9072210c3768746926324c4007800d00162404710ce790c2925765898f1b129a00ac084891f003e2ee419d893107a2100c61c8961172a3ac41d788211c422682494c10900160ce419e840101f9091612284c79dd22572122c9391e3625340848029001e0034005802d0e220914494826704520824684890c848b24e47868b131e362534388802b03e63cc41228f2b0d85091678d894d03e609143b98954848b002c007800d1e36253449c871102121e8c4868f470672082459d84c704893d1e08483ff08023ce63d380949e573c6c4a6800f001a002c3528f2a9be717846f94f319e3625340f9800f001a002c3628e111e571a9c4a88f238f462452786cf1b129a003c006800b003a1dec7864f1388d21aa43624f11860a2162786c00f001a002c78d894d0e222c4c4b681f3047600ac3648b450d8611a423589510ff61aac18e832102ba0e94006800b001e007478d894d0212247c48b8069003e0ebc7588c83120630b430d83f7177221644c88339018a08c449282fd023e11126fec1090816102404a4bcf90d6011a0d5cc79107100ae49e8803179e19b4007800b001a2484015890f1e36253449a8b13123e007c1dc8dfd07a210940d58c0f15f63ac4710c78511f137f6007800d0016243c3368f1b129a042448f801f181e2bec758878511f2362c59a4bcf801e002c00689210056243c49a8949036237f4589810907722f3c2124dfd9292003c005800d0056243c49a8dfd07a20ee43b14dfd8212002c007800d0056331c4b880f9121e2e6e006800b001e24d40348067079e24041dc89491e362534007800d001631243b189151736240c1cd8285012a143432b8f13181d2e6e033800b07160f645c7814f12c2186c5cd4cc7801a002c007806900ce169407e8c790336065448083cf0c2a0e7430d8c25126100ae78d894d001a002c0078935021200ac0148cc712a238842f985e112922504786812901da24041dc8c49122a3c4419c82311bfa0252788cf1b129a2c4c0848029001e0034005802d07a20cdc21182db04c2241c4be8903172a10344b04f0d8212019c08f81cd03220cea710c00d0016003c033802b00523882663c00d0016003c033802b0052331c710c133025e26440c78efd0399331e78d894d0d4a1be42fb85e112722dec4a04b13801e0034005896d10062484710800f001a002c4b6880312420d0c1b1892506c224a478d894d005200b4791890d0df21a946638f1104c208243728b130bee178449c849b12812c4e78d894d001e0034005896d10062484791890d0df20d0c1b089290d4a00a40168363124a331c788826104121b942488f0d12920424017802b026637cc4c881a31282186c24d868316262442788c02b00520be42218f1102653c8e1a1800f001a002c4b6880312420d8449481091dea340a663c00f001a002c4b6880312420d0c1b1892506c224a478d894d005200b437c86a51e4617dc2f08f111272250417c849b198e0982791c00b001e00344b6880312420d0c1b0892906c624947868949021200ac01481331be626440d189410c3619fc319863717e62582788c00f001a002c4908f1b129a1a9437c86db005200b42fb85e112721d1c4a0849b198e099a786c5f31e713c2e0068f0d10293bc60848ed708060cec41f80691032047c2268ef11e213bd608483d1080620b44b04ea981e2179c2e04e2186ba24d270fc5fb1d5137f628688210c3634462af8610988305f40bf882e986f1f8441c4bd986de24b60788bb891a303c42f38ba685ab0b5411a481585ae08d22b1c36f038e1112267c2090681125e11a834088430ce41a080f107110f1e16283c683b7076c0e9831c878f0af421141a98a8615d2084cf471282387c4a481a912c2042449a8bd912590ede170820b8ade1f5a0d4c1091c3e002c007800d0352240c10583b71882) (ReplayFast.packedGroup 6 0xf045bf83249deb259404b891d10ee30b442f8887060a09d40ef4ef38c8a337272dce5b0ae53bc62e78c129dd3053430b4c938ee6324a773c0a501463082640c301060632044da4ed79dae2712771c133026202ec0814ed79dae27343118ed49db30d846344ed79056029c05186330c6e1a6c4e84b6196c21b9a76acc5513a13b4e36287fb06413ace27a8ec909ed3a865c5869a9c7315742324e338eda1d5a2d5c7fd0b55389e5128cc5149d0b5619e82d50675387e1438768876720744108781076630b26fec65b029218526e4c53b02ea01ca6bcc5850bde1a62626c785189935261d783bf07e222bc6164d3d880e20e2663c9b50026004400a89669967208463cc67308491a8e2c2884d0d452ef601380250d91242602f89090f112e6e35e8eba96273b6430a490f935a004c00a8011121d2c26180834506592bbe2298e388017002c7594991801638ca3c8c00b0f2125860058dc88117002c0454959801632ca044c00b011100f6005803c811b002c046403f801600fa4aac00b1a79010600580408f37002c3cd495180162bba039c00b00e525360ba8169073d25263ff881d1a9e35224a0c7330de524f62fb812a927302ac42c493582ce053a494c28f057124960b5844a923f05bc0e54917869631f2387c5451d411bb632085b387c620c2267c5b30a9616c2084c2110dc502560f48d7880d30db41fb8d028057002c01f803d06020c0c4b38ccd120500a60f683050641007e1b6833e801f03e419d400d8e822062005c01f0b8e003c006800b12da264477e8109001e00340058949100624844cc85d9124a24a4078836f1da9007e78d894d0212003c006800b0052007c492837706e62484483802b12aa019e353802f8ee63be2015c00b001e003478d894d021200a400f892506e6241c0f9836f126a0ddc4908c33120600ac4a8802f0f6e37f2017c00b001e003478d894d021200a400f892506e6241c0f9836f126a0ddc4908c33120600ac4a8806900ce3c0c3db87b9012a052c7a0402d8f0e0eec40f401f805a00bc00f4245832a03f206ec7df0d3d00be0158951005e2bea00fcb13001e00340058029021225a478d894d06da241c0f980dd0642031c062800f001a002c4b4800f001a002c014810906e2248478d894d06da241c38981f30056254448f8917003e00bc36186ab0d522214584402f8016003c0068f1b005e253206ec00f001a002c014810912d20dc44908f1b129a0db4483871303e600ac4a887fb0d8600be3bd87731e462562015c93d001e0034005890101ba2524007800d00160424014802f06e6243c015893507721d8c1e88245099e2504663800f001600340148109005e3c6c4a6837512421be435285f1986a0d02267c93512920ee43b183d102122e6c2ef80f90cb616fa122c02b126a0034005800f021200a401780dd12920dcc48783b90ec60f4436d82451736024407c865b098f12f42e24245927200ac49a800d0016003c0848029005e03744a48373121e3c6c4a6837512420ee43b183d11282331c24d84cf1675037678d894d001e00340058109005200bc1ba89210df21a9477f8ed3132225042f78b7b127100be007800d001625b4401800b001e00340178949120e00ac49a8b131e36253448f801f01ba04140f98b0707721e143c38325063a353c1838d8881bb0e24014402f801e00340058901005600a449e8623132217c42f983888057002c007800d005204241b689071e3625341b889210d4a3be40178961098a1dcc4ac89150f520424005800f001a00a41b689071e362534589898112060fdc01589710db608d406e81ab81f20d0206ec1090016003c006802906da241c78d894d06e224843528ef90ee624540178961098a3ce44ac406b8c7a20aa017cf1b129a003c006800b0ef61dcc4ac87a5122900ae78d894d001e0034005802902120dc449086a506da241c77c836f0b4a00ac4b089010212100c78d894d001e0034005802f0cbe20e44218edc805f0424201800b01fa3c2c1a0402b9e362534007800d001600a408483711242107c1b7890f06da241c0f986a516263be46ed802f1c22149448f801f005600b406e8c41179a16d4087849f08da031c724402f805204241b8836d083e18fc320802b9e362534007800d0016248435289070df20424193891f122e00ac371882d04222f52016cf1b1d622532015c829001e0034005890700a620b2014c02b0212003c006800b048a00b44b0840306760ce426381ab12421bb40148839033a3c2a014c2091e3625340178029001e0034035800b108621145de890d046a2cec04984910e1d2ef6017802900d61bc43df870f8b1613c2376c02b021200b44b08403001a091426381ab06721bb44ac872b10291bb6084840306723c6c3e786ed0e9106ae006810908060ce40d5872f102906ae41f810908060cec0058ef1103217a40d544c79e362534007800b001a00ac084802d12c2100c681890d048a131c00e86f70d4a30d419c44c78e863bca016cf1b129a0914015800f001a002c263802d0e861ccc77345f5898a0072263c4c7001e003400589071e3625342fa801d0e1e1dec12284c3123e007c641881f02c23ac44428ef91b7a017c354893191aa11b22fac00f001a002c483824500562c4c78d894d021217d4395898112060fdc40a83388beb1f3c78d894d048a))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbe38e8d5a83e31bf40f8470f813e1c3a586c0391d452bc61b68f0888ab115475b41dd852e07721d9c55507652ba605f8ea493d313cc2a784f693cb01840098011002a24324f0c0610026004400a8968848b02fc12249d9944208a456549d180c22ec24b0c01312c101860308b0c939b0f9c5cf49c9868a31f24e2c3a5122d270618e8325060e03224dec0c5064126e64ae87d6936b1c045cc471b8e3630f24d8cb0f0e1d26b625d8ae892cb21ac0248246923b088419c45cd802e034a2b6c77b160d132e307839c812f2c54032c4a10b99018603289e100c227a46498096814f109421482bf05c9025e4f089a1103e26e41d283b9137a210c773406580ca2764352877b0dee1b0405389d1099615b405389d100ca276437b8d4f1d621a943bd86c1012e2474456c05f11aa1b84229846c89971dec05389d10dee30f20e9c4031a01029635581d2814715bc73840a188063022041c3b90849019603089e90f6a30a2031c70b194d01860418bff13ca018404b891d00ca26b41b18063136207cc05087f90ffa3be4362831d06420a8c2928457018e017c59388d5117611b43bd80451cbe356a050c0a113b2018c4d88bff13ca028c3fd8ef90ef632bc4f040a3923a025c5ff89e5014e274403289ad06c63ac46a780631362221443b8eaf03e6259419087ff018a3c62050c0a100c626c458381f31c22149435280a713a2259404b891d1a9e3ac475787ff185a0c1c42c84530dc1028603189b1160e07cc5ff89e51c22149403289ad06c61a9408480a7105206043fe8457063a0c8415180c7018a1dcc77a4063814e27444b28097123a028c5af84cb00c637ac4ee8b1480c7028c4ec806315fe26d2031c061137a029c4e88bff13ca028c2658b5f060601944d683630d6e259405280a1012e018c48e836d181a313c39981e9040a27041908f1303a239ac0628af08997029c5d689d08147029c4e889b9175a2ffc4f280a713a201944d685d906c63ac46a7823b00c226f44b28097123a028c4e6878500be2c9c58788ed115a27244da836d07ee271468183a513b22e6c4ee8aed034e18f4340882f0ae6385426584c90d8a1b940f6821893bb20b41628d0893930d8c4b280971391273605389d11a9e0d8c4b28097123a207c40e83a50c3a271458789b513930c044e440a397fe279405389d106c63ac46a78061137a20a44b280a50146025c48e87cf0ef6320c427881f0c3a0e9458789c5089626d464089c99e763c1a4e2c0a501460db41fb844480cb271403285e11392029c76a4065939a04145ff89e5014e274403089bd12ca028c0508097123a3b5c4e4806518de31b44da830113ba0de44d881f3122e0c84061815d0b4604ac23380d70d923a741978eb110360fbc6d349cd97fe279403089bd014e274405180a10b8e172c4e689c5139231bc63689b5060227741bc89b103e60c8406185a308ce1b24708877b0ee6276465689e093bb029405180a1026204cc06b8d59190a0cba125c301049516ce00c80d087770a74151842884db149c2908682810f0a6c17240858c7a16ca041cbff13ca1be438589d919822782030c0a713a23154415882d07b226e41e88065083e021404180870c66337430a861109f201841cd826d165e277428783ba80c3018c03083ce982f1a9437e8b2c91ef084c584468784d609a40f082048777020c03083bb002e0a1c0a743bb810a018c47b814d05110ece23184bc83a7074c36140a7938a0ecc4e085ef1916028c0538c170d350ece1d983bb13721a1c65489e893ab056c21243bb877627a4343c9d518310eee4e28c871916271405380a3077627242ee8ea08777306441483b3083e202442887cf191627143368965012e021404180871dae173c2f98687135a0d9c415882d0dda18fc1e883e11e9a2c5466e88e1116e184458f8c8907762084293862100b63afc0af815b17f60b921ddc097123a0e941de83bb07362c3c3bb8f0d13b932266458c190d0e2c7c308882d07a2207c1d28f2b1e1a0e6a4eac84113c20ecc4e2880515fa275260ac15f11f10ece60c8c8b010a020c04389bd108a27a41d985c71e350ece60c89bd108a27a464589c5010a020c04383b31392177478d43b3983226f442289e9105a27140418085010e30644de884513d2305466e86410c7e212c4f28ed70be626b4343884d13c21c5c645866d12ca025c1e883b31372184430a8c8901be0d5c696849315da238471189dd18461dbc3b8881f02c21882711c14d12ca247428788f703a20a1c42d839b074a3a0a644cc19137a21144f4884d13c22714711895d19121f4a711c965012e2f521d9c9c513d227844b28097123a0fa41d88b150766388c0b08c89103d30564de8c19108a30527aac017029d306605380a3191630627a9c82f030e16c27a8c3bb103e0a74214433386a20cca16fc78305be1f4a7a7c1e507453d061a783011e8139161dd8e449e9b259404b83e107c62bb27a5c3e110593c6e78d8cdc9e1b143c7864f498752207a7a3c5450fa13d061ef8b1c9e73143c3084f3380960452798c72715cd3cae4ee882d19520f444dc839b04da1d6c791c4f90c213c6e05380a30d36191476b89c89e1b0a1c47b4f0b834e19fa781c29d08453bfe1a08257067531ce0a683a0939b273403285cb18e53bf63b986c29deb247404b887712ca3bd4106885e96ff) (q (ReplayFast.packedGroup 6 0x18dc55b50058866200480250119592126c53d50058866006c24683cb091601c439787452009335666a8abf0d5a2af2802ce1f0c2e0e64103809303ce08dc1fb900888671b3c805801b1626407c27f860f0a9a122427390110d321a6c2199004a023402c5898399072a407c2aa860f003613fc244814500e6139c2de850d08ce40743999010a02f2a7c31b8ab8a0230f4437a901918021bd468b90110c6e405c50b81f31561407e80584671c3e406c308501d8e9207e415c825303cd406e31983d10dea406256ecadd1585385e55d8e1715b140664178d16a02f345c36490158c6e2ac2809ca8715162a346228a8ea0232a7c54b8a9d188a2a6a807c301065940361808b1aa017197459550099802401e57d8a58a00b202c42850038d9e1232755c34306960cf46634db99d561ffc1f68db88beb17d44855001833606541d14fff832a02fc0814ffd80de01c41e64ffb909a2e7a7fcc6f91a113f2e0098fca9d33213474c4ff787fe11327fac2f90e5a09a27f9cb1310ea185a7f8c7a70f5236925f7c58517dd3fbe2de85bf097203bc6d242dd9a9e3cf416e42a983320e8c12782a905153fb650b8719156d3fae078836f067d3fa61d786949fcf177c6534fe580a209827f1c8bb014d3f860d883b915fa029a7efc2ed04c13f76076833e9fb712dc02041ab882a06aa7e6cfc91f993f6664086f29faf1c9c3794fd586da2e227e9c3f707393f46114836d0e5a3f3e6448d009f9b067c2af82d91f97004400a89189f93157c0cf8fc785b2004a7e2c7b90f6e36927e1c7ad0f5e36927e0c8a510ed3efe28782889f7b12dc25c801100813eee00a8011002625c27dcc7b11901373e42a883893232e3c1c8861b1b9d13563d987b1132106a626881a909a93ede53a8c4914f13ed61b48045022132ae1b48caa9f67104c19c4fb1980604c27afc64b1ebd3ebe16482fc9f5b0dec223844905e605bc0394fab86de2ee27d4c7b30f6236923f9c7f30fda0ae27d3c6150c2205147d2c50700e53cb61dc8425181e068c7964fa386ee0dd40274fa194020d9c5324f9f8e321f426cacd950de53e765508809105a2bfc1e88a2d1812014c5094f9b809e13ba7bdc3d31ef50a0e14180129f3308bc110874e9f2f1fc434e4f95878a0f0c0394f9387ee0ce2781c2a31e053e4613d839a9f1f1e9c3d480109b93372450c87071579372637c8713143501860308dc880170184005499180c226423c8c0610f21004e030801280230184008401580c200523cdc0610f3525460308950968701845a14b3f80c22cfa582c0611609013e030804e80a30184028488180c22202039c06100e53e36030839b073a09fc0a280729f171be40fa8b4505460c727c4c6a50df21b027c3c0610c5618a40394c9d8b9e327277ec6a71df93e1615982049f070dcc6cf4dd980c200546ec4cd780c2197432f8cd69f0332041a04f7f95ae0f7c5334f7d9462084c5594f7b86a20f1a7bcc69d0d4214cc2c44f7780c2193c5d18411110216f27bac0610e5e13c427685ff009d03763ee80dc9be3018400a8df09913018419e8c890de53dce2ac861916d218447b8c1691e993dbe2078bc6849f067c1274f6d85ae08ca7b5c019002e123403882049ed30184316862f00e53d9e2e48c129ecb18a430b42898ed20b4c1444f6380c2004c0088015120532861a88ca09ec3084c38486e4801b0dec424800c8a17006c285828a9ebf018428380730c4e3d7609f861496a31ccc5a84f5b81ee0d027acc1fb1a953d5e04780930976006407e4f4d832a37aa795c3d1170d2f960788be49e3719346534c858e86321271bc19f032e18525cfc1c70d410f1e1d48309171e3d241d88b9f07220e3c29381550ede30b41e381d91c6d39de73b8c2c96471d0c3fb44358336030217dc08f00da0bec1fd843516453c6607380889e1b204440586989e13052467b80889e0f0dc40ce819f06753bd61128c089dcf17a41d94ed781ea05240604ed58ab627422dbc641105e061c2db4ecd80c21cfc2c285f91bba1a641be837b009e3b3c27a845f11413afe24d8eb78df62f02752c52d0a253a8e5288a4b141615b45264ea1949607cc5054e5f8c3218440b4814e9c6713b423184c09c4701b43184d5b8b7a16fc6d88da71ab6118c2aa883f106a388c04781950f8e18543b3861b074620744008c251c6329443bd8a4a9c4736943de82d30a2601bc038852d079e18541cd8deb817e053a6d8c061191220e26d3c8031505369603080111321325e3528c969ab701842df880b107e200c4008d071ab218643088195017e05a430d871f0c62053c29d8da509ee12b42548d5b13213696030883f100620046d28abd15622b0453a8ce9157e387c3de855d002a242a6d2ca8d0ef6326452c4d5b8076103c140839a9ab3352430c861102d214cc3184d498a9a14a42c54d078796186430881690a6e18c2660c225067132be0b883ce995b0b643e34ca7895a16f2652c4f309ea14c42464c8b907a322c5d14c9399d22afa645c0610bca193c2df85bd1913066c4404c87809a09aa642c04d04d1320616b896098fb03e42df496180c22582636c3b918d91f163a98d068eeb1dd465247c38f86024c3e24c6d87823522029c23b00a5313e3868c3c98531c1c5964c1980723b32072c82901c9303601b8da497ff026c7184bb1929e36c25cdc6a71c65) (ReplayFast.packedGroup 6 0x1fce6e687f2a1af09f43b447f38fe6435c853874300de01c429590c30c2e347400b8288a1af435c3f9839521b61cac87187e121be18cc32590e0a1bf136c27385bd219a437a871c7a91f1e1e9c6408ff1002637c44f2890b0682305e60b8cc6a1c306044158a54a1bf06045228a4921bb315452a50db8f461d3286cc3af1b7d435e3d287f2a1ab0854869c8591c8d43461f38a2aa16b27dc2e789f28fe71fcc85a90cf8c66119c37a882b1a2d40f652085d514911fce85a87f321861d0c81e884d2172433627384e30d3143165198a371ac233923f9d0c52172184430a90c310ea14ac2a683cb09ce1d0c04880931af21a6c0b183c900e6053c00b8203051e1fca865c5dd174d432652583d914c1431e0a48010a18b430c3a190b5207b1bd481e50c39c1e122429b8610a183293c1ec8a64a17f1ecc85ec65d0cbe117285dc011029d42e631188a0a16f25846d28340a16b0e5461b865d0cbe119c37a87b308b942ce18190b1875e0e4a635ca4b18d62982857ca8b0f8a2a1a856c7b3002142ae51b8ce11ad142761e98a60a03741344108c1f19c1373629b859b09190e563678394883b29943b78a66872b373484e901b083a186c1ca8b86a03711843b482d9073218640cf9086a027119c809500b881e197400a4395872a166c20e4b0b869628ca3f2c27f0ed10e5620e8537091e1cac6e6909d08c242ac1e884670dea406c68386190c4e0e641ca807316161f940f4900a8fcb1f9415c501b9b9a42748558467033e406c16c87a7002942ae207841121531ec400a509d883a166c84e4c91958a324456b50a78e721d0c244501f947a0c0480f50a58ed21434851c82d1f9541a60099068a143220484fc6590b79427620e86cf1141426e16c827f0ed214343e550998336369284bc387089d425651b876f147137363678dcca0ef41dc5505093984a294a58dc355163510ce00c850f086542463138072a0e73094839881ca11f20b4548508d8302290a216c42d085e1a82845c1e7011542265218e8f15212e7e4228b9e9b9b10746e682d9033e166c45090878abe00526e6c41d0b363732842c6a5192141365258b8f14c140f60c08a4f14963a8477e445d802a004c22e4dcd8796228400c8433886618625c3cc01103910ce0b48197029d10763679087209a38dc20e908505b2155c81e843307a2373423a8b869b9b383c6e65087906e421620e903d08663ce458f890b210a32fc48c5085886640f420e8b1f0dea3ce40458e37011a1ed44f286a508ce1e94648801ca09b107481e83cb1b9b1da41cc8616883b1b3c20e498d84aa004220ec2d9207a263471b8dcd0b321074826855f0021107620e84190c2214344e88f631b4a3f2c19e836d1e2a0392826c633086640f44c68e371b9a0f448268475105e2462826ce0f0c2e053c03682889b9b0b64219903d1c6e0f445818f63002a004401583af106e37327e4cac315b24134565498d87963f2416c8d110796263281ec6cf20792e1e5c38918a0c32c7c83086108aaf00442ab8ee8a0ff294c83f8ad0a1072b4c53f8ad7159a2f4c5504ce995a629fc56b8acd19d22aea840c5c50b7a17b45744e27949a389c5054f15885e3c52243c52b08c2121a83fcfe915a941f65298e8f15b141ee4168a5515a63fa456b507994a60c0c1c850779d1e291283acce915a9224e4498922a0e7293c3b78a50a0e32b4c3b78ad6a0df296c52b8a63136a299a635c30318d541b60c08a54a0c321d4230808ca07b41841e88467207941ae1a58a3ca0d3195c00a801112a9419e6d280f709660102832c45f0975418e05f80fca0c320dc82f505588ce415460089a0a0bf184482ec55910e9416e10182b892b325544ac42d58c2e0534409803d05a9416648a890b188a007222ec011122a1174485505795c228ec1a28a68a0ab293c5258a53188a29424c6c617002a00444c6848ca0a707a41305037817a40da828ccd518021b04543504f9802207a826c4c515a9412e2718531091d3f1e1dc8a60886710cc71b8fc6a0930b845305047903e41161d78a4aa0870a040f35041881e1044009503f95b22b145698c4515ad407e5118ad906c2288c5668b1b1479402e66a86c5105a2b127e4c19f032e184a219c467203e402c2198483207e14347e48610a07f0f4481ec6f5105a345a81dc0e51416292c0178a4ea07329545258a4d098a294281bc165029d10ce36784328b932b8c53e8a9f0b922ae2219c0910866006c00b848900de053c5894c5195422b346288a7ea06b0c0c5e850338ee636f280fc6cf203d40c6170902f8ede1f4a0b5c12f026205ac069502d95161ab4544502b8d5a30a27becf7d142d40a627384db0b79407e21980910796005c00d848d00de053c30b44338d9e407c4018432a04f2b4c3e28ac4a04b2afc54b8abd20432e6453a4f2b8d8a1f140f98a1c886740942ab8e1f0dea119c21990211e56345a812c43320421bd4308850d08ce32fc68b50219626024c00d86f5081a2c0458184ff09121cac3a18cd5046e4082811c8410d314086206839907a2119c0f381e918ee1b145618a19146635cc806501f8d9e10cc00d84670dea0f2c245872b0e86387c30886330cba33541e88831203d31de50d8c771579407e5118c771589401656c8a23158a349477c44338866200c8025015a02a2a5a80ecab30c6e2a6280ccad7153a))) (q (ReplayFast.packedGroup 6 0x18cc4158a90a1b7184430a852b028a01ca6ffcdff105a45a45c88ff3946e0f7c532475184360e543a887b70f721b3c86d8ff3050e004c0a583a2a1b71cac39690da9fe71d443da86cf04363fcc3998e0f21863ba4319913a9fe71d443da86cf04361ee423386f51fe618cc89d814d1dd2155c1e5819d0b42030289dc82b12313fce58f801d120e44ec48547518d9e086c3a8872b1c1e19bc37a872d1dd23fcc2448071040e1eb48ba505995a22afc50e8a3703e6245a819c347187d3fce23390328ea31b3c10d839522ee3fcc0a5814d20b21d4439990c30abe004c8bec28122f51d467f981450ea211fc039827b22f70e6c8bcc3a5209d41662339058a2ef1b3c8095175a08608b40095059a0b224828b9c27b03cd45c641c865d1a961f1a819c90b120e40cc48a516f811602343e44f7f9efe28e28b6c84d094945ae5cc9166a2d3298c1ef8a34a2cf295c5ee8a28a2cb1a54611876f02c21f4c3ac875b05361acc62e516394c62b248b0c3b90d2945668ac801ca2bf09ec039515d850e0e8a8adca610ee629928accbd31229455e10f9042a2ab352c0095153802608ac82151519242022c046808909b5453e4ee8b10a087410c00950238c92408a8a6ce1f011a452e21e87ca920b241451d5111a22203f2665c09319954526045808d011217d28a3c4c5149545161188338a28715b451151419d1e3a8a842c43d1a221f2a10dc21b210a44fe391872f227b200c24550858436200c842513b8ef636f2842c21b08ce1bd4367848b0e7e2a1c5449085151944e62b68a1090e720f4439421b8d9e086a89bca73152a2acc5cc8ab4a26b20841d78c0f147d44ce84f91318aba12f27cec3af1f3944be0768da4a25b208440e8ce10ede29445c78a66a25719143085129981a1b9247fcad3159a288c53f8a3d15421ab47b047f58fea1132462c6ad18fe2e444158039058a152c0c5887911fe231432183f116f6014c50750b5867204641a04e9fa16a3a7c2e98a6ea24f056c214512592c2369419f512393422932890c6951471447e4499104a23b3a3c528511b9d1e293a88cc0bf007937566ea8a54a22f2b4c56686ad18a144460ce9110a02f405c56c51158ede3d22889c1950b89420e8418ad8a2230654309510f8c9618540c687e10fc61a7a688c50d1a210bae17582b885070a0c845510d8506079a00fc03d007e007a885ca490c6e2912884c35d14d5441e15783cca20b0eb447c4fe586da00441128af105da03a47f251038a1a191c308508b9902422c3e551018c2a185c32e8874a1ff0e3c879c18302710e16028838504c10a763eb829d0fa141565478a810ba627d2139c39307220b0c1395049827e01ca7cec3b9147d24165148a39146a28dc5e98a2c82cf059c4824f6584a611126b4c4e3075e1a546b44f6189363d821e3c9c31276290c5468a2b14b209e41e34ec384560d0267cc3af148524960b889248fe736144e744e394ce0f4c51c427984f228aa221d04914310a265218cf9152102ee05d803c84f30f4c52c421b843642e413c864b2186185427384e31d8509e63f9905504363e7437a82790c660a2423390f2887b0b4c3b44289a0aa086c7ce82790c8e1fcc14487b91ec63a3c7e542798fe6415410d8f9d21720e5423386f521864334308861509ce138c428850d0a0e1a6c0b18441087a110c0398f4d21760cec13c82b90f7207a47b250f786960d8c4f64f6599223d94877ca4b15fe28ca7ced0b90c922c0c861861509ce138c34d818d02c6373210dc7f320aa43bc144821b1f3a18cc23386f521e720ac6484de783f209822fac0110be932465628de7192117d64f280130bea3f2a635c27918d6022a7cec21b0fe64154877828908ce1eec32f87bd09b6335a6e6c7bd217531ae10f81e689d313a45194b6d947213a61a5831e89b700444f2801312160ba600e877b1f11086e3f9905521de0a243a384db09d2139c1ca84670dea341c23f90f71f9237342d085bd0c221854286832b21fe01cc7a6821b05d2265242bc1f903cd0ba649e812f06f2073210dc14f002e0e543f9905521e60ba409a884f0e8e13a423386f5043607a47c28259088e31aa10dd0f304f20b5c174821b057209841bc83c88657023c3e5421b8dea0a4409a874704761d4c85b90f3029e336415d82e904f202a415c82d7074a0f2442b881f006e38c45b68f9d07260e440ec8273116a22cc43288ab0432086c195849f1a3143fe09a884f027e059c0a1816321e6022c141821f03ce0b340f4844b18d73d9456290c918d543de683859b21ed43f613e81e6a1f7309452850f9829202227b2c6c50d921a947b250f7a0aa43bc14487f30e8e1eec683847f09d208ec1ca86f50c2218542d088390f7a1d9c42a90f3031a065409f8149127a01cc044829105e607e415c81e7074a0824110885721eb2b0c6848aca90af43d44c98a33157a27f448b86e306963a0c42b50f59a1229347908ac8a1e72634878c0131ec6242c790801c9ecb1dec56442898e661edc1448e0f0912430c7b2806f0f72066485d50efa0aa1fcc3a484670dea1ed40c08a4b1d4238c436442898f6e228424683cb00e21da43378283051141563f99054a16f439c85b50ed905640fa875c9a1149d43a660086c1208d439e112833906820dcc83150e59466131451c50e3898a299a870ca3f07be289286fc1bf0d45) (q (ReplayFast.packedGroup 6 0x179c68dc1c71f2d23c63568b9118fe1d7c3bc854b0582190c47888b491ff0cdc39b87391a3623fa74bcf03103d23fe84783d11d2e1bd447f911704123ba274bc6f51d2e3ba42b1c2090ac53ba619c83410712048408e8f969d2f20b48b4918d22d628dc5ee8a649a370cdc30a814b0e6e44ac1d98b1f0e721bd42e285bd0bce0e2407d86d10ac6082419c839908121a3e0f38da50a1200f22b1cd1b1511132e15983ce866f189431380730e720cdc347827b84f60f441fb882d203d09ee17b884d1f2a44fc2258563037e3b141cd906304f60a9c26583408d1f189431380730e6e1ce434785bd07661b3c36890028d1f1894313807305ee21347ca8e970d1e179c1fb90969b1b259c4868921120e139e1aa900c866f1bd439c87370c360cdc89e917109ce0c9c548881d0eee2084416882b0c8224ec50889c3205a2a240848c6c89cf45c447f882d22d645a219bc7370c4a189c039861b066e0ecc6c683d109cd36363678ce79b1a2082367c619029a09ec13b804109660f2a19bc6250c4e01cc39c82d50b7a17142f386cf03360b6420d8da501ee0cdc368917315ea00f2367c3890c363b140a6860d15d20ce4232803d184e35b2273c82d091f303c5354461959631fc56842d585aa14dc10d8ce70b363e421e5c015029618621cac7851039086e23086cf04360e5467383cb10e6341a1e5d19108c20b5429b86cf091e339c774848d0032139c82583cb0436186c68386190c4e053c048818d22961a84425901aa323118416a85370d9e339c77483cb0436186c683862700e61f945c34ce788c2339a8c7c3b914d1132e26582349a6334c46ea4e978c4e1a3c3468e9700e546365098a9915363314516518b950a15bc536518197461a3484f517f802625b2348c691089545e65088213145545c66078a64a27f213417b8f950896111c0e38386a27b303c52d513b803a308c48a51018ee629822e1c041007a170a828cf9504fe358c101900385ee3e5415c4f918e461cbc2474ee98e6a1cfc247471b943229d438d8ab09bff0d7c5a44dbb9f2a0e7a40bc44b102e1112265c2cf1b75086e10d82d50c36132c3678b869a3b2a346118a8a89970b5429b84610436119c37a86cf1f22123a10dc21b05aa18242af843d002a118432f917688c3166c16a421b85aa0e5410d853720060bae3058ec51f0d0b5616a84610c2237fc16a846109163ba400c84670dea0bac26586cf1a3a11d48284d1da20234740378803091d445632b865b0029421e62a8a4885d70b542308dff09163ba417588030d9e4022837d06f14c94146397905085d70b542308617028a19bc6ff848b1dd20e5484382eb1016204c8bc86d2a1b733946de8a1c8da70e6c163844685d71b4c23d8f9505d601ca867c2f108953ba616a84611dd218427b2c36d1eca3022857c2f906da11127cbcf970d35427653685d515094186293881ea02729645459115148530fe5158c3f13e93e4639590ae9e5342745254eeb83e62842774c2d508c2122c33784cb0cba00543678dff202611d43e087469bff0b5423084cb0cde19743d980149b770b2415c4ce78d9e201a63bc3c305d709dc175479594760f7c534475183da1b123a2c1f314411cee3d780148a570a941cd44cb85aa118424586cf219d122e3378d11087a005216ac52b05aa1844367879485ab086c39d84cb1b7619bc295839505aa1d4432e80130f661b3c89f880b22e2200c159848b0e8a081a3a8c52b099644fc31984670dea1b3c6ff42d59b7631dc16a473b899614ac10d83950e7641847c890da8e7736ec337875105aa0e6c140855f00250b566dd8ee908ce1bd448a801d0ede339c77486f50e461cec16a4c778e521d0477486f5122a0b56486890705aa33144b344cb8996086c8bf86cf0a561e5640183ca8ea31cd439f913c8997086c1ca84cb22761842265c3950436358c29584cb162e3ca2265c751072a086c6b1852b0d9e132c774913f22911d461ca821b1ac614ac39a821b0e7e383c774890b0e82241c394890d08ce32d2295cc770ea2086c1ca8eeb0d9e1e548c0846722fe14ac8c490a7162e45428c0c7510d9e1e541ca821b18ee3bac8c4846723023ba48a85181872a086c2658eea8f2b46041ca821b18ee1e5477551899c3e183c8ae4795a2fe183c3ca518198ee086c1ca8d631dd631dc10d83950f4a18cc8c0913b8a563e32853d17f0c1e457431983a304fe0a1403981712276429c2ab51878996452a8c0cee9227545fe30b83970ed1429e0ce80c0962f197c0a68b170aad3bae63b875104360e5423386110c2a3e9c295850d04fe1b3c77590a7073609fc0a58b1f0566422c0a587bd204f136c6ec4eeb8d9e31dc10d8fa704fe18540a586110a1a1d441ca846707362c7c15991551dd6242a63bc6cf230231dc319875108ce1bd46ffc82b204d31de6ff8751043645fc367839508ce1bd486190db0e8609ec1cd82b318ee08248b950ed95a229a459b8ac298ef33543718c769bff1d443679181043645fc1ca84671bfe18cc876518584420ce412c81e69bff436c13d839b07861d2437a8857041208846ff51838f66004a8c0d1810d9e1bd482f8467217d460610d917f0d9e1d443a487472202052c82f865d0026087c0a2901308fe01cc0fc9172a2ff086c83086331b763ba489d821b0d9e41846dd8ee90116119c37a90bca2ef) (ReplayFast.packedGroup 6 0x177c2de4f99983e3c8c59c4eff96ea16142f786231af23e5c3f6818d02c60b540e484ef0246168a6cec0f3100d328e5318b3715792c0607b84a9008126164fa85db14d910765678ab51b3a1f42141c64b0c29048627c875681e71084141902b0e7a1b34580812114a6328c83d90d1130a20b4654882b07a229a4319901713421dac84586d106723bfc7cc841d003e14340798fe4a1a30db4853cca914d12616651902b20f60c9c1418b010242294c366882d195220ac1e88a690c6626948538985230a007a853c50f21163ce4842c61902d21e4283dc2831602048483f502b85062c040908e8f14a53d96074803c9bd71abc3704dd9949a282c527902b14490a0e0908b0105061cf426fc805211110768a590850c3202443138dea8657171426f85be8507107458081210d9a328c71386cb0da2422c3a7882d07a23bfc141882d07a220ac3198c250c36344430a832b216d0a0e07b80f9007a0a0c286855f1cbd328e651880521a220b2651c1211c4d24d617187d68acb173c24d8ca3165110760908b010dea376439e90a70aca1cf44158633105a32a41e88eff083a41bc612861b0c2a3d3405f8195126a058c7b2441d8c660f4477f80f901ee30944d0861b0c2a3d3449a81631eca10722b2c92f12ee26dc5208a4d14a2293c5e9876f10561f4483d856f0ad615940c591650586218a853d0a7075e2bfc8908a36a19f0d2c51450a9869628aa853c977136e29045268a51149e28945e9876f0fa220ac83d856f0aca0fbc1f688629bb31bd46ec83271d1e446c88e876f125e26dc5268a0b0d5a1f44415907b03161a5461181090a3e31b2580cb010841423e0a186148aeb21a447685749603048439c8b0082ff06240bf4ed183ca2052743c3af06060e3a71cc6b11da12c067138b011d0d389e4028a42926f084449b417f82fe044a2bac4d109a614742ba46cd8d9a086a6ecce27105a2bfc0298a089603014c41641218d960482579cf951fa51d967ca86170eca0e824a6c34106720dbc88842ab87860aaa3cac79515b123fe7c386148c131044206840f002223fa247c7370e72048424788050da237641e8840f081a104411b8b010c12253432e8af303cd376661b865d0cbe36368c1865d0cbe1ecc2ab801512d92c062ab8b1e929b1f2c00a8cc713ca37c46d28915122201043568b691ec225c247fc3d1081e104430447cb91fe2c02304ccc713ca37642738df0891f1ce409088050da2123c34787b30f62182438f83fd186e182c32f83a300260a2a304c7b10c120f44206841120821ecc1458c7321523632304c39d0c1630da247c071118a192461b87b307a2103420887b122aa326c00a8d8c82430b54090908f0f9625348458919091e157c30482d9033e3f2a3e5ce1f213a141c28681fd00e61f2c0a282d922b925365c5894c8c13157c8a5850f0c12141c8539186929b0b54090908f1c72422c247914d219e141c286828703fa3e9c03987cb05b22532247c14d20962c7c30c909b05b2141c2868073091e0042867c2d52116023404587caa117143c232855d229538e684e908b1c71427670f828703ce143416b87caa11732fc8254e39a116143471c808ca117452c28780410112022c01e908b0b8a09fc4b88fa718aa1a3c75a509789521192848c6150c2205142818072a11f04843e14f238c363c8a825c14d163e3b141ce86191f0e1a3c0ba901f8a5a18c2806c14b1e093476308861b1a3913ae34f84eb0d392bde57b808c824310845c58120891f066c2474f0380223762247c1730181048609087a90f4e123c7814f91802600540088fbb0b9e2442781c8051dd2052c30a86190a0e186c0a58821074a3e341d083d107f609fc4178c0f227a1a3c31b8a5e9dd3004c720c015002225b2711c68f1f4d37ce1a0896692eb0b64687468f8c4a4242247c737091d158e2e280ef0c0d123e3d38cbf091d131e1d985c4891f1ea478e8461802a36942634121824210864028a90872f0fe48674337877e3902090cb8b100a048213dcb15116e0b9a090c7370dea09ec2478121152108360f58305041a077a090c42104f61cdc39c86f502422b2c5108ad1198a28ec1fb8ad1159611845c88491041216f47f586068243108413d87370e720b5437a83370c220ecc09085bd0b8a03c430341218dea09ec39b873905aa108419b86150c220ecc58f85bd0b8a181c08f86d102421a3c6f98f95072e140c01e856303cd1a3e0a583f9073208dc34748ff8a120232478c50900290cde19b83f71b42181c2de8491151631fc54448c580e2388a19bc61b213a208441683d1074a0e740b4863100e214541e8861b10420e941cd8975073a052c306814d103a0a8c4628d6d208614fc19b8a3515660f045e483ed17610cde19b8a8a918b207441082a305160aec04584650922231451a8ab307822f246e58bb0918b31fc54544218dea1cdc13d8421091f2a445408c55226d108613d87370e721bd42108611076617142de860701e22a444169169066e3fca210c27b0e721bd430d848f118a32fc38f839d073605a4318807105a60a2c6b68420918b186c416917122d20cde8bc8b9084f70cdc39b873911fe23148b685830c2a051413d8072918b23fc19b87370e721bd4774912b076613e430a85a5083e19b41c585c515d22a441938a8b151220b446286ad105601d447887569dd3)))) (q (q (ReplayFast.packedGroup 6 0x2684524863b0c7a1874758910ea2e726845214fa582c6185224bc2590c6603cc8b98fbf092e46cc7c38fa511fd46ce0798497150d3e96308850700e604fc0a191b11215125e8b982590c6600bc3a186f5092e3d767df8f8711fe1844283850d00e604fc0a191b1121a244404586a508c22dec4b8449784b245cc7df86330dea125c7ae861b14863e944b691b102f22a1431d8db50c3a2a244c189c31276277458a908f9d6230b27aec821103a0a8c8d944979f7e0b5431984970d1e01cc84786331eba25b27d2c6150c22050c7d24f5d9eba46c63d390509f7f006c7df46038386180a8b9c2590ea618cc07987cf052245cc4a589d3149646c45588db5184a268430e8908a3633e3c5434baf8a1e2ebc23251738c66096401791b504af18548d886151e720bd4036814f22e6065c0c681f904fa453c3f083c9089a095c0f351b58c6609646ce8f8f05221bd430d91b3903a1e148d9863b0c7a3094887c92f221d46ce6128a48a21f25dc4db896914993e3e036862316ea443c7c7814ea36305247c75173811215a28a7c1f904fa0ae2852c379038e113a801ca4d171e298a1c2ca41171e295a12cc63304b21e3c3b5917284b318cc079802f2312096480191ab070a186c58f86150c224294485500381e6096454349458a0e387a1c2c07104fe303c4108a61074a400c63981f9121509663199189005e1d0c37a8d9d04b246ac13f8385128a186c58f86150c222434852c14b0a1a41424a2c071181e208453183a5200631cc0fc890c870b18cc8d5827f070a459442b43858c6646ac17a827f052246244a2814d209631cc30c83c30566143416c8f8f086a102c0668239070925164a28031119223cc31d863d10fa25a66a7914e84b318cc8c487430dea19b43118b7522062c7c7d3814b052241444868031119224444798259235225a212cc6232206414404582f504fe0b5424b884d0786400c12c844707a242928d4c6a515f60d74607878511f227540c583e10dc22dec2a58862a3270f441d14435a09610d400851898a1e1e9c3d483caa2cb08247fc50518f52004a24bc58322c900be01784970ed628840798ac3160e2b2a24bc02f092e20ac0798ac320572b443b2c6331f31125e01780f314422b0c3a681f31b3a1d9424b905114a640ac0c05051892e03cc3a6802f14422b0c0f98d9d0eca46a224bc0f30e9a00bc5108ac303e63674534918f12fa414452991b1232646bc66587a70cd2067c0ce9189092d46be8d787a70f523c0c0a58ec511fd46be20584090f4e3c0a8c9d1af0cb6195c8c951b18c464674881864b23271ea47814765996a0b54319919d0302405c52987a7235e46c47ca87651ac6464a8d8d18f20a146be19591ad81f23fc28c9d097124246360a6904b171a0e8c32d8285002140ae417902b00a6294a815c585231a3e54815882ea0a329a44e48a3a918f2bbc236476587f20fec78143bb88161024781402f81e61d340178d9d196a231c1dd876b0f1e25447c38afb134229843b28a4a877720ac07988c7005e36748c9818114961d3465a8633077620b41e8905123573e1c7d343bb81e6231c50c83611b3a464c558899313a6252c530882d15f6303c1f086730c3a0eec8c250978a1e425a3b2c1450ec946a641783d12351231e463882aa35332d48d3cf951f1946962ec89aaa32b057c192519381e61d345c5919c918f03cc3a6802f1b3a231c319919d232a18cc3d387a9105a27941e88f1c996b1e34283858108fe18a429e48c781e61d346ce8633233a1bd465a8a17234a18f431d89af12de27740408c9f118e2d3c8c9841f0d4a130c1c58d09105a1b841f8845b88b60ca43ff51a5935e25bc4938a0d234721f401689dd2309468631d863d15da467e6a78b0ea29b026c04e8426996b03cc37a914d196940ae1e88f8c996b1bd48b686a501e61d34261887d205632d28cec6230fc235e28cdc0111be146662a186e0a32f36d46c84d0f9f2a343a8cac1811499464e0c08a0aa32320b415f82c5048546363c682d522c93c064738f00a30f15cc34151858c7618f45768b0f2307187c1de8820a2e7207430d8fa6a2db0844684516b8a4e1b028b2c78d0a0e189429e49d5877a2754410487d8f0a21f47c45155807200dc372514d86c237428a5c5070a7944fe620868098eb1bd42338c7504351f1677e87c5183e312463f89dd105a0a7c29181611d59146e28d8459094613ec45f88d888b7152c2d4845b094544f64269137838e2fba890c18d02c6072288dc5850bc61a6277fc2c10ebd00be77f841f01e633543a684c30dea00bc4ed8abf158e287477c87851e560424815511780be2bbc49850d18c4635e2815c82b0dc220b45868453119a11b2017ccd5005e40ac1938cd5098643445b5cf2b1dfa2dac60f8c491672148c14f816108aa232c46a88df00be01e479251118ee61dd47958efd183e312429181610626252447c50d193a6264c50c882b18fe0424416854b0316014c5ea402f943600bc55e508b87ee0e6a815d02b14362af483dc1f31df940ae66a882b0c663e647f2ca19165a28ca77fc6f501e620b46ba8cd50e9a367477f89db1336254c55f8ac714ca28748b88f2b13ba0f8c7588885077207cc30d8467064a030c0af85a3161e177c5768ddb15353bfe6ce86f501e61d346518c7f105612443198fe50c663bfc7cc90149fcb) (q (ReplayFast.packedGroup 6 0x71c71640bd8c6617bc31184c512ae277c35286f50f8a2b3c63a91031e72168c5ba861102ca02f4716850722920de40e3804d00e604c40fc81951065346e814909698730a1c0f34baf805e03cc7e486f5175e30e45608a6110562ac44c989d312960b7c41683e11bc24612635c61d103930e637a8c39159220ac628cab30ef6207433887d098731bd426289df12ae267c5338ab7234620aa5d7c02f10a203cc7e487470e922ebc5c585ef0c461bd486684eb0d32168c26e857916ea030c2de818d187231444a589d314c22a5c1ae83b910560c7c320882d0ff60c1418386e107c23062628c4c514ce0d741dc831f06023cb451c83d1216d07660ec8a86975f00bc0798baf18732b2455e8afd14c52ebe0798a87005e0762419cf3918d617d212bc6250afe1a620ecc4c5151902ce2628a9c805f095c31980f3005e2b1456686a515b2269c4af89e70dea20cc3a18a7f175e2aec2ea8c391a36295467783af06063ac462487ff1c8e22544438e51154231445e68dfb0b2202cc42c81d92161394632b865b1f960aec728834320d60d8c1ff8d9f140d394618183af16920c7c0f68e93016209cc8798e869a372b645628acd0d4a29fc55d85d50c66269c4af89e71a362a846288f67179a37ec2c8820901ae3ac47238859042a28f41b683f7067d346e1c58a7f158a1a9456c8abb0baa18cc4af89e70cae196c7e582bb0f5234945698eb10d86391c0f68887224532d63ff831f18cf02c40644c398dea00bc0798ac504ae18cc419874314fe2ebc56c8abb0baa2b343528a6b134e257c4f3910907723ac461c8aa118a23d9c6fd81db0b22434a61cc3b918922b4c32b865b0f523f2a5d7c833005e095c3a18a7f15b2191455085cf0c661bd453f8acd1ca22a82419c02f04ae03cc511883314aa06045628acd0c8e192c7e58c39160d20ce079874d098600bc51182570c662b1456686a515b2257c4f386f51066319c8cb900503e60d8477c8cb50ed61e143c38f9505aa1b145d78d1b1542385c5778dbf96fe34fa68dc6570cb63ad2633c02f01e6095c323864b18c73f2c61c8a23158a2c1c5664c398f523492419c0f30e9a130c0178a2304ae18cc5628acd0d4a2b644af89e70f9e1bd4535836518ea07c44198abb152230e450385f7077207cc19280c31e8930ee30d85a29873176463181b10c3a187c3408b0f11d246642b9483395b22b145118a6b06ca20cc54885ef0b46030c63348338c8e192c7e5861b0f52346a12bc0f3005e2b1437a8dbf14aa465c4198743134230943b58d250c36095c7ae4833805e20cc6df906c9067465c0178dbf14aa20cc0798ac515b2213431190d114fe30e461d8a0698730c0c1d78623159a1a944d3895f13ce1bd41b187ff18ea31347c58e8318722d2418f8c2d03da030c42c85a30b1e17745504e0189222efa6dfc02f106603cc6df8e01158a3e645694e01963e424c79c8f9512321e344a24dbf805e20cc079861b15223e1c68d83c30f1e09fc8c48e01074120ce01780f3158a36fc1e483a518922b4c8c4813b10653806306814d21ae2462419cb1f123220cc8d84dbf805e29ac0798ac515b2257c4f3904722e629541d48f4918921dac69287850f0e465c30a81351f1e2aec6da8c2d10ee2c3c443888f117244246df8303063e3f8470082729f1f1bd48ce8f8f1eb9465e0178a9087af0e3c1c983d7027145ce0179047212603cc0178d2515f629aa891c2710eb1424e58f8f3912320a1c6b183a1032e46c2823cf4314d53ad68d88fcb12320a146394d1b9a4a2072168c2d1073930ee2f98d1a917f005475a42c1916222fc1608c3aa0570db448e89a5003d3f8e537863714e5390e2c887fe92b7056c05347f18f0e1b0c14f881e8ecb188c32285dd2365096604f8099138e126c269402f805e20aa068c08102b63f8a017c0f301a22b0c81580d10c6600bc3f882590eca3e1c47f8f390c22141c039813f028646c449047658c660a447c78ab914a6278c4d1895b212618743b242598c6646ac3c782f5235e462412c83c30f2a20b21cac61d07291fc60688a8e8ecb18ec8cb882c84b309fc639914f12410346079802f0e8608ec37a825919aa03444e98993157a29d455f8b9118fe20b4162854b161a12540c58c9f116222fc4558c3b03b208641f382c10ef20a5440f40d1a08e0964079802f19aa03421c6c3af149d034663a87430dea03443b2877322461dcc5de8c490f8a20b43ac838d136d1d963a186f513b6266c4a98ac714f2293c3f8876505f229948d191a88fe31e1c72147658dea276c4cd8953158e29e4527887d13ba45cc612861b06060ebc43e89531336276c37a866d234246a447c87f114ca0eb40aa834306c60e4450083d11df50346319876513b6266c4a98ac714f221f44ee80d11f0e23fc308814500e614a475891732343254c4cd89db0c6619b48d48a65109a1a642ee8b7b153503463b2829113b6266c4a98ac714f221f44ee80d122e746848b940d192a6266c4ed82f500da0a44319866d0c4646a458f8a650786213485280d10b4617748dacd1f1535411e0798a8704b21bd482351b3a2560ecc2de517395662ad44a389cf0f89443e8488914a08f2a2454589c312761f123f7c18b10c5125e046851284b303cc12c84970ed6411c24b89510f1e1fbc3f6876b04b218cc8b98f8711fe058c34f86f5103a) (ReplayFast.packedGroup 6 0xebc7b141db8c163b12071c0e3005e076c0f58cd70f522b442078acb15861a9461541eb805e30dc071802f03b6103c20881ea83b7038c017830d005e076c07184eb880e10140f544718b2218e459241db81c6294c53483a9158631240ed430d986e0c2e3d98cd683e3105420981eb8f623c0a0edc0e3005e1e9456840e381c60c2c54341af99f23122071c02f035e210c238900519aa1bd40f8830b157a2a5c071864921a24082071ca9713a6252c42186f515622b740f58a4b173229d43a18a19061a18cc32e865f01c6076c51940e382120d5410980e283d71bd44c989d31296210c6da8b9914ea1d0c50c830d0c6607aa1d3c35504260c244c441eb86c226841d783031b6e2d243bb81ea861b2fcc7f2430b874e0c2c0f8802f0dea3bf460f861b1f32197432f830d0aae07cc6f843a7805e07c43b98f990cba197c7b3830d8f6600ba185c02f0dea11c43a181f11f32197432f86be83e3401455f8cd50dea0c2c3a684c3158e28740f8895313b63cac1b081f31df22dfc3c288ac861700bc8028abf0dea11c454d8ac70e86347c53c425993ae09644df40e38dca16ac67185b106160c3407141db881a3ea47c040e381c630620d7c02f0fc211c41d390050dea076c275860909861d0c0d78a868fc7004c00a890a835f19247db86331516197c32e81af0c3636320d7ca81151224ec4e18a59150a3bac508867f0cfa1dd470881af0a3a445a304c6f5005e13ac32f865d08e21afa275c3a709d61d0c304802e89d700bc23883a70dea30dc20887b10d7d11c632c87e309d5076e0178ca30c921bd4802802f03b61d0c72384c3194618cc6df8b6b1296274c5308ab1181e187430f8afb0ef221dc4678471217d328e0ed8743005e0e9c304c7b10c1230da0edc02f1c8e401437a81db0c9242620edc02f1c8e0e9c8028cd50dea172486686330cba197c82c85c90c661fcc65191551eba252c53a8a6115622a5c6fd849b18260ee41ae8afb0dca16443bc81db21a53d7632f865d0ee61ecc7ae5059958e29e454d8bcd01ae41642068f80a19b1bd40178e47200a426684c802f1c8e401466a86f519463e6453a8b7b152d426655f8ac7236a29e2615cc490ee60e946155029951640a45434b6b99aa2dac6514dbf9aea335455f8ac713b6254c5328ab5143a2a6c79581f115f607cc2e58aef0f0a36fa82cc7f319aa2afc563899b12a62ad453c8a371536126c7588dfb18261b942c890d4a0531dcc8034fa594ca0ee482c4c57a2e2307c6078a6092fb28444be8a588fc70cac3d88c370f66426235fc7b313ca004c00880151f76244468f890a8d132a245408d1f14d9180e85d801518ad13ae32c87b1186e1ecc7028460874f1afc802802f074e180c81485850c9213ac81185fb1f4a1a22301c02f074e1924802901b0c36185401790050d7e0e9c86691112036186c32487b1186e1f8c3d9819720461a7c0088603029d448e09a87b1186e1ecc1e88197206a3d8a888c6491746381485087b10f66178c23050cd805e0e9c32490050c4643321d3d005074e45ca7dbc5c715b6427c32c8db10b7d0e9e8918633005e391c80283a69d6b29847a48a4a9c8f19643d88c370f66381485085df08c1381632c819b032e411c30c46bf805e448c32c8633200a21041d3d01b19aa1bd472384c30e8635d435f894b13a6264c50c8a6114962ac454b8add1b6e0e9c6198d4f0c3a0c0c0f5c31f03d630b43ff8e0518951afe7958eb513420ebc35f8cce9d6b3cac01389b72222293a723d01b0b923cb440d87f31f6e391c55e8ab11ca62a5a723c7730f0e2b1c4cd895314ca293c55a8a9b182630cc7238dfb1d6945ce5218a8715161dcc7a48a5882ff05fc02282e4a24700bc8029029219b185409a8c3721630f4481a90939496293c59b8a3ea08f0cac26350298c36406a802c7a5005d3f7e0e2869e9f1f0de42264f6793423d8a7aecafb13c13cb64d08afb147d3ad60f6859110b1394630d91348917143c2454d9d882241047204d1b81d600f267dcd09057a1f4a471c8e3117532462ec8a8498eb0d8c4f74c5184fe31ca61ac34b1471246667d8a3f17ba289210dc35d14c503ce2c584ee817b425c48c814d231a2e341fd83f91f9500be05e86f501e600bc5628ad7159a1a9410d8abb0e8e1dec4af89e7098632445cb81f512692ebe1438c3503cd24d640f83131291086e336802f017a2b5c0798ac50ef62b344af89e70dea32445cb81f5103e20741e0852311f102f607980bd043624d44d8d015105524d605e80f304362ac45d7802f0e8e1d24560899313a6252c20f823b0dea3cf46a7882b175a20b4319863d07a224d4696895d146640bc1b68c751a362afa49ac0811ade22ec49a4969a03a20aa10dc02f017a03cc7e486f5043620ac2628c5084372adc56486f51056267c4ab89df0c7618f443e8eb112d105962628ab6817b20ac05e80f3005e1d243a38baf1582264c4e9894b0dea18cc0b28a870c4617bc30a8e2d0b46086c3b589b082cb20b41e883790bf601340e38133026218cc543862302ca033c03982f3088a18547ca8195206d31d64d2891d229102f601780bd10562b243bd894f132e275c37a89b1903a207c0b087d30fa220b414d895d0a3e26c2419c3ff21cd1f1610f8fde817b2ebc01780f30e8e1d246ce80bd105505962f7862308fe15fc2d1869b16ea))) (q (q (ReplayFast.packedGroup 6 0x3b860ec8a909dbb0d1c4c04edb9d1e450c5624ed1a23a2b5a753c53b0f4139068a08a55158a260451140f3808202340794e29a1de2b12702c5290b1137fe2628a909bb3141c3128610997332e452a4dbf907e20e420284070f761f8e00887e29ad320fc5f94cb9a28e294239acc55152d0d4e07a8803151203d44018cb90f4a2a4407a880301ea1cd41a98a869a0b35a43fa435381ea34141a98a430e8225f21a9ca4301ea1cfc59487411b7e33643fa8dd9142628b41a989f69bb31d046e7ca11145645e481989f48feb211c39f874118060df40e385fd02621a84771819b0fe936fe6b487411b6f28447758dff13e935a61b8873f0e82300c0e385fd026204cc7cb80e90c4e034a68fc1e1007d24e649c85be9a0b03d465c87a50e82423265cc0f5100603d439a8cb886a70f9c1a98e2899732a2c7cc8a86995b2a14651cd05150130ce5458a8714221dcc5834b298bca2e9c49cc5bd07661d9a490cabd16722b1a46dc9e51f76004c008801512223afc48547678c223dc430c40f581ea39fc07a88db127200bc07a87bb0f7a3c0c56180e30e922b543bd87671e7218543088149027e141c3b0892100e60bcc697914e8ecf03d456180e30ecd24e607a8a691586038c5298db715a9236e5618f9915a11d9e56a874f8ef62d5a3a3cc3314c91b462ac8512869b299c51c834d143d1b3654d8b1d140110be525806314a10e9e2508c7e865710543a342538a4645aa07ac42f01ea038c366874f100a094c01786f50da212fc1d390731342186c30886150ab204d465687c719021d9c1a0832b1e9a418c0b185fb0d36158446d876f1519236e5678a1d1d8229921d3c6f50da221141c28dbf074e0ebc46d476793420ebc66c90951ad20e42195c5e30656234484f80f7071212a471780408da337645288a0b149e0e143b78c5f147d1b3601780e301ea094c217873d100a391c17f86cd197232b475346cd94a2293c8b08a3e8d9715742ac846501191a4e3b78dfa897f02446514385908a2fca17fca4d14a229045228bd3149d094e07a842f01c600bc40282530f761b2c36887bd1dd2158c1e382ff07920ae43b38ed10c22381430c8433032a0d041c243c7908a34f21c2cd73078d094e01787bd085e1b2c3dd873d01c603d440286cd1dd2158c03885891a3e12fc4bc8e050ece094c30a86090292211449c4253805e10bc36586f501ea201439e87bb0f7a3ba42b186cd1a3e12fc4bc8e050ece1b4430d8dcf1072211434983c90c1a0ae40d0825301ae215c04480e720aa0e14801882116520ebc5224e058c32435c87c4dcf880e44d268fce051746347c1d986190c2206543468ba69a3f17148c08eda8ac71a3c7af86108387070c34d40f5885e201407a80e30ac532e62ae8f728ac741cc30d8a8d15122a2c308876f1db9155e05f8cb90c3214b430a40f5885e1b34071802f0f761ef42b1873d1c821b446ac80f51dc2130479587bd0f763ba46e782370aae186c30886150ece052468f4dcf882a2c646e74f2b8c023e6a07ad097065636940ca80f501f200f430c82370ece079a770cf390b1b23147704563885e1b3401787bb0f7a038c3a788050ac612fc4bc86cb0dea16343a38a810aae186c5368a890c2218548a5849b0ece04fc0a486e700e6022410488568ac7158c23088c50c2218540ca90468ac700bc2308ee1097a158c8994ee18a1e3ce48428fbe9dbb13e46fd43a7874e2b22723c3af0d153906402842e9bf71ab43ab43a7953a2b3c51c83a7143d37c616c84071dd136fe6df88389a3f079c044442f805e038c217883905b237c42188407032e347c30a4df18f7622b26dfc2d91c0a0cac4408f731b4936de3bd8f489b1b252c4e98ac1149629847bd8a329b0706440cd81309aaf355c7908a8c9aaf294457e8a3e9a3f186c826881d104238c43bd83a914cd238e47182e2885f038c2178cf994862a347908a868fc338c440e4747802245fa372c01100263b744854557984a290a217c55701c61d1c217879905aa1f843728ca3811e1f1a3f0c0e310aa10bc6008cd50aae1d1c26187490dea32b43e382d718121f82217c0e30e8e1d24017842f108a188c3088f3916ea1d843b382d50dca3d7c0a4893981120f240fc81e704a6453a217c02f01c61d242ab88550dea10bc49c8c3795922af47908a4c95bb0bcc22249398dea1ef42188add1e7218547708149027e141c3b08767011201cc0e881f905e60ae41d28439123a215c1048cd91a121b8c4a589d313262b045258ab114662c2c27486af1c9624e46234add8f7a10c430d8c110c3620841d28f8705e61bd416a914f15ba1d9c15c81e921f62e5c5b5cc2514952b7630c81490112119461284911496360c3704431802a0044878442f90aa10142038431085e005400889e512c2004c485803b003a1a948298d6a9313309c15c4949903e1d5c670455781c6155c456c5590fb618423f0ccd921d2009c40f89a1077e26dc4a48a488fb730045ab46e58c462dd42f790370b45155e3dd802e891f1ea48288e4081c7038c2ab802f0f4a1f6c247460b8822412c0444557805e155c07187370cb21bd440287a514da355c5404557805e155c61b46098c2a1a7c2d8c18d02c642ea1d3c6ad074d155e2ab802e8b5714b430c45578f621ecc3d291230c2a186430d852d0a2644d420388f0861b2a248bc8c3e83d7) (ReplayFast.packedGroup 6 0xce4104830d021a2a1c5458bf717210c361fb837106760ce42ff82451e0a0e8c7628ccb191d072e4008bd1200a2024691894515120c3442482f90e820dec69d8f5f0f4e3e9c30a807100da1e3c1e1814b0f521fdc22789610b0e32140e5430d950e2844515834706023d842ff830c9ec328ac3528f6114d925165e888091a460fdc1b883390676469c3c68945102a3fc469d8f1ca00b20045e888091a46400e544810d150e44e45464fe590023b8262fc70318bd324e6498ac09fc32c7c8874c93957a2ac46498a749f9b1ef400990411e0d3b867708a888f3b01bc036879c84171c041054ccd92c236946668cc69f7f3b141454deb893e37aa7dbcfff025d3ed60708c469f37197c208883897a320045e84dc18f0237027cbc4111e0d3dc67ae8f070f7a1f8a783c14b22ba3c1a7aec40f2082104400a8f5c9e0f023c32f8ddd0c153b1e207841113c1377628783ca9b3b103c6ce4cad958e1ef44f24bd197a237746564e47811e052c30a86190a5a1c7c4628631074205cc21a8e470a26006c1454e478a1e0a1c0444ddd9012348c6dbc7b30f6236dc32f8ee89b6f20ec3d98d9d107102ce0598a969b1f17f477144eba1c62982185c30b108613ac41c4d23951e076654481d914852ca62fc8ec683b33dc459486490c8e192c31981d91f3530ce492873f0bf21614006804f1d6524964258c95038e0df42fe85ff0e82300c7718133026203a46d280d305e20ffc49241d99dd22a44619880103b130ce69182f110961adc6198d8f192a071c1be85fd0e82113460183ff1dc5363e35b80511b6e1d046a1c37b1a860032619c5f9001a1ea46194be7908e1cfc2c28be69a7721241bd82f90abe19a40cf8d3a96533dc47cb91771652197432f8a431dd21ef47234b299652290a2ffc37d0bfe3772594cd8f15022ca42af8f070cd1363e32e865f0f663ba2488c011002a004c48849c9868a272418f81ed1b1d3e5e7b88f97151a296457e8d769f2f290c7cb86331f3729646d98a909f2f1e9440091729f030bcc0ff8c869ee7120403945458a8a1f52128c5fb0b0a09420f8c1f110713dc60b38a8e8eff1dfc0fa8b44926b009449a45658e0a1592755cda51d553d9e2ed8fb499571c746554f2b8cda0392154c19f05513c961ad8fe09cbb027c72e44db802a136a6a1c84d1a8510d60a684349a172ef468540f3807603ca755c9611d55014e414805299f71bdc67d47f58fea325213dc09d04f51b4e1fc86d29d9b023c87345f5802a17d2154c08f0551356e4248ecc9917322c6ad4f158df22772372c0150dc93b9e37e916c9db71ab40844e9f8e1635aa1e3c655078d2c5e58b8b1e841b1ac41064d138bba344a219c4331e7139e60cf900a97cb17ac5f24d31871634c2304c6450c1139064048e9e8a17024c28545178a2e3c9270ec8371f99018615b8060990f0de46434dff81360274214483187c220c26f8c0ad04e537665598ac9158e313c53b4dbf8b7e3b9c2e24db18aaa13d2580c5e90b7e2c042de4d6994be299452b8c4f8eda313a6abc7f7086e161a6a8cd511501059e4008166989720e43d887b3098d2fbe640826897c312f45b44b3f8b22312a594ca91150a2f84515497d8bfa0dfc40c434f84f228ac52c89f5069e2a1452c8e1d13e910b64238585165220620b3c16701ea25f421685e50c122fbc425881906860dec72046098bca16fc42e883d1b6110b64be816701ea2fbc4258b3f157a2b04525842d1aae35a46ff8e790c123b6a6abca9714ea126c56087011bb231fc6df8abe885b212c2fc842d10322b141bd8e8e967f059c5f7897d01ea2cfc5268cb9148a10b47954b3f967e2a2264ac84b0bfa0df440c4b3f82ce2fbc4be8a8d098a1dec54888731be21564308861b192910b642585f910320df41bd804f10e62cfc1e384051e2a10b42798579002a42e25f7cd5712fb059c4be8f7096532ca4350869902de063c0e44b29908e16145f78699024e3b3c27a845f217125f64238a8912fa0dc4766837b06fa33646e78b29150125f65218a5912fa322c7c0497d94862a1c7b98a431ece2a1c521837f12f93dce1ba897c9ee3290c0b380f5108e20647b885fd0bf201446a18db7150d350e17c826904d607847c28205089e0ad46a14f7182ce3dc47b98a591f0332a45484f7390e61e943d88413082a15a27b8c16701ea211c40c85e50bfa3d9e52c89f504f228ac5408309069e2c720b3c16719f12f465438a5915fa2a32263c5e908c2065c0cd84c70c31059e0b387b30f4a20ec3d888390ad2101c8b945698022005472f86d100de14b42b4416595622acc0b28aba82cf2a240b38cb917a22b5c7908ac497a307640b3ca9102ce3d9c5218a5906060f6430a813517a1059e7b88f67195a03d442488190bd2185430888330766171407c8f4d02ce0ffc2ac8da49ecf3d9c4248e509ecf394407a8f671ee30dec8464f679ebe0be48464f5f9dd63d7c3184eeb8a763baa7afc17502de113a775c5330fed0d4e3848a18869b29441a68ac881eb03d440080f510062a1c1a98eeb15193d76008890a9e573afc5204eeb9e42290a6abcd57150d3ade77584c51d6e29fa775ceb714f539e673c8cb89bff2a446ff8abf158229d44da8a969bff02cc2628a7b20223ada674c1d919d137666ff8e289067185430883b3210118266ec861522061624304808f1065)) (q (ReplayFast.packedGroup 6 0x469a0edc00b001a20045bc8ee0824f002c42583f706e22ee419c81db024e191c3259124824f0dc41fb800b1096123c09381c70bf6095c12dcf950891076e16782c9074611340e38244824f0dc41fb800b10962004782848f10f632540e385fd1a0a0974099400d9002002c7f28847001a191c325834505de17e439f858510323acc797825b0702049c59481db0d1d096e7978c7104b50bbe005800d0c96191c3198fe51002318c1a2800b001a192c3238fe512fa01442ab8f2f05de1d042ff4345801600343238fe5108e0d142fc873f0b0a20647d18eb2868b002c00686470c960d1440083530d1235da1a2cc8b068920ce6078a58801b003459b448f9e0a091419d43459b4a123a006cfe51002002c3d3800d0f5232944be8345106632fc78e497d908e1d044be4ca58f4e155c78e83d1192720b460b400d80161ea40068ee899170dd466045878aaa13b21cccb331e0a412c0a28f8d0732161c265909d22912cce03886251f4d05ae026837f02d50a0e0e58283159a3adc5624283850620b24a2c81d0ed6426c600425b8e7e2ccc12d85570fee0b4c3cf894498e32ccc3d4855698971ab43ac4c17954228f41258a0697ef0054009801113c200748b0891497df458c5634b8d8c963c721a9cbf706a629d23faca2b06022a046e78a8889d71fd432584ea96f3211c3a08d4312fa01421a9c35315792c065318a0d14ca3314513499b9ac23fcc1ef9100868b29ac5628a3d14460ee41a2830118e125d65318a5b14ae3afc5304833a3361f8c60b89e48e971a3c84845ff811e024c1698c8107460e6c1328145099517a658f828104ee4244045455793c23eec7e58cc71e82243a12ec74b04ba1132275c37d038e363a263c27f0f221da2247c37516f2274419d40b381662a6220cc9ff140613144fe43998a1e3ce434780610fc90a0e8b48f7f07be0a0a144c4eb14c50a0e2628a60846f310421241cb947a439451a4137811e02446ee400d8296102c762868f0505002e0e5800b0cb2059c76f800d026e20ec62590a11071003632c8c8b046e203441c840f081a220400684c6846f02442088f07097d04de0488e46801b15646ec400b83960a2400581370bd23f94006908c826f072c00581670cb6195c1448fe5211a0dec00682f90e8217b40288bee80170a240e58419171a002c2f481370cae196c40090030bfe1cfc02782371a2a004c14083f907360f0c71742378cb6195c00c814d0022329416885bb160104de0e5800b0bd2123c20c82891b1616f42df85ff01de200425684a90aae3694600914907f20a0409b400ba2ee2e3420c8289039620cc4628801040e002c00b897507f60fe411b81e7073218646df83b301f617b42de49758016006c20c81cb1e0a44c4840495992a6266c4ed8b109093252c4c989d31621002e0e5841910662314247828910920fec1fc84610516002c29b88f109663762005c14d001631ca424c48f1002106414489591092072c41988c5209625e47828537028a420431884b3002a0bc477588130b721b4a4acc48f1b6d14de020803d0b89123e20c82890396123c2f489590bfe25d432b865b200a14dc828895492eb16fc6538ccb15d2324c782801707f603ea4acc1cb091e17a45c6828912ea195c32d8537100217d41fc8285234e32040388507040e1da48218539212e25624bac5e90b7a16fc25684a919260a1c80088010bea0fe44ba82ab1c5f081c6a54c938b8602ec8c683f90869123e5c684190512072c4008fe5091e195c32d90050a6e41444b645378cb6195c8c683f90021123e0e58833118a14dc247801b050e1e9c10384bd03ce420411b800b05a1123e0e5848f0a0e37648c48040891f072c2478832971b04341444b0181820f1406a49798122023c0a5808907960a2c2968dba8a6f46340a683fb07f22e34230448f8c62051430c8dbf0a1e00f220cc28907ee072c1b88bb901f20ce420c86571901106620c828907ee20041b881cb1b3e2ee407c85370672123c782887f1926212422485b9874a34d229bc5e91602329c7178012891f469c03885071f4e14ec70f88148833072c1448371177203e41fb89a5067216e4660891d12c2007c28484b30c3218440a286310a6614dc29d89790f86212417c87410fed0a2624781670c660a24247908d0396123c0b3865b0cae0dd420c822506720b6420cc4192249402e1778d69844a09a2631c82b18c5123e4008fe51ad2072c2f4848f20513d861dc881b1ec10b4616883a0a00b1ea488a4b3794b2200459b4f6194c2307c532448f891e1ea465385bf1c8e36927afc0f91b4934564aa80fb1a293a965458773150d376684086189ad320047f28d6920512cde5438b37151535a60e58d69091f195c32d848e9ad31ea46ec45b986ea33042dc8d689bb31e9c72384608b730dd466085b89b1716f42df8ccb095a362a647c5bd0b7e0ecc647453189ea13cc298858a9b6f20046494d8b95d233a630c8ea50c29324e6498ce91bb116e632b865b0b7225845bc4d698cae196c8344cc18812330269dca671ad22982665c5bd0b7e118c647cae90c3125d684e89750566081a5e8c5bd076618424a2c39b0b0f0adc1e741cb950240144048d231b6e072c544430d87ee362a0e5c1cb17a220044048d23061a04345438a8b142245e437e8b90861b072c5e890051002202469183f706e2) (ReplayFast.packedGroup 6 0x24521b8c00b09d602321a2c00b01aa1f0400b814d163e004430c850d09fe0e7a168c80105a2004c00587b711590b4606a82c900150b36299858a859300fc3df87c10029076606a800b0f6a21cc3df840f20823b1c00a8011122a00743b781d90e621c8c8cd8cff1eb9076606a887300161efc2079041002a076212ec08f0405092e3d7801281ab45dc06a4233854a0a2a116c8210ef63f1a101cfbf07450766008803e83930b4c8bd40d5801603543d681c8839f2a5c519824b13f9072600580d50f6e14b20b5c1f3141d04de61f8a8081ab002c06a87a3026e006c3d7801302cf052c67441378016035439481c90f460df401f816b0f5e00541e5814b08c63c1437983d1081608cc4be8c9281ab04dc00d81c901aa002c4008c0119d2052c8ba81670e621cbc10380710b122d5c7864167803633a40a58013045a0a048ba880103b20a0c166839b02ce0acc4258c95040e0dec134881909c201420b3c01b06e2144c30886190c4e052c1a241378392035400581370e461e64398837d040645bc0b581670e9631dc3e4416b9fb621720b3c13702d6002c3978731180603540e4880b1022204c7bc8167039e21ec7db9120839f0b443e44167839e059c782416b80161cbc0e483710b120e9409d8f0c82cf0ce48a2814b12c104de06a81c9001607641be8fdb00820d4c23184ab0c36189434783cb011e0a0c0b388010f3204dc4258c771f2a3eb4101413783921a3c13b86270c360e6c1d284cb02d604dc1a0833906ee3d5a0b5c2cd0bfe098c1bf805082cf09dc164822710021e641018988826f2fe4600856d1efe1f4c641844281ab072400580d5026e1cbc0b3880b10223de40c8816a82cf3c740b5413781aa0a1c0e4800b1c4609741e8828307f6052c1d083a50566079c111856c81ab002c1cc872f03922ccc2c481671c4601b40478137171a022421a819101aa202c2fe86a0873307240058e2300da153c0478137171a022421a819b07f603541cc85ed174d0e6600581c91c4601b41cc808f026e2e34044843507a2066c0c88c5101aa0e942ab86f30976235c2b6c82d15ae29ac6cc8a228aaf08244168a6b161228f21ccc3990a9f0a0c12e439988162e321bec14d07322c7a1b8c06f0d2d072600583710f5a0dc40e4800b0e520df21cfc8c50c620a2c0ba8c7286e30dc41cf852d900222b2216c4b508c90e7e3db800a873316ac64d437183920dc41cc83fb07f2004a1ccc00b07321c8c3988371073e006c0058e4722ea081c03888c518b10e7e1b8800b1c8e05aa1ccc1c900160df614183fb1c8d0dc61b881cf03910dc600583710296059a1b8c00b0392186430a852d0a1e18c416c8173086a02240b3428391023f620e7c2d90f9107260e4800b0f5a002c14181cf2096002c394825d007e0d4c46289790e750a0e0058283039f1ebc806801281ff03fc0e781a08507412c005872904ba00fc1a9828308c61ebc1e5403f807e010437943538c2218540a58fd908c60102141c8c500161ca437987af19020a2c0a5871f073d07260058283209607241a98091097216f42e285ed01f60dc419c8801045e341c3654353839220041be835322fa1f221a9c00b0392412c1a9837d8732002a0e4c00b0506412c21688c50392024404988010f6e153c2ab800d0e620bf42dc8817123e0df440584468aaf16e46b6454f801645bc275cd07091f12d457a41c9839210b4400861b15222a2c60f89b0885b2cac1418b1f0016184430a814b085a1f24247916f0a2645d40388801021a081a247c5e921220f0c1cd442d8c2a052c0b3800a8733412c78e87b907030054009853686a73f6c2de881103b10d1626591748507200400582830f6e4022177c30114650a0e40081c9201109768258f1d0f72005400980411fb1076637982d70f9107260058f1d02cd05ae3dc801282cf1ee47744127942e39cc558400d8aba1bca005c00b001a1824324887302ce103c2088801024e1ec43d29041002a1f8c00889e503b224544be8773160e466a093c00d1002002c324816710e620f42068edf0c1209742fc81c90af21eec2ac86990d42186430d814d1ffe44840b5812714c62834530856d14cd049e1dc8126839310442078da5002207240b581d884bb0034400800b0c92059c4398edf0c1209743dd8559180218444ba861b19310976208840f11b50766208840f07a233347dd824b121d0726208840f07a23b1c66689e511ee466a006c00b101200340ec864502cd0036400800b001a19142f2885d0b7e076c0e4884b0506329c6ad8da507f20972141c6450b7e076c5e883b30c4a1a3c7ca86cf07360fdc1fc8c8f08c2071c2a786a08393002c00686450bca16fc40081c91fca1cfc21641db8296066c78241c9801a002c322885d092217942df880117a20ecc30d861902960724647828312fa3fc41a9882107722c020e4c00b001a191442e83b30c32052c2f28bd10d1e1b3c313861b1bbe07240ed88470d4215f4230840919cd076e005800d0c8a21741d9861902962204322885d076617945e8868f0d9e186c400839b07320e94093cc0110450036400800b001a049c0ed86470c960bbc6198ee085df20047708b79124a1fd20edc00d0016212c40081db0bf2356c12e83fb07f217d42bc86990c362514347425d84ae1f0a0edc00d024e002c0ed8c031fca13ac3fa42579666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x464311861109f219b405182ff097e171c2f9860b0a9e3fa453d460b85fe276c5678a651f4239144d0912d0f02447a2a7c2ff22c61ab4382912d12921ddc3bc825920de0d7488f44bf8392188c3088b750146153c25f90368233072405f81190beb2dd40a586230c2210bc2c1857d0a261ecc478442f90822dd431190230d3e17cc89041199006072405f862316ea18440a5811915c2028c482842f158e2a6c53c8a6507720c0418f80c30a9e17cc2b286cc8a9f188c40284d59c1e168a217c42f14f6458452b442f9006072405f862316ea18440a58119028a053433680a3085e0a4426a4119881a156482e8c81067242dc1a08389023213fe2f985a289ab2b84482906f15f6303c1dc916106021ddc6ff8b6d12ae3052217c74b079e01cc27f83771fc2243400e8bd312e102fe0518803017e29f45688ab9159610bc1859074885f02fc40185f4817f153c05f861b0392028c21784d520e61ecc42188390f62101c23045ed85e634ca20ec40d0839153e05f84d50146072407a86291f0e186c2a7913510860bdc6088d568a9f02fc05184d50c36309417f44d5839202fc21786d10bd910be05f861b100a315a20ec3271d8a1ecc3d8814b199902fe0e480a30c2218541d9841d085e171405f819509a910be20e860b085e153c0e486bf8c2a17c40cb87b10ad117c642188388a9f072430886bf085e072430a8135100a42c40518803083a10bc4028cd50c16072430884f90c2a1ec42b48921032a1b3c2f8861109f224843678cd519b21ffc2a786e10b522a5c7cc8a9a8da3210c78b442f900a10740e486150296028c21746cf8df21c1453a44e180261382217c7b1085d1afe4028e0e883b028c0e488030c2213e420e442b88563ae2305c1c90f66184427c80a3100610764028adf0839181620788388a9f33542e48cd915c23cb43ff913516b61fcc293881b0a9e030c0af80b10b46181408280c91122219c3c38779157d153e570831e8393072432f865d1006153c3d98f028beb201487645b193ca3eec48882d189360b422a7c8050cb20724051865d0cbe10ba270c54f13c110be3d986bf0fc61be44f2437780260a04820839a839320140e44371929e275c7bd8a6286a70f4c81a42d18e0a393a147c449220e11320e4c1c91006028c32c8c0120fe268417f41c99006028c147865d03921f1a147c65f0cba196473c840f2082335c4f28fbb00224564488428d9f2a0e72051c7b5100a1eac3ed87c10f7e0a3c05183710cb2200c308861509f215a46fe819516fa12dc02086f10da201c414681e7083a07a41688c0715a90b4660082d114f21c4455f42d1934210ba147c0a3051e19643df837d05a23e1c1a9841102963b121a9c7bf0be90b4630a835302960b421b8c65921962dd4689819516090a3e3ed80a30cb2185414787c10f7e1bac8898568851f196430a86110f822c7c0a588f106ee14da051c7b5100a0dc427080a3051e188c30884f90b6220e4420860a851f0a3c30d87ab170d1b2e0cb86898c3213e430445ff8e2e29d2147c4e10c2213e43d5841d051e2fe22d8c6110ab217fa147c0a309c20dc440186110f821e6460086150f7e16c42ff883910aa15a409f81490d1234bc14746978e1a2b0a344c9ad01110a3e00d84630a060a3c37980730c630bcc222824d057117fe30a819705050dc640287ab0fb6138405186110c2a13e42ff87c106e2182e42286099802413c6708b391d6917fe270861109f21bd420ecc01083a1d5c3538ac114ea30f455843718f7e20e40cb801106e113863d584e08bfb2b0c5108a531dba28ea270c4e10cbe19742facb051fb117b630d8805170d138637a86490cba197c16887c1086a22fc4888011003a24542b7865d0cbe39c416ac8050fc5028e3da87ab100a1384051879905a90dc647884f906e21efc16843718f96123a051c0a306e217b430d87bf06fa33a40a582d1227517b605187c10c22185458f84f902961efc168848f8b7224521b8c0a30f82123c1b880148147201405145e5878223e2051c4e10c92197c32e82d10dea1f0421a87e3002222fc488801d01462452270c4e1100a17943e090c31c1e1efc1e545e589c2197432f90651fb113863d584e08b57307c7d244e189c220142d587c10c462dd4308814b11e215641bf45b996721f8a2d5c4e1100616ac3df837d18021f042dc861502960b4448888bf002a3c0c3f18711187a00722dcc3fd09c21efc1be87c10c3640341688015227516ae40187bf06fa1f0442a8f9b05a200543f18f991229138640287ab09c115b65688773158513a67e384e88aaf1c443898a0e89c3155c2b683fd0c9234e432f879909c210d40ec82d30a7a165e7ca839a8adb0ff417545578cba197c16887c1086a2784008854f87723592296c4ab09d913ae3b3851319d201bc7a644e18cba197c1bf4101803205343058101163e165c06040ff8822052c07f44bb9d9214c221ac65d0cbe00521cfc011002a00ea1ccc83f0cbe34f21bfc4bb1fb10dee11483751912340a0ecc55908c63f6206ac0d503b2197c1b8c41120190d160a5841104b9076606a800b0f56076406a800b068a3b7a0ecc0d503b2002c1a2c65d0f823ba2168c7c1002507660ec80d500161f041a282d106e20dde3df801286e3002c397872303b20d1400580d50f820dc400a88bf0fc6244400e87b5189e) (q (ReplayFast.packedGroup 6 0x2fa15cc8570412088461b8d0905fd049600987b522a100ae09180970c922dd405188050c462c0c79c87bd100617bc2d180c31c5a00ac7cb81bd078e065c0ca869b0f6a2e042b08adf01ea1304279804d024a0cec2fe80bf869a097c6c6402b9b4a3c0c0098eab005600ec02087b509e63bdc3a48bf113c1025e05f8123012e0ddc2cd87bd1606431c30a4291809a3aca079c713143d025e05180bf08fe11d424184670246200c079846115be1eec2cd85990b421ef43088615204e05e47cb808903e238dc0c6819501ea079c13e88390b7e1d8442a84bb0522013c42b82090442025a148c12d029e0d0c21c843f057207a45a48ea283cf2b54561877b03cd07c682488fe81e7028c05f84750906119c09188030f6a03cc21841e795aa2b0c64b8aca81e7197c32e87bd1f9a3dc466b82e913c902fe0918377017e1ed431480a3097e16542cf80f300320a4407a87bb0b1600442768ed7098103ce05f859502460ddc3da8629097e03cc07a80a303ce162c27684911006201430d81f085231eec7cb801083e32b7c61b86e10d4a2daa0f3c0910a1a397a079c12301461eec7e68f97091d02fe1bb861502461ef405f8149131902fe05183770c2a02fc71685a30bbe200c09187bd100a18446a485071e722c0c07987b501ea2b7c26084f1052200ec0098179027e01cc0fc827d03ce082411090f5012f33644028c370dce342401c8ac11296274c5588a4b13fa28cc54b80971c9503ce1bb86151006048c3de8f391606052c7e681f11e0502fe05186150c22352409185071e722c0c2fb80bf0b4603cc0678fcd1e9a1ed42df80f5098213b2218c7bd0cbe1974218437786ee197c32e8805086212fe3de8122892f268451244618f6a048a229c9a114a50dde32f865d0246200c3de8fcd19ae10d400881f1917e007447987b502461ef44f280a3098620147b886e509b61a945cb8eb11269048e1bb86230c92417c1bb86490c46184427c80a3100a2dd42f785a3024640dc1e386088247028c1bb86230c9217bc30885a316ea38b40918805029607c4600846117ed048e2bc85550d36048c2774377900a0dda1c6c55508c633a21bbc37708a6413c1c68f992089053e1bc85ac80df2bdc0378073092e04fc00a406f80de140c044814e876b17a41da4453900a114a247c01501e5040605185df0bee005c08044538fb60ddc3088615163e13e40a58c010ab2114c3e384619a5e3dba229c7c1002a004c2474377900a0dda0d3c1a71add0dde401837720fe200c1bb8ad115861a9c66b840f18550dde32f865d0146130c1bb8435117e004400987e3003a24543858e710b7242f42b383f588aa2d0428b437790061f04051883706ee130c175845286ef0b4c3e080a3106e130c40183771796114a1bbc8030f822b7c66a80a30cbe197426183f508ce11d423f808b08a60ddc7ca8c010d822afc560916114c10fd63e080a30986200c1fa845395be33545c390e90a4630dc370845308da232c46f84610a8e145a230cc010eae43aa1fac8030f822b7c169883707360e941d181450c1e1f0466a8c010cbe1974640865907ea1b8424884650116352c0f484cb122e1b0c4a68a3287eb2af46158cac8617148c28e867c85ff28cc79481ce85231d2402784f0817f03342fb85a2814702fc3d288050146200c56a829114a63c845614291814602fc40187bd0f7604667cb8f02814702fc3d2880502320bfc05f862316061844283858916ea0c2c0c6869b0b8e028c3b2880315be09642f98f39029202240e88f970ac60a440bc81350cda1d4c4148c3707fa0ebc1818c25134242cc81a82730a4e0b0c458911f11820d2c1ae83f487fb29045258ebf14890c2e17f8623017e2c0c18587bd08610c2e05182ff0eca02fc3118b030f7a3dc44f289111d7e3eea17fc0bf0f4a0bfa04bc0df06ae3a7404b42ff85fe046405f80a307fa0c2c49c87bb08c21654217cf390c2a12f40ca8b6886170ff405188030b9210bc1858a7b148226843bd880514e90c2e2a78259097e2014266830b153a3afc560430b9b6a15bc4448c250fa218743bd830a899b2a5475f8ab086172a5c24d8deb061512fe5228ebf100a292a217c0a314ee2acc56487170ade10bc3e8446f967e1ffa217c77b100a2af21b8cac9149a0dc451a43fd823202fc8d58071085e0ff41e18f8c885f02fc17f80a3100610bc2a787bb1f9a3e5c6d28015199a00444f0802b00622f8448888bf0b9209647dd8b851ca637ac2b28635194110be05f80a30f763e5c4f2430b899a0ec44d088770ef6233c23742ff8f7a02fa0e4d0f30725046640180bf02321ef466b41199006196432485c9014602fc32f865d0cb218cc3de85b0817f072405180bf0c4618441d98d130146200c08c82ff14fa2b445658a9f136a0c2c56a42ff817e04640e482ff0f6607c43d88569080e17c21c2c5f31ce90bfe05f81c902320e1433680a3100607c425f85c70be60bfc482842f13b62b3c1a583af122e26841508781223e41ca217c2ff06a610bc2a7c6ff0e0a29ea217c2ff20e609641a583af122e26845c283ad05421ddc47c43539fd22b220f8c8451e2d04660e480bf16ea04d40518803023229f45688acb153e29a44da8ad5108217d40f88a5306a628ea08cc1c9017e188c3088b750232210421785830afa144c3d988f1032e20e208cc1c9017e) (ReplayFast.packedGroup 6 0x20e412087c7108606bc015827884830c3c0a1838305360cd41208870866b066c0cb80e316d10a6e0088380835f050c1c1830f06fa0d141c0414380562a3c0a187bb005606bc0a18383066a1ed414d87a51276270c5428a8114863ba45448ae5151a36d47258deb112a05e44c1893b06060ebc58c89f506c63a0c5a4885906ff04e40ea839285370c3c1c1814305360cd60a1802b035e2b6c1c187b51276270c4c18a851502290c5158ee9151205e43d28ae5151a392c1848d7d1bd62cfc1bf8859042e0f94070833486571e9467c429b805606bc1378433065509be78f8838835f050c3dd81af005636720d7c30f02863c7401583830f763ba20a1c1e7028600ac187826f035e2fcc421829a835f09bc1d481ae88b3321c0f08238835f0c3c07a802b1516290c0d78a87005642a41d789a10ed620845a4861b03d2184482e86d8835f00ac0d743a98056050c137845d15110e361a58a2c85bb21dc616885f06fe038474e42c982720e4a137c143048300ac5458a8507061eac546876f1342290c4c189c3127604343d58a11151a1efc3b787191dd205e416e414383ce0e34164802b15b624ec4e18983150a2a045458a5914860904544902d171e187430f835d0752207c1378779028632ca120c02b07060c3c12087bf09c220e21c6c2c9064e0e0c187840d107221543d884da859300ac1648279948609e422c42c980560b241c68a8c868b0d140a5801b19d10e363d8802b07060c3c6ce900d1dd10a6e14d8a80859300ac540802b05921f3c14dc29b15090b263e78855061e20e4164838c881f299451b8f7b149d0e36015848e859321543df83831f360b24008838d081d138620a8ee8899f0a9c145437f962a216407084ce8593004400982c90e4a0dfa26dd00d1999133638b8719141d103e008840e81e70e7c56a80f315810e7e6028e9114410dfe009837e871b1efc78189e1160a005400987e3073e245400e876d188a33fc38587d108ce466c2b0838c86ff3c0c4f088bf002a24441bf801d0ade1c9c760919a897f10ac56a8ac10e2229ea215c42b0d2e29f225dc0d71985103e45f8015002624443f18915189e00721c1c02b070600ac54787bd081d12861848460881f1ecc207448f87a21162230c3a91321116649d89c314862a2c52c8a2b07520c241a889d5103e1ddc3bc83911cee0cba13ec09309d609f4045440f80562a34015840f0f82290c49d89c3150a2a245458ae50ede392c40e8dfb0fa231fc46f861d08b2150427d443f80562a2a215c70b0bfd103e3d9840f011e024c187883919020b4c42a842b061e103c01587bd087e20e442a87c108bb40b4515810d1852284221fc02b0f822a2221acab30dfe2ada218c6391ddd0a6e5458a89138624ec5468ae50ede308c3458dfb0fa61f446f5861d0c3e0a6c2a08c5c883b00ac54643d788c6397a187c65f0cba0c3c1eac02b1dd10e3639984f0861f1ef4015830f07071f04005430f80562a3c015865915021ecc1874311888e11347ca82b702da0f32187c6590f8200ac56d8633005624ec4e18a85151640b45468a8915ca393c250849f0ede33bc61186950eae40bc30e829b18b909be1d48cef1e921de43bb8c2d04de1ffc2d78311061e0e0a137c8950ffa164459f826f07ad0e0e24f885886ef2acc3828a72869f1b3c53b82ff8e222af2174c34f14850936015880683cf00ac5474127a2c22962051c127156901be2a78a770e2e2b22015c0a3005601bc324884121a101be01587a500dd050e58783d51c25048e2e586808203044c4d5406f83ce01bc82e859b0c2103fe026893c80df079c015814301fe01bc42187b1020218ac3148d3d0c05040635f802a80df2014037861b01fe406a071c38d0c3101be07f802b0792050c0f388030146038c3088615020238b42d185df048a048c3d885690292065c41c834106761f743f4838904420934494806e8247028c0f386150056200c07180ff0c22040471685a30bbe201409a8cd905fe3e6485541018bee168c21880cf206e3d340cb85bf10721f9c3d58e3281ff079c01588050da2050c0f38803014600ac0718123070618ac7c3841d06ee04043d880ff087d040601580a302020ba21c1c14303ce184430a8b1f0296156421f412383ce200c051802b01c617dc17481230296104430c8839071a1f9c27642e986fa053421886188247079c01580a31006038c0a185f7086a3e1c20e862b0c3617dc0e6843f0af613dc02681231fce0e0c06181030259048e17485ab024510fe00a84e0886b184430a8b1f029623c421880130a2601041cf8581133910c62bd858686ef028c2ef8d8a869b17dc70542e98ada326453442b9809a0992071c72b01c5079e015865d0cbe42b432f865d0056028c40181e708ce120c0a18cd708ba1f8c37c87ab13c909f62098ec283cf197c32e86590c6600ac05188030286335c21a88bf002624544cc82d500260e7c02086a70ee63be4483874309e2158440f83a503d60ee434089e10346210c17c8c2082871ecc015412586e60134805412385de13a205fcdd1135d025e3b98ac68057048c04b86490c462dd4581802b02862c5c0a48dcc8057048c04b864916ea028c402862316063ce43de88030bde00ac23381251f2e158c0448e37031a065413e87b50d361a745c08adf03ce158427288450b4224f415c83890676))) (q (ReplayFast.packedGroup 6 0x2d344b6448f80260054008804100763e444cc85850e5613d2239c02f19b911862c786b30ffd11762f18ba081d718b46bf403d81de03ac125803c88b316ec0ce8fd888833db4379443f978a03bc7e1403f9e6212dc1148727001a3d6c01f8cf71eb23d7a219c02b155610be3d28aa8883b272c01589e6882f18dc209ca3d005628ba207ca6b005629721f2cd2507af00ac1db43d59baa34c487043b7954a1dcc55443b593422902050c22501410ec67628caf07390ea61148b50874f06741be43999f023dca1c1c26904ce0bcc10243539e620ace2008880854f12ac23b84f081cf01341bc835305f23fd464389610376039c03682b5054e0acc0ff8631089e360c0cd85f70252034c7b586f10fce13c2073c04d05f20de47fa8c8704460e0c0dd8073040a039c68f84ab08ee13c43f381e1089e066c0b8812881cf0de406580e6870701c42c0820509021bc427842e988e6005425382e887030de4026845904d10df6332802b0cd10dee0e08bb6805f00ac017437185da35a21a9c22705da09a21a2c4af05d315dc27842798126023c176826913a21112126c0b31541039e07381bb175508061b183071379079e3ba86a7183e312412985e4831b154c2af86a082fb16fc077829a82f700ac52341439006002a093c17d02f60cba08cc5d514f503d628b82710eb900ae09380f5028620f4015800b0f7e1f0406a87b5023206341a2412781ea00ac00587bf0f821ed406a83990689046607a8801028600ac07a80d50c92002c3da88730f82105c3d5868881eb03d43dd81270232050c32480f50f6a080401588390f7a3c0c2088d228233049c08c802b01ea09343da81e71a45093609381430232294c51d8309108a29a41e983708233049c07a87bd0231049e07a87bb01ea049c01587a51519049e07a802b0286049c3de82788403050c3248ba304020a6c0cd819705d1049e093824c85d32e9c5b486190bc60eca0f3c1430c921ef43da81e701f20a6a126c02b14860d7401589c31276050c3368b8f1e920ec473441e7828619245d38b690bc61a3479c84bc824f00ac3de8f971dd103d60f3802b151603d43d882e901ea1efc093802b049a2a32093c353149903d6093802b028603d413ccee9078e2962093c2e9024e03d40a1864904f206342b443718286192423042798056107c13c4345828619242b442e9887e03d4015812705d23e6c1ea87b115190cd63bb877910ed0ba60158f9b05d23ba2187c40d10710ba60a186491846186c595427d897616fa0d5c0150022004c48a412780562a2c0a18845108200ac0938a8c81eb050c32480f504fa080401581ab151d09f6209883884030b645d141ab805606ac3d98a8c835703d40a186490cda1f0401581ab0f9e08042028838849b1dbc0a1864918463c8c6fd41ab81ea050c324860481eb050c420884501ea2b4456a8a690ede0cd40a180f510822b541748ad081eb09340158143108a210404780930c920d1420987c105ae3d6c187827d1cbe0f5c27c887523022da430a8f4d0f3a2a340a1864901ea182436c8bef03d21a4c0d54345849a050c4228841061e1f041a2837112a6276c207434594a2138c1a243718ede0dc43568143129244b427c861b22550d160a1864914a2299c2508a38861f00ac545814310820ba420e424d82862114420824d0056404c20e424d8286093416984130f82211442083a31d9a0c3c5688acb15aa29a4510876f18bd0c3e0158a8b14b22b945469031142109360a18845108209345688ad514d21dbc18783359e92294a187c24d15a2050c42082e915a909363e0802b02862114420866d061e08061268200861f050c420830f153a0ba454d430f8056050c3368841108a1f0412642e98286192461186950c360e941da424d92762a2c5448a5915ca2a34120c76f17a61f441d38e5c840324fc4e38a45153a296c7bd8a2c83c306ec7c741af85f2321a0c6c65f19b5050e0a1802b00161ed40a188010056050c005830f031a1eac0d7883901aa0e64365418d906a07840a1883b035e00ac06a800b061e341c6ac818d012208042758f0919d1080639784ab06f63dd20c6c14310760c3c0158d591a0e07840d7839901220354005820109d633a40c6880f101a21ec09682e884031cbc255880d09d907860a1883b035e0e6401580d5148634ec6008f48835f050c01580d500160e0c18787bf0ad1050e0158a8f02861eec0158143061e1ec42ac8d1c83571d1c527414994c629dc1db8a1a8287050c1c1830f053605247cb81af01ea090420a80f9107209bc5b485bf049a06ac10084d906760d041b68441046a06840f0813f0f221b62120c30f028605241c1829b1f2e06bc12081ab0f4a0c3c015893b13862a145218a2b15122b9454689f506ae392c6be833516fa06547104335930624ec24886e10d5e0ebc741885883573e5c01580ef03562da4217858d09790cae64889f48483050c0a4802b061e0e0c14d8f97065508060158607127106be3da8148835703bc7874149861e0e0c0a1829b005606bc19a8839048203d43e387dd068a03e45b485bf06fa06ac46282010952136467486d90292347c1a042018056234c25e86070db2006c7c18200835703e45b48dfd20be19bc36c84631a3e06aa1bec143061e0e0c14d8335107209043e38843005606bc8b9434582860c3c1c1829b066a) (q (ReplayFast.packedGroup 6 0x14e211ac9b712ee02020f2c1c7109a113a074ca1501d2285c0158a231ae635d40c08a0b07ee0d0c1b189eb1b3e284c31b802b1056288a0a8ca1d0ee62862094c53b00c2161a074cd75068635cc1b18129109a287c4228a231d1e282c2d889eb038e14ac1d283c3078a2c647d5833901d207940a882350d2a287211ac68f2206320419c41e58746079416782351f8a080a295c4450a5616e67d78338825327ac0e381290b62113422482af1f5e0ce42d8c40307ee288c7478a0a825327ac0e381290b72113c17b85b08b7327ac09485b907a2100c4168a228b7327ac0e3844d055e16c63478a148253071c17885b1002610040768449089a0abc2dc85fb180604a40b88fab079916e60e386a31f6116c60e3857d0d3e191c50a42f185e23fda141cbf3078e0a0a0d3c67f034e19f2141c653002506563298194832f157c1be41958caa004a071c55b033a004a006c72d0f4608a400683410de60bf40ca819d01c500363d182290e5a1bcc00682831c3a065c071c0e3155d16be1b98fdc8b5b006c6ca45ab916e029a2d4c7a70f52004a0c8c191031e0d022cfc6f723321f422cdc36d177116662048f3e8b2b1bdc3bf458d94f629d42628a7688370f4468143a187420e6c0cb841a859b0b3475945898cc6004a2c3c39d055605a403945698c7a39322b3c287074115964268fde8063101c2028030853707e414d88568ac712ac2a9c47509d9153e50185d31539151e25b85418b7a193429cc5c108b216f229bce41153e28142e88a7c8a3b063c34d432b86562a3a281c55f1fb113c64c28a8e89d72ef44a544e987f60e6a272c7b709c71ee400944db87f6004a26cc5c50b7e12c430344bb954a1c2c555408d954a2aa40318aaa81171cb417c826281130224046808b002504fe09f861689433e541fd844a8653071c2fd814e85fb1ebc3d6801285ab40ec83642a580562a4a0f5c02b155506ae0158aac80bb0a9417e401f8bf6013400f402983da0014014831d02ba362201fc03f04523cc4440819b0679010601a8037188e25ca00ec37917250056566802b154d004e25d80118022258400980151b4a017416a8f03105200748cd83290356019c3f181eb13ca004c00a801100823f6439087c886ab1ddc40e43298026004400a882d13c20ca4415863307a224048d38071235625b2194c2d5003a466c00a80130022240c029882c83d7005400980111b4a25840f5896716c6128485141eb806227842508bdd1f9500c600a8013002225b40f5830105aa3c0c00e919b0e0e12847e581eb042613841aa8329002a004c00888f3119200c43ff8b1b1bda1ac435783ed09b2327c26d885e89c320ac2a586e689b73eec00e919b05aa3c0c00a80110026084c1aa83310082369406c8bed121d13666f68e391bb6327a1d5c7fb060e303437141eb802a0044009896706520b54781801d233612847e588f3119236944b0836109b61fec26c890303d63cac02983aa89b735ec48184d987ee0d02246c7f918510ca63fc82d51e0600748cd870709423f2c00a8013002223cc46483291f76376c2c8858f091a19042d49128891b12844158fca88e717bc765432989423f2c009801500222e2c29b425784260d5438386e30ff60cc419681870d5e1b9c70c856501be038460c88591cc624da00ec4bb003a278400a8013002236944b0805d80ba20b201dc01d13c200ec12b429b854a099212bc015002600446d2896116ca20bc5b1896680bb0f441ef8df2803b007445f84a11f9620ac01dc6330c6e0a6c7dd401d803a3eec779829a803f16143a184f4803b12ec16a8f03091e005400980110076258400f891100ba279400e870509360be412b826906da0de4663890f01be346212bc2d508e6017600f89110cda004c00a8011008236944b086f31faa1cb43938cc71bb633b402e401f8026005400880410076258400f89410039007e17c884d0b0a1d0c13284f509e21fdc2f786d7091900764f280150026004400e8329035600540098011105620b431983d11202007c6638aff04ad0ca616a8f030dfe005400980110d5a20ac5c88c7f105a16a41e887ff003e0ca4663448d8a72123212bc2571205017620f823b002a004c00886e5103e01744b3806903d5017616a8f030dca207c00a80130022242c00e8c8302c21c4447980311a5a2bb458a88e1116e188402e856b17e912ee7e584a180563372247c08305ab200c77440838026004400a85c712aa3c0c2508013002200542e3803b1b4a3eec7c889990ba625b448780830976071c8cd8131127a0dbc0618cc706020c840f982d48107123c66389e11e063eec2e9890f0026005400884a10b8e00ec6d2830109b204ac0d1808307be3f2c015890089b3030c77b448f93c23c0c7dd85d3121e004c00a801112da123c26c8373100a466c0098011002a007448586e519fd13667818fbb0ba6243c0098015002212842e3803b1b4a2584098833f03460f4404144a189420d744f044a18b8e004c00a80110082369425089070b8212ee2e380150026004401d8da51f7626642e98bf1121d12861a185c7002600540088041007636941b4890f026217040e38998891f3c0c2e38013002a00440208da50942170424744a188e63c0c25080150026004448885d5117e3e442e38ef30b85128678185c70026005400880410076369427a85851332) (ReplayFast.packedGroup 6 0x359a11acbad162902be521822b14a60344520880514961c4449789b703ce293c0578afd0f462942057c61b148e29245218805149608ac52980d114821c444db892f03ce293c8818eb1147e08d4057827d144a33641ab81e907aa23e41e08cde87ab08ac529861b220628fc11a80af100a292c0688a410e221454293851f07aa3d8c337864b03e2143c30a90f9044643f21eac7af0fa229421abc91702c2206c47c85230d9109f613e8d00815f20145258eb10456294c0688a410e2224bc4db8a0b1d4202bc4428c2d059f0f048ca427d87fe10047b142358456294c1a1836118ea0d2c5058a251a062c641ff8f62815f186c1158a5301a229044028a4b0e2224bc4bb8a0b1d423c4c11a881b064a0c740578f10846b08ac529892f12ee3be46de87fb1dda119c1908201018613fc4f740d18986034411a8a4d0e4a1ccc3958658846b08ac06886db005e291a068c22b1c4e03445268a53149609f4167866d02f60d5c3e78a55148a26dc4bb8ddb1e2a0f5451f8f9d06ba1bb4410823510d2149445d88fb10fa1884758895a87ab0b3c1158e27100e17bc0688a4d14a6292c37c866d02f60d5c2c28a55125e26dc42681e7149e16a441581bf0ca90d5e7138cb8859f034452682cf0b3d09f60688a4d02f6295413e82cf9c4e292c1158a531492081c49789b712ee21f478a8bc9175a2bb4758919e84fb05ec52a822b14a6178c167832706ae0f54679863304f90d5e71383568a7f071c426801c86af0344526817b0456294c52586f90bc619b449789b7197221342c281e7149e16a40df8b52859f0344526822b14a628947138a4b0df21a94167841f0cda05ec52a892f136e25dc65c8f1503ce293c2d4882b105a1b840bc854b17a90b3e1678a5106ae191452343578bc60344526822b14a616f42df849101f20d5c37c8e2714950d5e63f85a9149d0b3e29f8a3e81a3034416783570b3d0b3e25882cf15f10d5e068854109621bcc10485df0bd6081c1158a5313de0d5c415863309b2035c623454189621502068ce2702f60344522865d14aa33b43f08a551c62207c0b0822b14a629446968a4b0e1624bc4db89771d621f4428f8b71162119665258eb10456294c528870b14163a8444286588cbb197c068865d109a0bf42c281bf148617bc35186a10c363da40cf882105ee306a32fca49148a05ec86e465d82f60c9c48c8a5481a32914512820701a2290c4028a4b0cda130c1158a53125e26dc3248a0b1d421c4c0f388851d62293c3d18659949624bc4db8e310fc2207c68581611c91195631986a08ca7061c4174649845234041b68c888c6b071c1b7844c8c631c44672460b8fa61f5438b857081a3389c0688a4d0c161e8c84940d18456294c51f817b14aa0d74103866d01a2389c3838a4b0d4a2d5437685258e0e08ec4db897714963a843528ee7160e1b1458a852511ea0ee4607832502be1882068c22b14a628fc0bd8a550c160d743e7892f136e25dc521880514960ee435286f910423ac478a8b550dda034430745ab82b616aa307c87d1e2a2c42305ca3f14a214fe521880515fa292a103c207091f294c115c8031485081e5248a251486123c30d861d0c3e291c0158a550c1608ac10382d598aa2912115c02b197e2952103c02b14aa2014525820704562e2c3dc8f99149d08ae11586570cb63d8a115c6110c2a08ac2ac8f62845703e42e28cf7096e43e2103c9b7125e292c0158a491d622c3c45c8a5512ee293478a860f040e08ac7b181791bc508ae0158a55136e25dc29f806b15d9081e5258a4d0d4a29247588093011e08ac19c8341040e08ec1b68f25147d081e30a8f4d00da00ac16a82071e72443407b422b8456089440a460f80562e2c52a460b944a29245218a47005629544f786491055123e521880514962924512892f136e25dc30589ef0c1e29542478c0f190628fc5288631149a3f44505871310420efc1e08885161e227431a867f0c9318cc31b8dab148918d662081b28c63303c43e8d4f1d623c54669863d188219fa247c8051492172c5228c7b0922123c58c9134891f40f452485cb148a374c5268a4b17ca123c59d882104123e7416c8fea8c1f20145258c0f190628fc5288b1906de100c7dc83388c17292452185d9103a20145258c1f0ef626dc7588785125e353c5878e31149e25dc2198a551b96182c5768f150f462932305c63d1e150d4e1a98d008c13065441c459f82f629520c2c185031641e22a0c5e30a8102f601580bc84bb1a942cf41db9012014a0a6c0fb04b9051e0ce81da828300ac6c040898282022207dc147011103de07b80888197032c04440cd819a0222069c14d011102a60548088803300640694017802e03ea07ec01701f9040e00b81028c0b07ec13082630e7a0142141c8450f7a0a0a301c04d15d517fe5578c55152505b60b681630acd17f600d84c08beb04f48ae4569905618ec73585688be3269448e80888bd3035c0a745438a861b9a2f2c5bf0b8a178c25e452d88ee14b229dc1c70bf61a6a158c53b0892111c0b782b100e507ae0f590188b930d2c18085c3877e357440f45bb955600ac56b90191055050e36d81428a9b383c43a854d009a36c22d6c5ad0705105e51884171459104620880128b631eec3de80128b0f3a3c524453984462d42060c0c10111101e203844a82d305a41ce42cf8abe)))) (q (q (ReplayFast.packedGroup 6 0x19fc58a861f1e011986063866507ae349404b81590df22afc415863d175a11cc6e486f50b1215041ba8c01082a35846a78d2d0cf917e6066812e88b712a423a834c882b17ac026812518de06ec6d48551002505661eb8d250986031c332841f012e11cc66a8bdf06ea45545d68159157e274c3bc882b172220b463f863d058a3ab44348db511ba116c5ea4159818e19941eb8d25012e2eb42618bdf06ea30043e787730f0e276c20a85f91882183c30f815910411056063866507ae34945d685890a8211cc5ef85d90a4a353c3318b5f179210545ec8d608bf33c545d685f90c7a183c58a861f11ce461a2fcccef1cb61a022c4c0c70d7d0d663308588818f031c31985f8818f0f5c063413b909a0be437240c79802213440484730ed604ec06386550b0a0d6417b866886b3300409d80c70caa21341ac8ea48b5b1de4415882d1d5a31fa2b1c47319aa025c8aa8bdf06ea19fc3318edb157d0d667b48d78818f11cc6e4835919aa349404b820722aa05442d685250cda20241ba84c3008a1d3406382db048e0844415882d16f6062c33f805510c5031e2d685250bb611cc66a8d25012e081c600884d06ea1dac36582bb105620b40c580c70cfd04ee2b1813a8dcb1614591413b827606fc60082f91a4a16b4426866d012e11cc66a8bdf0dca16142be865500a2004c17f82bb22aa081c3758abf0de20e941e084470cc60db411a8d608de311cc4048c010a960be416b826504d207a41b689171ac11bae3b9882b105a274c5bd87ee812f11cc04b46e598020be4426880908e61dac334c54b0fed04ee60082f9109a158c225844d074a0db46b0866902761a7a334cd251802160c7ca86688ac70f442b145ad980221340e38ea50b5a44dc36b838505ee186c37286eb184e4292375c473101230043b5874d10421b2c1d282d908951b967528c01109a16b41c285f31ff615f430d86d705ee1ecc0098c2707a916b660083570c6616b236bcf6907091b46401856c8d1f266c41646899a9e19fa250c1bf109a1fac2c184a08cd32bfc20a447398020bf42fc8633003a35841db802b1a4a11cc41683e7201a10522fcc3b7005616b64158d248ac720b46924473997e0f9220aca4f0ee6292a063c3c1018e20840ad8bfc86eb1e143bb8abe8463156c2aa861081ab200c06a40e38c9a1944009401d8462300417e801d0a8203e4071423198021eac69282fd003a150407c86f10bf1038e5be83b6803b1a5c60087ab1a4a169417e80e3098615b400e877318aa20b4415866507a20edc319868f149e08c4860872d045216bc1b680510b5908c6029815081c730043d6865501c630043d58d250da21504118852518aa1994600872b0b0a17ec2b18ea484633004255872b0f563494368854106ea04140278c5508e61992071c6550cd20dd4071804f18021cac23986d10d7e1502071cc0101c61b5c3958c5b082a0cec1a0836f0462004c8b983b7019a43e406044158da2150460083d10b3e1a2433282fd082a2e5469246d78e56316c36b83410462053400946d788160bf2344cc010bf6161417e840b037a067c728869a8cd319540718c010f561bc469285f9997e0d02071c6d10a820dd4600876b0d12124425784ab0dca149402782450cd215b436b8be70bf21614423880301c63b3c45086988daf0e9c67483b68cd3035c2e983b70b6a00ac3198d250dae19a2372c0ed04963d9236bcc010b0a3a941db85ef0c461a6c0c7824b22322dd2344c6d106ea300436b80ed009e1eac2a08c010e561a24239c4731d491a263448d248daf0bf460046d198021b4407c82fc8da32d64752437586ea0ea42a0437598021eac69282fd02f21b441b6915b06ea15b41b985250ba6303c293882d10560f441f0863f185e19fc06b8b348da3340c5c4819b05f900762618c01105a20ac1e88633154a405434790c90da221340df8a19003a0db411480511fe91a3e0a58ec50d1e1852368c80900a6292a17fc6cf05fd1b3632d865700251b2e21b87cc812f025c55e46bf8cca0edc0158c551a491a5e4018ea48d1b0dcc34645c18b821a4e2de80ef0a0500f625b84b900791a360788b888ccb199455846898cd220aa33fc67d157e1e1c4ac467d8ef21dcc42446698b4a18dc80a86658ee62ad2331c7730f0e276c3078ac68cbb19047a9454195361dcc54b435982a20d642a08c01068e358432e865f96320bf232ec15106c215b4401865980160eda32aca790ee629d22cfc3ff0802004a2a5c02f076d0d660a8854b06b229822a5c1510ee60d6453245418a4a0d7c0a8452594021dcc4fe440785ee01ca1fec5dd097216f21eac1bf080d0d5e3d98194840f3cd441541b599120ce20bdc733005d034662081b4815f0344520822b14a624bc4db8a43100a292c38880af149a081c336817b1972079c527835702a60f044a888210c36291c2458d11097a344c1fe43579486201452580af149a1a941158a5302f629540688a410e2225dc4db892f1d622d9c3078cb9040e19b40f38a4f04fb05e42d4423586960c046f642079486201452580af149a1a941158a5301a22904388892f136e25dc524820706960c046268f8b1a9e30b42cf8f151bda08d2057c0af148620145258c1f0fc21e8c52740af8456294c5218805149624bc4db8977148e00ac52a8eb1015e19b46a7861d040e30b41a583011bda) (q (ReplayFast.packedGroup 6 0x26843d281508cc33ac43c18ac083af0a847e081d68cb30e3c1c981831b89135e4018a8300160ebc6bb86b71e4234d43d18a8c88df3c8455541f19006002c54141d183ee075c3bd899f08de2a72091c9c30246200c4f14123813a026c1d7812313760d74214412380b2015403b807900ae01d431c88490606270c4d0877b13be0ebc410861b018e1dac86c89af03a2272c20e85a9139e026c04f83af0cde141c0f889c70c6e048a0f8c08f07161b340f8861500da04d47a68cfd046226ca0e8c61b1386258c03c807700ea016448d805500ae0e2c33685a90f4606fc5d886a50ffe272c310848b0c96135c47a8b75138e43e40e88b3e8cab0e0c4e54639900a270a2dcc34b136516ae4e9835313ad075e35e81d68ac700ac4c5453980562b5c01585390e9e2b1229cc02b0841149670d8a2306c22b62218c721005d0e0e396802e85bb1ccc1148fce817b2a4456b85b90ef62b6438580bd0a4a29fa05ecad70b5616e455d865915ae1dec21884c315b21c2c4f3895f070607cc0fa8a230caa02f416e8aa088630f0430f882685bb257c4f3870b0ef6130c1c181f51342295455782dd0d8210c4413831b062e1df40f4823b0986279c4af89a710ee1f4443788cf009611b457786330c7219dc8d58d6f022a0bcc67d8a070ac6321a218c61d10ee1f444678671118d0b760f681f50ef6268452a89e712be269c3fc87fb0d4a1aa4641881f159a187418b8069147a10c416e43838d861b2440e881f0d52187c30e83bf1a7d02f656b877b134229542618aaf15b21c2c32c8383140e353c75886550cc21b245a28467159a14e405e46618476130c4f3895f06c63ac43bd870b1906207c30e831b10ee1f44437867b1e65195656b877b15b21c2c35b89e70cc10e0e56b877b134229542618aaf15b21c2c35b89e7009a0de44968a3d20d63ac432a80d7188e08241c1866195a640fc77e86a7126919663bd8ad90e16207433c87d087070e0c56687b7191a1ccc22c438395b21c2c35b86db172e1a9401781e9175e0e0a32ac77b0986279c5ac8acd172e16543528935192d16e62108ac48b5b19bc1be86108b5729ac57d8ad715221dec70645898452098a2b1c733159904fe0ba8171027e143c060433ba28a44bc19d451180361442118c36d15e20cec366859f046217122a9c57f090213da288c7690ab214422a5c39b08161024009452595ae30f455d44d78c8a1774311869b0a4a19145ba86230bba344c8658bd115d23d3426b8541819e168a292c64516ea188c2ee81ad0b7a2f4481b851b89ae168a24ac09322ad11ce555802b10562b5a208c5f308062a72207c7331815100e07881ad1b562bc43268012855f100c1b781c70c6a112415785b887cb18dc20743d7819200146f843758936174467842ff8936295a160cbc50bd612c43928692834b06540ac417f81e2399c5e28c0282b3104441c41519d4a1b44063c3e5012f2024239854b018e456c04b847319aa05fc0a88dc902b2081c0ae856282b311cc0bf8dc902b2195460082c10cca1614063915b012e33541de88211d4a186c2f783b710561b8431984910c224174276417f82fe0692160c0c722b63d2c1ba8bad010a460c33f41a5812e031c8ad8f4b08e633545ef837505821be455f89d30ef220b44158ca907c60694616867f1d5a221c2a48eff0dd106960ac86551802031c8ad837517be025c16086f9157e1de44c989d31e9620ac8c286650b0a18cc1de88211d4a186c2f7869b076e2dd40d29120858308ec063915b08e6335404b820722aa3d2c1ba8c010f9e0ee46078dff105a0f8c33f8b1500b616aa151cf65025d09462548552835b194463e41a59802056432a82511052031c239882d133604942ae87cc82bb0f8c416415987ca11cc66a80970d2e15b426182ff018e456c0d6915517be0dd45b381a51e96057441082a3077a19fc03a83e30b5a20bc0ac8633230a149472c866482bb1a5c2b684c308e60bfc0d6815d10360f5c160861f1a6a1dcc3c385e102b214921ebc6970ada025c261847305fe3354063915b035a2d9c1db881b1e9606948aa85a50cca23442928367105637fc431823787c608da0d6c4c308e61a5c2b682ff012e33545bd8540834b031c347415d898611cc0ae861b07ae34941db8b8b17a105fe063835d22b5057641080c71ec1056604b84c308e61a5c2b682ff19aa031c8ad836716ce45542ed8bdf06ea30043e789db157e2c3c3078f1511720f8c0d2882f02fe109a063c0c70ada11cc32c86d1018f05742398cd5012e056436780c70cca19541ba86e109320f5c69282c11e2a18f4344415d87ae025c0ac86cf0caa11cc66a8b67012e056436780c70cca19542ea8cef1a4a0b042398cd522aa2f7c331815d0a4a025c0ac80c70cca19544178bc907a2061c6b08bcd06de367c2a0415d87ae3494415809702b21b3c06386650caa175424a83d71a4a3c543b9851b13b611cc66a9155083e2f7c31e86630c3e06b46da88210d0605748aa86e1105a13245d28bd48a37025c2398cd516cd125604b81590d9e031c332865507ca0b0655f877913a6025c2398cd517be0dd45b38b9118fe20ac41682c5092a3ab45868db5058105660638665012e11cc66a84c307ae34942c481590df22afc4c989d3175a20ac416863d0cc214945f58669058a0b0c374851b0ebd19a61ba8c010f9e) (ReplayFast.packedGroup 6 0x10c5398ae306ee061455881f70db2229c23388eb0351060e4d083af1042149c05682a1004a048c181886711320fac072823b03ae04e63ff80b7000a0754164838e816f02b44d082a1075e20842938123004a2c9c45a8877114a219c44c830303ee312413980b7027201f40c1867c8077004401d83e9156e267c1c5846f1da226841d788210a4e02b4150802502460c0c54688f902be05545b690b30822075474281858542009462486bd04e61ffc45a85910b1e219201dc3e91a1a2aac1c5846f1da226841d788210a4e186c05682a10022041401281230606353c546886710ee2c9c6168891114a22d474281ed189207441eb8b6d01e208c2008c0ad004a0fa426b8123075e0c0c0088ad5140634344d0882106c62ed474182a10a4e219c43b818511f10046008803b03b60ebc41080e50476268429380ad05420094091830313f22a8c1b18bb51d06219c43b8185830a22644528c4906fd076e008803b03b61adc40280e5047626841d788210a4e02b4150802502460c0c54289f50646353c1b18e83066a219c452889906ff07dc5af837e86470ebc4fa83631d0606120edc011134205443a9803b01ca08ec1d788210a4e02b4150802502460c0c0ed90f7063e0eb44338b2703ae224445a87ff07ae02c40c241db89ae00444d0876b075e208430d815109161d4c01d80e507060be429380ad054200940f4812306060db41318221015206144b589fb13fa353c0f686bd10ee217c3ff858f13ee03dc118418593420ebc4108527015a0a8401283e902460c0c1b18bb510ce2c9c47c8909113222d40f6827316be04e201dc4d7002226841d788210a4e186c05682a10ed600940f4846f02460c0c5568ab90862353c5478b27116a076c51081d705f21ffc0c28a3b06da09ac1318051044237d4561856d03da31242458273015200ea0c2c0ad004a26841d788210a4e0a8409188671132135c1c58cfd016e04e40c28cd085270db42c441db84760602008c4850022135c05681f31bd1004626b8485140a076c191838b1442004451d834905250046426836d00210a4e1d7830309ae02b42428a05176a3a0c5478a3b19fa0f9c74381d5052604d45568559112e3cec09c455993460094452885f03ee1aa43ff8b750b1e191454f448583b60c8c33683af071620841c98485094b0eb41f54485909a0d0c87b801101d10fae09180ad004a0ebc41089a10a4e0a847454393815a268415083af1042149c012812306c244120edc66d07260fac0ed882c87d7135c1f589eb070627e21c9c0ad09ae1212191c66d015a135c1918393090b2ab4218c43107061d14561439389ae26841c9848487d702b44d082a1075e2084293802502460c0c1f54393886200bc3db8150864715f4048884d0cda02b40f484d7075e0e2c19189a110421dac30d843705ee1e9c2af85590aba05442b283930db201cc23d8481094a12143098f5522321712242c0ad13420a841d788210a4e0094091830313f20fae1b18e088647135c54784d7140a15f442680ad03d20ebc1f58a3b19fa0d2409a832307262b0c4c08a2105f215643fb876b104a186c3098aac87d707a41f58a2103e62b0c19183938afa21341c984370db20bdc2428f690aca01ca1f5c84d05f20db4135855f00a2434455643938f2e1e6c7b485648647191c55641dd838e03740f2401185f2167c2268669037e04ec00880512015037621b855f00c20372056c303075e0c8c01183e902462684410852702be077435b83eb015a219c48488990ffe1d5432c429786c203a41a58688815b0c0c1d7832313420a5c1c980ad1c4a060c410815f199e19841b18d968d1328c4513853f21ed19fe17c867b909a18d2330c4d7151e20140ee43eb83ba0c0c1d783231042057c4d08ccf09ae048c0588661052e38941c981830272225c44783ea8cc302c40af85270046219c44883eb81920d8c73f41dd86060ebc191882102be2684293876b0cc2008c667846f09ae048c0a881dd01620fac064836306920d6c1af89a315b22b0c51d8a6914423ac401d83911b222eb447c403b90ce226430d813511f204e4556866d02f2122c30a8b1323620df401d80f715e10fae1d788211342149c23781230606222c448889510ce3ac414b8e25158a0b261c983eb0271077618183af064620840af89a10a4e008c66784d702461ffc0ee8363018a268c5618eed211d077618187ff134205443a983af064620840af85270cc2008c1f4846f02460b244c98ac512120a5c71287a307262af405686b10d5e21844328899116a0772164c3af1042057c4d085270046048c1818eb10591198618183af0646008c66783e909ae048c56a89a110420d8c293815f0cf605443308753059119ee73d83e9875e11bc41089a10a4e3cf4091867f07d2009433d823b06c206041d68e8a8cf719fc1f489a10ef60ebc4108f3d0d2a19ea33fc4d71d0119ee33f8155216619ec0ea8f37116519fe01289a10ef60ebc41085271e7a1a54091830310ce2c9c0eb8899114e22d43ff81f70cf602dc0ea90fe87d30ebc41089a10a4e3cf434a81230606333c19183630046057c164c867164e224445a83d683bb0fa41f581dd059119f67498e868cf70ebc181839121660b0c74946778f7a1eec1e380128cd3111c7fe83108ccb1a9454b446f88de00ac331c6ef150511be015846f0d6e))) (q (ReplayFast.packedGroup 6 0x1c1404189cf016e26cc0aa89df03a2076c4f381a5136e08c41e883d3022a26ea118c0b71366020c4e7815513be076c4f381a5136e0c2408089c70c9e00444df8705013e026405f84d3092232f419741db82aa277c00889bf0e0a0a5c4dd8cbf0229075e32289ca822b004405f8e9b08ce26fc04f809909a6124408089c70106273c05b89b3001626bc04d853f05f221344d58051022a099406181e9122e0e944e1844b0bba16f434285a283a320240eb4155802226fc3828e6c820300444df85cf0b4a002c4d7809900f201dc03a805900aa027c02b810110921c4412c84d309221bcc396818313bd040600889bf0b9e020c4e7800b135e026404f81551356040426987050e2e275c4ef87ab13ce20b414b83d10461040600589af0922126c7eb89d68107010c00889bf0baa361431981d1138e00444df80bf0132026c04f871109a6270c24885bd0bc204042e240118022273c04189d7001626bc5a889c70087172c0ed4011813a01e403b807500b2015404f8057061a277c008832312b1004619a808313ae1ed44f380b7136602fc00883031375004600889cb008626da19ac08313ae0cd427289da866b0c344ef809d013e0c8e3b787d4861b020c4eb82fd0106275c3d589e7061a213414b89ba861b002c4d7808313ae1eac4f38585017e026404d829713760a4c0df89ab061a20ac0aa81130c66271c06b845c861b171c2e986a10ca2271a0eac5850f66065409d82f90f62004c0df83d500c21a7a041c08303a90a5e05b829713650c0e1ef914c852f0f7c16441a590821ecc3d881a484f302dc4d980bf013a026c213825187a20f7c4f388410f661822041c09d013e020c13c89de8107002c4d78293135600144db86db017e202404c809b04a2035c08985c7052e273c426813b0b0a020c3b589e7103a30c44154251801626bc14989ab0136027c12889cf052e1a040aa8633138e38ac4e142519356002c4d78743101221342c2830d0b8e174c04189c3138e279c1288be306050c364d58155138e178c5f18f771386279c1288303905618cc2f2429385f20a4a171c2c9137507860268379038e0ca4771819d03361b5c17981e0859302fc8a64297801626bc17c85d50bb226fc4d5829386f23212147c09d013e09e637f87d68113022403942318a7e26ea0aac0b7136602fc04c809b02a902de05b81d5937602fc0ea41dd838e0db42fd873d065201345db8f8101da154c039817102e609e400985790aa214ea05bc639016d040606b8100816f015c02c807500ee01e402a884903ba279c05b89cf04620fdc091423180ae016403a807700f20154424800b135e0db40c18231109a277a118c05700b201d403b807900aa212400589af0306277c17c8447089a0e940df881f0b52025a0eec0b7139e002c4d788450142065478b8123800a26da05bc00b135e0db405f8099013607744ef80b71356176409189b7061a044a05bc09b013e0a4c05b89e7051e1a020eec09d013e077474441db9b0a18dc20e40bf817e076c4ef834b046226ca0c1c70b0305076e1a589b306c626ac0ed89cf016e279c14b828f851e270a14bc1db139e0d8c4d5834b13663614149c00b135e17541498743137d0a4e00589af0b9617544e38415137d0a3e31986371c0d076e2dc81db06c626aa139c7391785076e1ae89bb03b6277c118ce6d03bb002c4d7870b0dfe16aa0edc34306ba26ec404800b135e0be4426853f0b3e19540ee41d7805e272a05fc35d137502b617982211bcd002e00589e306c201d403b805700f2015402c80ad1762002c4f18707047618e405f408393c6176c2e989bf138e270c2c28b810c9e3f9c5a587b3031e020a0eac3b91bfd002e05688030016272a056c05700f2016403b805500ea02b44ac8df913c6019c0e8c63913a507260a8881c8353027404f87a3030b1f5c4ef4183813a027c744415581be044a05bc829083902b604e807900ee01d402c8055013e015c3d189df015a3a3442440ad8f46277c40089e30e3239b2032c95d05c5014e0028a548087192c1fd8f1c8077126c06f8349188e33ac249837500ca11c2002c46f007600141d783030a4a0c7c410815f03510016029823b015a009409183af0606268441082a10a4e219c0eb88990ffe010c05b800503aa072209cc4670b4503962f786a280a711bc1f4803b15ae135c56c83af060620846da8155075a2aec1c88363221241ac1e8867f140d00ee029803b075e00444108d75094a0392029c03b075e135c0088821134202b4181838b0476014c0aa83ad072242cc1a1836320ae0d741e881d513e229644bd8d9f14b6061440290c880a726841d788210a4e02b4150802502460c0c43381d7113204e2021c0ad1d0e075405b403b89ae429c008c03b002202b41d788210086014c74381d5030608ec0d4c0ad004a26841d788210a4e0a84091846f1d1606020c1c9a1075e208429380ad004a048c18181d7016e1ffa029c0ad004a26841d788210a4e0a8409180110076010c43388bd1122135c082841f06060f9c02981d706d632d2021c4d707d22b541d783030716054c30f8155075a2ae41c88343109a071c1e8828e8077004420f80ad03d20fa426b83af06062684410876b0542149c01d81830c3e05541d68393072242cc1a180e907a2075417c82970cf6263c55183831b3e09ac6438293152a) (q (ReplayFast.packedGroup 6 0x3b5209ec8df017d000e37f80031e8e20aa001c82b0dfe0af4416818b027a23940aa8dfb1896207c40e8161052a1464080800309f50af63e982bd17210d9e4ae87d283df07bc1df891686cb148c1754333853e0bae0b081d4828f2b441a58a36827f059c00d814b011e051c09f83fb1e0a0bac101413f828e059c00d8805029604fc0cf861516ee186c0e4413f8296023c762839d040604fc1e74167829600ac0b383330c2a23fc30d8ec504fe0fec6138058868f2b645628ff915990cce0b3819f033a0bae17583330cdd059e0488167049e201401583a50c6620ac692881e866b35545698ac520f6288a199c14b073a3b14283915d027e01ca0d5c1ab202d0cbe6b98a21068e28ea191c665153100ee7ca84468017002c01d430d80162422184c00b1d79007600e800b0ad10c0e00e800b17a90b8e005801d0c1d00a60058028834f00740d34257803a002c12b42dd80160eaa0f3c00b03cd0b2600e8b3e858f00744e442998016220a14bc00b126909ee00e827a851f002c00e8862850f002c00e918484f3002c00e857484b300747764251803a002c6dc4245801631b2118c01d0e1d08b60058c188457002c75641db803a002c2eb41d7803a375a0eac00b11f1074600e800b19a506a600e8bfe801300740044185803a216a0c1c01d10bd055e00e885882ab00740058aec829f00740058c9e8287002c00e8b14827b00740058868825b007400588788103007400580808247002c433411780162c9a02fc00b00bd045600588768203002c58740bf801630b205bc00b181902760058b248137297c1f28a5a80f71c245bd40798abe19aa02ec5571b5e2862020c74309d900e60dd80ef025900de3d8809a806b0b1c02e403394261c6454e401d806a0d0c019801d12f637dc4d18079132e0d841a5896f05ba25ca01ac983100a00dc05b896e806700e4019899f003a25ec01a896f00f2265c6fb89a306963f444b94039806a00dc4b740359bee268c1b0897f0e3a260c4028e6e806725fc01c896f006600d44b540399bee268c00e897b00f2265c01b834b12e601a41f48976806f00744bd8079022a265a01acdf7134600744bd871706c200144bb8041017e3eaa019c00b1bee268c38b809d003a00dc019807b006a244c01c85db06d23d9c655824709a6044c14c856b02ae040208ac00512ee01a402041118c9a0ff204dc7b3002501de38b8c3c803b37dc4d1801d12e600dc01a833307be026a00ec09b003a01dc4b740b79bee02dc4d140779bee268c1b28077016f264c3898e6e803b01dc6fb89a3132604544bf871100f2265c00e896b06e602fc5c4401d9bee268c4c9811512fe1c441ae8829083e260c03c8997006600d401c80b70bb6263c26884d30222044c23385610186068c08b89870b6a18cc4c586230d3e214457d87a30039045e4c185dd1e8902fe4c18df7134600cc01a803901e2261c2e784d109a602fc2da84670ac2263c319898b0be6188c34d81170b45045603c899704521ccc08a8123095e04f40a1896b06e6322419d4143930e37dc4d18983006a00e40828367016e174c122898f0b6a18cc5ba898a827b04544c38079132e37dc4d18983006600d401c8b8906860dcc4b580b70ba6263c4c585ef0c4616d408881130c66030c0d1851b0d35048e03c89970e662b9a08ac0790752265a01fc36d007d0406433889e813b37dc4d187170139035639984b10bd6170205fc035007216d431b809a816f00cc01a85d91b59027626185d51b0d026e2b189a680f3262c4c18143134600dc01c88051676264a03bc805130501d6143827f01f604f4282807280b3023c048854b0741015e0dd8f19029d015621d826904d6088c7c2404b9006135c11580d51505010e116881c8043002c0108e3b00950046005802100662c42005c00b1bf2278a005c9c300ae016403a807700f2015431c884900221c444df86f913ae002c4e78043138e12c437a8c8d0bbe18cc2e091a51b09002e02b805900ea01dc03c80550c722124008870b13be1be44eb8711137e002c4d7809b13760be442681d50276279c17e876b037e026204dc05700b201d403b807900aa18e442480110e1609e44ef40118022082405f80b71366026c008800b135e082402b805900ea01dc03c80550c72212404e8959083a2e444eb8223044e39b44ef81010f5a0bf44158b39029a18cc27c83cb139504060088209016e26cc05f89b7139a107204ec05700b201d403b807900aa18e44248011041206a47fc8bb081370f448074099903e307441640838afa157c34c4011938637bc00889bf0e22002c4d78123010626ac1bc809d00f201dc03a805900aa015c0d4818312b2277c77e81e90115020e4e18011137e176c08089c70106273c05f80990136177408980d70229048e08089c70106273c00889bf1376048c4d585db138602fc04c809b02260a5c06b8b8113cd048e04e81010106273c4e385e7016e26cc16483df13ce193c3e08fee822b075c2df409d813a0b8c00889bf022a176c4d589c30b8e01d403b805700f2015402c8bb10106273c00589af06f2071c14789df05f2079404f8f950245027e3168e98813b00444df81150bb626ac03a807700ae01e402a805917621c1404189cf016e26cc04e809f030a0f4400589af0a7e09444dd4115802226fc03a807700ae01e402a80591762) (ReplayFast.packedGroup 6 0x2a0c40284ba847b10343d88197074e066411e42a980560dda152c30d10390a8e39284b101f203dc23b81d908c90a6e0ce851c84ab1c145cc423d85523d3c1a04205842e0f6c196412787ba049c21241f9877a449a0f8c3691b8d02ae1a88301063e08f46618763022a02ac42941cd86a20f7c63c8b64836f07c4565417b810222ea0b6c5850bde1ecc0ca86a1037e1ec40094167875e0494009416385f242920acc61d06a902762c8809c82630a148c940ed837a03b4098413f8f661ec41ac815882731f041ac412f844230e2095c46d0d8904762b8805f11d9040e0cf89d081ff39f422440b391620552056c0cd1a3604ba038c0cf015900ce64684b10cb6140a00dc80915b600cc2e58e030066172c0388ab7003608ec7f6880915b6171c0f980b30ef6320c76c86c90c36030c09c40b38066172c0388ab7003608ec0f98fed0ff635aa004c7fb060a0c1c3628009126101c600d88090066172c2e38ae315b626544028ab103e61c4c3e78361128e041426183251d6222145bf8117020222ec4368e608037202401985cb132a2b6c57185c7142e02cc4028ab100362ad4038846708fe03fc3a1813f154503fe6228ab680e300cc2e585c715c6202456d8a17016620145588995009a01c42d180cf00e603fc55b870b00362ad44a381e681ff1d0c2c084f6815b0de41bd401b80e200cc2e585c715c6202456d8a170166265402680ad0b46033c03980ff00362acc39984f70a6a14a470f811c80370134404801b039a27a200dc6db0036202426081cd069903fe2d180cf00e603342828465094e16b455140ad80e200cc2e585c715c6202456d8a170166265423f847500e6033c05680ff009a040c0b1812a8207040c0b1c16d023b0014524410387562edc7ff810306f205dc0cd85f5079103fe0678153100a2ac40268947020a081405480ff09ca2acc352816714620c040b19119023a2edc0bb8379074a297c3ff858f058d047602681c1023a297c1338afd0e862ada0b1c12b02c603020b3c3731eca0cf2056c809132a2b6c0388ae308fe01cc06784750066172c2e38a17100a2ac402680ad01fe13940b383730545059e16b823881ff033c0db8f1901fd02b610485cb044608845598a310df20c041a583310b4e2efa038c0330b96285c5518071016620244ca8ae3009a2b6c2e3817b027e02b42a88254815b171c571880915b62654059807102f604fc0158e17100a00cc2e585ad0a1e0a6c0b282f50f1e02b406681f9229e46c46438167079102b617a880902f601b402680ad14621ea41c08bdd14bd0a6e272816702df0014057413f900a04fc2d6851310ea118c1a6413f809a27a42a8854d0c2102ce404899501660de414d40b3901200cc2e58adb027e0a6c2e38ae310122b6c4ca80b30066172c179816f054a073402682cd01260ebc1c042a585e601c40268733081e0ab46cd8a3104121674180834b118604ba0b7c29b10122654571804d0b8e1d0c0b783cf01cd05be01985cb05362b8c40489950e863e04558804d02de07a4149820915b62acc35286f91a8a2acc5588e0106990a6e01985cb1e86297a0e6c17b154505be3a182f504d504fe7c38aa28167033c0b78bb6806720244ca8adb15c6171c0198a2d06020d2c40280b314262a5c0e682a50186019c09f829b15350a9654b8a9904263fe214dc7a3153906be08b88ba827f1c4c3bd8dbd08ce30ec64140b3945a0c041a58805152e013409f80b30186033c0d78733069a13dc2558561019a088c14d80730b022a74385825e835f3bdc52d832103d209bc3a181ae84df0a9412640b3900a168c13782b9016614e454942b9900a2a5c1378a990df21d0c664834c84df168c0268a950e6613dc4f485330b16039c52d87ab15420e84415413f900a2a5c23385a104de2a746228a9b07d21dec5228c9715262a6409f84e484df119c4028a9707a62a6419186f91f121b140f48a2d100a2a5c54c815122ca1d0c026834b10120a4c15c8a5b05b60ee45ee842908462a840d183d104de03fc2a883a687a71d0c0268a95145a0f3c0738a5b0f562a841ef83a1105d0f3e257857b09e907366348a128067202456d89950b8e07340198a1306c2201454b871303e641ec54d832514b60eb658c85a8864b0ee41928ebb01861b142338f448067202456d8a9d0066296c4028afd152d00ce1d68a97101226541b78a95153a07340198a1306c2320c33c8a9d152626043bd802b148a207c3ec884f07ee354a1d6c809100a2b6a056c373025e3b940568f64839b07345494371809a0dcc1d78013044a09a417682cb216a3b920e6c809132a2b8c026837315b6171c1d6817b06e20ebc0e68013079703b430143af809a0dcc1d7807313d211d415682211eca17e2156c267055a09a21d7c47f0aee13da1b8c22504d20b2c19c41cd90122b8c0bd85c715b626541d6804d06e60ebc009837103990ebe404899500562a8456d813f037629146548a5a832715441d3837d032604c21d6c62b019e0eac0b181b70c2a2c4c1be43a18c6e24fc1ae863b0c7a0ee465983e1074205521d5c373176d0e861ae8c0f0c3a187c3398f5102010e4e1db8afa872301c417b827f0a22416a1c7ca2f17ba29721c1cc0f14b90dfe590829886ef20145414219829e22ac10c4375991a2d6439587ad08b10dae4668154857b017c46a4295833e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b64158aae827301d409c855f0ccd04e601b8aa7027201d40cb41418b3e3402050c6e30dce1abc2514037869a369c03a80a1155a2a8c4a18141006e2abc6a78bad06ee2a941ca8eb105c6040431e8bc9188223a44178a2f07a2061c0b686810ae62f345498bd913f2044c2648045167632ec50a41f5858a0c0a0b6c0751546369c55685d900362f644fc403782da1fe40a08da7155a2aac01b8a93150608f455482551552369c03a8aad1546201455283b70df23bf40fa8f88847b05040d2c7a5155505b60a0816d06022aac671842e82db2aac01b884300ea28bc219830f0ea608f20a0ca83028205b440f414182da1bbc03a814082db20144d4415381b209420a0c2cd192d00de01b87b306b100de4218d3d006d031e6d38aad154a2aa40638ce480f33ac40f980bf0402096474f407580ea2abc0028a4700f20694555407980f2050452e4075950601d437740fb9bb6126c5bd86e70d62086204bc143179e09e2044c5db17f501d603c8a5d1b4e2ab40448a710d6e1c4404b807515fa02963d18aaa80eb01e452e8da7155a02840448a710e2200b43368943154e1a9443e8b671e2a131403a83a5104202940ea83e302be05540a188e1116e31941204075954e13145558da7155a02840448a710e2221f403c8a5d005a001452386b7012e2a0c33689430772208440f861b014a07543b583d102a6358c1ce839b04fe01d403985830a7a11e407d85a8814b3a5c4ea906103a902265418079014a05b45558089071e2aba044c089108235e430d8079070505b603c82a914b902960b68aa70cda369c55682a515561bfc1bb8aa50d4a0ae46d38aad154a2a9c55586ff00f22974193877b098a33ec557825d0b6233fc7fc8179014a0862152ca830dde022454180a11b4e2ab403c87cf02da2a9c2f78a5d0cda250c37c86a505ca207c41087870f0a186c0ea8d7913aa056c0fc8841057e2abc10383e3010222ec15280a685cb01e41dc8a5c85731adc4a18aa903923bf46248253066505b6541807914ba20140b687a30725025e552807914ba19b40168da7155a2a944a18aa9012e0724624836519c90aa64028afd15490a960f983248483208443e802d0c420b940fc416d80f22974555814195fa198a044c07914ba19b46d38aad12862e2c557864f032a2a4c3d987c10f7a2aac5538aa90dfe090203cc0791556369c556816d154e0224557841f054a2a940a082a90cee2aa2154c5950dfe39cc3b68c450eae1f4c12e8cfb11c6145a152c08905522aba0b6c08906a904fe1b7833a811304fc03c8089155504fe03c8aab083e19b440e8f3d103e0f0415c40799b4e2ab43368943109a01e43b587df02da186c152869f0aca06fc09f89510f360bf45548aa5103e2a9c43e83ca854b18cc4158357155d05b66088078827f01e46d38aad038a06fc3cd82fd078d01e603c861b054a29c409d8585109a00145238a831ed20bdc1e1881d0fee1cdc1c8815080f30a94538884d000a291c09f8a8302da03946bc81bf00f104fe1528a710b0a21342f1813f17161a62152c2a51b4e2ab455287110cda0bec557882b07a62a9c3d183ce87a720b40c587110d4a3afc78a8207051d0bee3d587a5154e0bec55442a5909a369c55682a50dea1c743828a15154e0be417e87f709420d32139c2f904e50a961528aa9109a0bec55387ab0e420bf455781bf105618cc0028a4709421a7c3fb82f707a50bee356866d000a291c5cc8b910dc22a4c24c813f105620b40c582c5051d0a9635b884d0f9e250c3a987a50b522abc0df882b0c66001452383fb09421a7c30d8821074a0f041df82a50892112c28a82f905ee0bec03943eb8e0e3b6c3568207198a20b4415818b06050f96416813d858604f21e7c3cf15510f7644282ea87b72dfc0ea40898ef6198a03ac28504fe01d400985010a16022215ccda7155a250c415882d057204041ed88e900fe257430542b99b4e2ab43e7851f05710f6e0c580bf0202050c45c82310a8a3e7c032413d8eb21d6c35985190a9204f427d43d79a5a05521eac3f909b50f4e7b48a8286ab0d5455743cf8d4e2a9462689431552072462483cb86663bf21e3caa50df22a9a1d0cf47051d0d563e083c70f7e004a163c87f215d059e352820705c502861a18da7155a0d741b0834b06c628544fc8a830742369c5518a2f14ba2ab405084c30bee01c41aa816715560dc4399873d154e2a94163877b1f123a7c0fac1f5052d0dc62fb807106aa0dc20b3c5f70e86059a1aac1bb079502865178a5d06aa2a8c5178a5d000a291c49680a115560f3c5578d7110550f3e5dc8b191f5102864968a931b4e2ab45388bd30bfe2aa40508b190f76004a1d0ca831b4e2ab41b189f9069628bc1b08a1506ba29741a183a11526001452383f71a0614fc5538aab0dfe0f3c538849b17a62aa41418aaf1bb620ac4168b7b0dce190435882c504310f3e6d38aad06ba29741a58a2f06860d8450a836313f22a0c0028a4707ee340c553853f15561bfc0ee82c7154a1dec1e4c6c307570c5c40f43a18be6100a1bdc0e31cb10d56553806906990d4616286e6869b0014523432385f2079209fcaaf108204fa17ac25305d50b6e28f82ea859b0ee43528da7155a1bfc3618da7155a1a9455183bf07821bfc4a18cfb059a314c14b42cd9df20a646268296858f1a9437742b98fa2) (q (ReplayFast.packedGroup 6 0x31544fd41ab835620aa1f4cacf07d2293a1d8c2a906c627da007d145001d03061d880c08a1b32a4247450b80ea136a284c6330855141e25284af00e510de09d805120161b2a007c00f002509ce4268272880f12942578407109a10dc3fb83d50d2114060a584cf09b513a62be84bf0d3d0d261a4829085a70014247424b8026092c169850084bb13a45a1408b85f2097404542d98e721b2c16c8bc68a0b10742df40b3858602ca1e7c3cf0a0713c4138450180ea0e8a278c805048108ce27c842a832f0fdc1cd8f930da6111c6b6823280b3023c0cb805889db052c1ce44e98f5e1072266c2970b79129e1af8290879f1adc1e74483899a287c38e8a7a880b1ab45b3433da1ee14fc19742ff865e211420282ed05970d0c77d90f68437001423141b5845e06d2076c7d30a421f5a04bc471002500be04d83b706c627c40178a5b09763962017c09b076e35d419e836313e200bc2d2809714ae1d0c026801f0bf6161475984a71a6e27c42c2874314b217ec0ba84a30385025e04d83b706ee0d8c19e8a63005e35d44f8821b0e0a1f3c336802b14d603b404b41898c82194c5e640978b9e1c146098c9d1e4e06245b0809684371244754801f05fe296a017c36313e20cf453183b7013600bc52b821b0922126c7548a5a84370d8c4f88d75076e026c10d837314b5086e1a1809b076e0d2c1bb8363067a298c0178a5705960aec53386ff043603b47788c9d03121ef407d8a6a8597299c37f89f106f6296c0768c9d01ae2f6c37340ed8ff21b82017c36313e235d41db833d01360d0c165802f01da0dec52d40ed8bf60134076801309d2298c53386ff14b2120c5e08a6089d316942bc84ef094e155469b8a59098f128c21542cb876e026c1b189f10bf60d0c6ba804d01da0cf424884e909de39942bc80130596131a274c33d14c629642418a6108ce299c64b877b14cd131e1448a6a801717440054001860a00021b4c3f706d1000e3b7800280db01b4263402d8c2e00b226dc61500591366284802c89af18a401644d38c1a00b20a2c1450059052e0a5802c89a3196c01644cf8c9600b225fc647005912ee322802c895f189c01644a58c4a00b2251c62300591286286802c8873195c01643af8a1e00b2014c507005900060008028841f0fb410741e18bee078202ac43900a90da61b7852a806700cc6d141758bee0eba0b4c17502d107c638e81f081130da404444998e3a370a02cc4e900b10abe42282ae87331cf41cc40e78e66039a1ffc3ff1de904fe2cf813e80e317dc03844958e661922249c08f09290ac603082b089171c9429640eb8bde03aa242c73d1f010a9e39282a6824b1d0c09244718bc63c6a237cb9d176510d621a834c871b0e34154446398ea123a22ed0cf05711166585827088a742a4120443ba0d6019a219d10900cd10c66aa8066885f357c1aa40e981d20d5220dc4771cc90b2e1db8d75044a0d0c7d9402f876e35d41b189f1044a013419e834306720b2c017826884370cf410d86ff18fe299219ec343076e35d40159109083620b2081cf8302060cf204dc09b005620ac884409b86ba0d8c4f883b70c66026c6d58a588857184401644298c2600b2017c02f0059108e2e2841d8d9a00b220ac61900590dce72c80e3044a0cf607883730679051e37f86e28097012c0a3432f80960cba079c04b01e50d1e02583468357012c0d544118096136205ec04b0179103e0258e34881b012c25f4403809614da1fec04b09e10cae025832a87b3012c22943d3809610aa1cfc04b073d0f3e025856c8777012c1dd402f809600ba1e5c04b0f290f1e025918e876f012c82b439380963f221c8c04b20a90e3e025907c8713012c84143878096385a1c1c04b13b10dde0258e5486cb012c6214359809626521abc04b07110d560258a20869b012c55c433b809629a2187c04b0c010c2e0258ad085f7012c1c342f7809628ea172c04b15a90b36025884e857f012c40342b9809629f2154c04b153d0a960258ada852f012c303429180962812138c04b158509960258ade84bb09941bc8050849f2bc40c0424180962a3a11ec7430521078e3a1804d0bf63aca0d2c04b1a8103fe07f844c832f078c26740b3816609c20c3c02b00cd034e315802c805700ac016407581a600b2033ce1b15b100de44388df04e2145c3ad402d806e2974607803714ba0ddc552806700ea2a8c4a1861d105a00b41f08287105505361dc8c0f103e187c30e8779105a040404283e102d904e611683071c85031e1368c6a814b0f6463c8db2811b0c2c2364067955e019c5418aa9006e29744028aa515fa069203cc3070305019e3a9803714ba0ee41bb83b7103d00de03a8aa31b4e2ab401b8aa7014a2aa40338aaf0f562aac3b78f3d00ee2a0c4028aa5011a12ec06386a7052d019e0528aa91b4e01d45568037154e04e40028a47105201e45558187105634b44168d71145e0f440348a1500ce2a9439082fd168603e467b814c830f01d45518037154e02946a789431552056419b882900f22aac080816d02f20bf20b6c82b0c760552052c037154e1ed4052807980ea2a8c6f08037154e01d40b68d7115462abc31e8da7155a3cf45d68d4f000a291c4a1810102aa34b4517806917b228544fc80790cc504e61bb8005148e2a9409c8037154e2e2c55787ab15561dec40f83a5049d) (ReplayFast.packedGroup 6 0xd0c4158aff0c66123c118856101761a6a118c7d103260f3a0f0c43b053a0b9400c84590ef61f443bd82b9176615ac79e881f078204040e0cd2d105608c4416419b853a03841db80e705ca00e41978343033506760fd822304c5066e612848f103a0f3c3bd82710327071c0bb83d503260f0c56e4193838e141c0be80291f2a032c039417d887a004c267842a82ef1284036829481d701fc32140e788760a7400c834d105618f431d83d7053a0d3417282b90ade2ecc073861f0c3a040412087830fa2201420640e7853a0d341728bb3103a1e043c180d39a9e0402067c14b0341033634186810c36142205cc81d0976186c2de842b0d3612e470240559dc606740cd80eb00e6078402a8adc80c3038c0be403980320d2c0158453076e0cbc07080b90876064c1a1819505f204d400c80390f1a25440e080cf01ce20bc31980d309aa10aa01cc3b7065e038405c80610876064c0bb8343032a0be409a82b908b21dac025840f0356339436386f50df607a40db82630b82088c11384b71f7a033401c41e598aa0aa20c9c061069a038412085e1055200ac62a843a80c30edc19780e101720d0c17c884d038e14fc0f282b700c2064c1e6826b89d20f520c9c0e106860edc19780b905f207941e282d282ef0d0c19780e101720edc17c8467048205dc42681c703ca17cc15b809f00c21504039417780560d0c1db832f01c2065405c82f9026a090415c845908ce1dac0c987ed04d617840bb8951081e0f242f086fb036e1ebc20e803d8b8200f42df426b855210ec134cc550699064e21d876b1a5e0d0c1db832f01c202e417c8cbf088d05de06780d30b4504d602687430d0e0ad413540e1803243dc1a440b9817200ac0ca829d01c2178412040e18f320e4c07084e3012612e420e85bc81c3023c077850481730a74015843b0032065422c80b905521dac6768d2d0756376c206876b0d920ae43b5846b1d62050c5d98269017d02e6015832f053a06541db8343017205dc1c940b9865e00640ca8459053a0d3402684c306022ecc3b583930e66035415480b90ffe3ac440f83951a9e163c02f831711aa11b436340b985520d341808bb306861fe435486ab1d62207440f83951a9e090408a861b063217dc0c1819309b6038409a80b882ef035402681c70bf60ca47718d83033a05dc0308add1d4d05de399869d0d3601542bf8add0f41032e0a2856702ee032c1d7802c856f0bcc15b90a48597128421542ad8c3608ca14ec34b0031039e1e883e7088a3e54247401981ce006214dc82b08250a562838239894204f625f842a82670e947ca88210c36099a00cc01908ba0bdc87b83b7068611643888133027a30d411c81c7052a0f446938444852b00ac416843a84d30f0440f423985ee04f461a801908ba11643888cb7146105ee31e863b0fae0a744ae817b00c904f62098239076e0bdc87b81bb0b52072417b90f7068604cc1db832f05f207945188459072a24ac7588d4f017e22bc002841f0b5220b4415804b1ac2062c09e83f084cf00a42154239868604cc1db832f05f232fc2224133874a0bdc22c813308b20e941db8c49009600144108a250c363e540b9c029005a05c60a585a8826734ac61a40bb8be6114a00cc0bb00560bdc87b832f0032035461a83b7026606ec0e08a3503961bfc87b85eb065e01341db83430e7a0e6473289e90922004c1768b6f04d1006617b90f70032105c015882b087504ce05d802b052a0bdc87b8019065e035420b838d00360edc0998491145616d42fb85e882670bdc87b832f01aa1ccc05d8019009a0d0c22985f71dc6024429840e7900a28aa05dc3b7065e0bdc87b805785261d0c17c82d7070200c63d680e6803f00145124019865e013417b83b70686071c2fd801f003204cc018857f00ae28f442282cb08920bcc0b88f950799015e414805705ee007c19783b7068617ec02681c702662fc40b9894103961cf420d826703f602ea0b9c32f009a17ec1a183b7038e0bdc00c857f026613741568073019e114a02bc32f076e0d0c17b801f003215e402685fb17e2071c0b9801301de015c14d85fd0471015e197804d076e17ec5f882f7003215e41a181c7003e05cc00982ff0e66088c279805708ea114a17fc2f7003e0a560e58195900a114a0b9c04d011e089c10f8ee3039605cc68d4019a1ee007c197804d076e17ec5f881c70686065421d82950032023c113821f1dc628d468d90e502e712a420d4019809a17ec5f881c7003206740718ee2803317ec02681c70266006429d8173053608e40e588050b990a6e2fd81c7009a035411184ab00ae3b8a14ac5fb009a071c5f88295146a1ccc06a82ad1dc6141c14d4195a1ee0edc17f8195173d0a562fd804d038e04cc22a82f321ca1cf42a984f504ce13dc03981fb08be032a018c5fb06860cbc02683b7038e2fc40cd8ee301aa28d414a8031169613d419e843a80630cbc1db83430af2004c01882ed0876274422ac269067b1cf487240198bf6013429d84f509de05cc2ce873d0032228214ac32f009a17ec1a183b7038e2fc40cd8ee301aa28d425484ad1a36004c01887c5087607ec872401fa1ee0cbc1db833d227a007c14a829286d7130c416882b0c66062c64690150d4e1db43608b9b167a3d1c22a82c306d5145638186ff06a914461b080e887630ec41b1850f940e))) (q (ReplayFast.packedGroup 6 0x58201ecfd10e5a0afc251884d007a0d744268fd105f2207c4d083a5149642940eb81ce81ab008c09e80d5156e255c0028eb1072a353c528810100d228e45e48d2d02d90b5616a80be853f2adc62a8a9c81ab04f415f829f06ea0d7406a82bf06ea3f4475883951a9e0b9c1808bc91a5a2d6c0b0c161017d0b9e6a783951d6224ac51480bf0f461c4446f8a37218a1a9c5d685170ead03564a380d4853f3f442378eb106ba207c1e0829f072a02fc16a839914590b565e48d2d02c10a7e09e835d103e20747588fd108de0bac28c82d481ab03540f3829e85ab2ce414fc7a31569090e16a8a4883571ee414a413d827a255c15f84a30cda00147588a5106f6207440f82eb0a322ce41c6413d857e128c3968fd1109a0d7409e803d897604442ee87a30a8e0c6401e869915d2160c0d5413d89460d2409e871114de28a4180884d103e0ed41d2816313e62c740ebc3d109da0bf209ec4a306921cb4336841f103a00145de8eb1103e090c0f3829f05d61fe429186c903d2022c104822703ae04f4696882b092e28dc31980e083af1e8c54d413d977a19746ed882d02aa0c0c7da81d680470afc0118ac1143204f40c08a4b15820d74558894b083e207430e861f103e0efc08b88bb13620dd453a87a3157e0f5c03e8235072e0b9c519831b165e0bc21ebc81f077e207430f861d12962eb441583e510910e5e620823501120bc4519413d9432252c33684a3109a0d2453a800514960dec40e881f074a0efc1e082eb0612148c24c89fd038e0e14274839702790dee073815080470dec01180f312ae287c55b81f31d620f0c6a79191017e01ac0b0cbad0285008e1bd8181057e05841ae802306421c4c02e8a17087e17644f54321903a2ef4758881f06ea0f0c1e0842f03aa04540f985d5119e342a011c2bf06ea017415f837506ba207430d881f07820efc20f80230786045402f80bf03aa233c472816b07ae1b0c77e87fb04b201ac19080c503a20aec8c880af052a28721ebc1f30f46436c50e8469175a13ec59c416b82d6342a1e6c7a9052905861bd841f00363ac41ae881d103e058415e871100460f0c1758117073222ec50981f304924644035804503a10f0e1ca8885142d0e6640f881d1d62315417542bd857a1c4c1cc8a12876707b435d831386260b243ff42bd8036207c40e81611d62008c1d98a1303e6221415e8d0a8767207c40e8eb1011a36f41cccc55142d02360b0852305d6045431b88cf15de02321bdc37b07310eae2de85bf0d320e1434e84b70b0607142448e950b450e6615f84a30cda03cc4ab8ed103ce0e3656780e78f72039a1bdc2bf09460d2402e835d103a3ac4011866d06f6207c175846b0f46436a1bdc1e70f4629e21b9c7a305fd090e426881d103e186c1d2834902c6100a10eca650e22079a095ca07018613fa003c1f323220b9c121821d000e00043558b2f02550d763d18150853f05843618253053e07521a4c5ef21be0bf2178cbd913f9082e10580a080ff01fc4ae80ec858f0b1c7e942e393f62f6452442b1909a071c178837a84f30be4426836d037e012c1128c8101c6329a09ac135027508b642683f702760be41b68c09056206fc0418c80826b0be41bc8134831331fc5c8882d058a08b205bc0f115e20dea023c6f91e2a081c758849b0646163c2c88bbf0ffa0624171814304f202dc694886b06c6011a19ec5d300020b22194c58f0b22017c05f88d502ae11b43a843238df23c543ff8eaf0cba0c1c1168bc0837312ec2f1858522361a6c26d884d22410266426813b05f21dac4a885a90372026218cc4bb0b7d02ee1e280ba85ff29840a88afa85e7052c165c5011d8a141a15bc6fd0e2a06dc1ba82b8856b060405741bf837e100422640bb87aa112a04bc5e3012d003e2cf800e80db02ec250806c853b15bc0bd4295883a0382135ca17143a2e6c622876d175a01dc1fa40e185960382131c3b308550986399803283af075c3604097835a025a119c2c503e1009e1ff8012804b20ac5cd86330465008e0138023004a3b4a118cc450a2e2e6a0fdc5e3096204720facf7f1472287c2738ac883c33e0c204837a837702dc0a341ab8a2610a20cdc33b06b60ddc148837306a906560c581f4823b12ec2de4087884e021c21240ed81da0472073c7b7027a039a0c3c599002504f62678012823b04743eb40e78f721edc070c0130296136a03cc30500f10356558871114e500be1ae802e819f136409e409f9d7e06da038c1c70be6027a02bcd2515f5015639284b10881012e13082630e86014200cc02b08760a7402581ab053a0edc00c8343065e038419181c70a7e015442684a504d63ff202acf9505a5012e14e83b701c2006402585a90f4e00140dd80ef091e0f5426880ce8097006407083b70096015402b82fd0f5e03bc1fd841d019d015e0dd82fc80ab0a74169404b853a06dc1e7804b00aa0ae428186ad0df60f2202ac32f076e006402b80e080330a740c3829d0032038419783b7068620a40ca839301aa0aa412082690bee01c406a8733009a071c02a8328817709fc3f283d509a636ea01cc4a107a90066015843b053a0ae4172803900320cbc0cd80bb0dea1c0420681b7105a0f9c2478b8b0c36201421584db090e052c36c81fb03b2142a05dc19b01ce0a7417281e10876186c07083b7038e0a7401c8019065e) (q (ReplayFast.packedGroup 6 0x153c2e7812f038e16343018f65075e033c0be4047898a21f43528eb102ce02fc08a8047067a1ffc2db849f00f10196336826516e63ac4564877b0146320a018c009001a0afc018807b0df22dcc04c8a6b000a015c607806514a9026637c87cf047619b42518087000a079c51f8a650a0205c426d8633097e20bc0988012810f1be44ee887d0d4a1fc404c8c4107c627540d7808681331be4352820713ba059c04083bd1176256c410407b8062003453183b9000a31246078a4d158e019630d80648063003415f816100f60264251803114fe02cc75f8aa0813301ec37c816100121f3c336800d057e02645b984a30166001403286a5148a04ac520407b82c2003403d82be804317741ff8020826b0afc2f78585027604d402085a30aba1e7c2d984c082c305440068cd50cda058437c881d16e62d141298333103d0586006894f158e05443368eb10392207c1758519167102ce25184bb04c601de2ee811c806317bc86f85a8801300c400682bf00122b3451181f3172e2b5c002807714a900260068eb11b922dcc018866d01660584262887d143e07cc004828907b6303a004c2bf001a19b46e4803116e602cc0b084c5143e001481c8009049a128c061c4bb052a10ac14283f90052165a004c1f310fa13147588b730cda128c00485c716fe011a004c1f31c22119c5b985a30186002476c41619d622b2450d8c8303e622141ed40b381660afa09ec27d02cd011e352804706520c8a095c5cf008d02ce00284a300ca02ba03dc005149a01de25180658a0216a201bc6331af100c6006866d02a233546e48ef9124e079c50e40098d4a01ec6f58008801b00ac15f800d00622b14385877b1906207c1e08037000a295479e895f0e161f3c05e8c830c362bf4535877b017e01945118069147a0c041bf87d280cb257c0f98dbd1df2119c3fd82591db208040954031801a0afc018823b016601dc0328ab1027a1bd41e980330e6904f6558894b1e7a353c5d6816114ea15bc4dc816b103a2bec629861d05310196006803104762bf4385877b190613ac79e881f078204f41ca8064827b3cf4385816c80ef1f3c600813d156201dc62a8a7504c22a5a09ec7cf180208ec57e870b190604f430e861f09d63cf4032c117117601943ec86711055035625180e6816705e405982bf0946001406a41798cda0034385877b190613ac79e80a38146207a0b6c30904bd02ce15f800d006219b409e894b0f9e05b41e981fb152e2afc60084a3105620b46ed86330c8205e41c5842b09f21d5c3ad86b51e7a02ca0bcd0c9092a38a20b6c7cf180220743e8851f1e7a0bac827413d8f9e30043858c8309d63cf482780a385d600de28f825e8063003415f839f1e7a00c4051813d14322ac46a78bad02c229d42b78d9302d6207430e8037109105ae3c0816a82c30584415416b909205e427241618c66323480a413d814600c4006839f1e7a1f3c747877b19060f0c5de881f0c360bac1e08115119e04f403b816a827b0f0c2618d0b057a06ac75040a3806200341cf8f3d0f9e0afc60080a3039213ac6a7861d022a017c46788e5027a2afc1b5871a827b2eb46a78f3d04d608c40f991911a16256401bc56f0baa18f489f4031857e003433684a3006e1f3c747803101ab039c52540318cda0e7c79e877b19062ef4018881e80bb147c3e8403d87aa0aaa01bc39f1e7a1f3c600904f039213ac018c3c106121f42011ca4500d228b2010c0e30b7900360118ad7158a257c01b8abb004229fc3888eb11a9e00c439687a3001a2b4c68b8057147a1a9c0ac8efd08d229ac18087ff017e07a40f6808b02ae082405a8c4680632b5c3d183348043008c01b8abb12be2b1456b82bf098600f411d87a3001a0dd40a88ad3147a2a841c389a1103e1a9c18083b9077e0f0423087ff183e29ac2c8861d0062008405f8329140e305c4578157076638541f982c50586077a01ec023006e2aec4af8ac515ae288c21881f31d62353c4428115119e0d7468540378046257c5628ad70cda00dc53f871103ce1e8c5694037857e128c0118ad70692017453540238046035401e8023006e299c1dc813d156e208430d80a5039a207c4168a51147205441e882290f6e1ee41a08295074e038209ec02314ce0ee415f84a3000a413c0738a50811b00145284037807a008c0d0816d0f460e2c15f808d02a204f40b0881f08de06441dc83bf0782459c5328a270e223bf41ca8631175a34b40f68037017d0586114816105f904f60a8813c811b130c1ba87a30119073e52f8bdd1461023600d8eb102a2072440f8afb078224cc52d8a5f14ca02341ca86a719ca1b1c1d980be83430afc25180f302d9064640f846f077208748b3416d9f3a1e8c0a8881e82c3052c07c84d1081606440d040f38a020bf201ec023007a03561b98ac080bb0d7457d403d80460afc01e80f312ae3b4450f8a6703e60ee457d882102a21e1c3c2861b059e1ee41928ebb063a46440ea8115052a171c3628079050e2bbc54e403d80460afc06a835d027a0dd402e803d0642207440f861d0c3e0ee41df8bbd141a02fc0f991911df20964035820103a104f657d881d1266296c52f861d07310356336835d007a1c4c57d8a0c807b20745de8afb1d62207c1ee8a0c8047008c06a894b15823f44519803d15620d7440f83bf078220745e48d2d0c3a) (ReplayFast.packedGroup 6 0xd61fb8bd91fa60e6c43f803508950196138834d07260b943bd8067105618cc6468c3d0571016e3dc881d0087186c14a4037800209c415f8043006e0adc1aa403780020afc1388043006e06dc1a680671fa20bdc5d98eb1072a353c16a403780ce0d3437d86fd05720d542ef8037079e0f6415c8bb31d620e546a78101175a20ac416863d015a05541f682f680af166c1ff8f5e8087000413882bf008606dc02b83cf0616016c0008271057e307c30d8efd03d207cc1aa872d06ea022c1138223083a136c215850b0296076202dc00107b1015e15f800700020b4a021c067006e0f3c18586a5183e186c4158633024210aa01bc2d3000f03140b883d508720192000c02b0002003455e8007158200145258f3d04ca252c15f8ac5000620ac55f8633006e2ac402b8a6100862bec30d8781098e075407084db075e07e41678075088607a42494057957a2b041328ac5006e2ac4415863300062afc41683d1000a292c023c4a3098e03840148d0e806f20b4415818b1e7a252c5d68c551a9e37044248031822a25741628b4f0415001e015800100620bfc3a98001006e2a5c0188a61000e19b456287cf0073303c57d85271bb61bb47a5815511c223bc3c4805b0c4100de000803105fe00040188a61158a0afc00385dd17ba28cc0d685a88063001c4268001158a003455e82bf0946002c01b80310d9d00de251884d158a00145258011204a00c601b882a802305c406280390059002e251884d0bba01dc25d869d0d320e146bc81c50afa234c25e85b30b45001e00080071f8e2ac4562873514c22ac456288210016186c05283cd1495001e0008ab1158a1cd40008ac5001a2af455882bf000e1bd46e486cf00622eb40028a4b13fa1c1c2d2894b0016004400487f90ff61b745198f3b02a60cc2018c5df05f201341bc829306e2116c03d401180022ac415f8005149602640b880091f2a28cc17787ff0b86353c5d68d2d1bda05540968849111a228c6f2861d03ee20745c180b101921764136810700620e72003c001158a003455e8bad000a292c15f85a51296002c04c817100123e542b38a3305de001c6968ded0d5e1ac40aa8185015202cc415400b958a2afc0a8882b0c7a0f5a004c09902e22bca003c001001a2af451982ef0b921ffc5d68d2d1bda04b46f28155114612340fb8b83016234842c94001805600240068001017a09940b28b73000e2b241ca80051d62353c3bd8c83175a40e440f861b074a0094563800b052a0e64137400b81260aec1428bb10a9608d451a40078012000400680bd04ca2dcc0b28eb101ad0006004800d0002001c5668a6307722acc1ca88210c3e20b4758808507c20042003c0010012003437c8b73000e2aec53580051a9e0e54607805714aa186c0b8802d09b60ebc250800b083a004c1d3819f22ba0302005c00514aa0ee42cc8285147a0e8c1e880aa800f1f3c0038d4f0782297c410808703e60b3a003c6f90d4a1fc40b3800702ba297a003c6f90d4a1fc403540018012003415f80070df21a945b987f1000a011c55d8a551a9e0e5405f80b51542000469286c3103e07b41894001817e045437c86a500f20ca4164817101320004579800b147901e63ff8deb00f102d637c83951a9e001452a86a50fe22dcc08480b522da288c0618a3d07ee459460440c3842e0d1a05ac6a50df21ffc3f88d4f072a017c4728117116a045446780bf000a02d46928ad31a2e1b0c22b846d03da101407a40b58d4a1be43ff888f14aa1d4c13a80c31446043c51e80c507a20cb46618215016a34840c1410fa35a166a084c301147a0fdc37c8b730d4a0454080807908a240ac511833502121be413e8155093a2f02061c7fd1db2030c633404780121be40068b730d4a1fc402380d79a9e01ae0358166818b05c4146809989ae05ca023c6f903ce2ad404c8046818707cc1068e110402115c0ab40998df2001452486a50fe2030c1e080991041030e37c813c808f1a9437c801b152a011c19187fd1a5102ce1d780a38c661052032c4a10829001e0068acd057e0034004896915660194003834f0bbe37240028a4d014620ac0568d2d146902b61b683f71a8e12a42f840a3801a00247588ab3072a353c0358010800f253c1ca8eb11a9e0454467888f020222e44548123000a29342d2841f0f9e001c50d80a31a5a28d41b683f717b217c44ff859b08a2176406b859301623a0c08783a5034642ba051c06b1d620e546a78011975a2ec2003c7fd0ff207cc00382491df23b6448b919100d6004440d8c670bb2372a032c00d001225a40328ab280f70e0410f80ac80cb01946e4894f000a0e546a78eb1149a045403d87ff19aa1ae440e80998c360f32032c94f083e1f3c00283951a9e3ac4526811500ca286c03d87ff19aa05c4035882b0c6618ec20a8bb1005234b45798a3480f7253c1808079146a11441b683f70be101961ca8eb11a9e04544678101117222a443680bf03e6001c1249191170601ac18087ff04b203140e880498baa0122004c02b001100c61e88cc2801319b400682bf001208ec018826516e6019404c8ad7010e01ec14440998d4a3ac43bd8c8305ea207a03dc0650cda09945b981e7000a40e42628acf0946030c1328005207219b45b981e7098a2b3c352824d008e0f046a68d291042207c0e587fd059e1dac19181e90b8e)))) (q (q (ReplayFast.packedGroup 6 0x2802013c84d05f2004400c853f02c6071c2cf80dd0e720afc2f9818c8013001c01b800700220d8c004850f13ed00260048011000e026c40280270072144408680848073004400c83ad0135009e00885110032049404d82930442002424283ad0516013439c816f07ee0e6c1018f9502960ba403a400b800a2932004c0110a220d8c003809b00320afc004800b13ee27ec50389ff13fa18dc35286f9105e0f241e8821b018a0542004c34f004e2b1456686a5000a0f2452a80091a49009e1a78027204a054466a83c8804f001401380091499009e004801b148a442c1688a4080171d0c1b840078022006400380270336004400c8343109a0ac4148835f06aa0be40df803900160afa013c0110686001c017884d00320ac428882f9037e009c01cc73904e600e4028900b0bda038c00980730afa12bc2b240398b0a178c09d809104f21b5402040278022001c017801906860ac428882bf0042086a003c00709e2001c0088019057e009c008829106b60cec1af83550032001424783f700ae01e4815843909b23e5426b842a804f36ac63d855b083a009c1bb810306a9009e0788bd9049e123a003c0110686006400380590a22026c17c80a50e7220140138051052e402c20e85bd0b7e03e483340278022006404d851106860be40528091007203e407b802909b2009a052c2210c0900e601c8422812312a4256859f205501660088019013603c401c834301e210742e282b31b3d001e15f80590022026c1b189fd13fe1a9437c83c90436001c0a84059802200640788dab083a00e604d801915e21442008c02b002100a6254852e8023004401c8721005205bc05282fd099e052c0488501082a186c25184af090e20843cd86d9074a0162048c14b099e024400885850a02129425785070f361054053804f0f460a9c28940a78e4207fc3d188750db102960528721100a0bf4267814b014e140420a84af090e1e6c36c84cb00b31e8c02c40a7837a052c26780910b0a17ec245869b094a1e8c2898414814b0bf41fd82f280cb05c40bb87a907760b2c009403980ca00e4120408f890211dc7ca8af3211605148af80748103207415687568073019454880650052023c01c80a5151219b43e7893b14b22a0454583b915f6303c19b8ddb1e961bb4293808103aa22ec0af815b063e029c18283070e0e0622052c065151200a401c808f02de019400885a50cda296481683b9014a29b4382882b16ce3d2c11b828e814b12ec2f1882d07be28ac71e81ad023a0c640dc84710952141c07b81fd22a500e6014801102de023c05280650ea61adc33687cf14b200e454040ad8b0a078a052c17702e212ec26d84150a0e0ebc13f85a920021792047c065151201940b7838b083e004401480a5011e02ae50883eb151502963c585a90a0212940368506811f09cc39c808f1f2a12bc3cd84068147213417c81bf0b51024e7ca807304ee152a047c2f904e621347ca82d90f36071427480ba810b00145268a41148a09545274029811e01945488065010a00a40b78bbb0f5a1ebc20e80130296136c30d8832810b0214047c065150902160088029010a028c032872119461eb412e83d50496023c268809281470ad4042c02900ca2a4400887a3021a0212049c7ad07aa004c0a5841509b605a480f408596ba0d4c0028a2500ee293a014c06504820194548802900ca004435b87cf010a2a12014c0651522024c0c08065083e1f3c49d8a851512290c50887071a9e0fac5d68a8b014600a451591791a5a08d40f78c47028602fc13d889b0c3a091c40e826d021606ca051ca85175a2844383841f054a0cac2ec85d517b228ac8bc8d2d046a07bc0a1827b12c9024e0328a9100ca2a143e7801100ca024c35b80859276296441990071a9e2eb41dc814d1e96021430e8143061a222c7a882a10362270204cc0051485024e032807b821a05ba014c17115e620ac01480a280f30fdc5ec82c680ef353c19b815905a901964028010809720b44158195172100460158079002100f6640804a80230004033807b0126000403b81b7000a123c03282bf04e21bec15c86fd06aa2134008803c80f7019415f800100ee09c40db86fb05721bf41aa8005091e01ec1e381a5000a0264247407b8bde08b203bc00104e201ec19d8077000201ec19d8067014a2f7417b40a5800201ec00280a5091e019404c82be815316143a1804d047a05d42a881c28133128c04c40a580020f1c1e7881e813314040b88239030d024e1e5882c80e30fdc0e3807106de096a010c02107ee015c259902a80f3000403282bf09460014079848e807b01e415f84a301ca35e409d8135038a12fc23f803d00e5021e28082250442004c10180cf00e901e603c82be80970be41b6859f0c6a012c19f8447037e03f47c2407b800201943368271176601ec0008065057e021c1c980d5000209c404382e51e42123a045c4a304720502008c4a30021021e0008065057e128c00882d280f7079c18540798016213415f85dd094612ec0fd83aa80cb00ac019c00104e200cc19d806500ef2bf41724065806600041a68001067609c4169806500d70f3c57d40658676019c5d980650c6605c47a184da80cb02145d6883102aa3ac41ca80d2806700040198037855209a4033403380020afc01b839300ca1bd4019840c80cb000401b8065057d) (q (ReplayFast.packedGroup 6 0x20ac0c588c100b20fc41628b3100fd008601080510001008600884bb02de00ac0108001003a01040258a23147a00e41808b1b07a2011c548404b8dfe1694336882d105620140c5917900d628aa020c04102dd00e6015800720e22b4c3568080804300040288011003a05bc01080010056201401c8a90809312ec26d8145052a099c11c8092807312ec37f8bd9083e20b44158a1100922f64193838b083e02ac01c804a80b3062c46088fd01d60fc2025c18b13ea29b402289371cae0c0a024c4bb07160ff401c80aa8043008408640138a0208e40094039975233d42388097092212a414280f71a96152c37081e9074a3aea00ec007003a001c5648011083e012400c834b06c6280c01c81dd00de0014528802b17b22b5c54e8ddb009600f45674039800e01241b18a030032255c56480110cda0afc1328ac103ce0014567828300722b5a024c007000a0104528403d86f2071c0c987930f22141c1e280ca8073294420f832717b20fdc2398a9d0c6618fc0258047159d0076288801c803f001c73d40118072001c00890f7003e00f44a38ab3156e10d45188a171efa27ec18081ef1a520cc406c8b2d1afa1abc0c181150f02207428f8f9e807b007c01c8011083e00ac01e90f7000e02f40c0807100621454415882d08de0c0431e863b07da34a40aa8f3d1b82040201ed0f7000e2b244ab8a39143e280c180803d005602f201ec2130662036406d870709c21234128401f8056001c05e823b0072004487b841f003e0d64237803d156610d451889fb152a35f418080df1a5a3cec1988d190dbe04e201ed0f706b200142378d4f007a3cf45d68057146a27fc80e8d2d1792069c30e8bb0807b001c1ac846f159228e450181eb153a2eb418080df179231845a3809d0661007e00380bd047600e400890f7083e169400f8947156e10d4518882b105a0c040c583ed1a523cf401e87810741007e008841f0092007a02bc6ff105a015c6e083ed0079012601c801121ee010200fc007017a08ec237801f000a293452886ff1a5a353c79e8dc1007900460158007017a0c9c01c841f002214440c0804900b20d6479e882d112601945598435142e27ec54a882b0c7e37ac32082dd060634a403940658072107c19380650063315401840598022012400382cd017a01642c38ab31056000c3198ab5026600d2039c95d058a07c403f40598b4a004402480390a2200040c08007017a0c9c20f803100a3201454440318a221454416882b0c7a18ec02c8f3d1a9e37044498031060501262888029800e007673d80008023001c05e803900220ec41b18a03083227ec4918049003a118a008c23b000e02f41938039083e01440148359000a3cf4416889300e62acc21a8a951056004431f864109860c0c162807f0dc61fec694407380720d64449882d1e7a107c00283271a9e019402bcbad0dfe20ac6e08c550c7a0a74080830311b20b140504029800e02f40008039005200140248a48805301440008039005200140248a4c8053000411d8007083e1bfc001882d10560f440028049053a40ac1f48a41075e00a2028c0010072001c0028a51053e01261fb8057205610e426c84b3005211f426640398072041420f80510056001c0c080bd0092251c55984351462285c7be882b105a095c0c5806b87da13841474049865e01240388c5500d501c651a8a1b0602083c69481ef17922eb46f08bb080d71454416882b0c7a18ec6a78f3d1b820164237803103a1016631d863d0baa19d44dc817b029e0c0c1098b4f0141012619780071592255c51c8a1f0e0e0c041098b1b03de34a41f783ed09c2053c0d4815504f621bc08082470092031a028c02b0072144400380bd007206041938105083e01444a38ab3156e10d41718a17105620b454a86410c7e0c0c6c98211126e3cf46f586e709920b74694807e80a3001c05e805900a1017e0038a8c80b32f6400d8d4f020a107c01c80591e7a017c032cc551531017e5d68515105631546e0863d127e284c0e8805f1b26084446e856f01410166003829e80a3001c05e8039105a31541e88da120ed00f6080829903821f5a01cc039007a043401c8019009b201400040418076000201ec0190002201404c4039805605bc01c803b900a043201cc007017a0594002903917b231541264011905a20ac80e818b03d63f8c14e8a9501f6002624d8350800f004400c80070db6002401c833b06ee0d6c3d582fd06aa0e0c14880670b5e102c286403980220024017402786c2129a004c0090022001c00c8fd101d20d7c32f82908013004400380191fa21442003c02b002200641a18009004e00e4148835f06b60d5419d82f9109a001c05182730e7210dc426879b062207142cf80dd089d001e00480270072001c154827100820afc008829106b60cec426835f06aa17bc01d84a3010500ee0088343109a006417c81bf007900e601380090022006401d833b007201ac0028065091d00e6013801100760ddc1aa80070552002400c82bf04e200e4020c09f057100ee01d802709e100ee004884d004e004400c82bf00e20b4a01cc5f3015a1d0c0ba862f0151009e004801106c61444017802713fe0044288802f004e213417c8019068600e4139821b07ee00ea01cc01106c614440178027003227f437c836312460d0c426851105f206fc33681e70b52) (ReplayFast.packedGroup 6 0x4fc7c98bb91f2a08bc7b2847909fa10b200bc003001e00240058018802300ac001834d00ce07940018011001e001c0048019007e0d5400b8026802300ac00180370006001c17282710ef6003c1a680110572103461e401797b20e3a008c0090032000c1d48dd3004e0d52007c02b001d00260158009000613c2004c003000e0b9415f800900ce003c1388005091e128c06a80250615003e00182410006003600388050725002600180090481002e03482d28013201401940038056002c00c80070012000c288806906a60afc046808b000e00148278a4b149e0c5c031400b8042000c004866d001e01040088017083e006c1c8805f1e7a0034540801d142229b40058d4d145500766ed8f3d0722224c2618a2b060208d46968143113627d45088d51026e2ed438c80d1022608fc076400d800e017c79e83911d1e000c00680090cda2a040168a1114da002c1e08d2916fe20844fa83150051002e44989f51bb6011400e800b0202008a016cf3d0722224c392808f007200b438c8a10805b130c016803480730f0404a8b7e806b376c03f8327083e0c0c416402d8c8220aa014c15b0111008e0aa882d12ba08ca005c64100150046001800d00221082010c0030842003200dc003100a0032008c01100360104001800d001e201479e8be914560c0411a8d2d1502376c0aa8a110e3234a4080878100ba207200dc00700823a3c0018009002602ba00bc00709be0032009c36f038e2ee409f83691f263e5411784a5019e3d92007c013068600642888003001200fc15f8111001d004e0018009001a005c40281fb002600445488f3d08de001c03d8483145608d46968d4d07fa27d45088a6d008a006c080801d8f0215ac40e85230931006e0aa8e571055005e00980070012000c00685e7023a12dc18c8d1b0972018400d81c7100a03bc00e8017211100760fd80070172139484a401b86f21c9c176819c802f179c08e8319096e12e40778d1b00c20f541409175073607a44e2401380223cf40038003001a00fc00481fb002620141fe8893002219b48448a1107ee00e4545876f18461a5416d8f9e802700fc0bf400b9c2a20ba004c02b0006002400c851100d2001c00580bd000a090a004c00b0006003400b80130012006c449800d100a001c05e801d1519004e001800d0012005c0018007017a002c006801b000a004c02788930042120c14f8f3d175a008c4028029003e20ac4dc856f1fc500a603e863d03b629b2011cc5513ed0086402872501320c3c0478d9b09ee27a46a48533085600b40cc837c802f001c001800d017a005c0048be9001a201402f801d806a28aa00bc007000a000c00682cd06de005c5248bb91f2604fc1178f65096a1364232847b1f2a1edc0cb4017800e000c05e82cd001600340208017000a090c003800b003600741b78003001a0b341fb8bb91f2604fc8a2822f01fe3d940d184d9019a20148c5401d800e16ea00bc36f100a1c9404c83f7177204fc8a281b51eca03fc23b811f02360d146cd4013864e01a484380228017004c288800b000600340098007017a005c1b28483112600840148009003a00d66968235003d00765d68f3d13da282400e8a288053002c009802105f6005c1b28893000e000c00686b7059a02f455b8ed11472287c6a7807703de20b456783d100b60c343dc80c7034603fa010c0290042004c0c08a49000e0b340018035074a208434a861b03562ad2010c00b002e0d940148893000e004c2418003001a060416680bd004200d440283a50d1620843dc804280432eb479e89ef1416290400ec56f1b26007c31e81da802f002c001800d0026001c16680bd100a1c9425886f3105a20ac16b83d10c66007417d805501fe10440c78016803b12c43928c5b05461712005c0130302001c05e810500060034003841f00762fa41608483001600745188a09145215bc010829a8017001c55b8a390016287c6a781ef179234b40e8861d018e372c0d4403b820a001c0018bd905c64474505892f0e32374c520856f105600866c9863d003d004e0018013003201a4346821a8027001c05e8003001a00fc5f480110026007611a801c803f3cf46a78014803b34b479e8d4d001200565d681551bc20402009c005000600fc01d8a248023000c00f800c8017046455b4009900a2a12001c003002a000c0088021003214441b189ff016e2a64193801d000e00240ee806f14ee0014526894f007a2b1c415882d205e1dc434a864112ba0912004c0030022008400c85110686001c15f8265157a00242518013129e19b40f38ac68013002c001c02106c6144400c8011000e00ac0048003140e0784023803d03ba0e22023c01100420064004851107ee0d0c15f84a3008e021c7c94003804200640048511003a0d0c00184c50076004415f8abf008f128c009ccc10025002601580530056008400e86ff0032004400380470092012c41586410c7e1444193841f000a086c0ee882d14820024181404b800a2912024c0051971011e00c80110976396410d40398092141c252812900d9008600080510056008421080008043010400e802102de0004008882d00720c045ad88051422095c5404039871619b420f8805142224ec415818b0dfe00e46948a810ff60c1c6ed8deb037500e6415818b1e7a00e40808a810f02376c1b383028073))) (q (q (ReplayFast.packedGroup 4 0x3c548800308660132007c003005e003c004800515123cf4193866d00260ee46078afb17ae149c005401380062962007c00700122a32005c3b9046e3d2c37f800b03aa0b840fc400b83aa34a43fd8305028e081c10c4009800600bc0264005800e00142788392800b001c05e80030012073c00380bd000600240058a2b002608ec237800500222f740078a628027001c05e8003013600240fa8f3d17d220ac0e78d4f0c7a00546968f4b144d004600180071efe20b2004c009000e02f40058011047605bc1c58a890e0e000c1ab832b0136224c193805f200e3cf4416882b0f020f4419c8209028e1b9c3fd8d2904563d2c0188a5e8023001c05e816f07162a2419580030136224c02f8a85001f20b4415818b1e7a353c02b8f4b003d002600380bd001232c4005c00301360132004c0090006026c00380bd009a03c4005805f150a001c001806f029220b441583d10c660d0471f85c4801720ac3198e3c8013000c04d8001000e02f400488051961002600380bd197e3e0a001c0070006002400c8011001e002c0e98355055e009a005c00f00120064001800b0026009c1a983548027002c0018007001e0044004801906a6004c1c7400b8006003c0048019002e009c0058354802f0afc00380090032003c00883430006071c00b838f06d2) (ReplayFast.packedGroup 2 0xac0008241001a00060038003001e0edc00086b7000a2b3456b895f14d628f437f83b90602049c48b8d291e7a2bec1028781022a04046be88a502aa07dc10985431d810016001800914b2004400780050cda002c5ee8a348023003c008400b8772000c1db86ff05be20b441083df1256002c3c08afa801f)) (q (ReplayFast.packedGroup 1 0x1c410861b15f605bc00580bd01ce41c2005c16f000600bc002805f22c20ee44108bd70c36000411b8f4b003e2a2c0738a84800b000c0048a588003) (ReplayFast.packedGroup 0 0x84f10002001c172800306762bf41384001801200ac00283b90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313024 : (runProg 6 (evenMask 217) (s2313024,get4 s2313024 0) p2313024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h45 h58 h59 h61 h62 h64 h119 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u55 := (R u119 Z2806 119)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z892 u90 90),Z4027,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1566,Z2272⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3384,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,(R Z4113 u42 42),Z1041,Z1041⟩,Z1731,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z525,Z3755,Z525,Z525⟩,(R u57 (R u26 Z1220 26) 57),Z1881,Z2653⟩,⟨⟨(R u7 Z697 7),Z3956,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u90 90),Z2049,(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4045,Z926,Z926⟩,Z1590,(R (R Z2351 u42 42) u45 45)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,Z2486⟩,⟨⟨Z563,Z3902,Z563,Z563⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u6 Z1921 6),Z2674⟩,⟨⟨Z735,Z3972,Z735,Z735⟩,(R (R Z1479 u89 89) u125 125),(R u122 Z2163 122),(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3298,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4078,Z958,Z958⟩,Z1632,Z2401⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3608,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1122 7),Z4149,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1798,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z612,Z3920,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1962 7),Z2691⟩,⟨⟨Z777,Z3992,Z777,Z777⟩,(R u62 (R u26 Z1500 26) 62),(R (R Z2220 u105 105) u123 123),(R u119 Z2850 119)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3323,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z4095,Z998,Z998⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨Z490,Z3663,Z490,Z490⟩,Z1181,Z1834,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3938,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1390 26),Z2011,(R u119 Z2729 119)⟩,⟨⟨(R u65 Z821 65),Z4008,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,Z2253,(R u119 Z2890 119)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4033,Z898,Z898⟩,Z1571,Z2304⟩,⟨⟨(R u71 Z308 71),Z3390,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),(R Z4117 u42 42),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1742,Z2468⟩,⟨⟨Z529,Z3817,Z529,Z529⟩,(R u57 Z1229 57),Z1889,Z2657⟩,⟨⟨(R u7 Z704 7),Z3960,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1427 u90 90),Z2060,Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z4065,Z933,Z933⟩,(R (R Z1613 u64 64) u160 160),Z2360⟩,⟨⟨Z368,Z3500,Z368,Z368⟩,⟨(R u70 Z1091 70),(R Z4135 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,(R u57 Z2496 57)⟩,⟨⟨Z574,Z3906,Z574,Z574⟩,Z1333,(R u70 Z1935 70),Z2678⟩,⟨⟨Z749,Z3978,Z749,Z749⟩,(R u62 Z1485 62),Z2181,(R u119 Z2836 119)⟩⟩,⟨⟨⟨Z163,Z3308,Z163,Z163⟩,⟨(R Z977 u148 148),Z4082,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1636,Z2411⟩,⟨⟨(R Z443 u42 42),Z3613,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1142 71),Z4154,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1806,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z619,Z3924,Z619,Z619⟩,(R u26 Z1378 26),(R u7 Z1973 7),Z2695⟩,⟨⟨Z786,Z3996,Z786,Z786⟩,(R (R Z1529 u90 90) u126 126),Z2228,(R u119 Z2856 119)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3328,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z4099,Z1002,Z1002⟩,Z1696,Z2433⟩,⟨⟨Z503,Z3690,Z503,Z503⟩,Z1190,Z1841,(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,Z2022,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z845,Z4014,Z845,Z845⟩,Z1549,Z2257,(R u119 Z2894 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3092 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R Z4037 u42 42),Z905,Z905⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,(R Z4122 u42 42),Z1057,Z1057⟩,Z1746,Z2476⟩,⟨⟨(R Z551 u140 140),Z3868,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2661⟩,⟨⟨(R u71 Z720 71),Z3964,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),Z88,Z88⟩,⟨Z942,Z4069,Z942,Z942⟩,Z1622,(R Z2381 u126 126)⟩,⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4140,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1780,(R u57 Z2503 57)⟩,⟨⟨Z578,Z3912,Z578,Z578⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1944 70),Z2682⟩,⟨⟨Z758,Z3982,Z758,Z758⟩,(R u62 Z1490 62),(R (R Z2193 u59 59) u171 171),(R u119 Z2840 119)⟩⟩,⟨⟨⟨Z189,(R Z3312 u126 126),Z189,Z189⟩,⟨Z983,Z4086,Z983,Z983⟩,Z1640,Z2415⟩,⟨⟨(R Z468 u90 90),Z3637,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1150 71),Z4159,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1823 u164 164),(R u122 Z2582 122)⟩,⟨⟨(R Z628 u69 69),Z3928,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,(R u71 Z1993 71),Z2699⟩,⟨⟨Z792,Z4000,Z792,Z792⟩,Z1534,Z2232,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3355,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),(R Z4104 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1719 u42 42),Z2437⟩,⟨⟨Z510,Z3703,Z510,Z510⟩,Z1198,Z1848,(R u119 Z2639 119)⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1408,Z2033,Z2756⟩,⟨⟨Z858,Z4019,Z858,Z858⟩,Z1555,Z2261,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3103 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z4041,Z919,Z919⟩,Z1584,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,Z2482⟩,⟨⟨Z556,Z3898,Z556,Z556⟩,(R u26 Z1281 26),(R u6 Z1914 6),Z2665⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,(R u122 Z2157 122),(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z4073,Z950,Z950⟩,Z1626,Z2389⟩,⟨⟨(R Z391 u137 137),Z3546,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1105,Z4144,Z1105,Z1105⟩,Z1789,Z2542⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3916,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1950 70),Z2686⟩,⟨⟨Z768,Z3988,Z768,Z768⟩,(R u62 (R u26 Z1494 26) 62),Z2203,(R u119 Z2845 119)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3318,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,(R Z4091 u42 42),Z992,Z992⟩,(R u1 Z1653 1),Z2420⟩,⟨⟨Z477,Z3644,Z477,Z477⟩,⟨(R u119 (R u71 Z1156 71) 119),Z4166,(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1827,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1386 26),(R u119 (R u71 Z2000 71) 119),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨(R u1 Z804 1),Z4004,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,Z2242,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4108,Z1034,Z1034⟩,Z1724,Z2446⟩,⟨⟨Z519,Z3746,Z519,Z519⟩,Z1207,Z1852,Z2649⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1418,Z2042,(R u62 Z2762 62)⟩,⟨⟨Z872,(R Z4023 u45 45),Z872,Z872⟩,Z1562,Z2266,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u122 (R u121 Z2975 121) 122),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z895 u90 90),Z4028,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1567,Z2273⟩,⟨⟨(R u71 Z301 71),Z3385,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,(R (R Z4114 u42 42) u45 45),Z1043,Z1043⟩,Z1733,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z526,Z3756,Z526,Z526⟩,(R u57 (R u26 Z1223 26) 57),Z1883,Z2654⟩,⟨⟨(R u7 Z700 7),(R Z3957 u42 42),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u90 90),Z2051,(R u62 Z2768 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4047,Z928,Z928⟩,(R (R Z1609 u64 64) u160 160),Z2356⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3489,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4132 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1768,Z2487⟩,⟨⟨Z564,Z3903,Z564,Z564⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u6 Z1923 6),Z2675⟩,⟨⟨Z739,Z3973,Z739,Z739⟩,(R (R Z1480 u89 89) u125 125),(R Z2165 u105 105),(R u119 Z2833 119)⟩⟩,⟨⟨⟨Z141,Z3299,Z141,Z141⟩,⟨(R Z973 u148 148),(R Z4079 u42 42),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1633,(R Z2404 u45 45)⟩,⟨⟨Z421,Z3609,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4150,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z613,(R Z3921 u45 45),Z613,Z613⟩,Z1375,(R u7 Z1965 7),Z2692⟩,⟨⟨Z778,(R Z3993 u42 42),Z778,Z778⟩,Z1509,(R Z2221 u123 123),(R u119 Z2853 119)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3324,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z4096,Z999,Z999⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨Z493,Z3668,Z493,Z493⟩,Z1184,Z1837,(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3939,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1391 26),Z2016,(R u119 Z2730 119)⟩,⟨⟨(R u65 Z824 65),Z4009,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1544,Z2254,(R u119 Z2891 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3089 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z4034,Z900,Z900⟩,Z1572,Z2306⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),(R Z4118 u42 42),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1743,Z2471⟩,⟨⟨Z532,Z3823,Z532,Z532⟩,(R u57 Z1231 57),Z1890,Z2658⟩,⟨⟨(R u7 Z706 7),(R Z3961 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2061,Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,(R Z4066 u42 42),Z935,Z935⟩,Z1617,Z2362⟩,⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),(R Z4136 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1775,(R u57 Z2497 57)⟩,⟨⟨Z575,Z3909,Z575,Z575⟩,Z1339,(R u70 Z1938 70),Z2679⟩,⟨⟨Z751,Z3979,Z751,Z751⟩,(R u26 Z1486 26),Z2185,(R u119 Z2837 119)⟩⟩,⟨⟨⟨Z164,Z3309,Z164,Z164⟩,⟨Z978,Z4083,Z978,Z978⟩,Z1637,Z2412⟩,⟨⟨Z448,Z3632,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4155,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,(R u122 Z2578 122)⟩,⟨⟨Z622,Z3925,Z622,Z622⟩,(R u26 Z1379 26),(R u7 Z1976 7),Z2696⟩,⟨⟨Z787,(R Z3997 u45 45),Z787,Z787⟩,(R (R Z1530 u90 90) u126 126),Z2229,(R u119 Z2857 119)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3351,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z4101,Z1003,Z1003⟩,Z1705,Z2434⟩,⟨⟨Z504,Z3694,Z504,Z504⟩,Z1191,Z1842,(R u119 Z2626 119)⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1400,Z2023,Z2753⟩,⟨⟨(R u26 Z847 26),Z4015,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1550,Z2258,(R u119 Z2895 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3093 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4038,Z907,Z907⟩,Z1578,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z313 71),Z3427,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R Z4123 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,Z2477⟩,⟨⟨(R Z552 u140 140),Z3895,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u26 Z1274 26),(R Z1901 u69 69),Z2662⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2086 u42 42) u45 45),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u119 Z3245 119),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z4070,Z945,Z945⟩,Z1623,Z2382⟩,⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4141,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,(R u57 Z2505 57)⟩,⟨⟨Z579,Z3913,Z579,Z579⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1946 70),Z2683⟩,⟨⟨Z760,Z3985,Z760,Z760⟩,(R u62 Z1491 62),(R (R Z2194 u59 59) u171 171),(R u119 Z2841 119)⟩⟩,⟨⟨⟨Z190,(R Z3313 u126 126),Z190,Z190⟩,⟨Z984,Z4087,Z984,Z984⟩,(R u1 Z1644 1),Z2416⟩,⟨⟨(R Z472 u90 90),Z3639,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u119 (R u71 Z1152 71) 119),Z4161,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,(R Z1824 u164 164),Z2583⟩,⟨⟨Z633,Z3929,Z633,Z633⟩,Z1383,(R u119 (R u71 Z1994 71) 119),Z2700⟩,⟨⟨(R u1 Z795 1),Z4001,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1535,Z2233,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4105,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2439⟩,⟨⟨Z512,Z3706,Z512,Z512⟩,Z1200,Z1849,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3949,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,Z2034,(R u62 Z2758 62)⟩,⟨⟨(R u26 Z860 26),Z4020,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1558,Z2262,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u62 Z3178 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z4042,Z921,Z921⟩,Z1585,Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,Z2483⟩,⟨⟨Z558,Z3899,Z558,Z558⟩,(R u26 Z1286 26),(R u6 Z1915 6),Z2666⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1476 u89 89) u125 125),(R u122 Z2160 122),(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3295,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z4074,Z951,Z951⟩,Z1628,Z2390⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4146,Z1110,Z1110⟩,Z1794,Z2545⟩,⟨⟨(R (R Z604 u5 5) u45 45),(R Z3917 u42 42),(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1951 70),Z2688⟩,⟨⟨Z771,Z3989,Z771,Z771⟩,(R u62 Z1496 62),Z2214,(R u119 Z2846 119)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3319,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z4092,Z994,Z994⟩,(R u1 Z1655 1),Z2421⟩,⟨⟨Z480,Z3645,Z480,Z480⟩,Z1163,Z1828,Z2594⟩,⟨⟨(R u6 Z648 6),Z3933,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1387 26),(R u71 Z2002 71),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z4005,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1539,Z2243,(R u119 Z2886 119)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3378,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z4109,Z1035,Z1035⟩,Z1725,Z2450⟩,⟨⟨Z521,Z3749,Z521,Z521⟩,Z1210,(R (R Z1874 u5 5) u45 45),Z2650⟩,⟨⟨(R u7 Z691 7),Z3953,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,Z2043,(R u62 Z2764 62)⟩,⟨⟨Z875,Z4024,Z875,Z875⟩,Z1563,Z2267,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2980 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u90 90),Z4029,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1569,Z2274⟩,⟨⟨(R u71 Z302 71),Z3386,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,(R Z4115 u42 42),Z1045,Z1045⟩,Z1736,Z2465⟩,⟨⟨Z527,Z3793,Z527,Z527⟩,(R u57 (R u26 Z1225 26) 57),Z1884,Z2655⟩,⟨⟨(R u7 Z701 7),(R Z3958 u42 42),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1424 u90 90),Z2054,(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z4063,Z929,Z929⟩,(R (R Z1610 u64 64) u160 160),Z2357⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4133 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨Z567,Z3904,Z567,Z567⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u6 Z1924 6),Z2676⟩,⟨⟨Z745,Z3974,Z745,Z745⟩,Z1481,Z2170,(R u119 Z2834 119)⟩⟩,⟨⟨⟨Z161,Z3300,Z161,Z161⟩,⟨(R Z975 u148 148),Z4080,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1634,Z2409⟩,⟨⟨(R u26 Z424 26),Z3610,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z616,(R Z3922 u45 45),Z616,Z616⟩,(R u26 Z1376 26),(R u7 Z1967 7),Z2693⟩,⟨⟨Z781,(R Z3994 u42 42),Z781,Z781⟩,Z1510,(R (R Z2222 u105 105) u123 123),(R u119 Z2854 119)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3325,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z4097,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),Z2430⟩,⟨⟨Z500,Z3670,Z500,Z500⟩,Z1186,Z1838,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,Z2017,Z2736⟩,⟨⟨(R u65 Z830 65),Z4010,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,Z2255,(R u119 Z2892 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3090 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z4035,Z902,Z902⟩,Z1573,Z2311⟩,⟨⟨(R u71 Z310 71),Z3413,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),(R Z4119 u42 42),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1744,Z2473⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,(R u57 Z1232 57),Z1892,Z2659⟩,⟨⟨(R u71 Z714 71),(R Z3962 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,Z2062,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4067,Z937,Z937⟩,Z1619,Z2366⟩,⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),(R Z4137 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1777,(R u57 Z2499 57)⟩,⟨⟨Z576,Z3910,Z576,Z576⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1940 70),Z2680⟩,⟨⟨Z752,Z3980,Z752,Z752⟩,(R u26 Z1487 26),Z2188,(R u119 Z2838 119)⟩⟩,⟨⟨⟨Z187,Z3310,Z187,Z187⟩,⟨Z979,Z4084,Z979,Z979⟩,Z1638,Z2413⟩,⟨⟨Z451,Z3633,Z451,Z451⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4157,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,(R Z1820 u164 164),Z2579⟩,⟨⟨Z625,Z3926,Z625,Z625⟩,Z1380,(R u71 Z1988 71),Z2697⟩,⟨⟨Z789,(R Z3998 u45 45),Z789,Z789⟩,(R (R Z1532 u90 90) u126 126),Z2230,(R u119 Z2858 119)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,(R Z4102 u42 42),Z1004,Z1004⟩,(R Z1715 u42 42),Z2435⟩,⟨⟨Z506,Z3696,Z506,Z506⟩,Z1194,Z1846,(R u119 Z2627 119)⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1406,Z2025,Z2754⟩,⟨⟨(R u26 Z854 26),Z4017,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1552,Z2259,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3094 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,(R Z4039 u45 45),Z913,Z913⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3441,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4124,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,Z2479⟩,⟨⟨(R Z553 u140 140),Z3896,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1277 26),Z1905,Z2663⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R u122 Z2155 122),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u119 Z3246 119),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z4071,Z947,Z947⟩,Z1624,Z2387⟩,⟨⟨(R u1 Z383 1),Z3524,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4142,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1947 70),Z2684⟩,⟨⟨Z763,Z3986,Z763,Z763⟩,(R u26 Z1492 26),(R (R Z2195 u59 59) u171 171),(R u119 Z2843 119)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3316 u126 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z985,Z4089,Z985,Z985⟩,(R u1 Z1647 1),Z2418⟩,⟨⟨(R Z473 u90 90),Z3641,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1825 u164 164),Z2586⟩,⟨⟨(R u6 Z642 6),Z3930,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,(R u71 Z1997 71),Z2707⟩,⟨⟨(R u1 Z798 1),Z4002,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1536,Z2240,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z4106,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1721,Z2440⟩,⟨⟨Z513,Z3742,Z513,Z513⟩,Z1202,Z1850,Z2647⟩,⟨⟨(R u70 Z679 70),Z3950,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,Z2035,Z2760⟩,⟨⟨(R u26 Z863 26),(R Z4021 u42 42),(R u26 Z863 26),(R u26 Z863 26)⟩,Z1559,Z2263,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4043,Z924,Z924⟩,Z1586,(R u62 Z2343 62)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4128,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1758,Z2484⟩,⟨⟨Z559,Z3900,Z559,Z559⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u6 Z1918 6),Z2667⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1477 u89 89) u125 125),Z2161,(R Z2803 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3296,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z4076,Z952,Z952⟩,Z1629,Z2392⟩,⟨⟨(R u65 Z399 65),Z3585,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1795,Z2548⟩,⟨⟨Z609,(R Z3918 u42 42),Z609,Z609⟩,(R (R Z1372 u89 89) u123 123),Z1952,Z2689⟩,⟨⟨Z772,Z3990,Z772,Z772⟩,(R u62 Z1497 62),(R (R Z2217 u105 105) u123 123),(R u119 Z2847 119)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3320,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z996,(R Z4093 u45 45),Z996,Z996⟩,(R u1 Z1656 1),Z2422⟩,⟨⟨Z481,Z3651,Z481,Z481⟩,Z1170,Z1831,Z2598⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1388 26),(R u119 (R u71 Z2003 71) 119),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z811 1),Z4006,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1540,Z2250,(R u119 Z2887 119)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4110,Z1037,Z1037⟩,Z1727,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z522,Z3752,Z522,Z522⟩,Z1212,Z1879,Z2651⟩,⟨⟨(R u7 Z694 7),Z3954,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,Z2045,Z2765⟩,⟨⟨Z878,Z4025,Z878,Z878⟩,Z1564,Z2268,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R u122 (R Z2998 u90 90) 122) u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z897 u90 90),Z4031,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1570,Z2275⟩,⟨⟨(R u71 Z303 71),Z3388,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,(R Z4116 u42 42),Z1048,Z1048⟩,Z1741,Z2467⟩,⟨⟨Z528,Z3811,Z528,Z528⟩,(R u57 (R u26 Z1226 26) 57),Z1886,Z2656⟩,⟨⟨(R u7 Z703 7),Z3959,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1425 u90 90),Z2059,(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4064,Z931,Z931⟩,(R (R Z1612 u64 64) u160 160),Z2359⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4134 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨Z570,Z3905,Z570,Z570⟩,Z1322,(R u6 Z1925 6),Z2677⟩,⟨⟨Z746,Z3977,Z746,Z746⟩,(R u26 Z1482 26),Z2179,(R u119 Z2835 119)⟩⟩,⟨⟨⟨Z162,Z3307,Z162,Z162⟩,⟨(R Z976 u148 148),(R Z4081 u45 45),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1635,Z2410⟩,⟨⟨(R u26 Z433 26),Z3611,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1139 71),Z4153,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z618,Z3923,Z618,Z618⟩,(R u26 Z1377 26),(R u7 Z1971 7),Z2694⟩,⟨⟨Z784,Z3995,Z784,Z784⟩,(R Z1528 u90 90),Z2223,(R u119 Z2855 119)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3327,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z4098,Z1001,Z1001⟩,Z1693,Z2432⟩,⟨⟨Z501,Z3689,Z501,Z501⟩,Z1187,Z1839,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,Z2019,(R u119 Z2742 119)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4013,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,Z2256,(R u119 Z2893 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3091 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4036,Z903,Z903⟩,Z1575,Z2317⟩,⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),(R Z4120 u42 42),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1745,Z2474⟩,⟨⟨(R Z550 u140 140),Z3866,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1234 57),Z1895,Z2660⟩,⟨⟨(R u71 Z717 71),Z3963,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2078 57),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,(R Z4068 u45 45),Z939,Z939⟩,Z1620,Z2368⟩,⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),(R Z4139 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨Z577,Z3911,Z577,Z577⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1941 70),Z2681⟩,⟨⟨Z755,Z3981,Z755,Z755⟩,(R u62 (R u26 Z1488 26) 62),(R (R Z2191 u59 59) u171 171),(R u119 Z2839 119)⟩⟩,⟨⟨⟨Z188,(R Z3311 u126 126),Z188,Z188⟩,⟨Z982,Z4085,Z982,Z982⟩,Z1639,Z2414⟩,⟨⟨Z460,Z3635,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4158,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1821 u164 164),(R u122 Z2581 122)⟩,⟨⟨(R Z627 u69 69),Z3927,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,(R u71 Z1991 71),Z2698⟩,⟨⟨Z791,Z3999,Z791,Z791⟩,(R (R Z1533 u90 90) u126 126),Z2231,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4103,Z1022,Z1022⟩,(R Z1718 u42 42),Z2436⟩,⟨⟨Z507,Z3697,Z507,Z507⟩,Z1196,Z1847,Z2630⟩,⟨⟨(R u70 Z674 70),Z3945,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,Z2028,(R u62 Z2755 62)⟩,⟨⟨(R u26 Z856 26),Z4018,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1553,Z2260,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4040,Z916,Z916⟩,Z1581,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z315,Z3445,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4125,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1751,Z2480⟩,⟨⟨Z554,Z3897,Z554,Z554⟩,(R u26 Z1280 26),(R u6 Z1912 6),Z2664⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2156,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u119 Z3257 119),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z4072,Z949,Z949⟩,Z1625,Z2388⟩,⟨⟨(R u1 Z386 1),Z3545,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4143,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,Z2541⟩,⟨⟨(R Z601 u5 5),Z3915,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u70 Z1949 70),Z2685⟩,⟨⟨Z766,Z3987,Z766,Z766⟩,(R u26 Z1493 26),(R (R Z2196 u59 59) u171 171),(R u119 Z2844 119)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3317,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4090,Z986,Z986⟩,(R u1 Z1649 1),Z2419⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,⟨(R u119 (R u71 Z1155 71) 119),Z4164,(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1826,(R u122 Z2587 122)⟩,⟨⟨(R u6 Z644 6),Z3931,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,(R u71 Z1999 71),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨(R u1 Z802 1),Z4003,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1537,Z2241,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4107,Z1032,Z1032⟩,Z1722,Z2444⟩,⟨⟨Z516,Z3743,Z516,Z516⟩,Z1204,Z1851,Z2648⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1411,Z2038,(R u62 Z2761 62)⟩,⟨⟨Z868,Z4022,Z868,Z868⟩,Z1561,Z2264,Z2911⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z35,Z35⟩,⟨Z925,Z4044,Z925,Z925⟩,Z1587,(R u62 Z2345 62)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4129,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,Z2485⟩,⟨⟨Z560,Z3901,Z560,Z560⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u6 Z1920 6),Z2670⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R u122 Z2162 122),(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3297,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z4077,Z957,Z957⟩,Z1631,Z2399⟩,⟨⟨(R u65 Z405 65),Z3606,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1797,Z2560⟩,⟨⟨Z610,Z3919,Z610,Z610⟩,(R Z1373 u123 123),Z1958,Z2690⟩,⟨⟨Z775,Z3991,Z775,Z775⟩,(R u62 (R u26 Z1499 26) 62),(R (R Z2219 u105 105) u123 123),(R u119 Z2849 119)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z997,Z4094,Z997,Z997⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,Z1178,Z1833,Z2610⟩,⟨⟨(R u6 Z651 6),Z3937,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1389 26),(R u119 (R u71 Z2004 71) 119),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨(R Z814 u145 145),Z4007,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1541,Z2251,(R u119 Z2888 119)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3382,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z4112,Z1039,Z1039⟩,Z1730,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z524,Z3754,Z524,Z524⟩,Z1214,Z1880,Z2652⟩,⟨⟨(R u7 Z695 7),Z3955,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2048,Z2766⟩,⟨⟨Z884,Z4026,Z884,Z884⟩,Z1565,Z2269,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313024 ok2313024)
