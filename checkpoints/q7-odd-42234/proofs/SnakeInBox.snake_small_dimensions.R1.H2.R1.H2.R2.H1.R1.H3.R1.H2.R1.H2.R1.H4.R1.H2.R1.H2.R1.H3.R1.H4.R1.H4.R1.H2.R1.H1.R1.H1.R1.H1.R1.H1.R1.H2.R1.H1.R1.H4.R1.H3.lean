import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2469483 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 102265856147496) (lf 56628540153895) (lf 56628540153895)) (lf 14564335815) (lf 141302345490649)) (node (node (lf 1695879) (lf 3260753) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 13893198023) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 3391869) (lf 118209782210711) (lf 118209782210711)) (lf 434217) (lf 136903762043093) (lf 16175194343)) (node (node (lf 4228112407) (lf 14362001415) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 123709890928845) (lf 1711436585126035516))) (node (node (node (lf 873787397950718084) (lf 3195163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 123157382692916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1044953874766020744) (lf 1876069)) (node (node (lf 5570207763) (lf 3490139) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101206733) (lf 136905372803241)) (node (node (lf 1269787) (lf 1106053) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 136904298930329) (lf 9372026984762097385646)) (node (node (lf 6509830175) (lf 17046683655) (lf 6509830175) (lf 6509830175)) (lf 4765294659) (lf 69825498701915) (lf 14093884496544365527102))) (node (node (node (lf 1630343) (lf 3408175) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 138550679928886) (lf 32438747504683) (lf 32438747504683)) (lf 7315497035) (lf 129757741613220)) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (lf 1482915) (lf 46734814781461) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 14362386518) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 122060556427418) (lf 141303419314353)) (node (node (lf 11208532131) (lf 14630469649) (lf 11208532131) (lf 11208532131)) (lf 55531042086981) (lf 123710025195727) (lf 141304224751857))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 126458065109076) (lf 7315365933) (lf 7315365933)) (lf 15906611405) (lf 130857454854310)) (node (node (lf 47830433718291) (lf 3424627) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 1761367) (lf 139104396091621)) (node (node (lf 12684861595) (lf 139271) (lf 12684861595) (lf 12684861595)) (lf 1135011022429913244) (lf 53332555767837) (lf 17181909208)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 12027664488512300269574) (lf 8265145767599913156766) (lf 3326211)))) (node (node (node (node (lf 548883) (lf 3391763) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 123156577386536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15637995657) (lf 141302345375905)) (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (lf 16040714439) (lf 16175145191)) (node (node (lf 7896026205551489900678) (lf 3506557) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8120606761) (lf 123709622509721) (lf 140203907735783)) (node (node (lf 10805829787) (lf 15033171975) (lf 10805829787) (lf 10805829787)) (lf 860289795624386718) (lf 139103322218653) (lf 139104127525053))) (node (node (node (lf 565253) (lf 3490079) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 113813212455107) (lf 59930162274341)) (node (node (lf 10134659219) (lf 3211615) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 138554572243056) (lf 7583703085) (lf 7583703085)) (lf 5839167571) (lf 16040960203)) (node (node (lf 32437673615379) (lf 10201636888) (lf 32437673615379) (lf 32437673615379)) (lf 12685107355) (lf 52233044189211) (lf 13577312605488510992432)) (node (node (lf 123705863954589) (lf 11274616849) (lf 123705863954589) (lf 123705863954589)) (lf 5033746499) (lf 53332690001951) (lf 140203773386943))) (node (node (node (lf 368657) (lf 3424565) (lf 368657) (lf 368657)) (node (lf 12550774955) (lf 119859250413626) (lf 12550774955) (lf 12550774955)) (lf 6241755205) (lf 61029942616135)) (node (node (lf 86321931657363) (lf 3457383) (lf 86321931657363) (lf 86321931657363)) (lf 1499283) (lf 1531270608053633044) (lf 68726792429613)) (node (node (lf 2214830107) (lf 15033475168) (lf 2214830107) (lf 2214830107)) (lf 8389107765) (lf 1810525) (lf 9445818464107209818288)) (node (node (lf 1368227) (lf 15301640209) (lf 1368227) (lf 1368227)) (lf 15369543875) (lf 140202833862871) (lf 1157564759124410608))) (node (node (node (lf 385041) (lf 3227973) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 139652204838996) (lf 15906218155) (lf 15906218155)) (lf 6376005711) (lf 1908841)) (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 1540278906820018198) (lf 139104396091565)) (node (node (lf 14832378013) (lf 10200743943) (lf 14832378013) (lf 14832378013)) (lf 4228341807) (lf 68725718556701) (lf 8523849851)) (node (node (lf 125906229436579) (lf 116558433779736) (lf 125906229436579) (lf 125906229436579)) (lf 15503777987) (lf 1843297) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 136350717116456) (lf 127004935774371) (lf 127004935774371)) (lf 15638143173) (lf 9445746397716005126304)) (node (node (lf 663569) (lf 3408215) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 138553498501216) (lf 12819243183) (lf 12819243183)) (lf 62127843434573) (lf 15638257833)) (node (node (lf 1677910037) (lf 3408255) (lf 1677910037) (lf 1677910037)) (lf 991257) (lf 15101272277) (lf 140203907735727)) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (lf 1144019320927797406) (lf 8265136760400524181660) (lf 139104060407996))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 128104447385737) (lf 116560447045686) (lf 128104447385737) (lf 128104447385737)) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 1237139) (lf 3408225) (lf 1237139) (lf 1237139)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (lf 6107619411) (lf 15973843146)) (node (node (lf 10404368998033204142098) (lf 12080685108) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 104575551798932480008470554) (lf 132507192107241)) (node (node (lf 1008894837821505680) (lf 12214255633) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 97322144410151951708749891) (lf 69825364451415) (lf 1153061708313116862))) (node (node (node (lf 9887797121271134814212) (lf 3359035) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 131953878499386) (lf 837765199746654370) (lf 837765199746654370)) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 117110136283283) (lf 3375473) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 121510599237781) (lf 16980517101)) (node (node (lf 2214830101) (lf 15436128358) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 53332555816989) (lf 1007699)) (node (node (lf 55528357404707) (lf 16107044881) (lf 55528357404707) (lf 55528357404707)) (lf 14295867589) (lf 122610245099727) (lf 1157563659344281824))) (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 7449731147) (lf 66528037642343)) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (lf 3691421721) (lf 122609976533143) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 12080021511) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341871) (lf 123709890977997) (lf 8523833403)) (node (node (lf 125906229502117) (lf 125354526933016) (lf 125906229502117) (lf 125906229502117)) (lf 127007486173379) (lf 1585320401457348688) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3227927) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 102266661453876) (lf 100617059360931) (lf 100617059360931)) (lf 1044953874766020804) (lf 6778806339)) (node (node (lf 1712273) (lf 3539287) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (lf 12396716465226540220432) (lf 16712016101)) (node (node (lf 972865490711134356) (lf 3539327) (lf 972865490711134356) (lf 972865490711134356)) (lf 11585104751533025091626) (lf 14564368537) (lf 17114718415)) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (lf 516129) (lf 9298167940976408625308) (lf 1720444884832075838))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 125356540198966) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 46730922074131) (lf 3514795) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026328720) (lf 6107586579) (lf 15973564586)) (node (node (lf 120409073885339) (lf 12483338298) (lf 120409073885339) (lf 120409073885339)) (lf 4094124085) (lf 104576584825607806998102042) (lf 141303419347177)) (node (node (lf 2885984291) (lf 14227767313) (lf 2885984291) (lf 2885984291)) (lf 111063963566275) (lf 69825364418591) (lf 141304359002337))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 117661971955796) (lf 3288703013) (lf 3288703013)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (lf 12685058197) (lf 120960776315028) (lf 15906676941)) (node (node (lf 6241624093) (lf 16644087928) (lf 6241624093) (lf 6241624093)) (lf 139100905971885) (lf 68725718605901) (lf 25233924200)) (node (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 8412670172895966150788) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 1433745) (lf 3260747) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (lf 14027448523) (lf 62129454227497)) (node (node (lf 118208171548823) (lf 3195259) (lf 118208171548823) (lf 118208171548823)) (lf 991287) (lf 999917878962077846) (lf 69826572574799)) (node (node (lf 6375612447) (lf 12482723847) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 139103053766869) (lf 1711436586065690716)) (node (node (lf 8412526040113556504708) (lf 138548666662936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027382981) (lf 1585320401323032608) (lf 3293453))))) (node (node (node (node (node (lf 286727) (lf 3260687) (lf 286727) (lf 286727)) (node (lf 56628003266595) (lf 116559507521576) (lf 56628003266595) (lf 56628003266595)) (lf 15638077639) (lf 141302345490641)) (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (lf 14966972619) (lf 15638257893)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 434201) (lf 119311441764505) (lf 17114734831)) (node (node (lf 6375596055) (lf 14362402902) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 139103322218709) (lf 141304224653533))) (node (node (node (lf 1089541) (lf 3244315) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 125356405981236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1044953874766004360) (lf 59930162520133)) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 16174948557) (lf 16175145129)) (node (node (lf 50029859676187) (lf 1089553) (lf 50029859676187) (lf 50029859676187)) (lf 105016045559979) (lf 16711884953) (lf 1974385)) (node (node (lf 6509830173) (lf 17046757502) (lf 6509830173) (lf 6509830173)) (lf 5033730115) (lf 53332690034719) (lf 141304358887647))) (node (node (node (lf 11342651529) (lf 3309873) (lf 11342651529) (lf 11342651529)) (node (lf 1342097980676988962) (lf 139650191573046) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3359079) (lf 46732801187861) (lf 46732801187861)) (lf 1482899) (lf 51132995510293) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 14630469637) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 999920078253801626) (lf 9445818464107210014928)) (node (node (lf 11476967587) (lf 14630920282) (lf 11476967587) (lf 11476967587)) (lf 11953868503918561476612) (lf 140202833862875) (lf 141304224751841))) (node (node (node (lf 1679533) (lf 3424579) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 131955623329876) (lf 11879686315) (lf 11879686315)) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3473779) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036613654) (lf 52232641470535) (lf 132507057823949)) (node (node (lf 14832345243) (lf 1187847) (lf 14832345243) (lf 14832345243)) (lf 1135011022429847708) (lf 68725987057741) (lf 16712007896)) (node (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (lf 12027736546106338197510) (lf 9371954918371161194654) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3522835) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 125355600674856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14564335813) (lf 9445746397716005191888)) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 126458870415456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 16040845519) (lf 132506789404841)) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120606745) (lf 16711885015) (lf 132507192058063)) (node (node (lf 10805829783) (lf 15033491552) (lf 10805829783) (lf 10805829783)) (lf 1144019321196298414) (lf 139103053717709) (lf 140754468831452))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (node (lf 2751782949) (lf 138550545711156) (lf 2751782949) (lf 2751782949)) (lf 120410416455883) (lf 13134568226422340206660)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 7583703081) (lf 139654083887216) (lf 7583703081) (lf 7583703081)) (lf 6107603027) (lf 16040960171)) (node (node (lf 50031738740763) (lf 11274616837) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 51133398278171) (lf 13577312605488510795824)) (node (node (lf 123705863954585) (lf 11275477032) (lf 123705863954585) (lf 123705863954585)) (lf 5570617411) (lf 69825498701903) (lf 140754603065566))) (node (node (node (lf 630801) (lf 3408183) (lf 630801) (lf 630801)) (node (lf 11745452195) (lf 123157785346106) (lf 11745452195) (lf 11745452195)) (lf 7315497029) (lf 57731273252903)) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (lf 1532067) (lf 12544200348022960848916) (lf 13429734148748914294828)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 8389107757) (lf 53332555817045) (lf 9445818464106941382832)) (node (node (lf 1400995) (lf 15302008932) (lf 1400995) (lf 1400995)) (lf 117111747289283) (lf 123710025162911) (lf 1157564759124410592))) (node (node (node (lf 647185) (lf 3342661) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 7449747535) (lf 62129454243941)) (node (node (lf 47832447049751) (lf 3375481) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 1540282755446259734) (lf 139104127590605)) (node (node (lf 12684861589) (lf 10201653272) (lf 12684861589) (lf 12684861589)) (lf 4228341791) (lf 105180088500219139439820828) (lf 8389615707)) (node (node (lf 99517413531813) (lf 117657945423896) (lf 99517413531813) (lf 99517413531813)) (lf 14430101703) (lf 53332690051153) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (lf 14564237449) (lf 9445746397715736690848)) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (lf 62128917192783) (lf 136905372803301)) (node (node (lf 84122774184073) (lf 3441023) (lf 84122774184073) (lf 84122774184073)) (lf 8120508441) (lf 136904298930389) (lf 17114718439)) (node (node (lf 12819095707) (lf 15436144742) (lf 12819095707) (lf 12819095707)) (lf 516157) (lf 9298167940976811344028) (lf 2089087))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 117659958689846) (lf 792726454291169416) (lf 792726454291169416)) (lf 13893198019) (lf 13134568226422339960868)) (node (node (lf 1269907) (lf 3440993) (lf 1269907) (lf 1269907)) (lf 132503030849705) (lf 5839151171) (lf 15973843114)) (node (node (lf 10404369013426501156891) (lf 12214255621) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12550758555) (lf 104576584825608357357961242) (lf 141303419363565)) (node (node (lf 1008894837821472912) (lf 12215001142) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13356277955) (lf 69825364451407) (lf 140203706269886))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (lf 14832738507) (lf 13208337187768711561254)) (node (node (lf 99516339658901) (lf 3408241) (lf 99516339658901) (lf 99516339658901)) (lf 3557072917) (lf 121510330671253) (lf 16175177933)) (node (node (lf 4093911069) (lf 16107044869) (lf 4093911069) (lf 4093911069)) (lf 139100906021045) (lf 51133398294605) (lf 811091)) (node (node (lf 55528894275619) (lf 16107315312) (lf 55528894275619) (lf 55528894275619)) (lf 15369609413) (lf 140202699612375) (lf 3162371))) (node (node (node (lf 647215) (lf 3342663) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 131955757547606) (lf 15906218149) (lf 15906218149)) (lf 6375989319) (lf 62129454243881)) (node (node (lf 100615582834835) (lf 3473785) (lf 100615582834835) (lf 100615582834835)) (lf 8120623157) (lf 122060287959238) (lf 69826572574823)) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (lf 8523341855) (lf 139103322218715) (lf 8255135803)) (node (node (lf 6641602578041397330052) (lf 126454038577176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127008023044291) (lf 1585320401457348640) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 116560312827956) (lf 127005338427555) (lf 127005338427555)) (lf 972891882010476680) (lf 6778806307)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 138553766936676) (lf 12819226791) (lf 12819226791)) (lf 14027448525) (lf 136904835899561)) (node (node (lf 972861642219094152) (lf 57349) (lf 972861642219094152) (lf 972861642219094152)) (lf 11585104751533025091610) (lf 136903762026649) (lf 17114718383)) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (lf 499745) (lf 1826911) (lf 1720444884831944766))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957384) (lf 126456051843126) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1679437) (lf 129757943210180)) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (lf 1080961229026295952) (lf 1744981) (lf 1941613)) (node (node (lf 120407194820755) (lf 14227767301) (lf 120407194820755) (lf 120407194820755)) (lf 4094124077) (lf 122610379350219) (lf 141303419347153)) (node (node (lf 6644080675) (lf 14228267092) (lf 6644080675) (lf 6644080675)) (lf 1613893) (lf 105784551419033653416149022) (lf 141304358969585))) (node (node (node (lf 1417349) (lf 3375425) (lf 1417349) (lf 1417349)) (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 15906513101) (lf 131407277777063)) (node (node (lf 6641530511650192507012) (lf 3506545) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148056213) (lf 118761551593620) (lf 15906676909)) (node (node (lf 85837127663781805736280084) (lf 16912449541) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971869) (lf 68725718605853) (lf 141303956185305)) (node (node (lf 88253503491431971867082756) (lf 16912621692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630279) (lf 140202699579599) (lf 3227907))) (node (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 14027448519) (lf 66527500738601)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (lf 3691323417) (lf 122060220711062) (lf 69826572574767)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 69823216672799) (lf 121510733455517) (lf 1711436586065690684)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 14564253893) (lf 123710025212121) (lf 3326221))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 117659019165736) (lf 56628540137507) (lf 56628540137507)) (lf 15638143175) (lf 141302345490593)) (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 16040714443) (lf 128108608659625)) (node (node (lf 7895918115861830975622) (lf 3441021) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 991285) (lf 15101272279) (lf 16175194319)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 123709890928797) (lf 141304224653501))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 126455917625396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1663051) (lf 59930162520101)) (node (node (lf 5570256915) (lf 3342685) (lf 5570256915) (lf 5570256915)) (node (lf 7583703087) (lf 139653412798566) (lf 7583703087) (lf 7583703087)) (lf 16175079633) (lf 16712016041)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559963) (lf 9150593986187843240088) (lf 62129856946225)) (node (node (lf 6509830169) (lf 10200743953) (lf 6509830169) (lf 6509830169)) (lf 5570601027) (lf 53332690001999) (lf 141304358887615))) (node (node (node (lf 6198790635083801870468) (lf 3375413) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745468587) (lf 116560715481146) (lf 11745468587) (lf 11745468587)) (lf 6241787981) (lf 1892455)) (node (node (lf 83417800140907063963435012) (lf 3408231) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1532087) (lf 1531274456545771588) (lf 68727060930605)) (node (node (lf 981886983818403986) (lf 14630821978) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860077) (lf 120960977551514) (lf 9445818464107210014896)) (node (node (lf 1351843) (lf 15033171985) (lf 1351843) (lf 1351843)) (lf 11953940561512599404548) (lf 123710025195679) (lf 141304224686305))) (node (node (node (lf 918828892453732484) (lf 3178821) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 136353669906516) (lf 11611234469) (lf 11611234469)) (lf 5436465227) (lf 127558852591782)) (node (node (lf 47832447000599) (lf 3506547) (lf 47832447000599) (lf 47832447000599)) (lf 12819292311) (lf 1540282755446358086) (lf 132507057823917)) (node (node (lf 10805813397) (lf 1105937) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 68725987057693) (lf 140754200363224)) (node (node (lf 99517413499043) (lf 100065759117336) (lf 99517413499043) (lf 99517413499043)) (lf 13893165251) (lf 9371954918371161129118) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 126455112319016) (lf 96218610196643) (lf 96218610196643)) (lf 15638077637) (lf 8302034753247350751392)) (node (node (lf 270353) (lf 3490133) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (lf 8781650092566125297862) (lf 16712016103)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 335897) (lf 14564384921) (lf 132507192058031)) (node (node (lf 12819112095) (lf 15301640199) (lf 12819112095) (lf 12819112095)) (lf 1144019321196298398) (lf 139103053717661) (lf 140754468831420))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 139650057355316) (lf 3288670245) (lf 3288670245)) (lf 13758980291) (lf 13134568226422340206628)) (node (node (lf 1220755) (lf 3342687) (lf 1220755) (lf 1220755)) (node (lf 91882494582086001678942224) (lf 138555109113976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5704933443) (lf 15906463915)) (node (node (lf 50031738707987) (lf 11275378728) (lf 50031738707987) (lf 50031738707987)) (lf 12819325099) (lf 52232909905947) (lf 13577312605488242360368)) (node (node (lf 123705863938201) (lf 12080021521) (lf 123705863938201) (lf 123705863938201)) (lf 6644359235) (lf 69825498701855) (lf 140754603065534))) (node (node (node (lf 630813) (lf 3424567) (lf 630813) (lf 630813)) (node (lf 12550791339) (lf 125356808634426) (lf 12550791339) (lf 12550791339)) (lf 7315628109) (lf 61029808365639)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 1532051) (lf 1531274456545656852) (lf 13429788191944442740780)) (node (node (lf 4093878299) (lf 15301910628) (lf 4093878299) (lf 4093878299)) (lf 8389107741) (lf 53332555817037) (lf 9445818463007429755056)) (node (node (lf 1351717) (lf 15435874321) (lf 1351717) (lf 1351717)) (lf 125907840311491) (lf 140202833862863) (lf 1157564759124345056))) (node (node (node (lf 647175) (lf 3162439) (lf 647175) (lf 647175)) (node (lf 12685025453) (lf 123159664394326) (lf 12685025453) (lf 12685025453)) (lf 5302214727) (lf 66527500755045)) (node (node (lf 84022336846697872777953286) (lf 3408249) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 450613) (lf 12617996332616565440534) (lf 139104127590573)) (node (node (lf 14832345237) (lf 11274616839) (lf 14832345237) (lf 14832345237)) (lf 8523341883) (lf 105181121531399715726917660) (lf 8389615675)) (node (node (lf 125905692598437) (lf 119856968712216) (lf 125905692598437) (lf 125905692598437)) (lf 15503843527) (lf 53332690051105) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (lf 15637979273) (lf 9445746396616225063072)) (node (node (lf 1319057) (lf 3473751) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (lf 62128917192781) (lf 16175145189)) (node (node (lf 720660063086346376) (lf 3473791) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 123709622493337) (lf 16040911055)) (node (node (lf 14966579355) (lf 16107044871) (lf 14966579355) (lf 14966579355)) (lf 4228358193) (lf 9298167940976811278492) (lf 69826438225983))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 1044931881915957412) (lf 119858981978166) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14698537163) (lf 130307766132933)) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 5839151123) (lf 130857723052202)) (node (node (lf 120407194837147) (lf 12214902838) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 104576584825608357357895706) (lf 141303419363561)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 13624713411) (lf 69825364451359) (lf 141304359002361))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 15906480331) (lf 13208364209916567142438)) (node (node (lf 117108525703317) (lf 3441009) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136010772) (lf 120960776315076) (lf 16175177901)) (node (node (lf 4093878293) (lf 16107217008) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 68725718605909) (lf 203417839222866)) (node (node (lf 55528357437477) (lf 16643981329) (lf 55528357437477) (lf 55528357437477)) (lf 15369674949) (lf 122610245099679) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 136353804124246) (lf 15906349229) (lf 15906349229)) (lf 7449731143) (lf 66527500754985)) (node (node (lf 118207768879251) (lf 3506553) (lf 118207768879251) (lf 118207768879251)) (lf 450601) (lf 122060287959190) (lf 62129856897103)) (node (node (lf 2214846491) (lf 12214255623) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 123709890977949) (lf 13946306041455445753914)) (node (node (lf 8412490009117514285188) (lf 131951596797976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023109831) (lf 12986944728738600452128) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3326231) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 117659824472116) (lf 127005875298467) (lf 127005875298467)) (lf 1044949476048404616) (lf 6913024067)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 139653278580836) (lf 16040452263) (lf 16040452263)) (lf 15101206735) (lf 15638241449)) (node (node (lf 972865490711134344) (lf 1105925) (lf 972865490711134344) (lf 972865490711134344)) (lf 11585104750433446215706) (lf 16711950553) (lf 140203773452495)) (node (node (lf 8191210140627843104918) (lf 16912449543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 53332690034775) (lf 14093884496544365527102))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 1044931881915941000) (lf 131953610063926) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5436448843) (lf 129757943210148)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (lf 1499317) (lf 51132995625029) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 14228168788) (lf 120409073901723) (lf 120409073901723)) (lf 4094124061) (lf 121510733373595) (lf 141303419347121)) (node (node (lf 2886000675) (lf 14362001425) (lf 2886000675) (lf 2886000675)) (lf 46734412128323) (lf 105785658228184424664121374) (lf 141304358969569))) (node (node (node (lf 1679493) (lf 3440961) (lf 1679493) (lf 1679493)) (node (lf 4094009381) (lf 123159530176596) (lf 4094009381) (lf 4094009381)) (lf 14832738501) (lf 131407143297191)) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 120960574849172) (lf 16980484301)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 851282596235411612) (lf 53332555767885) (lf 140754200363224)) (node (node (lf 88255274378863047984037892) (lf 17046683665) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56630687883331) (lf 140202699579551) (lf 3260675))) (node (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 14966989007) (lf 66528037642281)) (node (node (lf 118208171532435) (lf 3277179) (lf 118208171532435) (lf 118208171532435)) (lf 8120623145) (lf 123709622509781) (lf 69826438291535)) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (lf 105015911309487) (lf 139103053766861) (lf 1711436586065559612)) (node (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 15637995717) (lf 123710025212113) (lf 3162383))))) (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 119858042454056) (lf 56628540203047) (lf 56628540203047)) (lf 14564253833) (lf 141302345474265)) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 14966972615) (lf 136905372803303)) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3557105689) (lf 136904298930391) (lf 16175194287)) (node (node (lf 86441664369572614550798358) (lf 14630838362) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551833759) (lf 139103322218701) (lf 141304224522429))) (node (node (node (lf 303109) (lf 3440925) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (lf 1486230763086635074) (lf 59930430971973)) (node (node (lf 10109185061857406386195) (lf 3162463) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (lf 8855446076609906966672) (lf 9150666052579048063144)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 12685107371) (lf 1794139) (lf 13577312605488510992464)) (node (node (lf 87046200935750735069642768) (lf 10201735192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6644342851) (lf 69825498701911) (lf 141304358756543))) (node (node (node (lf 237585) (lf 3391797) (lf 237585) (lf 237585)) (node (lf 11611234467) (lf 117660227125306) (lf 11611234467) (lf 11611234467)) (lf 7315529805) (lf 57731273482311)) (node (node (lf 83418980732527781374738436) (lf 3424615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499299) (lf 1531274456545771540) (lf 68726792429645)) (node (node (lf 1286173) (lf 15033171973) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 122060489179290) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 15033573472) (lf 11476983971) (lf 11476983971)) (lf 14295802051) (lf 123710025162959) (lf 141303956250849))) (node (node (node (lf 253969) (lf 3195205) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 138552693194836) (lf 12684992683) (lf 12684992683)) (lf 5436465223) (lf 130857387475110)) (node (node (lf 47830836371475) (lf 3539315) (lf 47830836371475) (lf 47830836371475)) (lf 12282290327) (lf 1540282755446358038) (lf 139104396091597)) (node (node (lf 12684894365) (lf 1187975) (lf 12684894365) (lf 12684894365)) (lf 4228341815) (lf 68725718556749) (lf 140754200363224)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 14430036163) (lf 9371954918370892693662) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 131952670539816) (lf 100616656707747) (lf 100616656707747)) (lf 14027366537) (lf 9445746397716005191840)) (node (node (lf 401425) (lf 3359063) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (lf 1712209) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (lf 991273) (lf 136903762043033) (lf 140203907735759)) (node (node (lf 14966595743) (lf 15301927012) (lf 14966595743) (lf 14966595743)) (lf 1144019321196232862) (lf 9298167940976811344076) (lf 140754468700348))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 102266795671606) (lf 92919941079177) (lf 92919941079177)) (lf 14698520779) (lf 13134550210374361710628)) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 139654620758136) (lf 97318524526761) (lf 97318524526761)) (lf 5704933395) (lf 16040681643)) (node (node (lf 10404224882845128286226) (lf 12080021509) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819325083) (lf 104576584825608357357961290) (lf 13577312604388730732592)) (node (node (lf 725166411895472272) (lf 12080783412) (lf 725166411895472272) (lf 725166411895472272)) (lf 6644392003) (lf 52232909938767) (lf 140754602934462))) (node (node (node (lf 630829) (lf 3522871) (lf 630829) (lf 630829)) (node (lf 12550758563) (lf 126456320278586) (lf 12550758563) (lf 12550758563)) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (lf 837769598329962642) (lf 121510599237829) (lf 16175177957)) (node (node (lf 6241361947) (lf 15435874309) (lf 6241361947) (lf 6241361947)) (lf 68723570810925) (lf 68725987057755) (lf 1007715)) (node (node (lf 55528088969251) (lf 15436226662) (lf 55528088969251) (lf 55528088969251)) (lf 125908377182403) (lf 140202833862815) (lf 1157564758855909600))) (node (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 6375989323) (lf 57731273498665)) (node (node (lf 84023517438318590189256710) (lf 3424633) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421737) (lf 122610110881943) (lf 9298240007367613317292)) (node (node (lf 14832607389) (lf 11275395112) (lf 14832607389) (lf 14832607389)) (lf 8523341879) (lf 123709890978005) (lf 8523833435)) (node (node (lf 125906229469349) (lf 123155503644696) (lf 125906229469349) (lf 125906229469349)) (lf 15503909063) (lf 53332689952801) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 100067638165556) (lf 127005875314855) (lf 127005875314855)) (lf 15638143185) (lf 6913040483)) (node (node (lf 1450129) (lf 3490135) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 131956697071716) (lf 12819226795) (lf 12819226795)) (lf 12396644407632502292496) (lf 132506789388457)) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455803985946) (lf 16711885013) (lf 16040911023)) (node (node (lf 12819095703) (lf 16107233392) (lf 12819095703) (lf 12819095703)) (lf 516145) (lf 9298154428528259072156) (lf 1720444884832075870))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14698504387) (lf 130307766132901)) (node (node (lf 29138736029715) (lf 3490145) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 6107586627) (lf 15839346858)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 104576584816600607743361050) (lf 132507192074417)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 13624729795) (lf 69825364418639) (lf 141304359002353))) (node (node (node (lf 1679505) (lf 3522875) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (lf 12685058213) (lf 990910679573102740) (lf 16980484325)) (node (node (lf 6241361941) (lf 16643981317) (lf 6241361941) (lf 6241361941)) (lf 139100906021021) (lf 51133398294557) (lf 2039929)) (node (node (lf 55528894308389) (lf 16644186232) (lf 55528894308389) (lf 55528894308389)) (lf 125908377247941) (lf 140202699612367) (lf 3195139))) (node (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449862223) (lf 66528037642341)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (lf 450585) (lf 118761685827734) (lf 62129856897071)) (node (node (lf 4228128799) (lf 12214919222) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 121510733455565) (lf 2072701)) (node (node (lf 8412526037914533249156) (lf 136349643374616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8486466157489704943750) (lf 1585320401457250336) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3162395) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 119858847760436) (lf 127005875364007) (lf 127005875364007)) (lf 1044953874094915720) (lf 6913024035)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 16174948559) (lf 16712081641)) (node (node (lf 972865490711117960) (lf 1089543) (lf 972865490711117960) (lf 972865490711117960)) (lf 11585104751532957843482) (lf 15101272217) (lf 140203773452463)) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 53332690034767) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3309867) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 5167996997) (lf 127558718357668)) (node (node (lf 46731190542357) (lf 3424613) (lf 46731190542357) (lf 46731190542357)) (lf 1532085) (lf 51132995624981) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 14362001413) (lf 120409073868947) (lf 120409073868947)) (lf 8389107771) (lf 122060556427466) (lf 141303419314385)) (node (node (lf 6644129827) (lf 14362484822) (lf 6644129827) (lf 6644129827)) (lf 55531042021443) (lf 123710025195735) (lf 141304358904033))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 15906480325) (lf 130857454854342)) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 990910679573102740) (lf 16980484269)) (node (node (lf 10537361557) (lf 17046741118) (lf 10537361557) (lf 10537361557)) (lf 1135011022429913260) (lf 68725987057749) (lf 17181909224)) (node (node (lf 95119098552483) (lf 17046839422) (lf 95119098552483) (lf 95119098552483)) (lf 56630687948871) (lf 9371954918371161194702) (lf 3293443))) (node (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 16040730831) (lf 132506789404901)) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (lf 8120623129) (lf 14564384981) (lf 69826438291503)) (node (node (lf 6375596059) (lf 14228185172) (lf 6375596059) (lf 6375596059)) (lf 140200551866551) (lf 139103053766813) (lf 14020088513050138345532)) (node (node (lf 56628003282983) (lf 100066832859176) (lf 56628003282983) (lf 56628003282983)) (lf 13356277897) (lf 141302345490653) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p2469483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22344eb81091597025404983111595223603d807700ae014c3b085ff0bce1ed42cc47eb8fd6223462a4b019602315263ac0e5034a139c44787ef115e17ca639c0c118aa221c3f28c7191622b4e0d285f2821326ec2cd854900f601dc02b805315a6179c2cc810913ae2c3e3da8760821326fc06f8b0f016a0422637c305135d2b4e4dd85490b3617fc5694c6b8e261eb2569cc6b18c6042606f89bf09520254049807712ce139c44787ef110a1314569811f02112b4e1dd8c6d003a03cc4d38099012601ec4b3842308362b4c1fb4c6d812a024c03b8967023e0412635c0df137e02d4587c4a9161d31a65f588ea98cf0c444d34c6581ca139a631c76113ad318644280e50fde223c2734c5f85561ca262ec4a90989316e378864e98b30f6c20e4c578de21eaa62ac4a9098d314e60a862c98a308743334c4f8ae61e3a626c7b70f19217e3db878a8fdb1fb442f4c4b8b4e1e5a624c30d134d2b3e56788be988f19b43ac4c458f8a1e2a621c687160b1f043af47d791f61f5a3ecc7d9077e2c123ffc7ff00e931060608b8e987f07ec3284c3d8d22197a3f8c7f100a130ee2858523137e269c61cc4a916d303042634ad38d220c4c4d547f395a61fca577cb690c551f563ea8aee986b30d447a4c37921230d65b684c698670d243be479d86da1e72618c8f710e90d861da845107b10d7e1b0805f06bd30be3c7878d0b1a2eba616c6170e022a82615c7690efa23fc3f7890d15c130a60588102984f086c3304c258a1614745364c2388ba0f62610ca6f0cd629c2200c4f5080213ea57ec57f15f9307e1f6865e983b140c27b4c1b8e02197a60cc6890cc1305e1e4863e982b2c7c3ac4c138ede2fba608c74d05261d0a607c7e5116217ca606c8ed0eb1302e4898c09974e1d62603c6bb0c7530162ce85f298070dd45e14bf796ce23b25f4c27100c92f6e4ab8be917b62c544934be992ae2fdc5f483010d4a24aa600c77917ff2d8c47f4bfd8a1e1d8a5fbc92f12ae2fa43ad8bf7057a24ca5fdc6f316dd2fe633486990d1a2f925fbc2f5174a24aa5fac70316512fce25287010e852fc62d38bef86de1e6a5f6cb4d09c9224e478889296032c042724beb921e223a5f4cbdb124e2f9e291876297cb253c5ac894a97c71b443c54be183de1a5c367863c976711a45d948a791ee229a5c2c029004a2e12403c8ad0fc701d43f1880697bf0d0c18d4bdd910e240c4584bdb85ee0c0c49982bd125d2f661a9879097af1b8c0324bd58dfa1e5a5acc029004e2d625e9c3d50c752ebe3738bae97a32b3c4444bcf8de62f3630b864e9797185c3294bc98d4a1d7a5e3c6170de619ac3284bc5842e19825e1c5a70f352f062ed871d0f552efe1f7865e977b2d8c4574bbb88ca109a5dcc29b01112ede2858760976b0f6c3274bb388d61e5a423c903108d2ec62df84f4917b240c45e4baf8dd201925d6c50117492eae34f875c97530fbc27c4ba78fce23ba40fc8f7103d2e9635287629747066c1c84ba18f3611dc3cc482191f620825cfc6bd0cd62cf25cec4370a892e6e27284750f2d2e6637c8796972f00a40128b8e972b17345c84b9383de1a7431e4b918e321eaa5c7c4a909912e3619f877c971717445c4c4350a8d2e1e3768064970b157c2664b838efa2e064768b7f920624025bec5010ec12d26014802516912dee285875c96f3175427d4b778e061eaa5bac4370a8d2dce2b7854096e30d5c3c84b6f8fde24343cc4b6d8fd622325b5c7c30ec12da626488c1918223644454b679206221a5b2c8eb16c7243c4864b61968223aa5afc8ef11e223525aec5d309f52d6e2a7877c96b3185c317483591d220d25abc7010cc121463f7885096ab0fbc5a34b538dae1e325a8c5170eb92d3e1ef84e508ee193a5a6c89311e2244a5a5c3ef0cc921c640088e910e116be25885af07be13925a4c4ab09912d1e27f84f6968b1f1c3ae4b4387de1a343324b41921e230a59fc45d00c92cf630b862c967705bc2ca845308c21ada59cc7bd166f14843b04b358d861b140284b2788a62c9a599c50109e92cc631f863d08be1b940324b2b89122caa597c24f0d712cb638086b896570a7c0444b298f761eaa593c4550f152c96194854096471c3c590c7b70f552c7e45e890311d92c7607580e915ad2c6e4f780c11441232646c88c8963304fc2a047e98fd2230258bc2f514112c5629187609627148c4f74b1181ca0304587c4e7098e2c06580888e961b11843584b0b858a0afc584ca3705da2882583c7030f592c163eb800c960702f42634b018fde221257fc6410c761a6c0f94ae9801a07645744afd8afa019257dc3570db92be616582cd00412bde35986b904ea11540324af585f228da579c7b50f5d1ffe3ff8af180a21f643f94aef8fa60032576c4370d6d2bae0068ae980a21f4c47b87f095cf1ff447b887c8dbb1b7c36e806495cb10d4571c5d70a7d2b861ba879895bf1af456ec3490ef52b6e1f784f295b310c41dc4ad7840a081c56ac00d00ea1f5c47d87fe95a71f64568c7ff00e92b3e3f38904959b0ed43584acb823a269a564c0fb09ed2b1e10b8664958b035c26d4ac385f228f2560c6710eb12afe0f7863e957b28943388a2695770c3c4ff4ab985ee26ca55bc2f9060a285a55acab515322a843358aa6956b2ad454a8671152d2ad63368677153d2ace0a0800f00c9) (ReplayFast.packedGroup 6 0x18ea372c6e517ad21b647b886c9a2f19e462f4d1586ea0c6a689c5790f1e34462a0853f04ea05845938064871b065c0cd8b3287170e34041838a82a72414459856502a61df2687c5b90f3534362c6858b00c9342e2c3858900c934262d285f708ce1392683c06100c60d72681c0fb1a060474682c40909ed340e0b281b1031e13d2680c19b071d33fe350875e91bf237c3aa4cfd83c618f267dc7bb19e52ee601f8bb899f31c441c087ac99ef0acc388874a99eb00b401884da99e7142c5d54cf18d26190a677c3870f5d33b628084d899d70e1c2ee87ae99d3266c04447fd91ee1ff2673c517150531e63aa8c7909c93396016803109b9338e3e887aa99c301d40768803119e206a4e7c9cf111d337e34c875e99bb1ed43d54cdb8f761d72625c769189533663b4877899af0aac3974cd58a922e32669c66b0c553346155872c8fd72e3406087eb1211333e28b8762999b14743b14ccb97a21312444c8f1111133263da8c9c917f23c445f4cc785da26ca662c6930ec5054e0a985f2909f21844274cc381660502660c6f10d6532fe3b78c62997b13943278cbb9192225265cc66b179e320c3cd4cb78d1a1d8a65ac6bd0ef2241447888ef0cee1d62659cc09120924064818901186532c63408762995f0eec6534cad87b61392655c9150e5a32a646c88d6994f1d645fb84c4994b1a545e94ca383de1a1431f4ca186da1e6264fc35316a52006400807490eb23dc43a8426993b1c4c3d54c9b8f6e2dda64cc59d15a5324e1d48426991b17cc1cc8bc298db2ef42f948b7917222da4edc43715da0ccc2a349b78d7a18aa3f2c7030f65022e38187d080af1f944d982bd135e015c4eb89b7011526ee2ff8760936f145c3b186a5060226aa3f2c08b00ae275c646859b0a9231b42ff89c713b6324c4dd88b10fca24045c689b69377025404985f3034a269c28b89ba99270bb44d74c6d80ae275c3af805718da275a637c5170ec131b63528c9295971d44273405798de015c0458311134e146417c8311159626cc4d380f301ae31b25c6c76d1719325e3b68c32992b2fac4574c9385ea26aa648c6690eb1323e3f289010ef1323602b808b00f601dc2bc85830bc121c637987968fdf0d2464445fb968223fa02bc5fb00ae21c42cd85490fdd24364868c8b921e23423f7c7ef13b5277e39086b08fdf26cc4ef876917de24343f788ff0efa0d2419f89af136f0afc4db49bb81ae047a2fdc08b137617ec4eb4c8997fe1df2643c77918ef2ffc3cb4c678de619c4631cc0b0f2d26ee02b8871011614044dd89a70ec61d842ff87cd0d4231da62dc34916fb17cc3be89d396fe22c24ddc09501262232438c08b00f601dc2bc85830bc9015e02980570b92174c2ca808b10e2275c633808b09fe026404a8093023a047c27884d3083521c63da8b7c8fcf0f6c62d45fb812a024c17c83111366269c07d85030239165e07d8c1c8213075c59e408b80ae014c084808b0b92174c2c8408b8b2e04242cd805700a6277c2fd89c70b2214ec04589d31376025c04c86d10e921bc43f3854918c61fbc486887098c719a445788eb0eb2275c2f981a5134e2be62878760939f1fbc475875893771f9c36887350d611f9e3688099012e024c3f386f10e021d344e787c113ae21c448687ef11d61d646238675060a272c4d589af118f07bc11e48718f2e1e7c3b8836f136e0b144d947e78132025c3a587830e8d022e02b80530bf6164429d8109138e165c2a4808b136621c408485970bf6271c02b80530b2214ec2a4808b13661f9c4eb89cb0cee1d6447587ef121a277c2cd807900aa0b1416389b704a21dc435c86f10f2d1f9e4ef87230b360264049807b00f2015c492850b1912273c39086f310e2272c335861713760f6420d83db0c9e231c3f389130f2e1dc416289b6937701e402a801f0d720b14128496384521ca2438c07900aa1b5c35b82c5058e0942045c9df1376166c643808b13ae277c3b889b70ea226ec64489cf0de621c2443c6bb0c5521c664489cf0a1602640498887083610841dd8c6310e21312443c967124a0f9c57c487196822212045c08b158232341f789ce8117321c3b889b70ea21d3c2708963011623ac47688ef0fde1f943f388c3121a221c45984c50be20eec2498c8b139e1bcc338879f0ca2193c142837b07420f8443880749917259c49283ef07722be2643cc87139e322c4eb83ef191a31f44754c8d8132024c3ac866905fe108428689a69917321c4e78c898132024c1f7868d0a161082643c6f30f2e243448987ef0fce23ac4638ac113ae318c642c50b0ec5318e33486990d4a272c4d58617137f080432845fb8bf617fc4df8c62909b23c44264c839226320647888c698ff245c5b684c498c3109437886b0937f04242fd89bf18c131f63f7890d17dd26fe04a80930622269c446c0fb0239165e084805700a616642df8596821301ec03b8109111a179a084c05700a604242cc85c30b2d042603b807b111a178429d81090b3626fc61dc9d7187631ee15e8c6185f226ca61dcc6f13ad26fe4dd89bf0952152404a809300ee259c029892518c2006c16082c701ba26bc4d9810b022a30ec4d34c618f6a1d7c4df854912ce2494202852308220ee44d3802109520b0c16489af136630ee6308c3a98f3224448188de981f303c4434c77861a26aa446c5fb0213)) (q (ReplayFast.packedGroup 6 0x36de568880f018936d61878db3860a27f26d8cdb105fa0c2450b4db193fa0bcc4ff4daf8ee21dbc5244dad8ee2360a6d5cdab1b5a29ec2d88a6c9b5b16842d38a6a9b572a4c53c859d150d36a612286b49b4f2a3c2a78a829b4b176c2ee801888fb11f424384209b47125424987fe9b43311c5384d9f881610443a343139b3e27fc18989e49b3f0bfc17e89e09b3b2a4c2a78a869b37086c3334d99849e2cd43594d97966a1ac26cac0871b27120c6c8c6b904d209426c7c6890cbd3636020803d09ed362e4f38d8113c9362624383f69b07360c6c3c36d0f3536160ca81409b072fbc5174d8186ea1e6a6bfc48b0e42178e04185e68bbf178c04285de9afb020403e85e69af71cd439c86b09af31db43b48a56820b06640824c29878e106a5e7c1990215268e33c867d1531267e16f82c103e9266e4cb89ff05ee27824cbc30d05ea27924c9ca890a9e29f24c7c9ed01ca28d24c5c9550b2a13524aac4db02da135202bc0570aee25524c3c76b0eda29224c1c2630d6525fe450854f11cd25ee1da83cb12b925de3b68c970ef21af451149738cc21014333496f859e00f401f82ea92d701840a04967805e00b416f4965808200fc333495d8d6209a437749598d6618f4487c1cb121d255629d857b04d201924a2c517196d0ffe28c876301f6340c5a3811b07fe136a491c4370771248628b891d8d321d8a134c6b104d21ae2487c26503e5240e2fa88b50e5d23f63358bce8043255401048f9928223e247bc93d11ed23c649a88f091d3257447448e79292239a472c95911c9238e4af88e291c324c447048df9252237a46ec95111b9233e4a688ce917324b445c48ab927222aa450c945114102264928088913b249444e489b9246226a01dc02b007500ce48f803290b3008c42c48fb851a30a2022c02b008902264908088803300640444017802e022200ac015011100864cb802091f3260c01048f792fe0082478c977004123a64cf802091cf262c01048e593360082471c9a3004123864b9802091bf25ac01048dd93260082467c98f004122e64b78020915725ec01048a1930e008244ec9670041226e4b2802080ff01fc010407d80fa0082020c041004100fe01f8020807700ec01040338066008242cc91d004102060408020807b00f4010405190b20142006c8590019207642c881c902b216440a4075915601d23efc8ab0fbd1fde46787f68fc3233c3f047dd919e1f72440c8cf110121e646788788fb723a43ed483191d220c240cc8e9103120464748810904f23ec413487791f621da41dc8fb107520be47d882e901f23ec407483991ee20e2404c8f110110ec647883b0912f240c46f40a79206029a431c9031139214e4818852900b243c4024861921e226a3fdc8610ff5215e4308856830f22e40c3484191722282414c8b9112d1dd647e8774904f23e43ba475591ce1d52405c8e50ea920264708754900b23743aa480391c61d521d8c86307610a2e420828a830f20a40c3415b904e056a053c809014d1fee40580a680eb201403a47f7900601d2028c7fb00a11fd63fa80508fc31fdc028400d8fc200323efc7df00191f763ee800c8fb71f6c0064b1d806a2c7256bc03715ad1f4e01387d28f3b1dc43ce4c038ee2300a084c66f021103be01a80ee855b023c15641a7811a069a063c025018d2b863b88ae083b7009c0ed41dd804e0772076c03501d9082e01b820a841300dc10443e180720f821f1c03907c50f1601483c4878700a41e144978122125a24cc0910931031601280c49aef1da456e4d758ed21e626b9c699190930a604b8d72984700c461144a7807a30a21fbc04107ed026604c84a681b700b406d40dd805a037215bc097056d0aee04b82ba835f02540d741b3812a06ca022c03b00892cae0208b2a820700f40814105807a0412083c03d020d088601f8220821700f408542b9812e0ae20d8c0950361089601f8224844700fc11143d980620f620fcc02f03f107d601781f483ef00bc0fb41f3805e07ca1b0c03106c120b634d87628fa7185c30e861f001a07743e988f7105935ce13182b89ae310d429f4d6f886a1ada6b6c5d10a7d35ae21a86b09ad310d438a86b09acf010c2104d65886a12326b1cbbd0bed3586021811e909323c44244d5b83da18f259ac6d30daa01923f9c6dd0f190dee3b486f90df62cd41bd87f31ab51ff63fe8074966b1da41bd8d5d1669357e2e487ae9abb15941a8877c9ab71dec3bc8351069e158c028437b86f635662d6879a966b1fcc59a4d57849209da3fcc05111561fe26aac5b109621392604cc0911a9354e0b6860c91b3153c52d48d7854608f245ac8d711b222d26a8cb7f1121353e3b4877a9a9b185c52f4d4b87de30f23ebc7d7001921a647488689a9321fc433c8fb10cd351e35287658a461d926a2c6a517cd350e02181149a8315243c84d3f8de20f6c32f4d3d8086148c08e4d3b8ed6153c3bc4d39969a319269bc043084534d638987b29a67223c3ac4d318de2197a697c2050c3e1942696c6a516f52b9e24c8ae700e932fe2d08cbe9a570f9c2794d298ba61eca693c2a31a4b07ec1194d23833e17da690cb610eb1347e1dd848f0835347634d875e99171af468d48c39916230a565c6a5190923be2588a5a911f23ac487888f11de23c44898acb0f2d346e394877b1a332dfc4694bd787a6) (q (ReplayFast.packedGroup 6 0x90a599c5231239082e3b88ee50eee0d0c18089a912da082c501855f192e241447f888910a22d8c1b68ea906360c643cd8ba10f3205fc141859b15a220845038121140615042a384530b32051c581813084170c0477287771c0e1dc46f4831506da3aa41058a0f06be2ccc3cd830313c23a647764b33940e24b44d583430ee2244c488884916fe214c1818c970ef60c6c18c89e10a921aec090823f0a36136426a8763016a03543a082d5039a09dc425c06506f711442a2420b8ee23aa44b6892b135235743cd8bc317421e642cd85ad140a1bec379850109e62ccc4008a0d07e6037c41a80b1117206d4163820b13fe0b8c1bd8b7f10953576503892b13520d0c489891110922dfc4298c971aba1dec18d83191d7615242b186bb0d7a048411f87f50fc21fe44188825107e1acc2a08545090a3a5c0988007013e077416a4e9782e601bc2f3824319da06e474b4efb8d3218f277cc4b309c90a9e15386c50e513bde33487629deb224c2764ef3992e274c2f84ef18a9e325a777c0911b453ba646586ca9dcb381c6f4830114263b945018ee90b36169c502830313c23a04776c2ed13fd3ba63e08a0f0ee20db43cd830313c20ce4488885306320c6c489896d1256206c50282ed1dd227fa775c11b023a05940d84ee98a4603ec734891d09ee283450583db1971206e44984a909ca3a2472a8809075a05ec0df881a9dcb381c1808a13062a3b942cd85a10b4e281c50285790a022ccc2a084d9032202bc76380d502813b961808e0714260db43b8879b12220c0c4f08ee5140e0bb44ff851b135632dc48e83ff141a282c50286171dcf12c444b4ee58606278428d877106720db44888853063604842bc854509b2135417683b5019a27fc16388b89dc7037c72a4ee187b63b7e25484e4996f148c65b4edd81f6143c08e4edb8a162b6a76ccd850a893b5e28b8e8a9d9f3b3c29f4ed58d9e18ea769c641121e1ada768c5511da138461ea8e109da3049c2994ecf832a1512415c7f710553b362fb84450be53b2e10f86669d9310943584ec782be02ac06d4ec582be1372761c683177d3b0636b87909d7f0ce418d4ebd85de28fa6c3c7711b0d3aee1a2877b04ae0c6275cc0cf02e13ade28c8e8a9d6b0bd450b4eb3935e005400c801711c13ac62af8b8c9d5f23b45bf8b8c9d5b2dfc64b48d98abe2362755c169023d3aa62a785a1192e3a9e5ff879a9d4b29843798a6292c3109c43d805112c2003221ec43d0be1028e0bd80a302613a8e30b866f0c5d3a8614082428ad715ac3f088a29d3f005c45c4e9d802e2392748ca3f1d2227da74dc909116e17ca12ac1b904aa090a749c5031d253a662cd85a71c62281274bc0b505a93a5604e84b509cd3a4e07d8c1d05d60b1c16484d5076600fa748c59b0b4e38c453a4e8f946227a47408a589d1b03ec08d4e8b87aa1352744c4b50146139a743c3cf09a93a1605e82d49d07030c16a4e818a1e38ba581c4af16052e6e2db8b9a88eb11d42724e7f8b6e2fb45ea4bb38b562eca1dec7fd077a2b426f4cde913fa36d45148deb861a37aa73ec3c10ffd39ee51386f3144939e63c7878d0dda2bf273bc689177d0ef63f883bd0fad39d630d86190fad39ce2d38e5490e3169c4384e71838e0942657c549195d39be36b863c9cc7148c7314e6d895229e2735c2c70592238a6f4cde91c0d39a607d850d07de13da733c23f0d650ef625683bd09892ece5d985f09bd30c046f44e658a1637da731c6990eb9398636b894c9cbf1b5c3c54e5d8a4637da72dc6930ebd396618189e09caf091c3594e558952139a728c5611ca1394e25488089ca3068c2f94de9860637a2727c019002a00fa725c6cf1c95393636d86409c9719fc31e4e498dae2a72723c6bf092a1c9a722c1d70c65390e55486f3154534463c78d110f15344e2bc878f0f1609d46728d131c8605ac0328b270a8a02ac6c24e438af2390628b84d89b8f154c6e34e3f95161bcc5464e3d8dae190271dc30713f538e63798ae09c6f12b425787d4897312e43ed4e358b1a1b72719c9cd13221ffa718c5031c5f03ec27a4e2d83fe07f456a4e2b877638a631f863b04e607ca713c86d10c9389625c84b702562b526f7c4a91226245c44488931bde2022711c16f0b2138865a687969c3f030470ec54b098d386e18189f89c330c04502481b8fba206c17680ec9c2f225c70ac9110f2d384e6328a3c9c231b5c31d4e0f8d02197a706cdb51451382e5058301144538261bc83770ffd381e1808db51421381650283011439380e08785f29c031a1c3af4dff94560c045094dfd825a2baa6fdc51b0ec137e61b38a429bef1a343ae4df5812202342fb4879904a21e42134df3951229bc2ce8a7c9be30c0450449c39386006400a8017114137be45b84e51bae17c26f6c3c5001a21aa6ebc3ad08ce131c26280bd0886375a6f5cb1513c537a658a89e09bcf28241808a209bcb280c6f1c301143537861808a149b7336e40974ddf8fb6208a6eec6170c3637426edc7710ee62a1a6ecc3011405375e1e2886510da1f5430f83e29bab36046e9c8971221373e30d86190c2e00e462a80bd1b9d374601c846d1b9f0f8c00688729b9b1a343af4dcb8602281a6e4c55d1b8f0f042624dc58c2e225a6e1ca1f0b3a28726e0cdb51b7f28446dec301145136ee5578a15061228b26dcc82115a1) (ReplayFast.packedGroup 6 0x3d744af85a719ca24f448f80130022008c00782bd058a238449c877106720db45e1830312262444429831910360c6a7afc4830a893d7602d80590f6a1e3c7ae82bd058a0d727aec0130022003c49a8f4f057e3d6e17688e09e9f01640098011001e3d3c7aa88de9eb3064c1c44f578e361eb27aac2f712693d3e3da8761005a00ac0078b391e9e143c5e781151ea7063c0d84f51836204527a7ccdd0f5e0a7c1c48197031a04527a6c5a71b593d2e364834b0f0113f627e84d89e931b6c36c8064997713a465d86529e8f0f741ef8ad49e8b0d641ad8064967f1e343c5835906b62cfa5f4c78d0f1618f40b78be89e87344c2bc878f0f160d541ab845f00c93d062558e1e9e7f04e42a24f3d894a108279dc3b307ed3ce625286149e6f06243064f3583de18f2799cd171e6322f44694f2f8ef61de41a6834b088a3832486c79d121a345a26fc5830f161e3c13a84df00ca116c796c60b0c2a063c0d744df82ce05ac26f4f2b96161dcc5254ea39d4618aa794c76d1e4f2c2c52549c7938e005c00a88e69e4b186c4044ae983a62ba2791c34f0d921dea790c61b112d258e3b486bd0c2e19ac37989630f323c8432788c519022dfc46a877b072a1ca2790c6f30ed2258c3cb866b0c2e1af401c84731e42235446988bf19022dfc59e862b16b22f1c3bc83a11e4621bc1f084e310113c8e22481b710ce1f5c1e184af10113c6e01c8f1a9e431da437989630f2e11cc01c87991e42061433586170d7a3a0c39387fd0fc621f44398f230c561fa44838779088a17ac24b4f2388e60e8422183e10b4e125a4b1c6f30cd6185c3b486bd1226244448a88bf19022dfc6548b3d0c562d645e389630ef21dec741825d036e11240ac87f9106635dc0ed4f1b95e23c6a790c6f30cd61af4142827d178e230c3944f1f8322040a78dc4731d2f06145684e078086107a56dc017003200f22d9c5b317a925662d88a6e8fef12ac299452981ce381c1808a0f06da14a43fb851d14211fde185851f13c114a64b6892b13520d0c3b885291b6a284456d879b1d021e645d086f10de628344ac890511fe21244288319063605fc3fb807515a2209441f825505aa0d0405e81310956202473a8cb114152b6e49589a90686244c488884916fe214c64b877b068a0c6418d85550ace15a435d86bd0fc21fe474b8a0a8a5325b449589a906861dc42f4852914222b6c78d89111d021e645d086f10de628344ac890511fe21244288319063605fc3fb8075102620fc12a82d5013e052c72cc303018d25661a187710ef61aec35e8a0b0d02256256dca0312da24ac4d483430ee21e6c48989111092224c5bf8853192e1dec1a28319063615240a786c30d7a15ac3f087f90fea14ac0968813106620240df81dd0fb60b541d680b51cb233b408884eb140914a6501892b13520d0c3b885e91e3e1e6c2cd852911fe214418d81211b620c2c4f08e31140a16c45b98a068a5325b449589a906861dc43bd85290d7a281c56d8a0a9e3f0d0c489891110922dfc4298c970ef60d1418c831b0d861af40a787e10ff215ac40988330a5620240df81dd05aa0c2c72c4f1d8cee282a0ddc1bb03b92dbe5b788fe9e370d0c3b88b7f10a6325c3bd83450a520c6c3618559829e15aa294c5b50b660d0c3b88c97068a14a42ac855b06362bc442b8ad112323a0278cc7f91dd1061e25480bd030d3c5e2b485671c113c5647f88610a5d3c4e42b890a9cb304b409380c69c0f039c70383011cb2284a788c4c91e1f2db44054e5996d6148472c44df8f86160c26f8615081a1d72786c4a914053c2e18389f49e13059c13a835c900f15bc26c45bb900e16ea77bc87d092d3a8e3f488029d070244047872c9d031dc41bb8e378df61e625c3c6eb170d38b601c803509d1383624b8de980a2220a1a0c3411d0537862888adb8ade3a2a115c50515b5039e6f08a2d13fa28840738e0d0456166c2d38a1d061a278c7408eb484570db43b88a2113fa08ac3cd422d8d0e1d8a115c91116fe2e342af8a1b0ac615243b8833f0ef637a448c87ed1226320445f89ad125e3b5c28b8a2309aa1b241dd8af1045a2514512866f0c2e3a8c1158650845b0db44d68971128a289437e86ff1d462b440d0822d0739380e1a28de90fe2158c36187789bd315941a3877c868b0d146d1c6c50ef5043e44988891caa043c62a4963978e1af44b18b3c935f222444988b718aa380c72a43ff93a61de2073cde1145a1dc451089fd1bd228ac70687c1144e0db4073859b0b4e287428584f307b60fbc51286f30f32244c64088fd061a288c59989e281cf039c4fe418781da139a073c2f5142e28841b682ab0ee21e6c48c87ed061a278c48a8ca91222214c4898c81117e245c4d68971125e148c65b8b331dee289451186f303fa32e430b8e47178e345c396822b03fe1b042498ea30742039c50d818703420e7419e87f11c6e20220c3c49303fe368c716833d024a0c6a073c9ad12e226bc4978a2109760ffc1e18a1d10ca1ff43ea81a10252039c0c34f078a1a38ba782c6c10e5107f630f81fd0ca138366f08e0c9e07150476384dc9e03090c18c4eff9d36325a6f0c20b1bc13bf624a844b0e4d3b9625584c49d53068c0ab85f29d33185c552482b8af213620d3c82b034d082e1058df09d2f209441f8efb039a0b5405e84bf026220240378d5d837e)))) (q (q (ReplayFast.packedGroup 6 0xae007878b0f2201f44af802b0f8618044728023100d00ae007807d0f22257c3c5802d113a0b5c3da88e500461374425802b1e8a0d6c2288ed89097003c1aa832906ae212a011c2d900450b5e007807d01021f3c2f385011b1900b6007807d007a01040408fcf005a1e2c3c8885f0f82239416b895f0bce3074617c31111bd257e2a08b25129b05840a042d7801e2274471895f11ce00fc020803b010222843b785a10f36244c5d383050eb2238433482bd1fa20b5c11c894d119e19b446e495f86de257a016c02d001e02042c5857908722274686805984ce1ada016c00f005a238444e8c2f0f820162016c00f113a343415e835911e230bc3e0802c9fa3003c3708fd11a1a15e42c5858d06b207c421c8b311af630ba7e8c00f0f223d1416c83d709b93f3e2c18c448b232e9c56044d182da164426984d108353f3613282509f97199446e4e9788d23a5a7e4c30d11bd3f167e28fc791ca0af417c88f09f8b003c15e88f10da21b7c03f82b9113a1b741ad86d71f8a034c17b88de9f8b003c01f803b133e1a9411d4fc38b720dcc3cf4fc18b4e17c2575c7b90f152ba61e083bf15d10756274847309cd073e0ea81cf15d53efe36887429bef14746fb4fbd97ee13227ddc6a10ecd3ee63508b449f6f1c5c4a8446b88d6125a7dac7b70f593ece3e18fb18a3a1d727d7c4b10b3a13927d6c54918653eae2b9878a9f5316dc5ea4fa792c600827d1c4b11f453e96247841c9f4716c42734fa1833e350a7cfc7bd0ec13e761b987fe9f371dbc2d8879a9f331edc3d74f97896216742734f95924a23827c9c55f18b93e4633d87589f1f12a42744f8d8a7e3e2e24586b082f31c642eb87b282ef05dc0bc879a9f131c4c3334f8785d213ea7c2c7b30e6a1eba7c1c0fb0a122ec272dc7bb1cb5346e15583491a353e0625788969eff039472a4f7d8aaa1dac3be4f7b895615542634f798abe325a7bbc50309b53dd62af805a9ee720c40ee4f71853e0e42753c7690aaa16c4753805a8317062c0854f6f8d1e1d8a7b6c59d18c93dae35e87809ed308843334da3813e04ba1a7c34f1b4531a663484e89ecf15e426e4f638ace1de27b0c0eb09cd380e3b68e029eb720144754f558ee20de46ac4f518f721eaa7a7c443088a3172746c15902aa315273bc50d09e9328637c85ab0f2d2ce619382509567170c3d74967867e1dea4afc8f106da0b144554951849a1aca49ac771194124b65bf892d0ef124c63808e76925b2d9c44b86230989016e3b48c3280572394011c30511c1004e0cd8195066900462e68b22801f00440078013005623840118059860a2392016c2f911c900ae0098011001e008c47282bd05f224d2011c02d12620afc4b3802b0046016c02c87c106c5008e015802d12620af449a802300260044007876119fe143c45c82fb11bd00ae4a8892d0d4a00aa4a8c02d12620af417a8934929b197c4a4c6650e1a0882017c6190c361f52015c05b005600bc4a0c239047a0a3c15c493d860222e249cc7690de6346a494c8d316fe247e1a48780805b008c2858023060624a448f802d00563a32492c30311bd206e308875b0c1900c633287170441008e018805b00b2008c7b089308047003c0088013006223a4011830312522ce4290895f0ec21d8c3e38021060224b434d868f129a258c46e405d8b62304a018c023001e004c00887c30ec2148446f80130022003c7aa82bd06062382011c94100b200c4016802b002600440078949004615247ad88e9156601743b084db0f0e24f44b388e118e624a4044c11f0236062c0d8405d928201744af8949001e00440098f5b11d2008c2a48517127a02244a88ab30a92004c008800f196e1a3446f875f0f0e259c63988e0811325240098011001e24f4559852311be02244a68617103624943b889389cc31f0467ac69f0ebd249625480130022003c44b880b11222db46328c3911e20af4498481b8026004400782bf058a238440d8934811300bc3108e611df501764a08089058a24d4011800f0022004c7ad88e9124a2f3c15f88e10f6a2524559876100ba146c17888de80bb0b1449a8011001e004c15f88e10a920164016802b00ba24f42c8881b0bb23d444944b1185de22e2044c00f0022004c7ad88e90046249402c805d0112176467a40898026003c00880231eb623a449287b501121eb42458b108113008c007801100263d6c474892503363d8c04483851e9d3d8e3d480111b2924967b1805900ba249467accf50b213d8e3da87af19ba0a7c1c1871901112ace0098011001e166c2d3859d12be22843da8cdd0f5e0a7c4928383065e3d8c044492599ba1ed43d7829f124a016c02c805d1e9e0e1c0448ab31ec712142a34f5b8046016402e87770b3233d628b8cf499cb242445b8ad2804725244a080130022003c672893d0952008c4748f631eb53d9635e80209ec70b1449c8011001e004c15e88e1127a157c5c6890511122da449483011a8a24b27adc00f0022004c01189351eb6016c02c8f61857e0d8c4b34f5d900a23fa588c71b0111206e2548b108047008c7ae895f1282004c008800f10363d84470481b9292339449e89350b4e0bdc4948059005a00ac0098011001e0afc49c8dad1226245c44988b71caa037c08a819f103617cc2a588a09ec3008c48fc2ed1269206e0d881891ea61502011c9491282) (q (ReplayFast.packedGroup 6 0x1e4c10543cd88520f326eec94f1c6536b618a8dac868b1db41a24dd18ee63b421d4c3a91ba10ebe1d78ddc9b2b122c6ca42db8eda0b6a6c0c70d1f9d35760488e968b671dbc2d94d158ee23602686c7711a2931ee12b8d5c983f0a54738484b8396212a5dcc1c31f992ae60578f1e9397107c23d842291bb014c00b8015003223724d3cc1f118f014c00a8019002e2592049ca11042e2a8203dc053177101e600b8d0c80ef299c5588e7314ed014e55c89a700f601e403b80931d66231c0298b33139531263a7879693af07341dd864293570f5426e4093812631ec4eb409380a6272c04989ab166631225decbbd1f8141862d0854f0be1417e5b38c5ca08313ac5a68bc2a06f14342114cc7921e1aca4d7c905135e242263ec76917e124065788e96918f0c144eb409792022242049c05313961a6c04b8093118d26ce63e88fe85b70d0c3bd40958a361d8a02ac3091d65014e0298cc70582025416d8055136626aa61dc3b71b21025655c89a71876331c1618053012a024c03b8115023e143c0854cc780f601e403b8eb300a6331a02acc3b012e024c03c90370479014e31080970126015415e82c7059207e402982e7046641044d5505d8eda2b7a029cc3b1572269c04a809300a6047408a851b01b92ed65da841aa0b7146426c5059849e1aca82bc74f0c55401628c80d71ac12ae603c807700f6401415e8ab893670bd44d9462d8f6a1d7a0dbc61b036e18b2820c07900ee01ec15e904098331c2460c50558dfe35d41429046a0a71b1c3ff5051803a036a827cc830f3d41362af8cd8a097169c254855f09ca354466c5049889a111c2fc50478c2e1942822c55f1865410e6058d7483eb07040fa504186023aca81fc6c10fe140f63688790a077153c6098bff19b1304e2d08c12a073143c5d250378d1e40d61128232a067145c5d2503185da3aca4bdc3cf12f540be128902d8e421aca0c0c79b0302139a815c4a9194d40a61a690278ad21df2722c2a51c89409636282a90e51408e05a8114a04324b41e2501f8fc622b42de501d81c616e4273447588ee11d25cdcbeb16c62e6a80dc6cf1fe54066489891111122dfc7f684c4a02f2f447bd49678eda259a80ac46908ee1c9a809c4370a7d40461828eb28e4b1c941ce500f8eb22c7c317500d8da231120a8c1511bd337a424c500b90fe12627fdc6bd1ff618aa804cc150c55401e640864ea00b0c0c75950038d3e1d8a800c1a518d93ffe09f85449ffb320c3cc4ffb8fd2241c3bc4ff98962374c7cd4ff787b6306a7facad106962bc27f9c3bb0c753fc60fd86649fdf047c08e80a902153fb61dd8c07980e1de27f5c05115e2220c5688177093217da7f4c0d709b13f9e2108f3b08453f961fb83b70d610f3636c83cd0d6212241dc4fe3867e28ba7a2c6851e893f8612786b685af19a431e863f0d9e2a7c16082c307920b5a7efc2cb059a23c271bc3810e361eca13ec27d1c6d3f763bc877d0d860d1c3f84fdb8c4a1b2a7ecc841122d3f5e28084d4897311840b78064896f12dc25c447190c61dbc29787f70f3611c40be809f05122b4473a889695cf1dbc2d0875911da23ac47a8cbf194e218c5b188b707821fdc3cd8bb30be205f41448ae695f73f542c48aff15f636e61aa878c8a7314e4297817d029e36e27eac78f0f160d5c57d4fd38b160d6c3c74fd1894a14443054fcf8d163f2e10a86609ebf26cc00b8015003223c27a4c6710cfa28ec65189fe9e8b1a2c3774f43924e26943fc421d8e02306c33083e9043a010277ccf5f0a813b660618e5117ba315275ac9a7002e006400a88de9d2712542ae8fc09cf305ac06d4e4f9d6a27f2722c2a90ffd2cfe1d08ef8801f003c59f4e35801e3d0a6ccc00f1e892b6e0078ada970f003c5c34d97801e3d223f9c00f0fe52fa60078be889bf003c26f4d11801e34426c6c00f1cf135f60078e929a1b003c7274d0b801e366203fc00f00fd2ebe0078d7c9673003c6cb4057801e015a03ec00f00f900f6007803c92df003c4b74081801e020201fc00f007d2cd60078d8c8083003c0204965801e2592598c00f1a191b9600786e495ff003c6854afd801e2cd257dc00f175d2bde0078afc92bf003c598489d801e2bfa032c00f00c91b760078af68b17003c36e402d801e2bea015c16f02c60cd2011c0230a2e00b2011c00f0046227436e800f004600ac26a845f0b160eec26c88cf0d76010401d80d501b205ac46f88e10f1e257c210866916721fa4479875911ca1a945a3c30d11712ce6334862b1c8a185c45c869111b9257e007802301021cec04c87c3005b00b4472458b8dae008a268c76f0b621e5a016c00f0056008c44e8fc50dba238426884d901aa00b2268c0231f8a238428c802d8616237a015c00f0046227471a4023801e00f40208023168e23e2011c00f00562394016802105ae008c2c188e70eb223d445b80810b1602642bc88a10a9200f4020803b0b3a17cc0cf84d105b2069446f42d98a32045a015c00f0046163403e85830b1606c4040802d013215e401e80410076134428b84210d4a22e408b8fc880471e2c3c880230f6a1f0c00788e300fa00f444e851709b213540b582d907a201940d888e101b60d5469e820b1155008e007807f0f22212c015808111ca008c26e86b710bf114421c484b84ce2ce216bc00f007e010433486711f95) (ReplayFast.packedGroup 6 0x6ac1c380f7033944760f1863ea23729cc3798a70a233114435b46e78f1e1e2c3738d98a22f092c00b511590aa0c62889c35722230d54032510f86de28ca57dc7c515f5443617c8a32a2170c1450e51078a3213541e884d90b2643ec1e388e101aa05140a08d851a220214041858b048e1acc8838a290f821ed44a28720a213214c6865107858e441617c8a16a207162c3c84b6596ca24d2880c7ad0f5e0a642458014a1ff0cc486950fd8e0a1c1c00a4b5b8a4e261c5ad50fb819a416a25cc4b9141619d454a44b98cda19ec506405380a612e257dc05315f53f560298fd4801f014c0074e3580a638d26ccc0531b312e1e0298b869b2f014c6cb47f380a61fca5f4c05317d1137e02984de9a23014c6884d8d80a63632689c0531a25342e0298d0a9673014c59c401780a6005a00ac0530029006602980189a07014c6814b3180a62cc2372c0530dc92bfe0298afe95fb014c57e4af780a62bda4afc05312bd011602980449657014c595406580a6019236ec0530db9162e029858a805b014c01650f980a601e400a8019002e010433150f78c2e19b431550f58da21ad2879c0530af615dc03250f182d2136274ec05300323a72674c0530bae17646744da580a636942ee85db0029369602985dd0bb6005c6d288e4a1df0dbc55550ed8f8e33ca1b1c16f06c543ae13a827305bd3aa62f88ea91bd143a6029868d083a10642918044a1cf014c2c586b2820713cc27d850d02054396029835706aa0c940328af7085e150a74fc05300323a7a871cac10e461d5c18783050eb2283455e8ab505af07bc16b4d199a321c9a870c48521bf151c5ae853f21bb058c83a50db8152040a86cc6650cbe0a7411050d78a2213622c0c0530b021614032504f8de6413c5e350cf86de1e7a407c80f15621dac543480f8ed21dbc542478995521da45554353857e0d4a2c6c31113e10d4e1608053101e3f4c8668daf14ae0d4c36890cf0dae29342c585890b1a021c041871b0f5a1eac14d85e10f1219ac5278d9387de3e223c4c053101e3f4c1a9858b0b1243346d78a570b1a1c6c04180870f56178436f86d702da1e2435d90d88b1b203c7e990cd1b5e295c2c687ad0f56066c6c98dda8b1b014c4078fd306a6162c2c68a450b12292c8668daf14ae1b4486786d7149a29240b4816d0dbe1e2435d85490de21c643898ddb149e19ac86b8a4721b329343a782df133e07346968c5314a5435e5268a4f0cd605cc49b89b50b3a43641c3819721ad43665268a4f0cd605cc49b89b50f5e066415e90d7945e435c4f38d43133d435e3a78751197a0f741ef8c65112222545b388c9098e194405c8ad686a7014c7e9878d06b236641a984530582435635b86b105320942782c2a91e09434617b89e69bb7014c00b8015003222aa407c0531fa643342a482d11bb61dcc86883591b321e245988aff08a6296c53d90d51506203c358829f0e32270c1c382f91469203e6ed87ad0ee6376c6358a7f062a1d443a786f10e061c6c38c90cf13862b0433888ed11e623ac47a8ca716ce23245f588b7098e194432783a10f5e05cc4a189c10ea2166c2ee83111d5217c4535849309ce3a5456b80ed018a203c40b50d59fa643343b982bd146a0bd45e48a06a1a70a5c12850d180a61dcc7e990cd0fe60c543c686d1219e05b45a98a7d0dbe1aec8688a831792267a868c74f0cee314c0e682dea19f29443b98a80a19b014c2be857f1b321fca7e9c0531fa61e2a865c0530dc22f5c5f450c980a60f54745863b0c7e2554230827300c91fee24083b708710496029842f00ca15d409a854081772bc43eb80bb024a1fea5a5c6911695431e16682cb11c1431638f87b2a18714143074ae78cda32fc2a584ab0de62b9a83ac19120e94306307873b0c1942fe2a383310d6d42f614f82970d6542ee0cd90b0a173155466c50b78d06198285ac66d144942ce1f584f2a163064c2a050af870e0e147594205840208140ed4525808614926d1c5370a5e05fc6d150ad8b9a42ae38787aaa15303f403e50a7920a222462e50a58abe169c25487691226244448b888911262dfc45b8c5d18aa139466c877d1f820f040aa83df0d9237a2851c37505c503c6078807c990f1da464350a181ce28624d9c7691366336284fc963144d427613182b6a13724d45ff8966a133084411c50978a0e13ca84ac89712221e82849c09b0fa942464b3908f97fe361a846c69f0a3a1062845c59d0be1422630b855f0d7a421e25490859eba1de2841ca0105de28ba840ca4d03ae280283fc2ed060227fa83ec197071141ee2a3853f02c6050283cc05f0b3141de52886bd149941d60578140a0e7285c838c2f713c52b6e029801515b541ae30b906aa0df185c669506d9ce22892835c64f0cde19ac50748d991b229742aa8a7a88b3113c2a3853f02c611642cc444f88f2113c04c506986c2151c29f816308ba1662833c0f909e9303e0d28c0f16d141960d881b302ca010c08d4f57870a3d5a831c5db17213f3e0298017003200544744fcd883e108422b83d89e8f0a4411d4f1f853a01e2768c30313c93aee18189ea80f3014c03c4e9786022832738c30313e5375e3a98dd68a531e4c294420b85a2082a2c9c05302be01922c7c58f00c2164a0c3c0c1030d073e01381ce95d3009c5744e3380723d1a294c2d10a5110a63b68eba8417))) (q (ReplayFast.packedGroup 6 0x46345bf9185145144662a48669070e0e1488c868d24361c648dc9218a437359472b92199f9e00546ed88dd0042233c90bc76d242b185c7fd521386c2308c00e837aa41f0c942068415082211741fe8703159a0f642698d650e062ca4351920f217a0e2483e818d022e266a908cb8d1499483e1c38385002a483674e920b861e3a7a8a8c38f0f960a7c8a851f994820bd450951f3858e0b24040518d8eb223b45bf877d228f0c444fc437b86f6151a88cc3870362047c16382c92087237c18888e492d7297c8158a98891b1d645328c5d14e90dee0b1819302810c964b58325091a0dea7e4c7211f911236760835506ae0c8c88c806486f70c9485e896b091a0d94334837b2086066c8fa86990792238c474876923f1410e1bd8325217a18e44b5848d06ca19a48098b192162020447188e91df61a0c34a8e9d11ba0084379904286f725ac1bd87a91f930cb4359437b92d60e0c1bf8325217a18e42469013163202044788efb05f23a72192c96b1f921e441aa8357064a0dec0324fc99f92451c85d896b23e642f48fa848d06ca19a41e388cf0102238c474900f0d3e1a34010896311b9403e47188e90ed202042cd918c9f93451c85d896b23e642f48fa848d07760dfc3d387a90bae3d7c56683fd00f63e2420888dd0f16233c30b900f11ca1a9445c82ef1f91403e7e7900f119d48261768a22a40f28f41768a26a40b44948fbd1d7145147ce4b5832f0a81451e4b5848d06ca0d848dd8fff0a7e47cc35887a9228e122c00c91f70d6e0c8c3c851f78b3619a404088e90ed247dc34f868d0e4147ce14f8acd00fd25ae4b583d523e5480e00a91f8a3e725ac85e848d077619a4902819b1b2a1a648f98fcf24061e2a8f9c19b002a00646ed859b06ca1db48fb88f9802a3a7400c88f70ba6170c47c91f3138d48164b590bd091a404c34e8699216248046b8cd710029480645c830f11c9464e80988f7010244fc2548639077619a42a081411df61044206815d11ca18348c989c692d712344b590bb217a48043c591ff24071e9c1c75201a17a42ec900838ea31b463474e5201a17a42ec5728fcf091a25ac85d90bd15ca006400a88cf00f601047c488dd0c2e0eec8ff87a70822403c3b088e4a01f006400a8669201e1d6447688bd0c561af401086a31172075c7e4ceb31fd23f228ffc541236647f620884d8a39f2a645578aad239e2a828fdca3905fe27c24b5c361237646f44b58d950a7d25ae1b0896b0a8947e6471859b231a23928fbc8e5231a238a8fac01509063ffa8cad195156147ce2549192a3e336c46df51ef94560c2c4fc51ed949e1bcc52851eb8636294a8f4ca470a5228728f3ce1b145547960438388a103420450c51e1a3c2150a8f1ca4305e628b28f0d1b309b1477e2e88019002a2cd28eeca0b061a27c27b4c68f1ed1476e00a8020a3b30c148ebc2ed147d475617c8a3092d7006400a896b07b1474e0b09074a36702ac8d951d18c563a8c3f491a9120e259a8e7c963154d47361a48a2283cb079413b51cb8f9a1d828e4c3810706005a8e3cf911409123624690bd002e066c85e90b1002d47166bc877114a9470e3cd8799232e1bcc8cd51c194a646fe18589e6a37b0a7c35851bb8336064c2a151b9870e0e1400b51b7a36a039c52a51b581ce295c5268a4f12c629428d9c15f02813e2e2418f8a891b10d42464fbd9f7a1d628d8c11b023a059406e51af860628a28d6ca2723570c0c4fa519194c612a4539448da3220214043848d071d46a652384a91489469e20891a587fa13ca246c5d707fa103438c848ca30f461c52f51a38f7e182a8d0caaf156229a48c98a92a33f1d64550519d956229dc2d38a90a3134624537519b9516169c5385199942a28b41778a42a32f2aac53985a71519465653c8a931f2629a28c9c55f194d464621a8fe0a31f29d42d38a8ea31b302c3cd518b8f9e1e2a8c4c5a71511461e2af8a88a30b23b43ac8a3f05e227da7d3cfa7119d460e032842f16714606551855514fd452e00b914aa2ff0d64374878ca2fb1c143838adaa2f7317426284ab14d542660f09098a2cf14448b3515b8776456a8bcc2c1058601028bbc5031fd145d62818f7701ae136422e8b311b3245ce0f582dea2e314bc8b7c86111d53dde06b8f76a2db1a143304dfd824e37f28b5c36108391b3602888cd0d9945a61c385cf0f65459e34190c8a2cb0b2410f82c7229a199a8b1cf1306353ed63888fb4a16713fc8595161870a0e1c00c515f89b6255406d515d84260baa8adc54909a9456634883e9158d455e21b86b0a29b0fcc0205133820244ca8a3d1472299455678f8664a2a704043a5515185221d228a7c4250a5d45360cd848b053e452e00a801911c545260cc874aa28f122c0cd829f002d1d2e38b871515b50ade3a5874304de0ada8a2c8310fe9450e21b90d4a2830fcc1fa8015008144fe00c8015002e23e289ec7d10f5d44ee11d823904d60ae289cc7190f650f5e03283d709a944de5bf8d3aa26b14542c084d8a2671c7438f8adaa2630dfc3d941258b8a0492897c2b30e8d31a62548c690eb132363b4855f191a1df42d38393073631b45e14c8d8abe1da42d388ff12122d8c45b8c8ca25b0e642f9512b8aaa14da3a0c7410e7209da894c5410a7e04e42178064a24f1404279512586220be44f251238a2e448634f8cdaa23f) (q (ReplayFast.packedGroup 6 0x4a641e885d9181a136294cc5d914a62a646748aad15422a9c90b871b0c2e1af42a48f530c56136447287e901a2241c16d8a28a52b1c6c6d44c0da52a019460683bb117a4a24880529794820bcc5155101802a440294ac0cf0eb223b445e91010e36487e7a9807ea2033f3c46e8017119e008435e90f6a0af176461183d906c201842a28d8524a61c6c35a87d122012d563e5874b0d22487c83483d107fa10441dd866924da15242798b55239e415c949ca55155229dc5518a9115621dc437985a718c54a46041872122a149b629f843509b247fc936928f81061c8282bc75911da22f45bf9056a51b1e043be876d20ed415e9458977149a1af482b8cb4a517294464b8a26a5131c6c12286b2a50f04ec03e521794a62a645568aa1242e2a9a90fc7cb064a44f23a5c7cb064a1a9c1fe874b0a92487c9438d34a43f49cc5aac2c10586487a3a5c7cb0d4e10441fe92830e960c945aa928724e635a490e85e6a50f35a463585d90f463e243598295118d4a16500830914312d562a087cb0d4e104494184d923fe02ac03e82c7058247c23a5cd6909e62d542ea8adb0e961acc3338245183d4a0e6b48c2307b20d8403186b71d9e445c86a52818c5649fe56782daa4fb1c7c10a8666a4f728e44b18a3ca4d7298c4b18a608f9710443e5925517c61e4439a926b07a220ac6cc816b24f30d7493bc26721cd49d61b78a2ea4d70d84358520186860c7287ec4f701522cd27a9d1170d651f2e7a99201184643cc78986a3081a49ac3e54983848e1ada3e5c7cb21fa260c3a452018d4648028a8c13502764544032520d85ea3d7a900cf53082a10449008ecf06c2136490685c524d74874939520d8a82057c05590750312047490e80daa403480487ec70721fa1c149065201a4d61054208927507a213649318435240149d61ec836100c2151493190750236266a939c0e71b6a294a900c6b32402445c938824500a949c60328251019e01fa900c0d901a2019472b9200a4c714fc9318544a4df0f641b08061032b14fc2a2819519853d4e7a987031846015c1928f8480ab005474f80551d3949b62a091ff0b2602ac8a8ce5700f93d4e1928f850bb21a8c9368411081a45441fe8fc9082a49bc7a98fef133549be03083d909b203544cd526d8d4649ae15e82c7059249a647088b906122392933c2f9145d49961ba8a30a4c706548d9526185920b1c59a525f85f2476450b525d94aa0dd4520418b823e0b0c0c5811aa4b71044206860aa3c3150c306818923c149661b68a4ca4af0db452a52558af2308a929c015028145462e187bf0c163c4e2b78c2287230bf452043259e2645441c8832524a318e477d4325864a11741c8869f1e260ff41ec856f0af6134c8798415081a1a94346924707020e0c92581b1002a2b6c74f82d9061a3ad21c8cf1322a20e42927c297052209da8a8c3b50d6e42f456683310a8e066c8a8524d94720bcc5114d5784921ada1c8c3251aae49341c886a31e261a4492390f2936f2a7455589b715611cde3b48cb48723355c1ea8f13249a1cdc16286a71f6e0e44921c2cd059601f239bc3251aae3c4c92186390e6e43ca921c3251aae43cc78982bf0e6e0b2c0fb473784921acc39b9242a3bf005c8ef524d864a355c2b78f130af60e0c0d890f309a610441fe8415081a0dfc1c183811ade492c00a8adb022e4494472524b8bae1c646b252498e061aca7e4c5d309e5355e1928f1318461a0c34a8d571f91491e85e82490d661adc21a8720a17f40ac47b4fc9a17a48f47e48435217d3f2685e8fc8a48b065c56d51bd8f9e003a872caf706aa36326abc32518461a5434e84150c721044789845d077619a41c082bb2482355c2ba924300c9355e1c082bb247246f457b90e51aad46f61c1837f070215242cc813902d2151c7f784352392005474e913f11ee12a48de5243865a0c8413b52418ba6469a789c325217a3c4c00f837b1b2a066c00c523fa3d229e291ec53b0d62122c3904f139e260e2c85e920f071d48ee6258a46a467039c6ed4f139e2618e419292391df648ca49ec2c9127a238291cc53b0f521ac291bca53192e28a25c1cb830eb148d65c48014a4670c941bd8f130822105434e90bd24660e2483e818d023a266a919c38723e60b249065231858601f21bdc01d086e0dea71dca151c7628b2917ca9314d228b460789faa45b15d4032522b94ce12a453b522985820b0c59a5227948a29a42948a1aa44b28444fb83071451488e14f87aaa44336fc0739213948a46a465351bd994e0c444f4515189160062789c3251e2614ec8de819b22a20e3c3d48056a31b1db47fd51519846007c6ca80189e270c941fe8411081a484c2b7857921e60f1c78991510716483c8e5918d053e0e3a90fc8e311ca233c4748021238a32d26b7c2471ade005a8c6c549217a46328a8c5790ade1a7c1c59151241f0b1c164807c9e270c9490983c709a6103420a841107fa0eec9078f12a31b359472b8fcf002a376c47288cf223300843b68cb49e2743cc2bc857b0ade19a488c918d0d4a3c4c3d287609e2743cc2bc854906ca395c90f807d05861acc11f91f91c9e420c1a18c970eda3c4c18c521fa17a0e228c6c5790ade15243e887ab053e0e2483e818d022e463490ec2c324370b0403e518da31a48668a38aaca31b46344f3831114a546363b6833f0efa) (ReplayFast.packedGroup 6 0x1a94906930194260af497cc2f51481483635283bb0cd24be49068549057a4c04981ca0d05ea28ea980d21525ff283c17a8a3ca42b1db490a92fd94164bee17a8a38a5f30b0416188aaa41b1a9420683fd0822136492582c101a222e403f807d057a483297bc53b0f661c6c35782bb04ed4bd6500830114314bce5078301144d4bc6506830114494bbe83f8e4ea5db2814975c2f5146549be9718c2324dd4ba61558c8aa5c71a6431c50fd8f622982853d0fd14ed2d562af8ab394120bd451b47b196aa2a8a3a5c7bd156518e63a587b1214e1a7431c83bb0cd24b8c973ca1105ea28fc972c2bd1b794b8e57b85790a921d646da8359057a0b7c05a88ed16ce1334970ca0305ea28c2853c74b0d061d2c34a90a6a11f423c5c652b3861e284a853d0a70f624acc5508aaf154e1bcc5568a530a924b7296fca5325bb2e345ff8934a5671ec4959874aa5b31bcc49a52b38a920eec33483d50d3a4acc96c8db4a5b735e43be833f14ae016c50c52d9882248a2959d2d72427484c920ceaf0eb1429e3d8874b214e0f5492052a18efa0cfc6198a18a5330cfc1a48a18a48311742a48639077619a42cc924125322ab45328a7518ba2224482923705820b0c472529982de05b42a492130eb24b5c4768b6716fe325c16f92a0a14f1ec43a586390776170c8d383fd081a1a7434a92990ade299453a8aad14a615248538b8ca53311742ba806525664a6296bca67205629da94cd28924960aec13b82471b6a0af494c921d00294a6603e9298a5ab1db4969ca0105fa28ba959c35f24960af495952ab8b7e14fa3d8c74b25561ec2968c30313cd4b3e28a8fe8a59b01e456d82eaa5974ad455752c994a214a451352c7815e00f2962c7591b7d37e66fc8a56a5872954525855f1489468673691a0a5830db452752bfa31e2aba736ce6d14d14ade82b8796a4e72abc91dc30f1429465649a8a552476292a3d8c74b0d2a1d2c34187b09f1b24d493a87989adb10d47c647b18e960f5434e87b1256e0eec33492bf24d6465493984351ad949ce3d8874b256e1a7495f92b324e54afe3d8874b256e1a743e4925b0b824acc8f852bd860a286295dc30514594ae66ed8d8722954ade3a5869d057a3702661c1611985474e2df91d2a5670b04161921d25654ad617c8a42a56701fc94c51d38a82474c27c5291a562171494885409cd739ac16382c9115614a447052b1886a170429f51958eb223b45b391950eb223ac5b191c523860c3c1b68a00a55f0c640be8130a55b29c463289f28f631d2c3d892ab8f221a741e98d991b814aa64f4830d14053a8618e8ea106354a9e09a8064a4031db490052a3948e43f464b47b18f6217642a0813b026a1d2c0c88189243a483c1ea92a2a54b449455652a381ba104420a869d022e48966d89224a543287450d8f9314414a7e00a8137253b4a2403252999d3a4a4e17c8f5e8f631ec41ea874aa5070b0c8f847b18f62170c2a08411081a183493bc15d19851ec63a586950fa21ec247ccdf513891ec65728325077619a43d687b10e36005c47c8fcea4d728448c9c2f5147d43f6536855f14b11ec65729241064a1ec438d8015002e464c7e74fbda382286279bd14503b5366e7de8157194d30361558a0a8f97231c6cd89648e971d2c92a87cb181a1044206878b21fa1f3c2e28f370a8143f63a59255181a3b3c1b08411105610bc3c884151b3217642a08189032204747634c0d8e9649543e5926b21fa1e443c591ff0c021704403926302d610bc032841504da09c41338c0d0d4e439c78f8232981b1d2c92a90fd0f2249ac8ff878b0c02201c931842f1b3217043488c0d00a949c61848e9ea1fb43f43a5526b8e9649543e5841121fa1e441e8882b0f1647fc6cc816b0f9e0d743d19276815302a401e50fda4aa0f641b0806119861512807d1251b0b28fc5d7c2f713ed2d562af8a8a8e971d2c7898b550b8a1504208840d1e6d2d563e5874b16aa2ebc2e08d850d4e104420a840d201d436e52f926b14cd403e74c8f131f4e0d8474c8fa7085e1364807829d052608cc86d806503be02b403f50db82ca1f2430a500f9f4e10bc7a986b3048a49c27d3c6b105321ada6c2c74b16aa2ebc2e087cb1e2619a4941869108220f446068015002e376c8a5900f0a520dd447082bd11e1303638b8f530d66091493884d8975f1d2c789853f23fe0d825aacf130b8614fc2a08411081a0d84306818923fd1d2e3e583bb0cd21d2c348841107fa2d546068d851f4e021404185d50e4243f45d791cf2526166c91e84d901a2436a87ec3d10b360eec72b923d00ca473c94984d901b2436e3ac88ed11d622f45bf8b63136e361c50c90771aed3e9e3e5874b0d222d546068fa71afe35ac2f34fa78f961d2c5aa8c0d1f4d415e81786f3147a3454528502f949e345451d4fa78d22174474c841107fa36141e884151f4e1364879853b048a1ada7d3c5d11d3240bc15782450d660a7487e81df04653a6600a8fa6936f2a7474c89b69f4f3f3c46e80171f4e452a817c06501aa033c817807f058e436c27b502f802e40ba6c2cc2307b20d8403080630a8a3b3c83a8d85003613dc6bf85e70d6a021c1284c0d8e961a443e5841107fa2d542ec840d24960c941dd866920ae4a6460690f325124a6e60a9100981b19a41dd87cb0e961a442088b5507fa1034925832520ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2546383895096f315c49164b11886a1c143584af38ade1352309c06320f112363ed883c864b284475e8a28832b24f4346893d091a0c9469a81948657006409e8546832b24f419586130af21a44344857315e606541d9857f091a0ed42a39075003a05045bc8549077619a48de4af38656184c2bc8af715e64b7a309c93d091a0cac5798b11032a00741da854702c605040c48689078e103483484110f92184a588c93d057e2c441da869124d12c46588832b1aae43ca588caf3065611749714af38d0624f62468325217e24f457991a0927b24f45888361065611741ec848d217e151c57b857f003e007420a841107fa15241dd866923423f246ab90750282020c0c492130d4e2b34576826304ca1bc48d282bd206946968d280dd022e4c2c98bca29262b0c0c4fb530b8eb223cc46492d71a4a411a96bca61205629c2909d26d07b1468649e8b1106c20cac22e83d9091a42fc2a3857f003a484c0a080850c7224f45888361065611741ec90bf15ee2bb413391a0a42724f45888361065642fc6ab8af6a17f24f4588848d064a42fc98a874b20d142fe49e8b11065611741ec801d082210341b083fd091a152419283bb0cd241a42a38575262a42fc98581410312184c3df92d72426485a98ac32b08ba24f458883d9091a41a42ba83610a8e0074208840d2616050404281890c2635ec31c530b8656117449e8b1125c71234834857500ca4b7e1b08d56a34b25ac53750c7869228a2588cb1107924b8a789c36d1bf138de96f8aae96231a64789893d091a0cac1dd866908220ff420683c91f92492c71b854905960b3458850bf9abe181c7e44f138d3224f4246832b08ba152419283bb0cd23c4c032813900560b2c1668547086e10d41268411166a2c4603e8b109e271a54195832507920c9a588ce9d002e42fc89f420194060804518493da34a2c441e3893c96233c4c15f83c70d4a0b2c86382c5059a2c428d2c48d06564c2c2bd91a5032a00741da85470282021431c51a586564c2c19290f3234a0924576530b8d3e3c4a936c70315993c4e789832b091a0c94936856f0af244f2936c3251e2612347c24f1386560c9478983c7032a469687983279aae092429e843505960c9c19a4f138656133c24691a51e254946020803d09f13c4e19585790ade43cc26985490cd24c2c1da8acd15da355c378826704ca0b7c98a92bf0eb223b44758b7f16c64b6c8ca8ab0891b1234195853b24da3c4c2e985d10d1a18e2785ca0f1e16289a789cf130bb2175c195853b08ba4c94928931707b14946928848ca64b3c4c19590f30bb2175c29d8d57127a4a5400c4f13a4da12341958f130bc61a3491e5081942a0c344fd4f13a1020cac29d8f131f4e2402840d26d091a0cac29d8681210235fc3585081891a1a04936832b0a764202936c69f0919488614c82950ccd1236936801f065614ec22e83bb0cd22b345768f8b1f4e1bc4480931f00321764992848d21aa017c1338599234218e43488549077646f68de9220a34335ec3c6448d8bb2166c2a4824915ee468496b87690f2e244c4448ba709194b5e96b8aaca64b49b4195853b1f4e3e2c00c85d90af22bb4879826504ce09242698acd0de2166c2a4866905be4c5698a9323955a4c861828a2aa62b35e496d890511fe2e9c5b187590f2e2aba936c19524da0b2c1669314a63f17442ea8018920317042e2801884fb28dc2af8a3084b709f412d890086570cac1da8d6ca2231e441e59110a63b0dbc51f531b97de28e2150c21305414c6617c8aba9adb3b3c6b693179f4e0062986c7bb19f10cae0ca82cb065649b416688e1058a1a94588cb111fbd40b6166929086574c340ca8669205a4c2c98c83bb0656114488982cb262d4c66986902d2616065416583bb0cd21e4498bc2cd24c14c2e0ca82cb0d464c2a816c69d262d0c9e166832700fe40b2988c2cd26214c5e0ca926d24d10cae1958544a4d30b2c9345311a18e4c444725315858a497c4725313841a0a82988c03d007e0bcc17588f0a61b0654165930ca61f0d543c8530d8d224c2e0ca926d24d30b34934530985da3d7a877d0ef14794c1e1b78a3aa4db0afc0ca526191ca01fc040807d2535495609e85c50a85468e2e191a2a3071c0c8c14fe19fc2020431c50818b8218e63588fa70e410cae19586b6832b18e449e92e3210249543c587910eb61f043e181951a0e0f6441586a50d1a498c936848324c2420e72780e721054986930920f0bcd065684092e324aa1e441ad8d9908a20652982c0e725e94bde60f86b2a10318e434f90808bc7021c2f1529180fe020403e8e98a10324f484086390822472a90ac9631499420631c868d0c721a7c49e86390d4a48549408e6b2102260a940ca1524df0c0451652158c7249bc289880701a24b8c78983d1127a4a4495882c100fe3a62906c2ed145d265e4cb8a12a10314a472749df9f4e35b44ef4efb942a0bd4521493d8c723bec346893c9df718e43da8d130f161e346118af704e23bea4c1d083143124f6971863924de1a7c90686a51bfe18e4352832524de4b8c34f920d06be0eec940854921e64bdc49e8a4d2102293c528907714322e7c567891e927b4bc49798669242a260c49e52f7a5ee07140fb52818d4a104434f920d0776136497a92f125e619a49828e4f25fa185c35e9280a60b02b4163896ea41b) (ReplayFast.packedGroup 6 0x23ac5bf926911922d8c8be9055259505465d0823103ce1c8c3348f830da2065422381771296272452f8fd115121d644758b631fd61d3c3a88771149a0544889903c82a31d6447a88b711e623244768b670a92329c2f8844325a605427f5cfeb0f354b5e0738a4c9fd74c6c162925882ef1b440ca84470e4619a47e8830f14061d6447688eb11ea22f45b188b702ee1dc450082bf1b652dc600a8e9e82ef28244d4896d1256185c3cb8bd50dfe05dc2a4855d0ac2409c7f580e704a628045b88064a5a71bf4967c4670c9d05462a48af7098e17cc2f8825302a1111e368842f094615f423141778be617c40bb87fd10fa12641e084470c55409e6cc87909f07079c81382310e4619a4187892b12da26a45018a130ed23e0c504875911da23cc47588f5174e054c5bf926911922d8c45b904d20aa2f543648fea9f0719a43b48a03135225b449582f9062227fc4f08f830eb2281447688f311d612a45cd8b7f11922d8c8be90550f3647a65bf92691f3908c6118859b1fa20c3c50485a7140a0be418889ff1e0e2782793c7711e4d08c61188ba1861e28323caca610782159c96b4231a3d219a4187892b12da26a45018a13046228243ac88ed11e623ac5bf926911922d8c82690550d924b2a118ca030cd21d644758b630cd223cc464905511da49a45bf8b670bd21da44d4896d1256166c29382f922fa27fc3ca823117423c6c502517d8d920d2c6a74231894a14145d8810122fa4b3c36a873904614b3e27984f507d60f9c07f8f5324a14b2e3b485ab0b5a2b445788565069a1df2962c1ff0dfe411a942c44d0c5549a65bf88bd0d8e43dc2248cd8a42700e401b8652a4070f6c27947958c2e23b445e8dbd11d62d8c47988c920aa2d645bf8b670f2a0614823864f006e11cc3b48f1b0b7547a60f39027861e282a806caf722513f462b9900c9f7b0dc43cc4af3885e118a4b5cb7f16ce1da452f898d1392252c78d856712d6112c3bc435186a2409a49ec51115e5221e33483bb110e24f27ced0291f393c6e2dc8ad115e23a362b48e8d0ef936f61e086c70c55311623984e307560f82121c56f1fa108c65bc860a83cf08c455782431f5a1b5c0f3864116de4aea5ecc0d109b92dbe78d92028463090c7d68b6f17b21b5c32082310d3a284436b8c451e3636f2118cfad04861b5c3208b6f217e2f6433491e903de078c0f6823121aa2bdc2178ec100ca05ac0b3816124be302c91692130ee222ac7de80f3022948b61828e7aa4271e5c2cd8540a3d33eb412186d70c822dbc5ec91e8a40707c457b8ec0a3d31b5c6228db51e3709c436b81e91b3210bc86a4f17926a29126ddc935143131163c88d8d0ae61f3a17ec2fd06252f6612186d703cd2dbe1218fad0dc2079c5b7864103e207a457b90d51d8210bc6cc4b6f84863eb4370864117b21e2c6c6827115ed2b8637085731889090e34e8ae104860af46dd4ae184864b2a153c5690ace1fc2121c69d0485058e2a381631b2d090e12182a70d2a2dbc5298529068f0af45144243854e2a8434a8aa70de62dbc5298aad238a3eb43348a3f06ea2b84489891119022dfc4298d2f1e2e090c0f783470c81090e5298aad154e27544ab8a29246e0d1416d8bdf21de113435d814f047e1acc35b87f9086a20fc390827904853c5e153926a9c8714645624e3981e600f21a3c6bb12cd0a9e15382bd1c850a9e7218b6f0d2a3eb4334869d25a60a9c3ac42fd81a60b7a153d1c511d62d8c1538aa3155238e452042a7854e0bf451e86f314750bf61a386f305fa28321a3c2fd141d0a9e4758b6311e6232465488ed16fe2b843cc879713fe25d449989b1147a28ec1bb82a703fa3c5c6a78cd90e4e40541a384451c113c5e51d8a3d136224cc4ba86bb0d8642fc32081f103d24354478842f013601940a387f51e361f6c735c61d0c9d390e5b786950cd21a746d8920301ce378473592270a5225c449789ad1bfe4b248e292c523d223b44758e4309522dfc1bb837917360d143fe8f171fb9480e34e9284a3eb13ec20284f4a37b058c2a34e4391d62d8c3cc8e7b1c8623b45bf8ba706860b6c35d8cc09cd714142df84f307ce39aa8d2c2c311e140d606c9034a34304dc2a04cc190aa244c18c8799047e3302877c343063143962b792ce9f5b18d449e4b6f857e0b140f38fad0d76497c5508aa7155e2ab451486f3155e1da47c58b6f1aed42ae7ff87890ed22a8c52086f3219d3ffe3cd879721de1bcc9834fad8d9e079a7c5d31d155d331e879854091c747d458c43278bae42aa0f3c19503ce190412788e317b242fc1938af71d820d5c032842f1ffe3f82193c271248e0c9c7604bd98d2e1cd466348e3a1ca1e2a127cbd903e22bda0f3c1950d2a0b2c12781e7217e0b34471424fa17e0b3447241e7857e1a5433481e71f1618e421b824f06ca42f40cd80171f9e1da4901424f9f1618e421b82cb2621079e34a81951922079c3b490bf059a0b2c47441e78d2a06544758b630c8242fc1668fad11d23f845518aa9049e079c21786f3225201943cc836500553eb60ca86950c8223b45bf90bf059a3f847d6842f086a093c0f386b32252019439090bd00553eb60ca90bf11c2020403f87210d6609247d69128a17f10dc1dc86b1091218e283ccc010f3140d687984dc9fbf0f9c1dc44178c22105c3074e9d802a3a7275ec2c51fbd)) (q (ReplayFast.packedGroup 6 0x12a41ed91d314e92ed60a88d2101b22ed43e78d250b1615fc3c74d258f1a03625dac151154e2a8437981e70d4e010c06c86690ae6147c69286bb0b161b7c6938a53126a244c48a88bf190232a45da4d27835a04e489481710b8217140648e9d0596151421b807e9a4b03642b987909a433c6c9148d210d764cb40f381510d4e3c6c33491e9188e1bcc021866911e632a446487291a4e2f1a690c1511a4a1f3c690878b01b134969148f1b1eea079c0a8851f245243ac69086a700863c6c06c8669032a2294889932d1a4a0d74916c1ad02d6047a692c75904da09c447988c91a4a2f1a914cf1b02a23cba901c8a52226433452850eb9a4203640a890eb0f9e1e3a8f4c1cd265a314e30b8c52a1d7348478d80d902a23cbc3c88f758d764cb40f381510a3e1a9c02186691eea1d62872c0d5100d3dd6379866911da23cc45e8ca911922ed6393848f0cd2185c37988871769348678d80d903ce0544353866915ee3dd4872835504da3cbc021823303f634844898c81178e4cb2690cf2f245a348449a8a4e9a4307ec6908bc6a1cb054406c85730f9e15fc3f950cd8ee20db419c8cc09eeb054406c85730f9e2bdc2bf82710fe53c6e06c81510f2a079c0a886a701b23c6c15e900e9e372f54631c5730b1606544b5c96b0f212f5628f80d3035a35824b5c5731fa636643c288a589422bca3cac7cf0e6d1e2604c841a8e6f43347e945eb84d2091a201d0eb21e503660a881e7239e19a43ac81e701b223b40a891cf2576079c0a880d9153a2ac45558b7f0d7a259c15f8a56872b258c54641858c1a103449e417780a222942b640d982a2079c8e7866901b205dc0c28a97152a2a6c379876918c61bcc5448a9b131a27244a5875911da23cc4758b7f19522d8c8128d7506e24b2c361856319b106163348185153e2a8c54583950eb21da435e88ed11d62dfc5b1917d19b21e5c650879b0ac6159437d83731bb90e565458aa3129e26444e687590d7a23b44798b7f195245f466c85eb0ac61c9c37d92ca830b0e5499086690eb206141cac9631e5e19a43ac89630c2e23b445e8311110e390c4fa417781b205440f391cf0cd20e540bb8a9b1512297c511875917023dd20bbc1e702a2473c06c8395080619a49a0817726410e561ca8403953e2a545518a610f621cda1cac669072a252c4e4898d152e2a6c54491870de61da456088ed11e623ac5bf8ca916c633648128d750f2e1b0c1b892ca872b19a49a081770eb206164758b63057e4b620bbc9630ed227444a98995151a1d6447688eb02ee2d8c5ea840281b305443e481e7239e061406c932d2662480c99040d98a2215bc872880709aa03642068f2c830b17a40a881e7239e19a40c2859b0b7e17042e28789153e2a54551879507291e268e78789152e2a6c53786f312d51e2630b934124e61d6447688f311d623245b18beb24261bf48558e5501be100c3c491c50ed22f1c7e781fb06fa0baa201c8bd16b22dfc30b87970f361bcc37f89d115524ccc8f4418582a2079c8e78f1b265a3c6c0a887c903ce473c0c28669152e2a6c51187590de623b44b58b7f14de016c28285490805061678d815103ce473c3349341030a49cc9148769264148a630b934aa407258c797c305144d061633481e702a206143e49346830b185c8e7854916f2094c0c2927309521d6481588ed11e623ac01483c1077e2d9c65488c916c6315490986fd1b8a1e243b486f31d062f1c5158fc31606030c3f887d504061ff20c2d1cf0eb2141427086170bd2149c47688f311d62dfc4648b63242606143c4920311f906167978aa913b21bcc47e8bc70f3206143cb4f2f92c61df41a48a269e3717a40a887c903ce473c3349229153e2a545518a610ed232d42a48567268e0e563b486bd14c2253c4c889cd0eb229c447688f311d612a45b38b7f19522d8c5cd917d1a9e3cbc393872f0df60e5478d879aa45305443e481e7239e19a415f9229152e2a6c52686f325ba25ac2a4934714dd4b6655492d914a948a60a893410c2e0afc8e281e7239e19a49149273269712a49a4cf5b0eb14d1e28284038c16100c27952298a0a34ae6959228a68b279c96c89f4a687279c5c689f892d71da452f84a90eb223b447988eb19522d8c5cd90250f2e35d41b8896aa683298c4b18a66a4e729cc4b18a7682a31a8c0a89272a67f14647f4533d95fa4c6a99dc57917c54ce62548a30938f00644e34da995fa1c1c6d4533795ee14ec6ab5335812202342fc4c458fc621cc62253338d92314c12e8d4ea07b0b2c81e88e50daa2bf421b90f31e7d4cc61828a22a65f361c50c532d860a2892995ca2526530c2c4f953279222361a142c55f211d06161428473030a16ea0a8c6a302a14c963bc82db25854c7679187f0a6372c4498d8016a287007c8a1531b8e0e3d4a3f3c43707721f9c59c5311807e08ca985c43704d14c1e5c68a4ea5c72e3445548e791ee157c47352df8272151a969c305143547f65bc91289fbf21fc7ef415182a24b9a8abc2bd147d40f6165915711c93fae0ca893c9f3b0dc47ce46fd8dfa0f7c3274fdf95a212640d085f49fa329d42548804848f43cc89441e5848e0792369c4371fbd05460a886d30daa2bf46da8f83a1e640d406c91fc8da705440ca830f062227847218db4888f0c444f342318da610bc25183d10aee118a0bbc8ed11e6) (q (ReplayFast.packedGroup 6 0x4d3e0c6819702394d1e3d985e911da2dfc9a3934f24220be42a48a39202645a41c2934aa69f2dfc45e852702b3185c5ac934f16fe056492250b18a9242c29a7d183269b1af44b341598c2e2dfc45e8a51136a41dc5cf877b02b243da9a5cddb1eca259a9a3c76d05f228bc8b483851bb52ed602a86a702a2469c28286d324e247d47e4807b15b610241488385224a497c5da81e10465494e4768b7f23d249163bc877d067e41da8f4c76d24cd46fe00a80171bb63d9447391bc9ecb005400b8f65119d46f63b68778a307464444b4b0d885e2c320c2d0f50ade2dcc28881849fd715bc29f86a91fd506168c181890309460e2b791fea1eb01543e850ef886e483a81ec019002a376c00b88cf00421db465a854923fd135e2b78b730a2246cc26b4fd182a210d438c80551fa22574803c4610a7d3f4621a81510e321ac27c2d28b12ee46fa6dcc2cd00f9015634a80549adb06240ae92529ad71db48774ae98a8213740c991b292a342f439fc6b317721902374caf70dd236e202ac05515d2054439f8ce912a21ce467c47e799d21c44166903c8e7f054439f8f848fcb401c482473f95d2054402a838107063a7439f83268f5310d412291bd15c917ae21a85ea8e7f0544574805507020e0c74e873916210156574815100aa1cfc64d8fb519d11cfe574815100aa1edc39f8ce90f521e5614b90f50a762f8a39fcc9b02a1091657e8b1080ab05443ca8ae9151e294c556833f0eda2a8454c861702a20154532855f0efa23fc12292451fa109165568a650c2e294c3b6833f151e157c3be88ff0e6a09146948fd0848b1cd439c86a314220bd451f8387070a35ac74e405582a21c0c02a8b77048a1eb225ec33f0eda2dfc429896706321aec733424595d205446748385147e0bd43518a1080ab05445748aa11532185c3348739032a47a446284bd0bb233a498d86a30462015481a91830fce4a5403f853b17b1015639c85d9263606541af81f700aa30bc12244bd82a21f94574873902a2065439f8703097a43cc1bd8e5711ca1a8c5088d6d05ea28fc1c38af3870a3a7225ecc2f15e612f28f4c739032a1cfc5298aad16fe2e342a48c2f15e647a42ec931b11ca1a8c508830117b228a28f4cc2f032a1c0c25ed1e90a810566224825d02b215ac25e8896a68b005c00c88cea48b174c92091f5064e3e143889244a6670e143d652e3870e3f3a938c5d3032e47d291cc2cb00fd47fe8ff87409f0700549388eb28e833e0c2a04245846201fc1228065026e033c26b81710a3206ca122c2450e8101562ec85d721e614ec94a8054a3d345447c1d1b309b935b60ca924b086a10142a380ab09b52ba63518ae8985f10dc6b641cb83961aca574cdb515d230bc57e86d51f0540d602f9034985f2ba41188c2f23073e0c0324c2f82a22ba40ca8c9111da2dfc3818e57057e30bc8c187ad24721eaa617ce4309ba2f649318437185d460e0a887031cae43fc8c180571f09460e2a481510f4e0dec16192e311d12ba6334815121fe2ba438191830e721b5415f82c123d14cae3d6832723714ca63c0877b0eda4b0a631c5f318c54b2e4b392c2a3d31d648f484370d72434c3d652418ba61eaa8f4c8ed16fe47a2901d20314ed460e8c1805f02a21c0c35982bf22860b0402f8251245b0b0c03f5203a14e2e34523518382a2460c334815115d21d644768b7f057e480a914c5d92161480e87f87031cae1ac421b91e9858623a447392e2a38323a445588e7248143fe3db8736a0b70e0c8e480191e37005447b4efd81ea00f2631cb8d149531163d390ff0a8d2ed62e9850d24a203d48fa4ae982a21e563df87030b861eaa2c6c0d520b509ee4648ca90dee411c13d872883cf02f45744151814e2abc78d92ba81b3498c26e40a7814e079c0a886a701b22a642c6879514460c1454c458da662318c5ea858c8743185c1d048a58b1615fc239c02d0f1d0e8659e8ae90c55029e0538f1b14522ed498a40a79e36029c5128bb52651029e33481e702a21a9c06c8f1b176a11cc35d82270a4e162c0a38c452452311c379861711da23cc45288bd195223245ac8b3d21ee3a0c39487271dfa484c47e8bc703a6076413d849300a21fe43fa83a11dde21ac43988370fb616b41e183e1041202f405348a58de623b447988bd195223245ac8b3d21ee3a0c39388fd03b2110c4524c458622278a452c4671c1911ce5da8f1b265619a40a880d91e362ed40ca8473188a22948c54c45a3161d644758ba716c61e4488991c10de631146dd51c1a406289a239cbb51e3603640a886690c2e15cc3ac88f31192484c4758b63195223b43e791d31e5e4d1437988fd1d060c0c2394c45926a4702239d32f08e6288450c85ad0ee23a046228896a37f46fc50c51d38afa444c3c64133852a071c11240a78782185c2548e15117a2cf40ec8ae90fc203a405388251ce604cc449817d12261e7a70ac7711eea3852875c13f01013dd63b888969a4b39445744d218a3213525dacf1b01b2079c0a886a7044e34845508aa7176a0cdc69287cf075600b47ba43ab8de6185c514899912ae294c3b8836d126a244c4888c811012214c5e388fd075647ac18c80a5037a09fc3ef883705da08227bad1131a4f15f43c54d258086147c692922d0b1534962b986f30c2e0654452893d222629945298771126a244c640880911fa) (ReplayFast.packedGroup 6 0x4762202d1d90af229942bf854914521c6c38c8e9d0de219a4164920f01ba10dc491854707b6101420490751ada193c08b88c513ee2d9c61c43a5816647d407c9314862f02cc13281510e361c6474e8aa11532185c02a8a53154e19a4556876d0d7a259c19f890511fe47a445f8851173e18ac1d283870f5e1f447f581510e361c6474e8aa11532185c45f888714a62994556876d15422a6430b920b0da6483a172c4c703cf030c0f3426582a2099429f842f05ca15045729013016610c42c5813711ca0b04059815104ca2b9418b91f6886345447e88e9c862f10c4246426585ca2bdc36f80b302a2015426b92891d3a10c48fb86a704ca0c5a172c0b3153201545538aad0d7a294c0a882e515ca15040908af322c628fa843c55f210d458e3b6833f12ce0d9c8b14af399c645a4246caf30f650b960598a9900aa2a9c55686bd14a61db433485490ef2485c48288ff10a20b945568a9915422a9c45f8b9f14a61db430b8669067e47a415e83a59332255c51f836706360c6440481b904aa0e94052848c85cb2ab454c8aa100aa2a9c3b686bd0a921de448283bb0c2e28a48df893d14ca0b94905ce5314e90b960a88d2923ea0b948eb51e9854a1bdc64551e594a2317c50051c1a5a228628d3c08523c943861c287b288630e1c3d94159810a007421881410a8d02ce0ac805501661a9c36b8fad0c822dbc6da41859d821504138816100c902ce0ac80b31f5a1b5c0c2864115ee07bc760835d02c21502059c15902a202cc3dc8573082e3d4438c871b1ada150c4a6c6a915d5064e217853e8167064c0ac90e10a82404c29f842f0d521e4481380b3129a483c92f50e182a2064c38d805502b22bdc36f90e1057a07ac1608225224a010c11988fb15da0be48d250e18326497c870913d860a07ca870c1590cd21d6447988c915ee1b7c0ca86f1058e0b241828a2511c2193c1ed8922a04728c450b8b6913c935be813842f0d613246224928483e7288c30b8a24832705640c982bd21c1064e0c9925e83970d9c7af419382a2056464888ed10a6072c0c987ab0f660d941c2838703e635bc2a08ae5024242bc75f8dda9adf2d9c2a48af70afe1e0c1bd8d6f03620c141888a1b143a23844f18c55008603cc81141cb82b2072c92f90e184ca0c5c2a090130a7e10bc813858b026e3f1e1608fc4862f1cdc0a88af70f061e1c0ca8e57062e02147f2892324610c5e0f587b3249e0e22132d1a70da647d416082c30079072e0a8815903260af43d992bd03962b9418b41cb8f660d943d5854915ee1e0c0e5837b04a6099418bc305215d099647688530ea210d404085470d6a026c090823f062e23b45b38339067a288c4d68a21143624bc6e484c70fea204418880c483e70b948fa41938af215048ff90130a7e04d4217858b22a105660a881930e3607cc0ac913d23823eb41328fc6a163365c35485752161099687086db1c9a09940f88aed23d13f1e00a920a832705440f98159227a3eb43d981930aea36d4809854101660b047e351c18e3210d426b8b790a7d44f634e8158a1c32de4092853ea16304d42a1501f835a18321c8c48921c107ce8df81f302b21a7450981510e321c6c7e78055227a0e420f9d01f02b21a748df81510e361c647d680550cd21d644768b7f238244f496a90b10c822ee4576921d038a01f40f9813b0c26150289ec3872279496e809861302c5470600c8017002a470280fc1590d3a46fc0a8871b0e323eb492d901f1f9e48748f4d20f1b61407e0a881591f5a46fc34e80550cd21c6438d91e924b64874907875925aa23b45bf901ea4b7058c36d8e4d04ca2bb28f4c741002a43cc74f8e4d061207c475950b18d76365c3548779026a15242a1501f8fa24a8485887ae82c710dc809816322853f467a9929f00fd25462bd90f31b2e393413286b289af10d413441939b2e25420c2c1ed1c9905660a887930cd2149c0c281930bd2135c0ac895b133a27645518a9b14ce185c3d586f11fa21d6453b88f311d612a44648beb169e411c327871907ba494c5208207163a395438d8fcf02e6407a0acc15100aa06140c9866924b61c643ac8fd109ae19a44768b7f24e217a4293815923d149c63d7829f22c20e1c9a5525b82a206143d544d78ade2dcc92d84170312135a7e8cfd10f5d064e0c9818502a246fc38c935124a71ebc14f92e2a37f01546718150a07b10d44ae4193830a01540a886690f5e1eac14f81930eb223b45bf8719207a494c17c827ca07b45841c391be8327054402a81850f5e1eac14f86690e3240f40c983870a8215249298758a1eb0f7458e4fd1853e49c48fa8b2b21c22b6a0c2c6690eb206145518a9b0c2e054487a8fd10cd223b447988bd1192221c551861726a61bc432783db05f2290438d8923241e3f3a9a9c7b326a245a41c28fcea6a30be4520418580aa19a40c291e9953e2a5452786bd176b32cc4b3418582a243d40c28fd100aa19a45da87590e361bc42f486690a4e23b447988bd16fe23248f4815926a648442a4901326a14d560ea85bca6a71c6c37886690c2e221c32783db12464d46907934aa3d323cc46488ed16fe19a48d385050da647d47e4934b02020f6c5e6934682b34d1c47691e902b14d1e17c8a3882b32dfc45e8158976b054487a81851fa2015433487b3176a4d1c3ac534fa69e04747f7838515b5)))) (q (q (ReplayFast.packedGroup 6 0x210a689c4a91a23361c7ba8910855b0ab439180b31a2634443b14d139af229a454e8e6d145a157c6898c329a2301cc2af852325ca185c9c7937d143101ce5228a5f14b24dfc19f85a70aca158c84886c900e50ab61568aa3154a43f496093071af223fc5b18bc3110629c2156c2ad110702cc64242ad855a210e52a8a6715362ac453b919d0c2e471425486319ba6361a156c723016618c496190a7230e157c2b2856314d2169c19f90910d921d8c039c93b1372014444187f9108629a485385a71b0e24643f68917116e0db429192a913d2089c0d285f7073a126403982ac8c631c8c05987630a460af468844c1a5420cfc8428905117e212431884c105a94a7e94f8a38a72f0bdc520537da6fe24dc4da8a4714ae29548d48a4d0b4e42948e292a10f2e2f0c48286ff06e622244498f2516064de671984e49a234dfc9be937f1a224de29cac0b30ec54e4e5dc86b6a71f3bb48e2939127164e3a9c8ca1d078628aa9bfd37f14894e3e53b919d271b31cc4fc538ba542241440484a91d754e26059875ea70f27a41818a1aa6f32ac454e8e6d1af24de2688cd11270b29049c0c2f713f134466889381211e169c9c1c2f713d54e0649989b1146642947a6537f94ce29a41e18a58a6fb24dc4da937d148d45a65278aa322d22a929beca5714aa2934517937ba14a31f29bccb8d1a27185c7ae43c38b4e423a059c0b30786105c68985790eb613642a084d502be162c0ca441781661a940599379082e148c4cd441781660f0c5878416a6f3105c1e180b319ba1ed49bc8b150f5e0e1c14f8719103642ba9bcc417078602cc9bbc7b50e6d397e3e185731cbd105e0598699082d4dd66c683a51b314dce17889eea6e328ec1768a24882f02cc3528416a5cb288c784c30313e1105e97280b307864c143e18573189e105c784878aa5eb3c3c26252e581661a9415e92e526054bae3e18736a5ab1f0c96a52e581660f0c97992e525ea0af486e92eb25f5243637985a712194bee50a8a0b0ae21dc437989350c2e374a975d2fb25d60bd430b8a4314621dc4379893526c712a46e952f5857a4bfa979c7c122fe2bdc37351ff85da28ea1e1c3c323fe02cc35292f0a4a70bdc51d51ff87860af451d80b30d4a47d617a8a0ca36f46dc4ff82f113c146de177830713c9260e18689f8906f494c3d5481b86063ad2390c301141d0f0e05986990785138e1808a0087871c8405983c323ea1a9497743c381661c843528dff0e4202cc1e18a230d4a10361808a0a87871c8405986a525de02cc8df872113061a9420691b725e64bd405982e10d7a185c3528517097619a43b689671c0a241448388bf190232a413d8bf9173e221c315921309aa136c2a4881b0212074c4048a09096612d43ef800d106e21ac10483c30ca6110c2718ef2903727f462f86f10f660e1c9b190ae881b15bc49e840d10362dcc0c491fea6df0bb4520536d84ca0baa9b5ca2f26d30bb450c5363a3662e22884c12122113bb65168e4f860627ea4c1c721237e02cc9b186a523f24bf4727898325e61af44b38905117e0424776536794364d961768a30a6c702cc39091bf23ea4d72929c71924a54d863b686bd0c2e4d7e7ae8966a3eb02cc8fa850b01fe13cc1f382c724a14d763528dff26b71a9470586a51bca4bcc97a86bd0d4a259c3b689051a4e38129acc52914454d5e55486f315614b9e54b86f315394a3e042928ea42b0c0c5154ae985da28e246fc4610ddd1c86059921511be3eb43908ae911be3eb490a90f323cb07c47264721a42a237c7d69035237e3eb46cb872095d31354574875b0f5d237e97382bd242a02cc8df935725ca19a416091e5078e10540c582c31172237c17d88f0a3cb0b0428b93531c86135426d80450a9215dc068878906f6248c3d983db0de24bfc4cb92fd20d61af49ac8c810eda47929acd06b0bf649123c4c04101021e229abd215237e4d5c1e382c305824a429abd1bf0166145c8e593538ade144c26a51db802e476a8f2c8d523c94d165ff904ca42b02cc34c92148e7f1bcc84d47218c8242fc0f881e921aa10d491687210e7d48569729214a5cf1a9405952e58166142c69552e38f7a4b5628e8760a53f0bdc4f85287857a28e2942c2a91915230e46189be9a3334643bc527192a6295a90ac0b30d4a48549805265857a290290ac0b30d4a4852927c0152689485690a8a01057a485e17a8a2ea42b485450582bd25f548563b691bf057a4b8497f86bd12ce24149768d278c2e394a4a9d21514a11bae15e8d270f2649cc9a0896312a6274454691970dd628f28dfc69f016545a68cd908e8317035c28d818aa1bb28bc7f5c2f514013f46414880a9e1b280c51882ef143534be0e0803e9a4f461c688d189211d1bae8528d148ae33c34502448d81ce4702218d265148910ae2b8842b0a7d02ee30b84a910061d5475188c907820efc32786511a5e0f7c1038b1d01762b42202c5791a210e963758d2684cb14fc86e8546816702cc132869d25cd0c5e9728a1084cb0c5c059826502a21c6c38c8e9d00aa1a9c1d2873705822bcc3c1848c874b0c5c059826502a21c6c38c8e9d15422a6430b8a29074a29d42028a290e361c642188e9c880b2bdc36f819508092bce80992870a8112360a881950e321c6c1608e9d15ee0af40f5921d044a248c576840911f608ca218d013241e) (q (ReplayFast.packedGroup 6 0x20fc412886b078a013c2218ea10bf205d409850af820e42bc9df53c186e21bfc3cf50af820e42bc64d86d10166149c9de80e72782497a7adc6171eb6311a9e0c305144a287451685a71b0e244c5d38c47144618f431d81ed07a62bdc0c253bd92ae26645508a65151e29d45148aaf257e12a419c877106da361c4898911122e224c4048853116e39cc30e861f23d639440518e891bbd42be08393bf215e4eec9de93230f26157c9c8908f060a4afa9dfd2bd14a542be08393bb215e4ef6547925f860a2882588c6cf162142be9de8a25145228ac516855f0eda1c0c9508905174e311c511925f0d9e2c4485787b2a77b0c140598aa114ea2ab4254855f1ef21db40e589050776482c30b8ed515314eee9698a64a6cf027c750474d9eba4a82370ca8f0c630c444f742ad860a278a083c0b3020e3ecc64280b317ce02cc083874d27324d9c15686e10eae18c415e93af149e292c52391a913ce28bc37985a71a72433a9d7c7711e2643d48e18a6114e2466c51d89130952224c95650f5a76643d43798935122e22dc4898cf1112612a464086f30ee2169c7398df509ca2f6c1ef88d705ee28e49b1c617101118c65288a9f2322465c54b87710c2e18c23a6d367020e1b84059874d17ce11668d691c108b239ec3798e7088b31b5c31d83c9077611649c3893512264ec4444889326c631049dd474d81662f9c9b386e120da46b497291c10de6185c3b8874d270d4ea63b8874ca6cf02cc5f39366a7331b5c5b7863ca6cf0ab44fd93671f2b0af47ca5367855a02cc5f38eec9f4b0f6c7d253639442278c50b80e51ce5384e8c88a7313ea465c70950f5a70628ca849c9fb1f2b0bdc5214cf1a77228da46bc9f313ca27c433590f5208d1d3649a936327611b8608380b31609102e3e08d8d0dc21e2c57b827104da33c4205874c855b041c059862c8387235c1ce4107820e35cc15641078166041c0e18f9524ca0bdc9d489f89f2b070c08380b314564ea470d41c383860af40598107124a4ea44cd49258a3a2e920e1c10701664ea40e191c087630c0c50c41c3a75e02cc15681071f2a4ea49d89399059224945128a27143624bc4b889ad145a278c37984a9126a426c96e89130d761b0c36285490ad2222431d863d0fe2404c1dd88e1099206d40e180b90faa1adc1ee861d084a0ec2492c2c927521d8c3af8607058e404c4924f95a7324ebc08382ad26d64dc47ca8d7901664d9c25493bd144e24bc4b889ad145a285c37982f5126a426c96e89fd12261aec36186c50a9215a4404863d20261fc430e861f03c6424c47053bd81660c0c9d493bb85da27929d7d3af020d4e669cc8106a7633aec50e507185da41c2083c107055a4ec415e93b794820bdc9dacb3313f14ec60838a2b01661d8c181852313f14e269b78a2aa037406c51986cf05ea3cd4502501b8abe2e34482888920363e4a7caca3305da28725a3cfa72725041e15680b3020e35e47ca9389168e292c9618a57057a496e52385a7235240646c14b4781662f9c05982ad020e3e549c4939f07861b3c79a82c124b60b0c5a3538997ce4e227cac107055a02cc9c78f95273f1f343af538f948a292c9618a4714ae28642d392d198e6492e59989e69f2b041c15680b317ce3a7e9c383c30b3235e42af938f0d9e1d4c31d83bb039516661818a20878727bc4f589fb0abe0f0a083c2ad020e1664599939e999743445174599820e0ab450c8b3325a1041e1568107057a2ccc92d8459858e0b247ca4107855a041c48e41cb99964a82083c2ad17ea4ed4291810701660b0422c925b276245e48d282c3249600ec01f807f22760bd474f4107a76e0d943d981070b3205e438d81ca8b3302cc09a813b24b6365c03e81c50c79041e1b287b30a82151c2298599090a05a438d81cb016306740588106a76f4eec19f876d063604849db53bb8eda215c48592a10abe09f49dcc2f713dd4ede3b685410a924a84482888920e63aec25482ed20454ed659993b394620bdc4f453b1a4b648729d7c0b30f7a3ec29d6c2ed14594eae4268d0d10120c640518c7b040e428a9d4c5210ec54e562908766855b0ab428e9394a74f1af49d2c9f505ee28f29d1c3db091e1062314c62905a94e660598fa98f8e1d7a2acc4290ab20c6a156c2ad01661d8c2918e5393f2485417b9264855b3ea40598763055a148c4f882f7250d0ab60598763055a4e6452e8a4b15163ca454686170d7a259c4828e5318494e6605987630a463ea49cc89f305ee4e8615e8a3aa7333ea49cc939f93ce0bdc9cec2bd145d4e660598c85055a4e642af876d248a241430b8fa9101212a49cdc9eb05ee0af451953999f524e264f482bd05ee28c27d4c0b3190a3ea29a0ca21232b0c0c4f74fa9855a3ea45448a5d15163ca45468a6d1442185c2548f5d15bd3ea60598fa9144a0c0c5f389f29f5302cc7d4876d14320c0c5f389e69f5302cc7d4861703e645f61818be713e13ea60598fa914362f9c829c30313d13ea62af92a1120a20242548a1d17ce4e2a156cbf5055a1f349c4439595222a2454583951525220e9a08a5e855b220c1568a8b15262a2430b8a911e52292c52e89c51312251c53684a9273228847ba8809122224148ca8fa91b0e2b74814917d0dfe16e48295399855a02cc5f3937f93de0bdc8b4c2bd146d0ab644182ad108743f48b442ad855a) (ReplayFast.packedGroup 6 0x1ed458a4b13a6ba2f9a582c00d0756386c3da8bc90b79275e1768ed0915b0b449c383010a462e9450148a9802e23da25ac00d075612d47308a54902f1b3c85e44b5801a12d41d5859b05a2183c07386a1160a1e5653b8d13156119363ca8fb48c1f1eec67a45bd860615c618089e0896b0eac25a8a6688171f04349840b0eb9130623b80e6896b376423bc7c119fd0ef634f852319b50eae1de83ab148e0e8652287772586292c2cd8ed906924b4452889b512f241dc526928d0cd6241445f888916060e821d5c3bd0eee166c16884770f9a132407384b509820eac34d876688ef0ef42cd857108ee2ccc260c76d0eee0b442de9191095212bc4de90a7254626045368a6f1842242435e84c123a222dc69245bd8eda05644028a8d151223fc56f45718bae1db41de82d120a62ccc2b842cf803a007c167457194c6297c6f286bd0cd647449ad85231a8e010c1dd87a3083e108c7f2856588b602621dec77705a21c8c1de8a4b258615949c7937c8acb175c2ec87bb1bb61c443d6838524190ef62cd876d077a12d426484a9101205644898d87152513263bb90a7211e29e225ac76d0b36149c53489b914b2297449d908f1b0e42441b68549089a1594489891110122dfc42984b517be10a409087f10a8a207c241813102e6179a1dec5d70bb20b441de87bb0e061eb423b84c90602351c2b844c98eda20140ac88ff138e2b7418082910d762824259c6a10e8911de3b6877705a211dc25490a7271511de0ac9194877b1eec38187ad077a4ecc6a38f0c877b1c0c7ab932b22c23c6a1d5c4a902b2094e1818b12830f12cc1ee8c788307030462089d705a9003600681071542105c16881830ae6061c30b8a991cde3b046838184830f00340c18573020e294c53a8a6509522a840c38a9915c22a9c36b8aeb155e3dd437989111269061e00681830ae6041c550818704a62abc7a887b90e361c6474e93150a3e06ac3074253954e294c19c82d106020eaa0c3c5730f8a1294181860b0a3e27da0c1c107030e2ab40838aa10c3e187430b8a530eda00342f48a7514ca12a44cc89d512ae149c1298aa702fe030c2b48c37205105fe30f861d0c2e1db4254817f0d8a0aa41a28905120e23fc4498ca910a20ef427484e508ee1cfc0c1447788ee11a43954183830616f445488ad10421f8c05183691d7d0ef6323864d204907561a289051112013c2548b031bda13120bfc76d067205fc2b3885703aa21141b68bfa82ff1db419c84a91866241447f88891126214458187db104620f475080a3026205fc27341d58eda0ce425488570fc21fc44228849104a20e43ea885117d6241475080a31d1207542644253820e2a64529876d001a29d453284a9154226644ea8957082e1b3c40b8aaf1cfe4334444884904a60ef40618569098d0ef619c88570ace4b74581908f0dfe16e41de42538d9e041c20b800d060627dc58882530602450c50883f710d3147c2528d6690af1fc43fa87d5106202f416a830103b9205e36787bf0e0606f62528742830f041c5328a53155a1db453a84a9112e224440188c90eaa215c40288ff10120ce400685e9154226644ea89570a4e1dec5c690290d7611346608adf069e2bc43f087f10fea205c412883910d243340c384c907be11dc0ea8657014648040de8ea089930ce43b6877b171a1134994817f06d70dac75f41878952225c448875510ae20144428c791caa0f7405183c51d7e13241b58367030d33060838a5306721db45328a750952201447f877b0d76202400691a3155e0db466051a3954e1db4254880511fe2e342a48303234627da994c5bd115222b457887e306d210a28d1c4a50a3e468a2b0c0c30ac2131a920c0c3098d076636081d9167900360838a5305a200328e1c375275511c625584709d5300947544fdd868a3f728bfc79323853fe63b78ff889bf1f0c26f50cb8d2a432a895c4ab22552f06389924118d62f043d585dd26511b9e3e2917f15fe1b9a9bcc7130f7a1eac2e185cd0f5a066c994c07b0cce231c14b86b9217a11543fd4471804a11c2962c08d26f13aa66fa8ea89f3b1da47ce4cc18ee23302880c01922013f763b68fdc9baf00e46eb4d038a46340a93bc77726511e2601d8788a20f4cfc88344df8a26137a73fc3df1cfd47a633591e884f719ac13d51e18ade478274cc0191d31459638f9164a0ab19b482a4ed98ac23b62101c61f04053d9600c8f64a163171485847a98bae1ea28e2c66f25890bf617e8db0a2571dac89550d9803e4362845c54b2115437e2e990de9e9b0c547a650e58a2a43922c6c57b0b1936a602f8da886f70dec8094bdf8eda2f7a88fc5cf223d4236252908c9e270c547894f518b863d42661c57909a90ca61948cc2a15f1e4c8e24189831249da42fc3b510bd014e13a80529adb2bc43f88ad104061f520acc55f0eda3d7464b40dd892617c2006d0af001a041c2938a29277a0c0c4fb8a290602476450882c70592239480984370afe2bdc2a382650b1603740ac92891ada350a9bcc1a10bde4de29ddc5a924bf06842f942038dee080c3284eaf8dea2b42006c107277e041c293800d24be041c9dd8305144a28ac513855f1d5e2b02006c95713322a845328a8f14ea28a455690c709523de42af876d120a23fc48481cb1112482c42888b7074e2c0c26386170c3e1f7c3ee800d0186))) (q (ReplayFast.packedGroup 6 0x41c2cd83c3046612cc2acc2bd143912ce15e84b28983157c254876d1eba2e32259c4a90eda28842af874c846708cc52082f514262e942919380846713045aa92ed15661db41198b3325fa49146938904846708cc25944c1898228cc5d28523270513065d28523046628dc13e84b393ca33945c6423389521db4119880513de23fc75843c3820e183c1e192f309810f0e0fc82bd0b360a341aec69f17cd0a369c2876d078613242548233148609f484742339fa231920fcca2d144228ac2af9390839700340c18a1a80e729a403987cd19be220a039c10700e6297c34986cf162218ec31e8f350bce0f4c1e481e903e24aa40cc818f00fa019429180c9023101ce3918a6714d229743108073200506fe33588c31a2d060e15e93b301e73514970400d82ce003407985c3155e029c5298a6514ea12a4550859b067206fc30b861d0c3e2a640e5857315c21b5c617878b1b1218043018529219a108444488490086060c4fb41cb955e0db419c899913aa255c5569091211e361c2268569122624444248b7f10a610a442b41bf9a222aba079c167154203cc30b8a9914a6299453a800d0b360b4429393bd0bae1764674871b037e2a3c52981cb155903ce0b38a8f14ca29d42548a53001a0b4429393bd02b2175c2ec8ce9155a03cc38d81bf8dae3d4c944914311ca0b248eb40f382ce294c006852705a24ef418189f719d21c6c18091d914220e140218213058e0bac07988e5086e09a435c81f9051a08ca0bfc7110f6e19320b3c00d0b3605fc2e285c10b8615643a78167149e376c30b861d0c3e293472f8a5514ae29144da893712f2185452886f30f2e244c488884916fe0d246bb902918660d3c226885682cf170c16881bf0ae61f0c627878b04ea0d740b38be309662a9429483031a8e27ca259c6171c921f0c2cc86d70a52351c78441bf8e9e170c2e085c50bd2166c29381bf0966253c4e688dd154a2a8c13c92c1211e42443cd85670ad224445bf8853085235ac3fc883f18f512ce30b85270b3617a42e181bf05a20d7c2e0851d0fd612cc6c3852912262444352884916fe214c46886050bfe180c4a98bab06064ed25d5c34312ce1aec31d863d07a63cec1e481cd03da078c21082d500ca00ec05a813702e1254e30f861d0c2e1d3c1688a9b24b227244c6894b152e25dc1a183510852159c42b48d18d4a3ec230ac6cf08ed1566006817f0b86166c2ac8a6114e2293c6898aa48ab300340bf85c30b8217142ac8a471bb609e452b8a4505a2254c2b987c30f161e3c13a835d028e059c35d87c314ae26d449b89790a3a166430a8a51091e1bcc36b8a4d0cd61c9c46a88d1117e32045b1862b03b21bf47e18e7c92a7295428e87eb123a254a3f5c51d0b7b1f1c5d5455982fe15643e185bc8f2b1a943ae45bd97922cdc2de45998a3a3ce22acc00d02fe170c2e085c50b3617a429381bf0ab226f453c893f130229dc3b8908f06da0ce42b385691b0e244c488884910122dfc42984af095a12fc214831905aa1fd40dc87da8ab312a43ca876d100a225c47f891112ce4ae435d84771a222aac35e84b386062a7459989fa88ef1f1c34f84a518210eae15984b2837f26e449d8a6914ce0ce43b8908f06da42446c3844d12222dfc429855882ff00342cd852707561d3c3a9817f13222a2c530894f14e2293c23b83390b322a949608d871db2244c488889310a639cc272831b06320eb474480a3037e377a2ccc5d70bb230da23bc17f14e229842cd8aa30f622a2c527894f0ea61d3c61989051de6072c444889309ca119c6e7417f82fe185c3a7859b05a21fac23b8979148e24dc5258a57149a166452886f30f2e37bc34c8b3308b24b0a2ccc40b271d11de0bf85e30c2e166c16884771afe039c2cc84c914de29dc34d8b058dae39bc5dc86b28b3305fc168847701ce185c2cc8c2105a2039c77692e50d3611622ccc2d101ce1fac30b859b18420b4470d83c30396166223bc17f0c2e0b44582840b08ee4b5a582c2d101ce1a8461082d125ca3a7c70d47eb948a039c610938682ff17642eb817f0fd61ed430b8ebf07421ed430b8f5714720bd46a38a0a8fd71ed440d86171e120e8636b871b217a1eb20bfcd671a4a17642eb859b02fe291c1d08a5482ff0b442938b0502fd07565998a8883971d4c3a782d10abe4a840e58ef3120a00a444488931bae13920bfc81b1c3609e475d81d513122a344a389c513de05fc2b487ea83ab187c30e86172356157c3f58eff1de625a449381a1034607547774d678bb2175c3dd86171ace3c3425a83851cc6185c5744f0d8f763afe00a8019002e398c4674d67903633047844d258c2e297c59990529983205c25a43ab801a0eac5388a610952293c2cd8cc119eb34445524cc194e217642eb8a611516293c2548159154630de3da88dd1eae47fa5e8cbd10ef12c4e61c89fa9153005400c88a8960b148c599935d0ec512d63dd87110f590eae00682d1075612d45828c37162630849824b1394aa175c2ec87b51bb60bb45894c37949629142cd83ab14aa46a44f38c0f0a9230dc6bf8ccb0bc633046ed8483058e3642660d0ef1d9d30de4f385d70bb21ed46ed82f116273d5c5174b05801a12d445682d1160a039c5898c218a46010c352847d0bce06640c78d3c96270b4477691ad0de64ea2582c4b5160a2ccc1688b1317f7) (q (ReplayFast.packedGroup 6 0x24445bf885308521fc440f883923864a1a157c76d0ee22ac2146c2330952041c2e1859b051a0af432682af030629044b18a38855f2ac454e833f0d7a0a3e7ae877a851b08cc08385c30b8217142cd82bd051a12a40c18f5f1482424435d8476851b1f1c5219093272a1a8417a8a1484674bac08385c50b8222a42e18a690b36299c44190910f8e1c1c35d83ab044b0af49704193820e170c2e085c50b3624bc4d68a2514363acc51682790ee20db40c9861f03e6397c30a8a2b144e39ec19f908f21221e7436285670ad224443f8885310723c020c9c1070b8628b450e859b143612a425941838ee23752053c55f16ce2dfc7f68f9280e701cc0068a53030628a453a8aaf014e4afc6c38911057a1dc453284a9154228fc8c982f7142227dc02181891b8a2a620c4c1ef0582064a0c1c073001a28a45508a750306185c54c81cb057a06220e5c6d716de4e647d6864083132a8430b8a99151e294c5328aad0abe215c5c6859b120a105c4448f9323260eec55f8a10830701cc0068a2903062ab40c49375039633a43d186d7050a35ba0e5c073001a28a40c18aad0312105c9cc4193847a08e41478224831301cc0068a2903062ab40c4859b082e0af49358a3f04660bdc4fb80d30b16010c0c98af703d608f411c82c1055e08920c4c18900e6070e0068346831301cc54c8a75001a28a40c18aad21fe2a3c0e18353156a28fc17b89f7232628440e585d70bb233a43d182850312032c069858b1ea630bc472418980860b0c1608bcf11ca045421b81890a890a1629d8af70f064a520e5ca651542105c17b89f7154e26644ea89570466010c05a80d30b16072c2a4819383261e420e5c4a9098e22145b38b4117d622c472a84e5169e39449dd85f101d20f6c1ee848f092a35b420e86c107762bba0e1c07303062ab40e5807314ca29d40068a29151e166c20b82bd0b3612a45298a3f06ce202c3aa8b6d0fda464c17b8a1113ee08cc05a80d3098e162c2a485ed0f220cdc16e8043038508ce39b82c3058223948098af70f0e45ca0e5c00d00e62a845478a2914ca060c55690ff156a29d44ab89d513322a9c54c81cb22ad064e0c98d98839712a44058803030e31e45b68829116e1fa446483df1b92395472880eb01d22c746b690470d821bdc59e81d11c65060e0398a6514a629d42608a8e813b374c8174073820e166c006852703961d4c0398991151629844a789cd14e2293c5128183153e02745528d871226244448b889310a622dc73984e51d2639441d682bd147603a40fc8a95057247d20fcc61b005e1f6c3f888230676028c686409d944a166c2eb85d911ba09e49bb8a8b139a26443d88aa3260e24144848889112622dc62a8e551ca24eec2f885f3013a124c0d28db683074bcc42187bb057a33fc981407383961d4c3a781070b36003430b8073148e28645228a4d030629440fc8a570de61e5c34c939914aa4b0c80c41f9820e166c15e8a2f0786152496187b51fa5060e15e823280e7072c30b8107001a0a340c181f900e6230c54b82bd0dd64bf2039c1071afe166c03984c9057a185c14287cd1e260e845498a911b0e12f448843a190ae290417b86990eca27e20fcc107145a286c0fc80e703e61a6461084588307041c2cd85d70bb20e849bb81070bb2175c30b859b030629bc15e8a3305ea281417b882d0a4627aa0c1c40b03060af44a98a3716664ee24a9d3b710af187c30e86170ea61d3c19f855f0efa24144848889112622dc7c98b9718aa38b472a85f1013a3d3c6f6440b8c2e297c54d89c912962a242058279249d0e8649789ad143a286c51081f31d6609e42058a2b0f6a0e82205c61f0ea61d3c19f855f0efa24144848889112622dc62a8e5509ca4eec04e8e32851b041c2cd828d08164bcc03982bd10ad13262648a7690af185c14286930d9e3cd45598693203647e2142ca9b153a0a14544440b943607e420581f2851b041c2eb85d9051a0af43dd8cff1cb6215a486cf5f11a30bdc75a48578c2e4bf2146c1f319823aca0e5c1070b3600340e58a6114e2293c2548cf514c22a2c5278a71144a13049bb8aa2839700340e58a19057a28bc1468fea8787292c63a924a851b2e9429190d0846728bc5238a45149626d449b91a9020e166c39192f314aa4b0c63a89e7077a295c6bc8d83214a2934349925a839700340e5828d0ab208cc1e1874d857a039a1e1c3c30466041c2cc82bd0bc6340416384a90b3628b4510836d265e244c48b8893116e30843528e7309ca278c06f83db034a0bac2fb81fb0592123c827896f25ca0f2420e822f0c7d166615e8a26851b00340e583c30466041c1468a1d14f229cc51982f5140a0ae461093ae851b1d34559800d020e072c1198599051a215c461c6992731215e3a6800d020e072c1e182330b320a346bf85e30b364bf432692fb11861aec42b48c3921a3bea42bd23d1add1d36006810703960f0c11985990e9a0ae608385e30d3207bc1608225046a0ae41378f348e9b003408381cb078608cc2cd864d0dd7308487a90928c9b2aac3b88fff230624422ccc4a90b3628b4259c7711ba64cba146c3c30466041c2cd87cd03f20a3461085231df61d9c34c86eb23f108ce08382330f6a1cdc2eb85d90f6a12cc7ab8eb289671cdc50b82f513fa0bdc6a389e28467041c1e1859b046612cc15e8a2a8967) (ReplayFast.packedGroup 6 0x142c5d283cd020e174457082bd0baa275c10c92e505920b1c59a84370c721aec94091ad20da1bcc85080e70212280210cc50b01f613dc4ef82c907ce086401f4ae18dae0b2431c82c7086e2cd256eca01061a279a4efc2eb058e0b241c78297053e132403f49d78ba217548ef49b785da220e17a89fc908715fc57b8b871ab50f3615f83cd108626dc0c9484390860f343bb89d711060b2c8164293852608ea4a9c37d2275220e3bb839511061aec1a390130b360b144a98eec93af210c3bb87cd15f201da4a9c777209a23fc5b190aa9087275c6ff86eb12a60b3416588431d79275e03b903923ce26de37580770a1625be16582cd166a254e21b89530b161e0c79f4953985e4cdc4ed43cd879a1f341628e631253275c83947b18f9a34721e6c3cd0dae444c3d8879091cf14f46ab48df9e1e2da246bc88918710b8e09c8d9681df0b8c17b80ee91872a7451c8a9b2312208c4f848b98f7633fa03bc75700e60afc03b47818f2e1da43c048b589522c023c0c781148122b62b3840b002d064e0c98a60914b2c340324883886e277c85f8fa7247a41a2371c6e317ad210e17a88b8904712a42af8c748fb3017c0f8895e879b1b642178fa70c72277c91e83cd0a8e04fc7f0424f8dae093c32081950c791ec657b82491aae491c29ec53d066915c600c8ebc8abb311435c43ab8f320dbc1d540778aba01dc3ab857100e51e06558919d219d103661c8c4101c210323aacd4513dd157603b8755060615723b2c3dd1cd51d563ab80731a8a0c0c17682c513c91c863e68bc88ae32ccc2b1c2c520e515765998570881b15746f643c387760e963498ed487432b4c4f142b99b1a0e9488942538d8612542b189290e4d01de3ab8073057201dc12989ad12e224bc5128a1d1436288451181f3144e28b433584a91cf6169c65e83c3116639441d043c387ba0f7c49789ad112632047398bc7163a0f0a129c253081a1a948be425384a638643528be71d75094e1298e971a8a39c2129c7211be21a9412987628e431d5c039872105da0c0416289fe8e43185c45684a90e4219ac17280770eaa22cc6a28e4f0b4e1bcc76c88f907420c0c49347558cd61d5c03988bf11262d646a28e4f0b4e39cc37984a91126185c3358c81169e193c16287551bea22d4741475599020c0c46b472185721c8415c83030d4a2f9c4fa41099e66042203bc0770eae01cc3da86eb914a0b72374c2a50e510b9601c8035006e32ea16ed1d30f1501de15c875700e601dc5128a231456289c4b18a2d0ace12cc2058eb280ef0ae43ab807305ba0e541728a771546299c4ad899d13b24d5c54d8aa91562467425486170cd63b6465e83a107be0f744498c8100ee2f1c58e82c504650b7615c875700e60b74259856708163f3a16ec2b90eae01cc16e84b30c9b102c9278567859a159a205c2cb0c290b7615c82dd0eae01cc205906d0a461d8c3528e96881717b435e840b120a2b74794855f123d185604185d9065636e2205cb0b0d7a22fc0848303081628146a289ea8817157c44488bf0952102c263432b886e0caa2f6c30313ea15a629187630d4a1c822b3c71b049a48e4264c4370d7112ce2eb8179086a1c6457185470c26237c23bc3310d6911661c0905a882f0b1451843a18c2e12a43358cbd07be22cc46a89131d264f047e187fd1e0a1fc2172c3950f9a0b943b490db0abe0e8454a918925ce31dc02d43a18abe0e84538919b18e627cc6a38e9687430e8493942e5872a2a9453489a113ba39b454e8aab0abe0d2435e866b0f02241445f8889136e0b945cf440b85a62e7a1a3c61311bd0ae63ab807305720c9e3e086e91fa90b763ab841700e50ae619387230eae01cc16282b9142e26b44978a25143a286c5108a2314564dec51642b98eae01cc19382b9058a166c9b783470ed20b748538c3311fe2d8c5f782c514650b763b48723082e12a416e840b15110b76254876905b9105e162936485730c9c391875700e60ae44d6892f144a287450d8a21144628ac51690a518fa0f0e1628a1685731d5c03982b905da0b1452042b985720c0c1ae89ea85730ae419383470ed212a41e18a892312102e8c38c0f186627c448289091112224c45b8f9309ca17c41dd869f0a464e8a1e1c4a90ed21c8c3ab807305bb0f0c54590fd1866241447f88891e4a2d8c5cd8b0317860dc416e43c387420eb617683ab858a28da1d0c5a70abe12a43b48c33120a23fc484888911263c945b188b7170a2c0c9e085f1258a17ca15cc3270eae01cc16282b90a922c6480982cb11cd0d1e181835d13f50c9e3ab8073261a1eec1938bf50bb23acc1de881a848b10d496f824485bb169c2af84a900b624144848889112622dc6e48f93172e38b46fa87d91fbd0ae652c8a5d14ce28c45348c7d17fe016a146d27314dd08ce93d8a408327220c534409b8136286404e81070b864bac5278a550fd649c204dc09b013b147448e409b832608cc04d92eb1545026e5308a95020e170c552877114e212a42e285c111ba27344a789910b36423c84885490ace15a435d86bd0d921fc454f931b185e01fc15e809b005e0272119c19325d6041c2e185c10b8a166c1198a7914ee29bc89f909124e61aec3e3870707560af49764233820e170c15782330b36149c254828d0c2e2a6c54e89c912960cfc847909106da361c2b385691226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e430b866b12ce241448488bf116e18ac8ad85f2973b4e9c94f4b8992462f6403f4b51a4a627ca595ce3519851e5628b8794964b1a645a84b1d8bae2e2248fc7171f951c7638a903c8dd710dc83d42e38e2e1ae2083c09b020e0b8c2ec83831a690b8e04d868d020e0b8c2eb82cb0dd6159c00a46eb820e0b8c2eb809b0ace006401f43f18e3e01fc1f4865e85c7041c04d891f163a0fc4171809b0d021bac58e809b020e247c38e890d8e26231a38ec10701361c74040890d19ba41a258ec09b020e247c09f9234923f0e0486243f187e2005c4d3809a87e3041c04d803f07e2239c862801887e31c741f8865e8dd7041c1e6d37901350c9e3b48c890f2d0b8e4d38016820f0b2c04d810705c61a1c19483270b360afc3808c1b07b61bac2e285d5059a00fc21b8ecf0d62152435d82c5079a29e47368a2d156213946a8891e879b0f343b4938896270dbc52043cd879a244c488889316fe25bc3bc8244879b2c4c5bf8bef07992c4e4488bef12df28cc58684e48dd72cac87c4329890e122c32f42e385960b8c1668b13020e0ca409e819b00fa1d2c5ce432981360b340838329163a1bac2f3875b12dd0ca601f8c0106ae1f0c2b983b7189e0ca42a246598d1a239a171c2cb01360afc5898b250cd21a3c3408c4105c630dc166807d086e3b3c1a386b1032a19644914c37802a006461b4c4181362c94340868f0cd20afc589810718820b8e38b824d0d7210dc1714c418b8a240400a8c379d66231c8a58fcf16e2008437887691eca346a600c5e7229a0d5a592d39f01362c4c08385c506ae2c94595c717049a1ae4166843700812c962e28901002a00fa14cc29505321982589c09b134e026c08384870916197c04382c51ed12bde5348b1314f12b663e386871f61210e12486d50d65041e04d868d199a041a29eca2314720bc44f841078596041a122c2ed1455041e29e810701361a1c1228842934f10d438a8b2e8a7b026c346853d273d0f36520827d0799210e04d88e7027a210a473c35700f62cac33048438136151c21b82cd007d14f608382cb059a0b1419785410afe0cb429e90e700fa3dc2083c107059a026c34388430e16197c1f888e690870b2c04d8687108500fe01f80410cc9210e16688430e022bf44b2813916e924361f88ad8918709f4811403d8032005c01e48c194be230c54441079182041c04d890d1ad21d2c1a3490d91822c6480988e785960202460c609020e026c46083470d1a210e166832b1f6e006400b804110852306166809b0656404c346884305960102421d1550f951d761f490d88c1318243a5c57d22262bdc2bf858b0492239a308c407047518268068b250dbe1e4229ec58b13b50d5e3328f1f0cbd06fe38a89a6820f026c3408107273d06be33084890cc9041e04d8681035e093c37586d71cde041c3c3890f0a7a1ada0d7c843020f1b5c760863b07a6444a04dc09b00ee170c083874b0f7a1eac37881af0a3a1d7434c86a50d3e1c641c18381239215c400c924f002a23747e78b710042185c35e81be83ef1f1c3509394813701dc04d85bf020e16fc84b82cb07ce0b34020409b80ee1d5c04d80770a3a16f415f81f685c70b3491c41f785c60b140fb807706ae41c411941f783ee020c04382c505c601dc30882330c1247e48cc836f121a166c460490d846647e41b7920724121af44b18c1106922892460c24d0ed20b341659291086e404c4ed86b90a921aec37890788c1314743528043272a3f9c3048fee8c232c7403b42bb8c2e230466941f7858a0b8c03b8b1d046624348fc919906de0aec61b8e99059a0b2c24e85c10ed24a440fb83e520263594308854916f21bc412482770f321aec60043578a3a1f0c2b9878f06ae444c2508f2c85c71a644868c41166601dc16282e2921b249403b42e3986e0b8c4864c4185960b3471483c900fd0b8e2e0843505c615d45a08b78986f17141954c21866e30463b4879b17fe353a5e7c7c719fd2eae34987c727292db65218b55945a0bc44fd4b4f9ebe059e17a8b708137059c04d4b418492365c35b4b1d8f861baa586d3391465150e3b49078851b0a3453842e3a0262c647f082e30a85184621b901316f2014c6ab445b8c7e09cc31d4233948608cc51d432ba4860b760418085065506be3e18573189e0b741ab911308b62c9c308860b24aa14840d7407780ee04242e981070a163f2427a83eb161a159c56d4b0d810a102a585c0850c292c065128a2d1456427c511429d853a1ae2577c94b131a27243ff403d808200f427d4ae1871e4b324efc2b3042608ea4ebc55f2686069463148fd8d422ff2084c1090d3e321403b44a7a0d213d43698efc891b3b4450b4431856608ea1e6ca411866285a084c9df086242044ef8109091a10c403b83cd020e17542cd92ff11fa43743b8836d25fa32e41ed850b094e13da22bc421083e115c04c48fd941a0c344f9448d9ae601da218c9df02123bec03b850f13be04241e681070b362ccc841876325fe275c4898c81117e4c0c160848c840310c452f8201209d123697e88fd0c2e12324efcacb00ed275e82b8dad24ea1e7a2e8c2f713f513be1768a1a891b0f6c27b80f5007a221c491410980ee042428784ef079a0af424641098212472a277c1090f9a01dc1e681070baa174468e8e990426277c2778760843301e489d410980ee) (ReplayFast.packedGroup 6 0x2641dd83d5078e09a401185fb156a17642eb8ddf0e3601fc7a982c70d76116c5624195961602641e382690bae174c28c819504e7318c01d8043058e47c20cac09907a216340328b0b07760f541e38269004617ec0ca84150d4e1aec139826f158a20ac1639310958b2a9c5148a5315322ab4550927f20dd20ae55a845b8eb223b45bf8dd508b649322fdcab50bb2175c2b388ad0c9a33a446e82f39f9e008435e845a80472c2c04c83c704d20f5455a85d90bae0eec2bc82f3004625442fd84d9082620ac38d8293169d17ee73c929f16a21e4435d85fa90570f1c1ea83bb10552546163904290572ad455b8aa714522a6455088e51ea61aec3c4d185117a41ba011cb0b01320bcc1ea83c704d22ad41dd819508221aec4158023253e2d442fdcd8508b72c7c3ac42f38af20f1c13485d90bae174c28c858d0b161e2c0ca87a318c63d4c01d42698bb2175c38987cb197225941fe8c268133026416180991c860bcc3c48cc10af243cc2a48b0b057e02cc111845b0bf609a44a886f118822ad41ed82bd158a2a9c5298a99155a2a843b687e58d7a185c3f28778958b1d6447688f316fe23245624c419246486a562c977158a193c30b91fa958b2a5454f86bd1a4925de54d8bcd15452546879930b243517ee04186eb1c91044e2fd8bca81330bcc3c48e03198243cc04c85770166116c58582f30f12330455a8099022615e470185770a920b244bb45778bd6102c00a41138a322b1204cc2f30f1233048798099022602cc22d878905e6026408982231616330470185790a922ad413485770de225441ed892300fa0b1c4bbd1f70eb223b45bf82ffa3de4a2c4bb89e705fe28ba4a8cab512a21d6454c8aad154248dc30b87e492a323b44798b7f119237543278617152e29344bb8a9a8aef2c2c3c4857905e6338a192c75911da2dfc7c291ee84d33a7400b8fcf1bb6006488c924e82272c2c17987891c0617ac456840b1d6a31041858e9c81330bcc3c48e03198215e42bb90f31616146426d8e190166432411180990226419c4a84223810a10d483d4113956a02cc04c8fe70832044c02183db07ee007c21b837b044609a417586f1064a1d6447688f316fe23246ea906b249938662f588ad08163862701c5791616380638d8ce292a302cc28c84db0832108c06681130dd613d41fb478985e62b9480985410f124cfc81a8bd911c6254490d874092a32c2c09e8e011d39238e041856702811e2670d82f38bae176447182f30f1214ec4a88e0316822e7403c8017002a01047c48e5a92a343cc2bd89511b2e393438d93929c071e247018b0b11c6377c71a8e63a3b22adc5144ddf8bb2175c6ef4e038aee146426d80cd1c062d0638d80568f130bcc4718789168240d45ec84dd24c610dc217806523ca396e2ec85d716162ad47248ce91f9e1d644768b7f26953926160807e9c6b1f447ab406180c2017c4ae86ef086e487a5a0c5d90bae2c2c26a85191682377e6ef8ce8996b1a7488e4b4185e61374931843709aa146458580ad12e701fc16392048f131c4c65c82f30e26135426e9263015a10dc03f81c912e50bce47185d90bae174c2cd8b0b0ace15c44568ce9173a01e47e78015227e01040108f8911ba2b044758beb05e615242bd90f30aee14ec3c48b410a32193475a8cb50ea23192179c567115a15c41798c41267e0bfc75a42f38ace0bca471cb0b0af2330c7b3851911c6498c21b842f1c6a40d42c590269c6b4814011c2c7015a008a70dcd211e05386600c87889c0717642eb8b9d002e1e22700ceb505fe15c26c4c3b71b11112622484430be137d63488fca9bab37545514df187d20ee26f6c40b1d39091e42182469bbf3acc1858eb49bab2a7c5128a4f20ba2a526a7c5671a9d23862b388ad11c20bce17985709b73404c29f8541085e04d457e91509b6f0e1c55b4d8d8276151a6b3c2db192e1aec2a486b1202615042179150906f20dc9a84d6585f228ea6adc2c7156d353e17c85709a4f15e436f930e9a4b293c8de8aa29a271ff470141878c3a061a688c6b504c61d1a686c8dd05f23d5c51d48e38af217642b388e305962e740114d01856a07ac11e4cf5988e2c7e58f90f699bf0ad411e82730e8d334e1c2915c99831c4c3d58b0b0af21f4231ac635032910163dc8404997b1edc99d4cb98bae17644634c89842a45b2585c945161531ce3dd8e008e131c245944615944a288c335861498c73cec22b4b0b98de1ef458582bd058e145c3b18c630bae17643d387a303624b346398c77078e0b2403f4c778592457a639cc73078e105403f80cd023d31ce02b84d498c70b140594615943207cc8c68a2284270b841bf8567059605e430a41058bae17643d392cd04260bac1648104973b175c2ec80189617145c5ce8c6f0f761ef42b382cb1616318c2f58571002a006458e804108ae1a944db4c638806313e819899a988b22fc5cf4c419616159c75985eb8bae1c642f54b1d802a006401d41b18362059487848e18ace36e44708eb3027e2c7230ac6150ae130de33c8ffa973b2e740598cce8527086478f82929803469c1c4807b1e8d2e765ce84030a362e949774ac5819a136a201c51b1fd2035c201851b158a06543b14b9d98de1ef43dd87b50b361e8c5ce80571dad2e769c293a5173a332c28b8cf11802279417a903313c1300617b81a51476)) (q (ReplayFast.packedGroup 6 0x28fc17a8a1104db1a4448f426997d629d451f84e507b649f4121c2f5142107d638d81f50eb219a448f82990cc236d417c86b9043e086c21b91a483eb090c4758beb0046174c2cd81f5070a0a6c7c483db04c70be44b741f58ba61c6c63581f505f228cc10f86610d220af470241f591d62fac38d859b1dbe0f6c7c48ecb24fa0a5487386b300be1b5c3c281f505f9090e0118a63004609a43ac826307b6090c1c2823684d319a433e891f1405098e38d8ecb23a9090e2cd88eb17d6008c2e98a5909d6037c11b82bd22ba379211bc02323a908c618882f903be08342608a0113ce0184517420d942627e40308a4083bf28244f78061146d050618882f9061e27cc51d8061141903f62af8e5127763fd2055c8ed11d62dfc5f58edf2405008e01180ab0b861efc12140ab841a43cc01187030af62bf472b930b01fa48c407e80230e062c2c055820d21e615ec57e82371cae050474e8b1d061e34045b840fd841a43cc01187030af62bf472b930b028203f4585823103be01f413487b3031a0e1c83e8263262d09a66db87b284c71464066811883bf2c2c01180ab0282083438190f30af62bf40ef8237893e10d4688423180461c0c123420d81fa008c3818db902822b94106933f1d6a2c2c1888e9c841b2b94585814101fa008c3818db903bf404474e4141804608c40a0857b03bd050607e80230e06159c0418231202615048d981410e82136410681371c9105060a080fd2026008c0418b0b04c64c5a0a0c02301fa404c38190e10106098c892413b8106021c4738d3481fb17642eb8b0b01fa04ec6748adb002e2c741888eb501ae14640d881168277008c0a080fd1616008c05582c102760f1c916420d95fa01941588d9e82770b042b385d309ba2f645c4926307e2362207ec023027603f40a0d0f30a7636a209dcb0b0bb2175c13440fd80462c2c05582310e0608dc136858d00461c0c1188b0b015608dc1368f57197a04ec1af80fd078e17640d9814100fe489467b82b3041a103c11d426d95fa01941588744846f1e9c0118cbd02760d7c07e83c70bb2175c3818b0b046e098c0d9827304da05044729117262636fa139c5d9004603f41e38263036632f409d835f04da05046ad807e84db008c11881de84c743ec2c6933d00fd08de118873d05624c6c032807f0b1a06cc0a0413b81fa0f1c2ec85d71616008c47087e681fb17642eb8b0b004602ac38180fd027615ec87984150a762bf46d486b519d201e458e8bb904c608dc7c1413b961617642eb813b04d34044674413b804608c409d81df95fa4a720a0c1371d7104ee69080fd1616137493180cf086e25ca07ec5d90bae2c2c0118d4f0fcd036e28c8e0681571a2402a4099843e3062030c04313bd015e15982a08047008c2e18b730a22015c055880680af008c2e1856f16e6404c02b90d724360afc8d940578046170c5b98de1080a15bc572901300ae2c2c03083bb013201f485d8d350046170c202856f15ca102c5858de11ab609ca04cc079002e01047c482f280c324f4011405781061c6c03088e28047008c1618099004603f409d83c707a2015c0a080db07aa0eec585921b156a3a7460a910082770f1c72440fd80460b0c2ec85d7004602641e883c707aa0eec5858269156a015c07e929b19d103f604c83c71c92008a02bc5791f8e409a011c05700462c2c0ef813b216613fc27a80fd1c02005209dc02305920bfc585809900ae036c1dd83d503be008c136827301662ad41898719002a04ec2a08549099e318c6d8804306490c4e0ef8b0b00ae338a17fcb0b03be015c700426d8ace15da06dccc11a6a1c4c57290bb01b5077e02b802300362c2c2bc8af321f635c438d90e1240906560218fe6820b19ec50740db80f6239c1fe866680af175c01185d9002a2c2c0828e3501320eec1ea85d70046176400a8567020a2c2c0ca8057156a09cc9d2845b0a7a1af48f340578bae176400a871b00ae02b406d84d8832b175c01185d9002a1c6c02b90fa820b008c585857921f6481458580230af243ec98b8db50046175c2ec80150ba615e487d81051ead036e1fd84110cbd008e01180db028317ac11140db961602641ea8023032a0f441e383bb028209b4205807d058e193402f827305fe036c0ef42ff81320f1c136807d058e102c01181951616146483385fa84e72a9c54c8aad0d7a2b120efc3d10c9a02cc1ea8ab507761d6447688f3117a2dfc4648dd504e61bc435381fb05fe0c4c2a481df082613620efc1df04711a9e82391fa8c9b4a9c66345fb81661464631804323e109ce72b86bb21ee288c5268d67153509b61398141161602641ea8023032a2ad41e383bb04da0bcc00b82c7222e1c6c35986bb08b62b12179cab524c109ce0a0802301320f1c585851904e64944700801684e7026428c8b0b07aa05040118195078e0eec13680b304e509b655a8567115a193446e82f31d3905065858099004606541e883c70af215040a0813d026a01f405980650b160b1c3c8826d04e207242fd8235133517ee2bc854123b2441a0a0c0230af2150404c819507a20f1c1ea83bb161605042c681610f221aec55a895108b62a9c5148a990f122a8222dc75911da22f429e90f726e105060328d27028106561e38cc11a6a1c4c57290bb11ce0ff43e54023832a008a20ac5d90bae2d0400b40239616) (q (ReplayFast.packedGroup 6 0xdec22c80b307ee2c141038055016602ac7ac85471936008c208931888b3015420c820706f60be422c8661156e4c6410891a488b31a4498c441980aa1eca103c0ab00aa008c10383171bda1c6421a8ae30a8e184c09c88a4862f0ae418b8e9c840f02ac02a820708030b841bf8179065615c2103c20700aa100438c87a919c51006200838308ed1006103805501171ecc04587ae840f02ac02a82c50572081c89f83178706182215cc71908b61eaa103c0550802081c15c87a50c11081e20087190de2116402a8c9b0156106455a8759020623b447988eb11922fac02a87770156106418a87930a4e129c195876516ce2e5c25489c71ebe005400c8017249e041418b889b0c2e411c1038ad715a2209c7c044a786562372200c05508021eac23b845b886a116a23bc0ab2525116e571900d0f06092435a445981560154011845b0e32116445482dd059601f43a58b1888b70154055802308021ecc3d588a9086a2b8c2a3878308ed106669a871307061eac4638435134e135c2ae441582620c72207c043227504161ef8104880b3a0c5cb87290e4e3d3c722440187061eca14dc207208d09e610b916c848700e401a8f8f130104162d28ede820700e401a8c69130102be0578aa7020a2a5a057c9a31e3a2842055c055004602ac04d868d027502ae055805502060e140578023015629945478aad0abe015412181030702294c5c688ff10a20cfc3b6829f19c629d43d58365010628fc18d82f7024227dc2a0837b08b6205c61180b3232628442868043094e108c39d931a82071ebc3d987110fa102ae02a8263048602bc53a871b1a5202ac36b90bc8157090c0578a7500aa020c13c80ab020509e602a8279015e090c53a8567147e10040598023053613d4132844f06c2108c8c98a1100862eba14dc56700aa02bc1218a75080202cc38d8d2905220a6c308926a88031c6c694829b1b2502be20c871b04860154870910d1a52205c3d5845b1aca0fc44768b7f00aa159c202871b21c21064121910d1a521eac22d80b30522020c20a84b512ce1aec98d8747081e10040578cd50a8112d638d90e126a1105602a841488b704ec39c90bc8833015438d8ce3080b01542b384050156103a202c0550e36438420244158e364384933441186c2113c1348525083102ae38d87b30f560a5c05590bc881f020c375807e880b0b0455b43fd808606221f8cc47268d0c964af81ed00c90c5e2d48f6086270be44d8424380461384121856700aa02cc039871b21c2020c17c87b3061e44944ff82ff80863002158c2ed136109e63888b2084d3113c8b542638e364382121c055218a098c38f8385147e37d412142638e3e0e146fa931884630cec57840aba1ce1e0c8d040558046175c2ec8055173a01e400a8017008202ac7c4809a843f1a041ab420d90ae1302055c05519d2175c2ec80ab03bf0c1406ec2bd1d6502ae2eb85d92525015602a80ab0046026c38d821f0d1a1982055c0550046026c0bf85d325da0834011859b0ba6175c2ec82790ace015404d80ab096a31ac3da81df01ba008c04d817f1566157c5c689051212222444988b71f2617c41dd848f1dc243a207ec03519c103765258979136a294452392c304620f6c76f889111262d9c5bf88b301ba03f2118c68d06ad083602a8023013605fc0558c6b0f6a47e20efc0550046026c0bf8a0303be0af46f141df8046015404d92e102ff1a3c48f40ab8046026c2ec85d70cb102664e78ede80ab008c2e9809902fe166c2eb85d90ace01cc189805504c602ac0a0c3050ab102ae01185d3013205fc2cd85d70bb2159c039831300aa09a413182e104f2050405582b10eb219d418881df041a215c11842b18046166c2e98567013201cc0bf85d70bb20c4c02a826304d223ac5f58e55070a0af417f40ab81561d6462383050cea293450c8a010d9e3cd2055ca4b25860c444da897911da23ac47a80ab16ce2fac45b83df18aa39549dd82b084d3008c2cd85d30ace01cc0fa8263a3aa44349338d6504c609a43ac86750c8e08c2134c8ed16fe09a2131c0ab1dbe1d6418888910cea0be45bf826304190c4e13c87d11eae34348ea83130ce22b0a189c75911da23d40558b6716fe22dc01c920307be23e407e826985f22904131c27d171903f65cb8a4b14a229549618e511f264eec2f884491dde03f4362927682ff05fc2b385d300460264039871b0bb2175c1318669156a1b5c9cc8f532512450c03f82c9156d098e134809904c60af4011859b0ace174c039910b070a1d644758beb1caa0bfe06f82f3a2ba36d2142c6d71cde18d4320426384c60f6c01185d30ace01cc3ac88ed117a1c6c6b282f9156e1cdc0e58285147235bc30b86bb0c560eec49182b385824692158ce9519c1098e011859b0ba6159c039875911d62fac13142698ace174c011809900e6008c8ea81f5857a4b4a04cc0230ba6159c2cd81f502fe0ac45478a7514ca294c55684a90abe2e3447f809904d10ac615983db02fe360438d85670ba6166c01182b101561d6433482f90cc2087c55d42b38e36363a158cd81004609ce1878a0283eb008c2e985670bb2175c2cd81f50fa231ac14d88e7217a3e2433486bb07b609cc3ac8a7514ca294c55684a909ca0cfc6a8927684e723b40558b7f14ce09b64b38a4483eb07d4139826d062d0a860cf811884e7) (ReplayFast.packedGroup 6 0x1c640fa81410f65003603980a300aa170c64e803d14ea008c53287ab0f5e1c6c3818e9d07060e1c11b8a530166003451f8aad145202ec93540a380e6015405180230b8602a407a8101038502a60398a3f01523a74094839101f22eba094c0550f7e01cc3dc80a3155a04a493585c3016602a474e8a53147e008c5328a75001a28a405d87b31eb241f40c682f713ee150453a87b9155a15243038b8d0232241405a888918a902ee0b9833f0eda2a9c378813b15322ad494280ba827742c479a40bb95421db455389d51332255c54c8ab50d7a02ea094c07300aa028c51f871305ea28442e18d3506f61a44330821105da25941618a28815301cc02a80a3147e170c041871b0f660bd450880a9016628fc17b82ff13ed02a6039805505ea28442e186910275028e03985671bd901ce02a85c301522e4405480a3025201542e18f5700e61eac3818206825301542e18b771585028e05480a3007b01542e18d5f03fe00f40cb837e814709940d3826900aa170c64e80b30046149c0948f5700e606d405188dc84d301542e18836834f01542e185670802069a132c0550b861cdc13487af202208de02a85731ea225348dd4213861e283a0bcc49d1a6d02a6054808703ea02140bc8141871207d402a85c3028205e20fac4350e3201542e18b2f23fa151c98590ea815301543df80a903ea0c142cc42078032476a0fac0a903ea040602a85c304c60e44080803c83eb01542e180a9042603d405981b5040e08dc051c67103ea040c02a85e90f26149c182830f0ab219c419f876d09521d6447688eb16fe225c5f589672052185c35d80a3139226a479a89ac81472dfc1a28b670eda12a45cb80a3041107d601181f4846f01542e180f5046d081e02a87b9057a4c820dac2e1060a0ae207acd35070a06d2054c0550f7e02a456180550f72069c2e180b30046149c094839104ca10dc17c820715b61c6c694807b05222aec55b9125047608d407a81e100750e4602a837f8a0a2ec2094c5e90f264d4417c8a33145e28ec4ba8933136228c4586876d067e2b0447688eb16fe2fac1a282092052028e4538839103e214c44b861d0c3e1f5475080a31d1204a49aa40a980aa1efc56180550f72069c2e18d3506ca1c4c9a882f9145e02a425e88ec81531d643348677027602a21a3c6851e69069e2b3840b252505260ba8149034d0cc62478cd6862f0bc450c411f86fe1eba054c2f91ebe2adc8929319147206ac021851f19460b0408e811f079202a215cd39d14310a6e3618f6284d301542e18f51053e1eba0ffd2231abd02ae19f8a1880e7176467740558046015405580730136041c69a871306f609a4707829b036a41f40ff917909ea143c494429b80460fb404d41ff80e609a4011809b0d021c4c7078661015607fc11081c10c7e0fec3b141ff804601cc04d871304d2041c02a8d3506f602ac1c486810cc207fc6a2821100fa42ec16186132762307c35986bb276612a48f3829b20e2230a14dc889120a259c9b54269804601cc08380ab00aa026c69a871303fe1c2413483890d1a198414d9228854f32dc4cd429b8c260d1c97b4269836a10d46b490070e39088e347875e83ff008c039809b00aa33220efc82909d101ce0ff807303be10d411141df83fe077c03980ab00aa3a7414d8b5d21be03e421b826885373a7404583e704d327dc90e91ae83ff077c055805503fe09a415c8dec84d307fc0ef80730156008c6f68719086a2e2c0bc84b3165e04e409f8331053623920ffc1df0156015418b41df80e601540ff8269054e0e440ef8ce2854f09a40ff8055054e0ae638c8b1119c50ace33f865e854f09a40ff807300461c6421a8b8b02f212cc5978139027e0cc4040829b95fa2bb2134c1ff00e6015421a82b904470fac86f41ff80e60154055803d03fe04045ae83e7241d081e07c912483ff015403980ab007a4494045c0f91ced00f600a803c80e7008c103808b00e61c4c0ff843509ae1ae460f83ed0ccd07fe10380550046022c03980ab036a34d474e837b243a47da045c20700aa022c0bc837b23e607fa0efc4350e32088c2a381371671041605a8d428117015405581ff020a022c1c381de84130d141538fdc83ff0414103805501160dec55b82f90565072e37b829a830b071c1104105820a1c6402a82070f66469c0a0c37b23e504160828141221a041602a8c9b040e02ac08281b5016607fc36b81cb1cde0b2431d83c9265a061433886750042078c5074185804606d40e580b31cde4b4c36b863b07a60eec8158549030907fe02a8c9b015604140da8ab50412081c0ff86f10166103c20883f7241e02ac02a8023002a005c58e826920f510463ac88f3119212a40da845907b60af489e864e881f015405581b5046f0af499642098046015464d80ab020a06d455a875911e6232410381ff0de222a45308a5f070e411c0fd920f086e4db20ffc055015606d40598c9b00461ecc1bd91b9070e0fdc00a907b160a2c7413441b59a6a1c4c1c388c6820b081c20c8713020a072c55b410580aa326c20c8713156a02ac10382370eb223ac5f588f3119202cc37882f9146e28ec7af8a39020a411c30b81fb0c9e0f6c0da81ff13fe103c89241b580aa12a422c81731362040c4008835061e008c4ff8209082206d46c6807c88b3404c65789228833081c05580550832)))) (q (q (ReplayFast.packedGroup 6 0xec10c869b0d1e4a4206ed3090ae201e601989c70a3a00cc7cf89c680833e8c2d88e20806700cc020890d11b901062f48055002e006400a80410076037403c845681bb062c03cc033001a270c00b8019002a145c47b854b0a463ad403c913f0b3a12c463a80dc8317006400b80150d32233c30b8669031600cc00685e900aa087c58788e8843f006400b8015119e270c0108041007625fc3b58f651a32347c7fd418b806600344e180790bd2069c00b801500320154010804100761bc466e8fcf12fe1dac0c584570cd21a6435288cf1eca2dc430b8d3b1ff6241c1dd8ca90662106a0c5c033001a006400b80150bd225fc03c913f1386167425885230a2e3ad447b882301bb303c06e4033802e005400c80550042452c20688dd0de601e42f481a72296005400b801900aa103410f88dd227e169c0108041007600cc3cb86690cd6244c22b924f117e2224449852303160b6475a8c651ebd1036346803e806701e489f914b0b4e17a40d38645043e1e5c48988bf05b2320401942d980f244fc02a801700320054020803b0ea612a425888f71142145c22b8699119e3a644438cc2843f006400b80150ed21dbc3b888e9114222ac04d85791a4e44a2019c079227e1d942d3879712262444444889309ce00cc44b418b857a3acc2f48055002e006400a804100761a6459984571d6a145c47b809b1e82270a019c5e900f244fc02a801700320054020803b10b200cc30b861f249e1a6422b85230a2e3ad447b8c65081a037203cc50b0032005400b8b3480ab006400b801500aa161c03c4055802e006400a80410076159c34f85771ebe069c10f8517083e015445081b10316006400b801500762b6c26982d911a1062e2a084d923660afc81840558032005c00a821f0d3e00ec02085170ace271c891914b0842123c89f85d30aee3d7c6098913122e224c45b805520c23f0475a88e90a92062c3e08fd52465087e2bb8f5f227e087c29188d0843f005c00c801511ee010401d8567138e1a7c2bb8f5f1f9a108410f848f0136336c4e1914b0a962ef460940798d3e005c00c8015008200ec2b38adb00f22d0c285809b09f2336c2f245d38aee3d7c6a288d08b871f1c28987668b33167463a458d895631fc6094577857a3acc2bb881a8b0f140459a45678a3a159a2bbc3bd0ae30b1457045678d3e3cf22aec019002e005417c830501bb037447845598ede16c43798cab0f2d14f634a8ed48a63109c298453b8d3e2ff2292c7610ec61a843e644f18a0a2ea226bca690abe2ac20ccc4f103320d5a238c76f08e21e5a018c0311c1d081e244842080b3014c0b7864108ba0ed402c806482ab270400689dc80132dfc5b3876b09563df43bc84c504c2055422587f100a221ac4668009040e225a004c009204111be3b58009013e44ac3fb846f084d133e2d3859d1486003451a44c19476290c37985a10ede1e5a25ec513100d0fae1818a1687231684847433d91fe2d8c6c1422d872208b2118c33d04610e4634383ea845b32dc9cd8ad918e608b41c885a709673e544fd4391996e4dfa153cab10b422a12116c22d18e60e44153850b14f10a9e153822d18860e4425984bd057e423c52344bd8a1608b225ac9f119ca4842259c50b14ed0e4665b8390894f417c448439183d2310c4a28c73054e2b64253916903d22b641538c7318862514253926509c20af45868a4313ca1da41c844a789c20b8446093810966129c4fd882314d1129e1708769094e0bdc4d98c7d111227a44888f930952188c44b44b389c22a4c4f78f29071234e45f744a79166244c2f98c7d034a2792153c2bd054d11de1868a1288b70c344f7445993da0c3450344199b3a2ac2208ca6d14ee153c53543eb98360fcc1f542a7996e0a9a13ec27d14810a9e1538c4315b21044520903304f9104656c82a719e2310c17b89f90abe40cc4f4440f96c6304a205ca3508030bdc4f643eb8d0e45e460d43cd90c614bc3808ec8874b32dc4f74391834a17cc4578b63072229e45f78a328723069408685f3115e2d8c4588b7f116622244608c7512ea24cc4d88a31148629045cd8dc91e963e745e1438994da12a452e437f8b4e2f0c17fcb4d1dbd0ae62d88ede856739b4006819c853b3f8c520419d86fe067452c42919bf23c4c93a421d86de28d20f4c21d03d2392a10ec687053a007410e829d05fe1a1c159829105710dfe0ce88ee86f727ac5698a6c85ff0ecc1d242b992920aca14ec687058600fa10fc2b30e16087a148ccff0e663cd2146c80f15624d5c3cb42698f1a1e3c36f8b3084cb1afc81f42298f862cda0dbcb3d0e5206dc12c82291e6d08de46c8a851522152c5334207805e1b2a0ffcc1f053907d60cc81a683e31f8c43984a91caa1394670800907c507861f483c9083907260328b8717ad070e5338a77150a152c60241af8cda311c5b08bca834f178400685e682a300340a84173833a05cc263419d895612a453541018b3a04020b9c8d90a962a120a0c28d14f104ee0f0820f0471042e00e810a82531a0c31d410191da23ac47a8b6717d622dc62e8faf0be20eec7d240f58f861e343c580bb8b0e3662054cf6f0135028e6c18bff25b501ce0e481af0cc21c5c3548ecf002d01562588f6c807b1e8c3d2819c8047365c32081f103d243542298064801b008c02a83cd00aa170c0068085010e) (q (ReplayFast.packedGroup 6 0x92c17141258436005a04ccde10131036621b83cf01b10266367800d015a1b6c5bc89491b2e049403e9013086e24042cd85bf0a8a07fc38b816105fa0f6c16782bd04f219846df92270cd2026491f42fd924618d433142cf929210dc171800d1b2e0f6c1d982cf19460bf45578a5314ca29d451f82ff1a290bf614c863705f90b3e4a482ce86bf0d7c55641258db62de49588d97026e02b42a286a9026e2de42a085c502490d7e5148aaf14a628fc1ba83431821049600c82c919124a0a056c6db16f225246cb86d7024a006c09b854107ae026c1618df7015a18141af8170824b1b6c5bc812500fa404c21b890107ae026c340829905c504962c982c10249164e36d8b790db2164c25e809b0d0201ca092c6db16f2365c2a292b1024a1aa400c82c70436026c87289288437086c85b4949929225bc08349499b2e04e436d894916f225924a4c00d1292166c35d897312de25fc5478aaf14ca41343b488ff16c60b140068aaf1f161e6a4bfc2bf058a2ada4b7cd9702721b6c4b74973857e1b5c991496fa1e625962a28959886e0b324a8ca4105f22ab24a6c2f9099d25266cb813912832dd4166493d89522e6a166c2cb059906fe0df8018921b13842f4859d121a465a49cc0d50af61362486c00d150123de77a89128ad323dc2b48a2691ef0af46a292fe91e309a41aa802d16621e2a1adc35b133d23be2878ac911d30b24163914c91cb066c473408981ae0222471c5170cb523861b78a2c899f28dc2678a3291bb146c7b7419983322efa468c3f30cbd233e1c180188bef17dc64a8c64919b17243d548c791b2405c61940ab944e02ac4fe92e91445230e362834b1271206e40d88578606215a460c52913cd22b61818a1e9157261c95048a993f22da453348a78e321c6c00c48a19a5a1ed4259489b93e629fc5458e1f144922361088b4a90f331ac3898c9d0336069c1988d95090e314242cc0e71401215e18689fc9037278418089e28023004422f881a906f29fc2558a60906b29f42558a5e905728cc2588a348b1b152c2c6482786da292240dcfb50b9e3e62388c019034e1c44594481783361eb2403ca710b6229fa3f3c95914f90666285868d07de3b6c24581988dc71a5437145fb88ca383207ac7c301ea17ec13a840c8f97418c7ab8ceb00311ea650e8dc30b4e0034516426f83de0d1c11e826f0f511f060698eaa8f5307bc4a047a59fb214ba3d1c78b1c461e323c7c2c10ddb0b0c03e40238dda0d641ad8b8700451bb63dc86ec80472bfc575400f993e1b5c7e98b53001e05bc01146ed8f1a1e3c3768afe8b9f17342e7479f8916069a0c4c69b031220b4209c4130c7d1e263478bfc88bb2c9c22e80548b9f173c00c42cd859a01f20efc1df10151d4e28b90c88e97217c24286b28cb71d8c3b0869f0f99007e00f801b1a5e196c31e47458e0a1c1c00c4641968e19023a0c7c30f151cf678a87788e771a4439bc75f0ec614743e6471f8cd61bd496787268e1b287c5168a17143a286c2d8855513651c2695d8aae8dbf1acc24286b688ab1acc35c8455087113a627284e90b3a263a353c68d190912ce35284b3199e29a2259c4bb09661a9c04d8cb71dd91a9e56586a509663ecc6d586a68967351425946a789761b7c04d86a51f66351435344578a46010c35291b11a7a0074832808507ee115a353ca871526152c25d86a68dbf32dc7768cb70965163e30b84ab0ede20222b1c6170de6385a0dbc66b03b21b040db40bb9fa602ec20643ad95960eb220bc30313d90eb6083858f17921ed43e082bf0a9236ac0ce8d45245e158c1d68a5d14b227a463a8416875b36ac36583ad0e120c5436f8913111230e438689f48dbf3e6c1b782c50dbd1c7637984d08e1b1dbc76c89131222245c444889310c622dc62e8b03167e1fdc2978e93277617c4097846510f11c2e50e8709981e27aa375d00118251b7e51a8a1713ca12ac60746cb943e29ec60789ec8d4f2a1c255922e87af144c1eb84d91d0e19fe067807c8cf7404c58c807c851b0a345514659a02e42e2326c54f1e2a34ea311ca371a2a292a309c7bf21590a4e89d8083052518461ea8cb48c1338dc556460789e6171c0ccc4f7033213ca1ebc58107ad17ee57f8fd286af0ca41ab45eb88aa1fec2f54587946a152c51b40819b5e1e5a03fc4b10b0d01f603e808100fe00622f5c6a90cbd179e10b868b16ad1786532855515051776386870b0031176e2d88a848bb3003453545d7953619e450945d3950229cc51389f5151a2aa42ce81a50a9e1dac62d44b595122a6c6f984b48067147c02180328b133e6c5a68fa28b0f16c45f68f9a8aef218447f403f80861a740f782c1031218fc16183c9007d15c60218e2f01f622340c790648acf00342b386b30d62434c03187fa8acf003436c86db0ff6434c35c455d8bba176c00c40d9a1e60362144c79705121e6a29cc69d17a513e65ca801889a71b5c3c5863b08ba2fa222fc387003110363c785890fe50cc68d387ad09161eba16cc45f09a9062e3cf818b0f35087e5ee84c684330bdc51a418b8ede1bcc540416784922cc206ec6bd1a7501e62d08d8680ab1b5c769403b896216c429c8c9309c900ce25286a30841006600a855d1d39005600b8015003200cc4e380dd1d6600ec4748fc501e900ee06e8eb3057a3d7c3bb816700f2015400c8017002a) (ReplayFast.packedGroup 6 0x11bc0978071084d164e522855509561c8c48288ff121222244498861116e3dec26283bb07821644299852f013e052c2c98a4b059e17c40978465093222044124593a1da42346568a468b231a7c2c88a4b21da14745238cdb0b62295a2c8c5a10b3a295c67d8a468ae307b457f4503a4d241543ff44ff86e6343a27cc6fb1f7900265b380091ef5135e2868570899b1ee4084c1091eae173c3d74445947219dc51e444389fe432220bc5050c0d0fee2848e2e87f31ed43d641f9806a07e21ebd2131ad906de02781b6814735e405143878eee4b2a0b9c4bb02e50dd63c9878086bf258c8524345972e373a18bc6170e3d0bfe2d3904085e70bcc55b41d98cd607620e5c66b03950bf64ed82cc828b1c4c35840d1a2b2057203ec0d100f903fe07f807c8193032403e40cd819a01f2065c0cb00f904fe09f807c803b00740a24143803a050a00dc01b02850b5e4f489ed1efa27e2156c31105590b3e2a5925e855f12ac2a98443194d020e0438083034e098a076c043023901ce01086d70d9e1aec039818904b60abc076851d105905ee35d86cf0dae0084039818904b60abc07687bd1a3903b611b80ed059e05ec50f8b33082d05ee795876b145629dc161817a859f299c3b58a5a81db08dc0768a6714b6297452c87790b3a242445b8b3315a627a2076c23701da0b0c3bc890511122ccc0ce84c716361ea45b489eb0f522da42ce89ec85872a14548859d14ed03b611b80ed0ef228ac5488a7702f72ccc9c640ed846e0674482888901da28ac59988a881db241444482c9046e067416184c701da28840608b3313dd03b60ce82e1121222dc2f884931666241444484c5121222dc22485f3098e23fc43088930d960dec39e85331f2e3a5459f810f084e05ec076881d10f50b262b485d285872ccc49442af8312142c416428d854e0a3212dc25b031109e6258859884b71a6c3a9424b8f2e361c8f641ff8ad227d20e0cb13156106a68bd8a58831301cc599881a82c72a440d289f882c30bd450341099eae0e1c27c4073857a01cc5998103857a266a06cc7bd0f5e1eb438d85ce819f16c488740ad8f9a2c92039c1ef0311008636d800d1292005c0108073019e02b408440cf80e61a0400686d70d9e005c9cf407380420af4039802105860b0403e83c90da5022e26b8a9280e701cc01082c100420b0c00b8949001a1b6c367807d086e058c6bf85e31b2101ce045800d0042005c4a486db0d7601cc0678aaf14a6463c84840cf801a4ad44a492670042003436b86cf002e252409282f9147a28dc4d889751266036447688eb16fe2d8c06740d98eb23d2416083c90dd9033e6508e811eaa344a045c6d712a101ce3c7843702c60fcc98f922105c50086010808b0db643cc76b40218dae022c36d894901b2057400680171b2e1aec01089390a062adc557918f06bd008604586db129203640ae92250db6022c87980210db21b5c7a280730db6252404580d921e6365c03e80cf1355022e0b0808b262e1b5c0818dff0d761b3c36b800d1292005c04580210d02040c0d4812503fe4b0c5228a1913ce1de406089051112070426641ff801a005c08180e683830b1c71541a99c7606a40738a2e8353039c18b81a88207003436786d70e760082045c16100421b5c3678017011600346df80938f9a3972045c16100421b5c0e0808b1a8a2ab2045c6d7001a1b3c00b808b03fe2aba045c6bb0dae25240068125002e1b3c99288ff16c61b6436d8f45044e19141258a530086022c68a8a3f0126040a045c00d0b364afc04581bf923e06fa125c6d7001a005c36781ff8f9a088a0e0cd4514510586010800d0dae1b3c00b89490db61b641828a1901ce3d1418889e30086441410b8103923e44ea010c00d0dae1b3c4a480211e5e4cb408181250d764a640ff877a820719c41258ab08043003436b86cf002e252409286db0d76040c5548aab154e2944513810905b6082c06c88ff175a2d8c8cb92b7058e0b2401041038206003436b801712921b6c04d8a65155a2abc5298aa1151e28a4379855f06860c9c615859b147e058c0aec2c9058e01f2081c6db129243cc00686d71dae1aec0b040179bc2005a056c0d90f1d005e05686cf002e2a9c04ccf2f057a2b0a00bc0ad001a005c36b89490d76058404c80ad001a005c36b86cf129204946cb81470206293c5308aa3154a29c40ae919f0cfa283416b932c82bb253c4e6899111da23ac5bf8b63127a0572081c00d024a1aec338825b0382040c4be425b801a295c5da8ab0838319c40ff81c104971d644758b6325b107fe2c8890483831bcc33881470d761dec0e08937136a29143ac829b11e623ac6338ca916c61c9c394825b0f31070635d87790de619c41a281c1088a1c9c2c888d483831bcc33881470d7607fc10d81c118123a0a10dc93b172e2fdc3ac41c195e207043ac41ff8de619c40a386bb127e26f45788ac1038323cc4758ca916c61c9c74087971aba1e620b0caad155e294c39f8aa082bb3a0414d83451bba38246874137826e01f2092c2af1af2295204cc0ad0db62de40068d970dae1b3c2df854102ba1f2486140178132005c21a86a902c204920d4c8c113c5058600b86a901321b6c5bc8d970352171485b81c10d0618fc32f83f907f6183200bc0990db625240b080170d72307c85b401781321c54858801682c3))) (q (ReplayFast.packedGroup 6 0x21e426587971226244448a8c8116fe218c65485fb12b626744ec8a1315362a1455185d712ee0aac62f86ff0e5a1afc3608467092e21f443f87fd15e2155c09187f68bf740a414d874b139229f454a8a0b1296303441a85550ce6230c39685fb0a5d132e0c986cb0de620dc8c08a0d14fe253c4e68991152a1af4265874a90f3064c39f809b15022aa42aa908f10af0afc03847818f02201e507830d03fd1bfe8e286ff06e23ff2369c6c70da636f23c0c59b09421cfc04d851d1a5605043f388070b62258c542474b92c61af48c08cd889971cf447f88610a661af466c88ff16c6241444487970f360a2437c817d15a221dc265843f077e109a265cc370996027c73a4637901e041c092421d97fe42e2067c0cf0439128634c86370e6d0f4e25083d30845021e5dc808710bd18de34c87810c6e39bc36b890f0c761d2c35b481d98ba0eec2f893a31dbd1ffe4898889172e37ba3dec69916f518de3c08e5f0c6d1e0634c82bf27320afc3b0c6990ebb39bc36b8485968e18ec42f83d30792021c5dc84848ea71a6470880ac8e771cec06e473f942a1cfc9374741857a1d743c7473f857a3bea39dcc4512090a6614c86b289b3136426a80d50b164442393c0e700e119f606b867c8e3f0c0c15e8a2c8e2b144c2de44858d661adc24284388ddb2cac04d438b808a0e2a071c0e301c22b52253c4a71dbd1b6e66e88e507f1121e2438cdc832f197c1fa84f50f66065c47346d989fe2d3480e46d3959e3362365d35715451a4e38086b28cfb136c1e7878e8cf3031c003936688f71c746418bc687170f5434c85170846107c23d838a8ca71a445e24299853242743a3464f8f561eb41c0855c8b6b173c2da463781ce041c0384635950207fc7a08a268c0f05ac19a46058dee3aba2f1cd1b1409174e3d593330b9d05262aa8b8c81574b2403887931bfe4d6435e80e712ce17a403892c926b214a44fe8679135a25c43b888ff12162d8c42887ed1d024a64055836d05561be41ce885702920c6a2e2c68f178916d646787ae8b331554004459386e6356209dc0430276129428f886908460ecc0658e3902350a1e32982870c9d1646066811a881f3b9c47642e9881e23fa0c8c7bf19f2173c3d5418185d2199a04bc4b10a9e025c27240f989ee13cc07c8356828716e40c0401b8286064400d4143a58e06440a1458f8d2205422b6c5091591137e2da83730f3511be1a48f7c88c70f6c7d743b18182231a160cbc110f101f6160807c8497146c828407180e232dc4f38ccb057a0ec20a9c5b7173101c6038824b148a026c524869902a615542a58a5514961f0c269415382a61c8c03886990496026c5248a450c42137c4f3856d149606941348a5708c622cc458888916fe18b423744638496026c524856d149601c434c84630ec509a62d08c6d04d115b604e807089bf2ccc038415380e22944599824b013629245228e6114aa15542c884ab13ce1fac5258c0f02a628621e1c3c318b911ae34c8bd288cb1a4c5a2438b8aca2f4a125c92100e301c48198464836b08a426f4071948a026c52484ab0716295c6d781b513ce11ac525854b0b42069460785f3143222bc5b180710495138e38e84998b1e244a235c38b149e14742de927125aa29520dac1b51a8a3faa0daca2f057a06d450c44478b3a15544d780dc8717026c5248a45071629542aa817725c6292c22387bb248a242445b8463174a11965008465242d118e291850b13ce326452344478ec21d7c291850b0d3e279c5239245034a167474d438b8f6a2f2458a8adc850b1a6c31e42699b5e168412541b59a8a138a06cc0d902ef2954092800d130d036606c8a570f7211aa06cc0d91b5e15cc3c8838b143205dc5268b6f050905de6d7857301b21d0452981b50f8a09a43c8838b1432409c21792ab148e291424c817720560eec250846287170b446838446836b03647d58dae81b3036452987c304520d4c8e040d9836a28bc06c82f914a503662c587c3081a0d4c0b58a190716036452b8daf060212f4500822301350e2e1c5800d130e2954235c4cd145e0d4c9b4417782ee12643a78c15192105de24c85490eee24dc4da85e90ea21d3c3ac88ed117a11ac6cd862f0c561aec12f81770ede2bac52b446b89321d644798ca907764af42a48777126e26d42f48fd30dce1ee45288a571b5e1dbc23581470b1625aa235c1770ada1b0415488a30e5e1ca4440846a893319a433b866d14a2293c3e286d117e5111e8578daf0ae61dc43a0849914a509a63b88daf215e09a452584470af2164c931842f09330c1424c45938af2435a24cd0271431111e2c590e5088d09a66d790af0ee21e4c3ab85e909323d9c2c9858b02d61f3c13445938af2462a24cc57914a21d3c3ab83bb23161aec0108a4d0cee4022232c301057a28620a9c4bb045a026c52480718bd212ac7308a551496153c3b58723126e26d41168a4f00e222145b3888910c222c448281530a5e17c43be8779088211941308de880e3398452a84ab1496153c262869f0ed61c8c038846f11fe242443088b70a5e17c422483a308ca0f146a4849888df293452a84ab1496153c26283bb0ed6301a038ce6114aa12ac525854f098a3dec25d876b0e4624dc4da8dc9077e164c8148f4b0fe2207c618807110c622c448889d71d520ef42d98a5680e312ac3b585330a5e) (q (ReplayFast.packedGroup 6 0x6ee04581cd10a6211c5bf876d06860b6c3be834f0d76113435e81d5097607742ad81bb05aa00943f087f9102620fc33c830b060e2a6429c8a10837707744298b7f06861db41a7877d05b611340e6855b004e1fe441f82810a5620cc44b83010375077616b82d116fe022c16d86bb0d7a075454c85391b7d07565bf81cd011610544ab840114ca082441c881f0eda0d4455781d506861df416d8853108e0c040ee82d5097e02f4142889706ee0c6a20ac1d505af2dfc16d86bd0eda0d3c1a1877d10a6105418081dd029e480414081b91ee620f20eec02716fe0b6c35e876d06861df4226834f039a214c3f087f905ae2094419883f112e077414080a503724aba142cb7f0eda0d441a1877d05b6214c25f80bd112e04c40be8284882b2dfc3b6834308021df42a482db089a1aec1a781cd10a6211c16882d5061600940ab87e10ff22094409883f0cf212fc05e8897050a0ddc54391e3185e05721bbc37706f231ec20a42859ad62f7c1428c7a83ab2dfc3b6834301161df416d844d069e073442988470a4e3df42ad85e1127625f43f087f90fea204c41f830103aa0b54185867883ab2dfc3b683430efa156c16d844d039a214c0ea85d088030c14200450784aa35aa140c76d06860c6c900828104a910062908365011614841b38a3f16fe1db41a184010efa0034541855b05b611340e68957154e0d3c3fc883f0fc2204c7be85e10a92214c4238301060627dc33c8d7d05aa141c2e8c2d7112d14865bf808b05b61aec05488531ad62f7c11f81210d661c6438d80190606476488f89f688030c145bf82db0d7602a43df87030ba61002283c00d01160c1454184b114e911b630b8a6e883326644ab8ad48803022c4298a3f06ce399c6b541d58a5612dc0dc9200815300345bf876d06861df404583051b4d022e0ea808b16fe0b6c05492e303ee448c23686bd15123bc453e42d784be45140dd41d583ee02a404581d516fe0d0c3bb8a9d0e7e0b6c20c86bd15561a842e141f7815207545bf834303ee2a1c7be8a6883ef02a45bf877725c607da054c08b03aa2dfc006873f0a0e1004054852105ae2a72290c00d0e7e179c52182f10a4627ea200c1d5001a1cfc283868f08021d8a283c08b03aa003454e8403117a2a9404d86170802135444387628803075428342d7a0ba2aaa045c401001a075416b8ead0eee022c283c51b1c9d022e04585211c9d10065bf8c970c4a174451a834303aa0b5c28392e30eee08dc28d840086530ca447246258686075416b850725c617443bb8ead046e153c28d9373146d141e5bf8b670eee2a1c20c85130a0e1484534855515ed174616b81d516fe0d0c3bb85d1150e10647be851314d1174616b8b7f0eda0d0c3bb82d125c60b6c3be86bb046e146c2b5863b0d36206a2b5c3cf02b911b65468ef115010b5e16b8b7f0eda0d0c0ea882d0e7e1df42a492e30eee003411b8e8702b90b5e3b1869b20fd0a16037813083ef08dc64b41d590a62dfc3b68d7706da016c35d8d6b17be08fc14281d503ee1a4c16b8a610136185c2e88a5a85af2dfc02d8d770d76214c1b68d6b047e0a140fb830117be053c22684290f260734168831505ae149c236892b0ad617a442c446d850a1a8466742d796fe016c6bb86bb10a60db46b5823f050a07543498bdf20661db41688dcb0c4a4bc20fbcb7f068612ec7bc83031efa07dc349809a83ef2dfc1a187771b9629ec0fb82d683ab0a14168830103aa11b4501881b1416146c662446d96fe016c6bb828506061c8c429836d17be053c22684291a8a3d0c77441d586062dfc7bc846d03aa3c244f787c71a3907560fb81d488db0c04168881b14162eac504428596fe016c429836d17be053c6bb844d1ad610a40e688470eda0d0c1428025013e1fe43fa87f1107e204440f8303018e052425f813100de31ec44b428585aa0c041818027037207fc3fc8adf106d07364238b7f0eda0d0c046808f08da26e418289d5120235dc1b6805b11ce1aec1ce854913a2216c56f8b63139222a405a82d50602073414289a8920327740aa92e31de22712473c46d13720c144ea87770f260c044d486a10606170c4d2851b0a4922a667689bd17863e6c4e284bd1381189630b85d18a56225a236cb7f192e12ec423855f0aaa27144e0830513aa026c23680c1196e2692236c4bb013601ac03480670096011c024834305aa0c0c4d2852119622bbc0eb82b19352034415841bb8c4a06ea1d3c3a70a5e3b7c21f83af08da0f1471383e2880700344548a430ba2239c20193ac91cf003445490928ba3003439f809b0152174428e873f044612ce25987cc8ba300344548a430e7e174404d822d0152148c0068b548ba300344548a43001a1cfc35080950ba122a6006873f1152179c467d033013522a6006873f0d4a22a4006873f1183034404d48a9801a15e42b7939e8927124c2cf85f091471d645af872e91031a0c0a8487f860a2aba167c5a3059d1c265578709057a4ad243cc61b100920de41981dc906b1a742694781857e4aea239c4730f1517ee3f087f5104a1f6c1d18da28833203c20c877d1561048e09187cd176e0af42fd81231b5608dc31b84a10e7e1e048fc47e78a4620723c0c2bf067b0cf492245fb8bf6026a091c1230bf71a3439b44cb8fce27c451c8f7f14dd048e2f4863709421cfc04d81930f02) (ReplayFast.packedGroup 6 0x2614258866902ab273c71640ad930e1dcc54240978e9e1942048c7a91441023e5408e61150502363fd895c80d7176c53b406990f6109a033c65d0525012665b868f0e26012c2e28069272e01a438985c5001a086403492e30d1e1c4c2e2866102fe0844024804b001a019c035882b099e28dc2a781a50be622c45bf88630a5e109469d86bb028901ae17b8069a5c61a3c38985c50cbe0f6c330817f04220124025800d00ce27ac4f789ed13f21674034809713c501a64f684b107b61a3c7b7822d03fe13a44488b7f01ba27c4203826e80cf019c4f6876b13f1019e9cb876b0431012e32f84870db50126389865f11a215748a081970a1e48744944047839a27540aa8047138209e404d40478502087c4ec825f137a07344ea80ad1352023404884b1008e271410485f70a9e17d44d888b3111240cc4dc8f4103ad011e0e689d50a3a07344ea92e313ba011c0e689d5015a26a433486a1011d011e0e689d525c6277410f89d900ce01a4024806b008e012c0aa8ddd015a26a4416876715de1f1c0ea4281934a07344ea80ad1a8a26a2047c08f13a1087e0e689d5043e09e605690331351023e12f89bd00ce01a4024806b008e012c0aa8ddd011e02442ac421f839a275410f89ad04f203d44e24279937207344ea821f135a0afc0aa809b1382398405689a9011a152c13489dd04531ed45e4421f839a27540aa809b138226e4730825f137a02b44d4809105a2087c06089a504522714104908b1166224c7718456843f07344ea81550136270412f819d137226f40488303045227142a5821f211508a64d281cd0452275212fc1cd13aa02b456589a883ab258c4e8415582aa1e4c05689a9039a275434781d504be26b43af822d0f9a07344ea80ad1352099e3478ccc84bf02b415841d582aa02b44d481cd13aa1a3c7d989c503aa26b415f89b506da1dc412f89bd057a1e244d882f71349097e04680910412358c5e141d5839a275405689a9060635144d24155815a26a40e689d50d1e27740aa862d13b105564ee81cd13aa31cc4e88155039a27544ee92e3138a153c3b580ad13521a3c12f89b901a232144d889bd04f207544d286bd1666272212fc1cd128a27520c8c7bf032233e438785b4849f1a740f78c170f1d08262ce85a702a9075e15e89ac839b0c4c15e8305135905f661d815c816f07740ae40ad815a02da0abc51b1c623b740c781b0815b02b44ec815713ba1ed40068155039a27140338069009201ac023804b02fa377473089d10ce6023c046809103ae1bc466e859b041226e42a589030d761e8c59386b0841302b44ec815713ba1ed463741d7815a27640ab89dd0f6a05540e689c500ce01a4024806b008e012c0be8ddd1cc227443398e8311b622dc0eb8c6f1371075e04680910a9617e20abc1cd015a276473082270f26055c4e487530941055e0338069009201ac023804b02fa377405689d91cc2274437986731d0623546408617137e26c415e8156839b14740568b6b13b102b60338069009201ac023804b02fa377411387770412274433981cd135a075c4de80ad25c62774091896312422722056c9d10eee019c034804900d6011c0258ddd138a093c4e08155001a026c4b180ad1391093e047808d01221dac2a7859d120617d435d86bd1162272434c846b014e26e20ebc20913a2019c034804900d6011c025817d1bba075c971824e83af08244e8806700d201240358047009605f46ee81d7049f27744b1824e83af1e4c0aa89c5041227440eb88b116fe0374127cd731391075e4e2879302aa153c99a41cd8eee05f40eb850b0a2e148c28e81cd137a26e404d89a5046e235c45941d7841227440eb891d1391075e0338069009201ac023804b02fa3774339808f0122075c35e8b9f1e621cba104c30d06ba26920e6c9c50eee023404881cd0a2e17e4006823683bb0f1c26a41d58abe0ffc99a41cd938a277447c85a70a1626f20ddce6f0eba093c5b7417d82fa0c3c4ea830d0ec6148c4d2417d8d1a02da0abc3011359053e1338afe82630f1c26d40c787e6199c279914909ed02de18789d4814b2614268898081432a146aa8a76811700844408bd280df1cfc492873f00de022c05084b30ecd0286352873e811701bc39f8e610a4901be29189fb0e3e424a013c401004e022c43f402796fe0b6c3b683430efa1134050825f004e06ec0e6885306da35ac5ef81b9029e1fe446580a5112e14ac03740a584be3f6a037c0a116fe0b6c12f876d06861df422681cd004e1fe441f87e1104a214c75080a5026201bc0be85068143211c1a182d5004a06ec0e68b7f0eda0b6c3be844d02ae02843108f19060a214c5bf84290802022c1b68aae8143211c1a182d516fe1db43be8157004a02dc25f80a11cb22dfc3b683430efa0b6c2268401039a214c4068813103e1f84791825708522a7418e83790a5604c205bc84706860b545bf876d0efa055c16d844d004a022c0e68897018e0c2c05b8999153200bc98e40c78eda225c5bf82db108e0d0c16a877d02ae11340ea80250376100404581cd10a60b440ee8a99131a2a7478c8309249a095c2148db30bce0c7454a809f0c3e18743ee87df104a204c41f83771efa031a0eecb7f0eda0d0c3be815705b6113401281cd10a63c8c79087e10ff22094409883f0cf23a842aa828483ab06ec0458305154d))))) (q (q (q (ReplayFast.packedGroup 6 0x13a40e881cb052513f602484bf8606287c5d2850b14d6147453d845914fa01bc6d584bf14fe08b454084eb8d7a26bc66c44bf974a142c28e8dab0eee203c25d819d14f6116453e8617112e31c225bc04904b5116659984591a8a27b412788ac871f06945be438b96660e2a08fc11f17ea0e3a194cc9d065231aa1c7cf570f560e3c3d7411787720b32078c1ab01e2045a259c8631121121e028886a871f0e3c38c838488bf146c33e442788be109a1c7d28f071d11fe4868a7288e3069c00c92230f5d117e43b8210870b0e1422f4171a65e28b206ac0d502e10b760d0830680270b3416e84371d9e43cc1248d5704ea004a236c0fb19a63692235c6f70dd1115e5478a75257e16740068a82889b22dc40e420788fe081a214c05100d10d164898889068a05fa20cc2791049105650e84b1143d10166a68a60880311b453843ff8432065a1ebc1d7032d0e1e50689631415011e023841886f3011c78c40018002011c2fd437780021ffa1afc001008e1662071c001008e038a1a1c001008e181218ec0470002140a004c001008e00220dbc047036d08c6023823084cb011c132431b8002011c238403b808e000401d41f18002011c0f843138002101207ec04701f907e602381f88617011c1eb4309808e1b32183c001008e39120f3c0470002079a178c047000216ea172c001008e3e7216dc001008e37f2017c001005d0b5e023835e85ab011c0008ae68563000425b41cf8002011c0e74293808e38ca142c0011ce90a060008eee84f300043ee425f80021f5a121c001008e389210fc0010fb5086600087d4842300040238ad084130004023880083af011c00087fc839b000402387e280eb00040238074837f011c3f04051808e01420dec0470fe906be0238af0832f011c3f8417f800237ba0bbc0010fa5055602380010ed239fc2d8855509a21e6c14484df0fc621ec0aa88b51dbe11c44484155808e000430b85b10aaa1da432483dd0da6109c39e852f0d9221044848f9c82a30e1c3bc41318e06174a089c58109f903e65578a5315422a6451f8617030502b634881be814b02b40bb4073803613da036ca5b0b3a297201cc9870ef900d63c78519006900de3c7803581ae04c2010c5c70b960062000c0010041005e34883ef0a1a03e2000c0011322005c4ba82f70069005e00b800113220c0c01accb712d100163d687ab217a1572000c021000a00045db89808043266401082bd0399008617c8974802f0af44b84005802e25c4002899905f20af44ba4017800a0c144cc400580022604002830100d9001600b8005131a00044c08037007225c401089950f8e262401a8bcb0cde01b6565896c806b268400089810c8a232448a82bf12f2361c03c859b130a142c8df87628043005c4d08005131a00dc3798bc711920afc48a893512f1005e002898d006e00e400687b525c61eec4c2899d13122654335811301b9001634c800113022ff44b48005061a25b2002c00115962602000c0350072005c4c284b1004200044d0800502fe4b8c2768989112622cc03687b50f7626744ca854f0cd626345998ad312d101b600281510ebd001601089990cda263433889950d9e00144ce80210cda263433a896d002e26140a8806d17a625f2036c76b09c2090c2aa889116ce2dfc62e83bb0c8607bc6198970800b0084336898d0ce2265400089a100071edc86540018042054400089990ce219d4336899512da263436781d6800300e400b8985096200d42d884ed112a232444989131122218c5bf876f00da00140018001123601cc4c48197132a39844ce854f0a5e14cc0528d3b0efa1b24363814d12c1029600b8985096200d401c85b109da224c4898895119201cc4c48197132a39844ce889110c62dfc48d820880e700e400b8985096200d42d884ed1126244c27080a502a21bcc7d489948043005c4c284b102a2191401b8035123600e4010899902aa26740bf84ed112222545bf886311922f2c32a898d0de201cc0d789a10de6265410489890f8e06f2104c0470ed6153c69d877d0a5e14cc1308441029a3c620d7c76b25c62624358854f229d05fe2d8859d00de4b8c4c44155804226640aa8e61132a005c4c284b109c200d401c87c30f6a26846d588f70e39055600b89850962054401b80350072134c4c686171975008600b89850962055200bc035007200344d0817f1332005c4c485a709d620a447a875902fe266400b8989001a268401c80350b4e13ac41488f5188e263401081510cea075c4b6401782fe26640a88035007206bc4be8c690cea19b44b6898d002e075e79a81cc835f05fc4cc8037007237840d7898c839b0c144b8417f801a26840a88645013605fc289856f039a2654104899d12c6075a104c09b0a261f0c37641d79d1626320e6c5c3013505fe322809b001a26840a889890b4e05fc44c8893109e244c04a8969039a25d46c381d5858a01c20e6c00d134200dc01a82f12146215c4b84197806e00e43798c490cad05fe00689a11312169c01a803909d505460a8899902fe1a7c4ca417f832e26340bf897102a226640e6898925c626844b180f51339073601c80370cd2065c4c68bcb1192245430b82e50ea212c44c2800d10e226820cbc1510d3226620bfc15113321a94180896c8217035c802804303561e3c15e810b02350546322875702a2) (ReplayFast.packedGroup 6 0x6a431b922b156201ac0cc889301420f6c48b88b7122a32a445f8aa912b605cc0d786c1055206dc551868d03860f8c436887d1a62345c3958a13092e17a42a585f30f9a351c0b141c3911222fc53b804114ce02740e18a9a82e7027454d804114ce29dc088808f122622240d4863724562ac403581991126028448a8ca9117e2aa443781730d8206dc1f181c3877e186462e862b046e24942eb41b795522ac44ad9357036e11ea0d4c3c10aa631720ccc91110c6244c4448557098e052c299417394ee04440478ab11226224c7d18041245618dc04e8a9b12b600bc0b989f8805f065c070802f101105ce0888041245618dc04e8a9b26c632dc551407d89be0a241084041808201f438a8a9080fb145c08885e902e627e429284768083066403e85131ede010203ec0410352284c347807c81c729043478111156201c4092925d18060bfc48983db109a3fc4851407d82224e7a020d0331426044404e8a9b15622a8c03e880f0dfe2aa4047866b0c2e1b2c0b989f912b6082483581fd038629dc37e876501c60102104cab11546203c37f8aa9055619ac36588c91902245446a828d0b66137c68b872d03ae1afc77b41c382222ac404e851702e640cc5098aa9055647e4022807d101e2a6c551866b0d960f6c279859b0f2e2454654872d091e30a40ae407d822201f40cc87cd0f2906660cc8dfe835305cc4c1419982e60af49c2407da0664d4c1e384bd00fa37fa0b9cd45260237fa04ecd73013901de34c819900ed02760888173166627e434c875f013a1f340f4921482e702745998a770d32044454881630352145c04d8a67038605cc459888907861cda0d4c1110cb505ce4908236822306a464281a9199e4b8c54881a917ce27e453b800d0586058c53381c311662224449817302223952102c00d0e26198432f83ed07d211540c2c295030906a63528a1325f20af43528dfe800f001c12d830101220af4238406d88fe2a32003c49b1b5613f40038df30d3601b404881ef016501b624d8dab011e06a40038df3040a241423784b700d9081644484bf093636ac0d484fd000e37cc34d817b0c760eec2b588d918ba01b20d4c4fd0936001c6f9869b011e1dac6d58777082205ec79a863b01220eec619890511120bb4267856b035102ce0bd863c800f13f417e849b011e1dac0598dab0f761ddc30b80070592024435e866b15be0d24482890723d222fc6548b9f16b240540e9820514da168c10482b1101108162588808800f13f417e849b011e1dac0598dab0f76001c2ce84b1151a081419f8856840b1af430b828e800f0b4400382bd099d03be1b28318800f126c0478a6d0b3e168c0598dab0f7629cc35e84fd05fa19ac310877707a2241c654846b041220c440c890b0fda2414640884d0e76185c113859b08261bc43d98365000e0d2c12c872f0bde0e72003c1db040a001c07744138ca24094102426f83de1a3c3b1841304dd13f624d80491b55126e0598777001a1f3427e84cf0a0608b424d4503919e13f426782f504b513f627e80710a0600343a64503801a02cc3bb87cd2066179c03b44fd857e024416284bf85da133a24dc2ed012111c617a84ce88bf259c8b189050a5a202217eca8b023e29c212dca09023e2812059c0b30ebd047e2d3859d00de003404740b38b36096c08f8dab00de1a7c23f845f0d761af48c4868105fa02ca22fcdab0b3612fc23f806f0b4e36ac3bb810708e229c40a086f308bd11c634782bf1c09117e23f806f0ed2169c334869b140a178c3d4830d08be27aa08fc25b001a023c2ce859b0d1a1a9408f92ec84b7126c34f825a872b1ebc3d583830e1e11c212dc77709fa140c6d5839504b6041a281c59b0f5e1eac1c1871908e113f63478a09060213a615f8a208937166c24d8dab097f1a34059449b80e20cfc25f8a8b09362a2c2cd86171512047c34d8b17099d12fe0068f290cd2166c343868f0d022a345048df30556315c645449b94da003404784b11e52126c0368f5d0291126e322859b023e133c17a9033141111662bc910312b23cfa226c6a30946108a044c0430f8202221e8ca7714de29cc0a080dd0bb109ae1f68239893e1082107c04307a201944e583c70472083c71c8590847308e4135823a87a30f4424d8422881711f40fa81a7031e047209dc6a3027500de28d803682c32cdc3e3812281731be4108408f817228d404781608527142c8e540f59112224c22640b9811e281c18082bd143d023e04780d11a8a102a047c0b90d4a3ecc53f80b904521d5c05c808f00de1bcc1498d4513da116453e86170606287c15f8acb104e36bc0ce8dab212902e614980b9046e147407a8293017208dc971806f150a116453e8963179e2a02149c75719ce2e9205cc0b92066296a0e8cb6317e102e605c8d4513d903d67b78a7e81730c0c50f80b9150a074407a8a7a83a30a4c0e885e901722a1427082291b5507461818a1f01722a1415f807103a2244c5e487b51b0e01ba0e8c303143e0744149cacb14d507464498f7f017d02e61818a1f0976116453e8ba50a3a142c53d8a6b033a12fc45c8a8109fa29fc05c8823017f0af451a40b98cd61af40d289430b5202e445988d5120a17e42358f6b1e960d3414040b98b4a16a433586170d7a04344a188bf1112224c640906f167a36f462a83bf017202fc15e830b146a)) (q (ReplayFast.packedGroup 6 0x2424444889310c222dc26385330be60dec06e8493013e05d40878e5501fa27cc4f886bd04f502ae00f80a10abe0af4072409d857a02ac053875b003e003404784ab0142157c072809d1209039600682c51155029e0718bc9014d038e29180ab81560b1415e92988157247405540bd9dbe2e5c6eb908a815702842af80a3000e02ac00f800d011e3df448488b7017a037656981fe817b007c006808f0146001c05080bd0ed612ac2af8f7d11fe21842978909116e241444484c5092611241d1809310ea203205ec01f001a023c3b580a3000e12ac050855f1efa23fc43085330a5e242445b89051126222440284011dbe2e5c8458e89075e375a055d121003d028e28580a3174a029e15e881a81472ff428780fb1a06341408d409d911213140bd8ff2812712ac48288ff1212222443088b7098e14cc5698e51013e031203bc35f1221007e00f80a10abe01bc03b808f0b42423c0ea407780ee007c25d809b020e08b403888c101cd01de00f80a100ee001c049809d014e02ac16280a28157028400f8077000e024c04e80a70976026c0ce806f0eee18dc2af87971cf630cc25d809b120a222431a86f31666226a053c4bb01360674047806f05c21ddc31b8b010282029c1449045120a23fc4448893173618d47a081430e3a07c2053c4bb013601bc3bb86370abe244c488888916fe18d43a58376814712ec03b809d0136067404980a10eee18dc2af807101ce1a6c80c409d8d1a0272049c2bd003d01de3bb82928063027c0a5812e803f0284037855f0976007c04d808f0b42423c0388077003e00c41ae809301560afc839409380ee007c4cd853b006301bc25d87770942048c1198b01236e15a41778386803f1a3403b80a100de1ddc25d86370abe024c250822d003e001c70280a30952029c08390191122023c3cb8d3f0571007e34687bd07de3b0c01886650e66007a049c68d0eee02f41f78c1b012502f6346864500ee02840378777097618dc2af800701c60cf409181071c0a382c164808f033a037435e89050c9a1c3482586591e4a009405e83a881c701bc25d855f045a381470580a30952041c04780f51fee0ae203bc07701c6351405540e3814212ec03b87770c6e157c3f78155014201bc25d80e3020e023c2d080770eee42ac03788fd01c905563bb89310125038e03b80a100de1ddc25d863700e207dc48880e302aa168404786a7013505566c1806e81c7028403b806f1ef2241444484bb03ee2444458889105a21a942af80071a2a2c3481187e7146501de03b8777097618dc03780a11a8a038c04d810700e21a9c0038155045a41ca0aac55f02c612a40aa8d8b13e224b4488416394e628cc5378d150d7a4d120aac55f05ee28f42758a3881c7023c6a286a5014201bc2af877702221d7c07187cc822316844f186eb142d038e050806f011e351403b86a50eee12ec31b822d0ec6142c2558b5101c6304c48989111126225c30b84ca81c712ac4998a3914660b5c0aa4077814201bc25d8b3301c601dc0b1808f0222093c50b4163813607a483941119666157c2d08c13122e22dc569824f13c501de050806f097602ac03b808f01cb0b442af805b05d21232055c2d10eee12ec31b806f0142157c05540e38eee1c82055cc330606123447f81d113d5028605580a10976038c25087770f61038e006808f01c6288405586991e5212ec5f38b1b118d038e0718a0901562ccc22d40e381c602ac34c80a103de09bc05940e38156028425d87770f62048a055c4bb01561a3404d808f1512038c54540ab951212ec055809b1516023c071c8d90956028454686170d7a3ca484240ab81422a3454486bd1e5212ec05588d90ec6309429189ef01c628845e88c3881c702845468a890d7a12ec05588d90ec6142c612852322d227bc0038f291efe323c448404980920812055c0a10eee003404980a10eee003403784bb020e29b400380ab0c4628dc48988931efe0e92050c69f190a02843078a9281430d7405084bb0136236404780071e5227bc84783b109d201c2050c0a118e62a4a050c0e3011e12ec1c4800714da1c8c794822d14420ec405040e38976001c006810700de08b40388a2103ee4c9a050c3491e52251c25d808f11b2231c753835f064e02f41b9836f06e2224423a80fd1f4502763bb939e80d74b54020c06b01ca2b640b189f9008202846a2809c81430394088859b1db64672020c0e500821a9c915409d82c627e4291811115622a44035804101ca08b451586450d3e18dc533809d1536038c53b820b14aa041c047823701ea0284268828902862fbc23a81f082c701ac072822d2429039603587eb0082038c53b809b02222a44153823700d61a7c31b8ab102c62f0c0e0811115620b1492b40e38a16400c03540938f9a3992035c06b0a162e940208111012501ae035804102222494049c1231bfd01ae020806b020e026c0888ab114ee027454880ab1482024c4fc899701ca038a055c1071182048c0554163922e22dc489804114ce02842f98523021e27e207ac89111262d9c489831b098d028648980f5122d01ae0888ab100d602840888ab1008218dc5f78d8714820b1452a40a194ee2aa4088809d1562244c48a8893195202840b186f907be119c55181731426175c668417381a235149c24163813a2a6c0208a6714ee044404789131112) (q (ReplayFast.packedGroup 6 0xed41db84331fae449c0f089bb0bc903561968321057e04bc0478365058a00bc0ee81b511e207446d5806f0ede1e6c4888863036203542a487830d6e109429782ed08290356162910301aa24a20d8c18d0362146c0d941dd859a0cb415f8365058a01040fc86b90d6e1bc40ea86bb070601bc0f485430a9207720fcc041059a0afc0978365058a00bc1da843303c201bc0f484d50a9207de212808f0ed60bb450e84150b621e947cd41e9858a146c49441e187060e0400a41d5914e3dc2097c965001a04bc2b788e283a31ed447840a7814e152c1bd404b8e26012a0e2c76f116622bc4498b631aaa34fc3cb40a78a96134448989171112224c45b8c5d0776029a0e1c4d5049613720e0c07114a506de0378aae83570ad413b41a9835e402a0b3c8f10f06059c35941238e061edc09187ac8333114c358418b8d3a1d720c4c8eb16c623cc46486f30316223c3cb836501be1d3c61f82ea82c718640fc41318f7e04c205fc6c7035d023e0478a83017e058a044c51901124cfa0b1c08f02c62a0a01fc2bd007d06062e787d082f71a741fe41758d3a43220b9cf9916460e1205fc2f9017d058e1828a1e82ab14c43ba414187de13ea045c15502e61a0c5e981411b2e1b5c1ea8ca32192146428b916708861aec0ba808a82ab1a0c5e986cf07aa37c435481548117022c40786110cfe26ac0b182cd052105d63418bd30d9e432428b808b0282184438985eb191205541668d9082e703440a0415582821a0c1ea863f07d20554117866282c715242bd8dab254a1de447f8b630f362db20a0c6830e8205020aad16707aa1a0c5e981e11be211e42b241418d060f5431f81c51c5104be4788175059900de28c89e5005e0c4451f402f805e00dc4cd402f806e27940a0802f147a08b41f5402fa066058c51b803713ca05040978a41034a05cc51984cf0d1e24cc5188b0d02aa285c11182bf0f6a28bc1488a430ee23d3436c8913122e246444988b70fda39cc5698ecd1ca234242c38307073a4e6419d802f147105d62bc84590f0a30ba097c037025d05ce353814082ab0b440aa4163828201ac0028a310a263dba0a0d0330281055601b8928828300dc4f28a310136001451a8a4100d612ac51b85870282285c60785a11142133a0a0ca31013628d4002806b0b0e1a9451b803713ca06945208e610ebe0afc3da8269212500de01b8155142d00de01b814082ab0504819907e82832c545998a39146200145208e61147a01ac51b87b5148632dc51d809b146a1264260412f800a28c44f2830d206627fa091c3830702006438786d11646120c35a83230f1904764108030821f35846a1850d01be3e5c53a40f78ef21df4814826108960de2071ca61000a2fec55140dd81a6257a062d1131d8215c473740a18142144c2de80dd20fe4b8c03780c501bb02842898ba4818b14a40ea40a1a5c600143bb80a10c421fac0c940b39f763762050d2e3000a297c28e8465105a128204fc2a91185027610e8f9a80d30edc35c4049835603dc08e4005800a147448e80050a3a2e9400292e300de1ddc25d87eb0a3a01a4024800525c61ddc25d87eb0a3a01a465b881a80d32e940914049960217b41808386800b027c04e8005021d007e06282791025001600280490a16007c2cd8d2a803f001415f80a1013e0014168801f001a023c2af80b30be2124c24a80dd0ed612ac2af88ff10c214bc4828889098a0e8c034855f0ed6205404940dd80e2007c0068149011d02ce3b584ab116622c44448b7f10c613143bc92450a5e0eec35d84250c810126050801f001a023c00380dd00e2157c071804906f6274c0a4404981c6028400f800d011e1dac04e8049013e043c059812f253e111c84489f2825f093c00240b381c6028400f800d011e0274024809f01ba043c097869902f6121405940e38142007c006808f0ed6027404f800701ba12ac2af852316662e9492292ed120a24244448893116e038a097c76b028204bc4f984471529050651c844713c904be84489f105f6282a087c5692749038e7cb84c70be6037c05a82a081bb0afc00240a78be20dec2478c591dbd027e00f87bb117233cc0538395013e066c58340a7803e1eec679809d17ea1c0c3dd8331102e1c4204fc7bb19f20e5434f87110f3e127c15b4005814e027402480dd23fe027406e800515d2185c00f800d011e1dac25580a10abe237c84286bd03fd001600f809f0142157c006808f09561eec006808f0ed62fd4381859b0aba193c00287ad052e4a6435d86b90efe109478a40dd813e012400f800d011e02840f98a2301ba33ec51340dd8ed612ac2af86bd2109027e024801f001a023c3b584ab01421ddc00380a7013e1c8c06e80e3144a422451140e38ed612ac2af80e3120a23fc48488891126218445b8b850a5e2024072cedf16060ebc05e40e38ed6411206ec3d108023d7204fc09f0ad20ef400f40a7813e01246a28188813f02744944049803e1a34024809d813a32dc04e801f013e029c055d1650ab9029e00f809d013e028e05380a30f65029e89988e909f5028e1c283f5030213ea04fc2bd0142157c00f80e50142157c48488b7000e0dec2f8848f003e241404e800d011e12ac44484c50776224c76f83db01a243a204ec2e1003e0034047876b095602842af80a3000e038c05387bb013a02ac482890711fe) (ReplayFast.packedGroup 6 0x2ce0098071003600ac07340b1996e0206015881a80d701ac34380810f760ca2040c01300e200ac00d80e700de39840208005002601c43b6802b00a640cc50d802706da24441818d871786166c1768e8e80d70204819801b016200ac03540b1a24602067308041000a00ac029801b002601c43ab8a1b013608dc0478391036e414c29187bb1cc2010400280b280970034047402b8056020404d804b057a0354058802f011e014c00d801300e24ecc4cd854b09562b2c5e487b500de36ac0c1929f01ea185c95640d5808200149d940b180261d82053c01b000a004c0388b8d121222dc02989e9034a001c2f94081a066012c081403d807a229a025c0350096351458a87b500820014112407383460b72025cb331a8a0af4025835d00361f3458a404b80260a44017802b009601c403787710036014c73080350ad245fc04d8913122e023c0ce8dab111222dc0c180730802152c2c48c550be6037c05a819f0a460462025c01300e201bc3b8801b0056014c57c850f057a02c43e68569006a026c04785a11b062444431804b0b1601cc2a584ab0a5e109431c86b1091634aa039c20114c1012e02f80d306b500ae353802b196e0af403989ea805703cc0158041000a32dc95480d1276500ae009810701e632dc02589e905ee00aa025c0f30d1a1d8c270801300e204340478773033a014c08f86450eae152c053804b080e1d7c69887b500de0af407a8fa3010200bc5ed80e91222060c2c68863074d029e086808f00a6152c65b811f0eae27c4569875f038a0352025c10d011e1a3427080f3196e06743ab80a7009606da053c0530a961a3408f84e1003603d40e280a71a7e1392086ccb701e60034116806f0036014c08f84e1002601c415e8dad021a244c4498e12821b245c45b891110a6244c449888901e60034037852700a6047c0098071005e4ecc0028b97095239547bf8e931ca201040c180e902c627c4083c681037503ce15e8cb7189d03563da81b6819f1aec34940b180363984285865a8143361c0138910811b08a4020405380360234029810d057a4d02046c05300e70bdc017406b80261c9a029c05300361d52029c01b15660af400d8de6805b1ed43e5401b803600b4133851d00d600143bb92e31f7220b40c9402d80d6001400d8a031bc6006c035800514061ddc971830d02c227a200dc5130b7a40cc03592e300de248400d8945100e0e1c17a802b857a00ba00dc921128a01ac3bb92e301422c02009c2c5005e006c035800500260afc277401b8026006c020800500560b1401782f5276640e4501402b8026041c0ce801b046e0104162800514ba001c0178a5918ea03cc4f4401b857e004c08382c500362c24047802f0a9613ba00dc013057e006c1d684730f6a01bc083808f058a00bc1768a211a8a044200dc2bf058a005601781b31105004e166802d01aa0ccc02986b7076a004c0158ec4802700b419980530d6e0ed4216842500260afc09080730386023c00d80150de215242ca81d100de36ac3b785351fb21e5a039c02d0666014c35b83b5057e144c26d80b120a1014e01683330036005437880d5058a1aec029802b08c2162c04680410a9201cc97184bd00de321c0678542811b0354016833300a600ac15f858b08c21aec00d80150de241440588073808215240038595190e100a029c2bf005a0f1c26e84d502be092a016c01501aa0b3415f80730d560cd413a8053005a02341e583cf0dde1ccc398875e811b137426a816b049501ce1668073022e02341e5816500c9045e16580d5002a0b34009808f00e60afc1cf801b0de20b1401790510a3602c40b38041000e06d43b581d504921abc032843b0796045c26a889d07b615240a687030e2615a41768a23144a19ac3f2414d87b61bc4037802f096201043b5875706ea244c4888c87064e224c404886304c2473427685330c362f6c074814d07fd075619a86b716760ed426a401380262bb20dac01b057e287416281b385da00ba0b3c8f109b21e1c5988249066902c60da92e30a360afc162802f136e0bb47dc88dd105a2c02039c51702ce0b3200dc01b059a14040b3401b859a01cc03283cb085a006a039c0b10a0201cc26a8165859a0ed46ab407381aa1404058807306aa092403182cd1aae2bb41db8595137613ca039c249066a0b346ab8aed076e01ca058c0150d520b341e3801b87ce045a00ac01b04920b3400a8501016205940328167878e25520b2c46105b102c63588acd085a2554032401580360b3412480150d622b3421680650a2e255200ac01b06660b3406a8013049a0b140ea801503660ecc0f081b507f2059c2c585df09ba07740b280b083c30b340d983b303c2145c26a41e1859a06cc1d9801b002609242c085170361077628d84d88367006c35681b30599075600d86ad059a0f940d9c3c7077106c626a898b08c20662097c4b11fa2139a046c51709b5004e1268249002643cc00c83331df1006e00d84c90599006e00d812f01aa0afc16686b9076a135428d90511d8e181a00dc12f01aa0b140178549005606c403286b304ea162c57e8d97066a01042ca82bf00363b1c97186b9011a307403782ed11c207da097ce41025e06c623084530d6904be06a8e410056019416690e7108625ec26e84db0a26165206ac32f025e0b14166832d01aa14041c681d50d72)))) (q (q (ReplayFast.packedGroup 6 0x1ac30b84b11012227a00dc78f0036034a071c8ed16fe30cc50e81f3081d006e3c7800d011e015c03d808d014a004c00d810701c600140168a8f155a115c86389f71b4e0e3a088ca2b0a9e2882086cc472661041e00680810e06010c28c86b10d46041c228844c820f10e43fd823881c700b4071831113d5038e18880e313e1040e2078c4681ef0d340d18b7c81eb1b1c89b864d116210f2079c4b11d12202c4208532814f0c3c504401b800a2a841828311144a27cc0448ba08027004c15f80050026006c731401380f6035400980f301ea029c57a40f580f6023406a801301e64d42053c07b00ae023405280d5002603cc006808f014e03d44768b7f16b60be414e40f5988e3592053ca9b149a264c0538b8c81e70af4188830509ae278a009c005014a023403d8057005a00340478aad1532369c07a802f0036004c079401b81aa1c0c898801b0ab9004e00280f501aa00bc009846d1c6103d6002800d00f6023402b8a9901aa029404782bf000a2ab46d3802d01e602244fb82f722ad03ce0028a53171a23fc550861714ca12ac40240d5818e0af4069c0051b81031e98c80b1800a49aa052c0a50e06363c1f482cc814b02040a284250e061acc046807b001a306460f8295038e018c3fd8c1b0cd21a2c11080a501621d6447682bd1bfe02a65bf800d011e4a645ad8a4b01522882058c005001a2ab45298da700d615dc5c640a58aba3e1c3d9408180f6003436a809501020b0439c85eb16ae307c5964081812a1aec046807b00ae003404780b101020354069914701aa034c052854f120a12d45d38311018d034e002802d155a294c6d389f708ae0cfc1c74081800a0034047805700f6023435d809501622bf40168081155a2a645508a75014a185c2588f5c8103020405289051212224c5d388b70eb2034c6d08a6e81a70c1425c80d30cda03cc52640d395164cb42a78f9701a6301406f8fa081e719b46f98a89144608340448a5e81c712c47ad40b38c2e4d22040ca7709620202058c005012a1aec046807b00ae00b4006808f016602c45568a991542029430b88ff01c6464c4028a11095600bc0448a6481c7001403d82bd14520c0426b8a108163003404780e301622a6c5518a4101e633d41dd8f77048903ce53384ab0101038e3e582bd0a1a03ec717855d0f4e0bca059c005011a4864006808f00ae01ec35d809500e202944828ba701660c444f98c4713e1035600286e0818f311c4f940b3857a004a058c0a5014f24145d3809a814b259c69d8a4a81370be451c8c471475025616282bf005d02363688c4d0f6e2f8c04681230e0605bc93c408d8da21edc381878d1fa606646cc4081805a2a8c7ad8a9a80f71c0c03d87bf0f5901ee0c8800501021c0c3df8131234e01ec51d82f9154101ee0068c9d0336173c03d82971f120b8c1db84548103001438187bf119a04c43228613094a020451f926b05ee01fc4fb40818e0604c43df8613119a191404040878d460652040c4a5263201c403fc6a30086147c7f34071800a403a02bc07100ae0cb429e87030d9e1ac4006885f090644e2038c7030d9e1ac400680570d2a1b3c31e80871da901be07b917a80d70014006808f14ea12c422b802d155a369c29740578d9e4922029c00518d6060469a402d805a02941628005005a023c3b5895080834c2c452402d801a00b43b481b70f020492017c0051cc500b60068125000a2ab415f82c5252d00ae0029322803709341be8056802b14648644013800a4c5a003c1870a96185c097889710164bd407588c510820f040e584270a5d0016002802f0056001c6a29070800f00ac00a80058056006c0098071000e142c5d280e700a60014016804080a7001c015805300d629844778acb103501ae029806b011a00ac836406b800e14040ae83f3018e0b9c27b405380de40cc015807f0c8a0204009804100e21db403580070a02014c00d91b5001a023c2a7808d23ba3c2c30b866b1ff60eec63b408d800e006c04a81570812165a040c06b000e140400d882d071501fe0038bad016600b6016800680df001c2858ba500563792003c02b000e01bc03f8d451bc901fe003807f00de00ac00d801300e202040718d4501cd0206040806f005635147024081800a0104003807f0136023c029806b00de15a4009807101621d5c08f808117f606da040c54b0ee6361c271837680df001c00d801300e201fc04d808f0ee6067405880530eae02040378dab20a6361c738854b1226245c40488b717b6185c0bf837a810302c4003905301020014046407f80fe023c00680d1016501fe058800700a632dc03f854b20a501fe0038cb70162414c65b8007014e010400d8527033a004c03887730d1a02c4035802b00a637343da806f1b5646b43858c0f06da0714493879b00fe3fe42498344816300ac0038a1b000a010405887b5179237ac4fe40b1803600ac0488a1d000e286c029801300e201bc3b8836d1b0e039c1bf891707b622dc058809b011e35142a583a081631a3c5634007a06600ac0588081012a37ec059800d011e1ed497880410036001c015806b0ad23814029854f002601c45c688ff10c2241c6548905117e1dcc33484b11ba214cc2978bf9025604b406a88090c3a187c10f825f0686094c81281bc81ab014c2a7802b002627f434c8a230c2a1cec21f83a3039d) (q (ReplayFast.packedGroup 6 0x17c51340cd8622278c6da80a989ae00ba04bcdb5005e085c99681fb0622278c27080910006289c55e8ac1015223cc95d88c91cf6025c63340a989c2003420a802f1b6a085c18889e30006289c996805f958223b4006808f058a286405487731456225c0c581f2807300bc0688db48023151c0474003805e36d4351806100864cb401c80030022012425288690f8a3acc2448fbe802300bc6da8039265a000c00892bb00861a8c51084d70f522874205805f019a288c08688ed11d623d45b38beb116e1b440808a1b0222021c21180850e0a0f1c77590591c71044624784a31f82444c6a0410189760b5476f881d011e0f6c2a490131f99017e26b8a1d14421ea402186a3143205c43b8836d1226245c4498ba7116e311c511816314360dfc72a83db01be1084076848f1a45004635180610086004426b840b02e5000e6da80430d46147c28685191442287450d805f145a003404780030a960404086405f805e0b1402f40cd8da2010c3518e6f1daa1b8c0f183c922260c9471c8791019205a408a405f8f26143450e8519143612a428f8a21012228640b8877106da244c1bf8ba70eb219243239094807300ac00492bb0072147c28685191442044450e403980be002495d802f019a286401c817106da023c2cd8f9b00f228741fd8a2080bf002495d802b005e36d43518061265a244c02f8ba71442135c0868a1d0d9e3294088cc8d1435033600492bb005600b46da80430d4600bc0668a2109ae287420587a9191a312c5e18a1b0de20e4c1cc8b7d0222091c04740cd805e36d43518061008601244348eb307ca03da01cc00d005e36d43518061008600e40b8859b1c5e024402484a510d23acc21183e5090210ac58891e107b100e6015802d265a244c488805f174e2dfc51092a10abe15240868e8b1435007600e802f0622278c015800d011e00242e79131157a289c94c851f1966286401c81490199017e00e802f1b6a0c444f18913122224644448ba716fe1fb4021851f00923acc02f8009157a1d62066d34d0a92286c7458a2280bf127418889e30a3e36d4021802f00d2287401592bb02ca11f40bc842107760f94240805f165e38e408d80b5019a2e3c50d40f782ba00ba02fca1925324b6c1b689670a921aec305860d01ee067c3a382a3073900760178db50622278c00e80430a3e059402482071d650076015831113c600bc006808f0012229c513911f058a057450c801d00be057c89a90e3143623b45bf814882cb1a8c34e8b0080d303ec1fd856d0042457414b829f00d205720b1cca507aa14644aa86e4821f1dc43cd4005800a043a057c005015d0586002845682af00142c7414d800a11b20a2c0050e11011e002804681f3001407c4131800a1822097c00523250496002920a824700147c5411f800a431a08cc00523b1045e00291ce820f00146df4103800a3a4207ec005185903de00287c881eb001450840e3800a2a3a06dc0050f9d02ce0028a3e814b00145534093800a2ab2046c0050fa102060028a7480f70014532406b800a28a202bc00513ed01060028aa0806f001454c401b800a2ad2009c005151e2ab4532855f001206dc01680130b361684047801b0de21d141958608803700140168009151e2ab400d8013036e1684047859b006e23fc428804114a60db419f805700de0484035406f800a47aa035cb750f1d015e0028a53001228a4073830313ee135c7314041859619ec4a08139008204fa01bc005151e2ab4532855f005a30cc5c68a2900530afc0e04013800a29942af8009036e423c0e08013000a29942af8911122e2dfc45b877d073617ca00dc005151e2ab4532855f001206dc0168a7508ae423c0e0801b0952157c3be8b7d120a23fc0d281a11112224c5b18b9b098e139c74a8bef051203f200dc005057e431a009cbef058a28fa004c0050e461e4c006808f0e06015c03d808d005a02040528013003608dc15980370012255c5478aad15322a8453a845714ca01ac07b80f5077601bc62e40098f260acc0068237005a023c391802900122a4454d8a771546299c7298c470d46010c08040298052252c4a7893b127e19b481540098012298452c84050206297a004c00915123d6c5454009812637cc2ce8a71188e00244764093860a0d7c45885f30be20e6c3be890511fe024c4448861101a45ec2978c3108920e8c5dd406b800a1e4c159800d046e00b4047872312ae2a3c5568a99154229d422b8a6501ea03dc351806f22f60efc05988b31162224c5bf88630b5e3d2c214806a816700144ab85f115a6123c4fb835f00862244231841c80df22145b3888917d622c448285af0be23d2c0d44037820e00340478793256612e43ac88ed117a2f945bf8b67046e00b4037803706be2982037c06f14bd00de25c802d056602ca00dc0a500260204046807b00ae1c0c006808f003649b43588425076e041c01b80e30a9e029c381805700f6023404080a50026006c083926d0d62109401b800d076e038c047854f01b618c2071d2b31ca6036e35180da806f00b4006808f006e2a6c53b82c3154612c48b88c46806f00b4006808f060a045c01b8a8b14e228942ce80e2822f0c14006808f1be629bc51180e389620af4297916f013500de016800d011e311c07182bd03620be401b4107800a1ac4212802d001a023c54c8aa114ea) (ReplayFast.packedGroup 6 0x23ec11d823d03d6307a031c03b010200dc05280950de21bcc37c86fb0082018c489820100d60af4100806b109a007403d84a9038203640598071018e013440480430d22439c30d861911f603a411d81fb2145018e05286f300821bc40e0836d1f3605fc100806b00c60af4026c07117aa031a01dc0950076036402692590f32244c5d387590036023e0d380ae809b0074026801b011e0744523408f803a302c06c8f17126a12a43ac8a4f1b8a23b2026c04d148e24d44898ba702be0be40688a32809b023c06c85e91e2e24d407587970f32294449b85b706e219dc0eb875910fa23b44798b67195205e40268497072e1cb201dc03b25ce1bc454a830f1416194c9a3403b812a00ec00d911b003a3a943ac88ed01b202e4379810105f24e8205cc4a91b8a2a7a01dc6f1012a00ec18782f9140a194c519403b8076023e4898ba7011e1d6201dc03b011f02bc33b81a0807703ac32280d9003a023c2d88f9b1b0e0a240fc8a450df202e443b803a811f0c14075801d040a02e441786fb0df205fc08886450de217a4104875911da23cc47588bd19522fac18882f903e2023c0a380630071023e0eb887d04ca03bc1e081b303b618ca031c58b011e018c81341db8c56186c0ed4209803a0c3c17c8a0301a228c2102c6f105f228f4329821284070bb410241fd80d6046608c830103f9080608c83010ca603d20fec0d101e907d617b80b28077058c3ac8f9b0b6223b4475836f16ce218c5f5803a83b7228c66b82a903b507465b28758834f0be40688114834303440a44195861a03d20c7c173059905f60bf806f017a409a0bcc265062500ee08581f1007639520a6c30f06220be450589f100d228e206cc77101b1042e2558dc681df125c183872e81d716e427f8d8701b102de501806913d1023e2c580ea81070a1405c406f8312074200ec10b003a080403586d70a7207fa00ec08f001207f410080370106010430b810b011e011410481c10672012c3b980b701c62f6c00d80a506020c0c07a8057029a02040b084b1112e202c4048803118a234c42088550fd2374405181d9003a0da414386f7040601bc1ee8e4705b5007630b84b1112e231400e40a38ee604ac1b5401d8502007435f8265035e075c1a183df1799007630b880b1082225c46988c51d460c5c397801d060e10fc29740838216023c0228201041202dc017830101ea085c0518713010605f47c440ab847e03ba051c0ab014503b62f985f1092612540d0408f8216033405b810b040201ac04780a986020c0c07a80a900ad023e085820100d608240e0833906da1dc405b803702c202040738d870606244402b885300de04840478ff90c2e010417680d10165023e28c8195011e066c0bc81a703ea063c07642098216081e162802e840b0b14059417d858e05f2100c0b70216003209ec0bd011e04e609c813d0e8905c650e85b102e102de0fe85830a2202da0ffc30101e907f6085802e81c32a4c1b68a4a8077038401d41f995560db4528410b857a01c40639175021507de1ac9172827f25340b04139827207cc685813e83e705cc358400787be001a0f4d109011d02e637d80b881d71ac405e806481d303ac0748046820b12c42a58e55098e037c08241e389561d642a58c3483c3010c34e903683bb010c34e849d0a3e358423e8d5283ab04e40cd418b82f2062c0ce41d3817a067200ac69d002907460bf819c829b053471841cf95a6038a0a5c0e300f6152c255804117b602040b0812525ea061c44f88050fee221426383c50296121a098c0930abe04c20bdc02f02f6031a0e3c30300ad07165ed8211008e06bc0e983408343068c0d083d683870c6418f8231025608420dec3dd077e129a07bc31113e9011602280030e26000c07b8667042e00ba07bc00307d203da029c91f00a501166da806a803b15340de4003803a01ac01784cd000500760358009144e01140f98a23009600b451586bd005e000c00e85c9058a287450c84b126bd01160048045005d05d62888174808b01141628a18808b0714515806b012e012c19f8045143632cc7be4045838a070c510801d0386288403582f9142e04242e485cd0c0217fc3018e8707ee0f540ba841b1d6e01120e2c1c314421ee42668a1705ea20d44fe401d80d600bc131801c838701ac2f4800c837b154418341b589563d747be41b38eb223b45b384691e9e0abc1784181835a060430641b180420fea012c59d0049042e08580888353149c21c408f8a8a023a0cec53f011d066e2a0808e827f04fc0474137826e023a0ccc57f011d04d609a808e827304e4047413d827a023a0cac579011d064e2be808e83231754047418b8b82023a0c4c5bf011d06062ba808e82ff15cc0474179886a023a0b9c437011d02f6217808e80771dbc01d40258a9602f2000c025000101f63b7807c82df1dac39e416b8a32083a0b3d347006d05963368c528217147c08541638ede137a0afd1c70101055e344826a80c31a8c03041499586029208ac4450165044610d8bda82034cb402040cda57606da04bcabd00d502466d980f480bf0d4c016400d860a000e6da802f0622278c0668a1d0122025c021800d257603449968003144e2af473d8ac118ce34cc0c4877101be055c50c895305d500366da802f001a0344512400d819a003420a802f1b6a0c444f186450006))) (q (ReplayFast.packedGroup 6 0x6dc03d8037016616842a580790956060c031891080df4ad48ea84ab0ee60be451b8a3905aa16842a5807914760f34488406390c603f4764852e805300a415f926680bf003c02f8063058a1b440ae81f302e61c1c35b8b47109639bc39a8b5280c7017c007806f00c600ba03ec0210019018e34a81ba80bf003c010801d00be06dc03d803700c60b140e0877106da01f4035830300ae023c18080f50bce010408786171226135c092408f80be0084031807d00d60c0c02b859b1e0e058203ec2bd00c7018c017406f801e1b44047800f0da204e4037807d217a2e8a03ed113066a092403e879080df1b4409c818f0021018e02f80b3024606dc00786d100c60afc0e08771018e01c40538193017a1e4419b806f0f3607a4488406f8b3601ba053c0af0da23664813819900ca0ad40fb81eb03ca06ac065813302e635ec11a405f8042003415e805e811f064c09e407d8332019202fd2b50042003415f805f0ee2499a02fc0631aca0fc44758b63001e0afc7c686d10de2017a031c00f0da21c0402fc1f30f1d016645b82ce807722c4896403189562d9c43184c700621fda007c02101b60164007803b106a041a02cc03b00be010400e807b014a051401b805900c61dbc255856280c7018c01d802101b602bc036c0a900d5016602f801b007600dc0208059003a01ec052802101c6036c0a2859b0b4216ac2d680af00d601b40e0806f00fa06640ea407da226008406d87f280df064c0e9406d8c2e1dc41b689350672244c4888915101222fc4248c8110a632a425684af03b22f1c18c8e4704fe0712031c03b00be010401b861700b2007403d80a50042036c0a2808102c212a427180af00d6385410181c080bf00ec01080db00be003c269806b0d0a07fa02fc03b03fa016401d8037003a008407180db028a3f4c02f80af0a9216840318917116e073c02b806d002e0af4063406d80f612ac07185a11222218c29787f71226224c5ed80811aaa3a241d7880880c7008401d80e3028a036c05785a10f3a00a202cc03b014a0514379805900d604640204059807600840a286f1003a01ec07180db1fa6017c05785490956168402c89131222245c4498863116e14bc0e7842500ae1ac42c5816d02d20af400280c680b302bc60982bd016500ee01080db00c6008400680590036008406d8145003a02bc01d806d1d4a32fa036cfd30a92017c3ac88eb11ea2d8c45b8bb300f900ee0108059028a38fc01d88eb16c624d415f8a4a80b3008406d805900c7003c006405980da00840a2806f126a01640538a4c80b301bc02c80630042036c0a28677197e02bc006406f80b2023c031802101b6051437886f9019201bc006807d8eb223b44318fd300be02bc2a4859300f216840f187f7023a01f2064c02100b20be4006802101b6051415f80af00f228ba062c759016f0be408a40af9fa606640c98d990fe5023e0108145003a023c78b80a7857e0032047c01d0de20be4518865304e5018e031806d92262e9c047875880c700840a28063126a294403682bf014e481a036c14501b601b43cb805f0019018e0318149014f39a407b40638de20074010806d14e60524031806f8cd22f1405740638de2298c3ac88eb17d63b7c1ed8667042e084a02cc02101b6051402c86d7001e2d4c269878b14421a141058a4b08ba444a02cc021028a3c9c03188eb16c601643cc80e11e4e2d8c1d5406395123e4417c8a0901a228da02cc6f10042016432980a680b3008457a403b951a2b045454021803a008403780c9036e01ec02c86e7006e01ac062803b00d21b9c03581c106da036402086170da21f14040812512260c0407a80b700c5032606480210dce0332064c02100de032457d80590dce034c4758b6300c60c14077817080b31b443e2805880c301840d840e98956155c92040d3821a040202cc78b00b205fa05bc76f0b621e8437884a50d461d0a02cc6e70da21f1457d8b530f1602dc683805915fd032601080c58da21c0435980b78f8a2f8c0a7840c813342d4511405984e21b7c35b8059035101be01086e7005d018e3e2817f17c500ee57d8021804200ec36b8063057a041c035869d060633f4737863b00ae07b41e4851f0086072471c80c90235018e010803b00c6013415e80cd060a39ec04b8c0b1b75018e0108063057e034a031c6d70d3a2f5c062404d8dae04a41e4815c807700840178071007e031a010c01d0076141404c81b7014a01ec01b804d00420104379861700c60b143b784ab02220702034c3030602015c03480f4809b026401b801d00f602940db803b005e01c4063804d002e162c03780408133026401d8505003a0534187831101d603bc03180b7247601a44fd40b7816e12ac01080e90c2e1bcc15f80d901fe04466e9893481ff280403489e681df0ab40348db481d303a44f940eb85f200ec0a68099003a290c0178071018e28c402680170b1628ec037c17d0de6185c3b784ab057e374c7c64063831201bc27a8173058e03fa010c06301d61c5c01040eb80c6454c27840e980d22832033c49d0841018e1f78ecb004208aa01dc145003a025406c803b00f602040e084a900c624d4489806701d20af408340e9926a244401b80d1017337140204067806e00740178071018e2024026851f0086185c2c580410d2202e435986b706c2107c36f80668173) (q (ReplayFast.packedGroup 6 0x1a54252851f00fe00cc021848907a6337c03281ad03b9031610a843080ff129403f4087894a1a8c021808702d611f480f4005800a04c2029c00500a5007600e81b4805700140154013800a004a061c01d02a5030600e845e8003007400040bf803a054205dc01d170502e600e84f8816b001414e40af800a09f2055c01d1f1902a600e829a814f00145804099800a0d8a049c01d1a31024600e91e8811f0074092408d803a421a03ec01d06a101e6002811680eb00748144073803a0d3a037c01d1cfd018e00e880480c3007444b405f803a360a02dc005148101660028092809f0014046404d803a0c62022c0050ddd00f600e8778807700743bd40318d9202fa014c1730d71008638084a50d120a6200fc0050042007c01b8029022e006c0528005003a024c03d804b0aaa010430b86bd00d63fec3bc8905117e22245cf81e7000a024c0258f7b00f500a60fe801f804200e400f8005060a2c02010c005005200840094029801a008600480230052010403d806b006e06dc0178021095212ac0408505031238bc0e34021805e01ec0358031000a007430b880511fe024c33780f5007600843138d768077007405a80c100ae147c021803300c2046c1ed808101be077a018c005003a024c03d8617100a211447f88bb00d600c4010811f0c521dea018c0050c2e024c169862f0986016a014d2d300120c145118a2d004602645128029005b03bc0174029800a0074515892f143a001c3ac8e7f11da23cc4758b6716fe23245b18beb1d1a050c18e86c902ca09743bd4023804601ac01785e703fd008e6da85e7005d0086788801d800a00b2008c0810962038c70e807a801f003c34883ef03220d5a007c88d028202b455c90a902e60042003ca1b09522872002c00f00120074010807b007618840078005008a012c3bb803100b2038c2a586d7009a0b140e087730672018c44888b111a6001c014825706020c0c048805709ae02040b085f3033e0e640119114805300840528777003a003c002803b0c4200c402c86d7009a038c1628063112222c446980070552013c025807b0a96124c02281c100be010418083030122015c26b808102c200f47d785f310ca219c1cc81d7068600a4120864b051500f6010800f000a011400e804b00f60294018805901c6013402082c50382018c44888b10eee00ec31086d711a6001c18180570602024402787730a9612ac04081611f5e061c1e280290c8e4bd2003c04b008a01ec07181c1000e0ce43b9854b014a12ac5ed806f0612125422584412092422c2f884c5033e0694040859b110a015c3e580fb10a2218429b8121007a1acc05587b280df01ec07181c10ee6152c0528bdb06020c0c048805700de03b426b8160800f0ce42a581a301d2030c093800680df010407180a5054a1bdc235872b09ae1254040814b0c8e3eba031c00f000a0114010803100b2038c16281c100961dcc01d86d7003a01ec2a584ab16ce218c2628f410776015c3208425089e14bc0b0830103c2024202fc2cf014621444574059899a003a026c04d0077003c0048021006e0164007804b0076007403d8005008a1e4c3bb80a5003600bc18083030122015c03188911162231426b80e30a96124c167804100be185c2558bdb010205840de8ed90be6067c08280231116227c3f481d900a206fc185887b01e63a243b9815480c700840078005003a012c01b8059005e010430b807b0956225c3b9805480bf1afc1e082bb021501660078005008a00bc18080d1012100ee00784cd006300140174021800a003c00fc3050089001615e80c7000a0afc34e81ba800b0af400240079112056a002c00f0096007400f807b0042038c2a58037000e13842558bdb016600c402086170012029400d82bf03821dcc1b3880325ea202444b880501621fa446483c1077e215442e88b3112222140e582cf0926131c0e680750422070c05a807110e620fc118800507c209540cf8bcd0e4a2cf2018c00f0076001e15e80068053003c02581c10ee6007403d854b09562f6c2f98493033e01cc011889f11aa14bc6308728804722244498104800f007c040800f0096007403d84ab0166008407181610a9631d402b80070dae00c40bd4007818e007c01b80810042038c007804b003a01ec25580b302c2008c02086170012029415f81c10ee6001c63c4023801e1c4c61e83e90f1d007e15e800f009600a4255801f00460afc0dd866915ea152c65383bb1c7a07bc06340318e260d1c3598185216d007e15e9347057e0084168801d006247540078009009612ac57a80c511da23ac47a8b6717d622dc5a484c5098e0efc17c8a2f0ee621e400f803b1b8a28ea01dc71307de30f4063401f899e28cc1888e511d2a007a018c029001e0084025854b15e900a600e91d48043003c3dc80ba801f0074010800f00be00a4031806f01c601ec2a581b70ede16840188037007601e402ac2c5038100ee25586d1122624444448863098a14bc1dd84250c761a5c02a4031895606dc3b7806b01c62f6c01881c101ce01e42f380b9122100c62a5876f0b420c5401d8911122e0164018403b862a152c3b785a102c61e6c01d803196ce2c0c018406f80c601f2018cb67095613141df8f21083200c2031c2bd005300bc014800f17c2031a014c05f001e1b44010801d005e00a43b9806f01c6) (ReplayFast.packedGroup 6 0x700a20004004800700061c4c32980b30d22352c0568329010a014c02782f7031a015c021851f269d000e04a8047000e00040028123016606dc006800b000601ec81d809d01c6006404040038002022c001400b800e011c0e0833f000a048c0db800d0076426c47f86f110a2013411f80290059000e04a80070382000c01b81b7001a003c05980470016012484d9163212204ac09680830181003e06880008007000400380d1036e048c04a800b008e001c000800901a2000c0598691006e00340e0934d067e426c84888ff0de2058442882f7009a015c11f8043003e1ae401486dd0d66005c05e802f00720112006c00b008e000400386bb0d7a008c01b4001800e00140588047000e0044009807b0d3a003400086bb07760f2400a804b0aaa003a00ac00b008e001c02081b70de6426c16681c08027001c00280b10022001400a8070802302540048007008e002c0248079009600dc35e801b000a02cc02081c1269a0cfc1b3916326c2241448388ff012222fc6408ca910a22cf418b804d0372090a005c009000e0292004c009000e011c02480050166002c012807b0e4606dc015808100ee0172007cee51112241401e400b801601c4003800b00ae00740ca400b8026002c0078011000e011c005800f0a3e129402581b7012a00840e08afd004e4242015c93100150096003802b00ae0654003802b00ae07d400ec5e70017002400e800b01a9007604a80d5007e001c0238049004a01ec00981b703820db419f8041006e185c00e8081095200d403180f9011e23fc2dc85b710aa244c4b38075009a02ac0188283042100760038047004a01ec00981c1067e010401b86170a1200740c484a50d4600cc021842307660d84611819c804b00ac01f4013800e004c01280d480a303d4002812e804b009401f4049800e2f6a023c00700b100fe002807080032afc0004039a2e6000201ac13b000100be0658000805b1e3c0004023868e000200fcbd50001005e84c800080231aec010400780020afc0008017003e000401f80050072001c0258023016e05240b386bd005632cc008402b806a0002011c009000d007e0029318800f000400382bd2631001e0008007002f0af40384007800200fc0028039000e052405b81670d7a005c17c80b4802f1d645c0803a800f00140038017263201c4007c00117aa2bf40074017800a4ad4003800126321a2c01c8071002e0224021813f018a4264680805f04a224445bf80cf017d001e000800526320a4495a8007003e2f8417c809b147628e458688ed0c2e018200fc001006a01c2003c001007201c498c802b0a12001c34b81ef1e6a1f6406e82df12be1aec19b8099035a008c608400780564c640388039000e142439182f9013628bc4998a3111da23ac5bf835f16c62e344b38189126a152435d86f10316066c00f907509e9001e000850901ae45dc7bb878f02260ecc27982b522e6166c2e585ff0bfa001c610402b807200ac017802c80730be402d402f80022f8498c402d85f202d451d8a39015e19b405d402b800201c40449318804f166c0c0402581120002008c0110079008e2cd90c0803f07cc09a8f53026d006634883ef082d00462aa826c801f000425286890a3e010c019909902ae0fa400780cb01e1003e2ee912f003100365c9800080172f8400040078d761d143a44005857a000600081fd00720002001c017001d000601780050006012c00f800b00b202940208007010212c4180830301ea015c16281c126c2003401b866900860054163807b08de241444480010212147c02480110b9a180c7f34011914e098c3d980190ace019a006c0050006002c18082c50382010400f80a500b2047c025801100f6007423785550c3a187c48288ff1112212442880a3001a2c0c02c801f014a009c46990250c3e18745ed821902ee0d040cb86c308d6024c2488046801b1bdc37a800d1d0a011a008c00b000a000c1818057060203d40258007010212c4020801f014a01640e09361002a00da006c0590dea0d0c023883b025a095490040078016001400180070b920c0c1fd8056801700141828002800f001400f804f0f9500160178007036e007c05280410de600340028081001623fc5b1893500a9002e02c807b003e02940358bdb0046002c488802700a90016003806b00d20012006c00700da0012005c0b91f86030c1084007819a00ac0058005003e00b40808305143a24bc04b8a271cf6001c50d8759013e01bc47688eb16fe2d8c05482e51ae9002e002801f060a029c0ba8db4800b00bc00f8145001a029402086f301c601e4005807b058a0012005c2e1003e029402086f301c6016408f806b0606015c0818065064d000603d80810962038c02c8001004e056444888b1004900060b0808100f612ac02c80e30a9e2f6c7c980110ac22c0c000913702de224445880e50119000636186c500a221ac1e2800b167e12cc000406d803e01e40ba810680cb152475b402380e602a403e81ae803f008c004807f00d6071c036807f00d6028418080f500ca01fc036802f014201ac180801f01e901fe156806d014236d40328db500da0284017801f803e145403f86a302d6161404340a180da00340b081b700d601640508207038101b6017806d018e01a403540c7805a01b6006806c80cb)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469483 : (runProg 6 (evenMask 217) (s2469483,get4 s2469483 0) p2469483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h89 h100 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469483 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,Z4034,Z907,Z907⟩,(R u100 Z1830 100),Z2467⟩,⟨⟨(R u71 Z310 71),Z3692,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z1997 71),Z2675⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,(R u32 (R u28 Z1386 28) 32),Z2252,(R u117 Z2833 117)⟩,⟨⟨(R u7 Z703 7),Z3959,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1575,Z2366,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3443,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4055,Z945,Z945⟩,(R u100 Z1850 100),Z2541⟩,⟨⟨(R u1 Z377 1),Z3739,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,(R u100 Z2048 100),Z2691⟩,⟨⟨Z580,Z3898,Z580,Z580⟩,(R u89 Z1455 89),Z2268,Z2857⟩,⟨⟨(R u32 Z749 32),Z3977,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u1 Z1644 1),Z2385,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3538,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,Z4075,Z1006,Z1006⟩,(R u6 Z1915 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z437,Z3780,Z437,Z437⟩,(R u121 (R u89 Z1251 89) 121),Z2126,Z2766⟩,⟨⟨(R Z627 u69 69),Z3920,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1487,(R (R Z2325 u105 105) u125 125),Z2903⟩,⟨⟨(R u65 Z821 65),Z3997,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1710,Z2410,Z3301⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4117,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1951 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,Z1322,Z2170,Z2790⟩,⟨⟨(R u70 Z667 70),Z3939,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1530 u96 96),Z2342,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,(R Z1768 u36 36),Z2430,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3403,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z4040,Z919,Z919⟩,(R u100 Z1835 100),Z2481⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1130 7),Z4140,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2003 71),(R u100 Z2679 100)⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,(R u28 Z1390 28),Z2256,Z2837⟩,⟨⟨(R u71 Z714 71),Z3963,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1581 u96 96),Z2371,Z3204⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3465,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z4060,Z952,Z952⟩,Z1879,Z2560⟩,⟨⟨(R u65 Z396 65),Z3752,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u32 Z1178 32),Z4163,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u57 Z2067 57),(R u117 Z2729 117)⟩,⟨⟨Z592,Z3904,Z592,Z592⟩,(R u89 Z1460 89),Z2280,(R Z2881 u64 64)⟩,⟨⟨Z769,Z3981,Z769,Z769⟩,(R u1 Z1653 1),Z2389,Z3257⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3566,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u117 Z1039 117),Z4081,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u6 Z1923 6),Z2600⟩,⟨⟨Z448,Z3789,Z448,Z448⟩,(R u121 (R u89 Z1258 89) 121),(R (R Z2141 u44 44) u58 58),Z2771⟩,⟨⟨(R u6 Z635 6),Z3924,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1494 32),Z2329,Z2909⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4001,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R u100 Z1722 100),Z2414,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3635,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4122,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,Z1365,(R (R Z2194 u44 44) u59 59),Z2794⟩,⟨⟨(R u70 Z674 70),Z3943,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1536 32),Z2348,(R u57 Z3106 57)⟩,⟨⟨Z880,Z4021,Z880,Z880⟩,(R u100 Z1775 100),Z2435,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4045,Z928,Z928⟩,(R u100 Z1839 100),Z2485⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3718,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4145,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2014,(R u100 Z2683 100)⟩,⟨⟨(R u28 Z530 28),Z3882,(R u28 Z530 28),(R u28 Z530 28)⟩,(R u32 (R u28 Z1394 28) 32),(R u100 Z2260 100),Z2841⟩,⟨⟨(R u71 Z723 71),Z3967,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1585 u96 96),Z2377,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z993,Z4066,Z993,Z993⟩,Z1889,(R Z2566 u58 58)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3759,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,(R u57 Z2076 57),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3908,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,Z2298,Z2886⟩,⟨⟨(R Z789 u96 96),Z3985,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1661,Z2394,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3589,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4086,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨Z457,Z3826,Z457,Z457⟩,Z1269,Z2156,(R u117 Z2781 117)⟩,⟨⟨(R u6 Z644 6),Z3928,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,Z2333,(R u57 Z2924 57)⟩,⟨⟨Z852,Z4007,Z852,Z852⟩,(R u100 Z1730 100),Z2419,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1974 7),Z2652⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,(R u28 Z1378 28),Z2214,Z2806⟩,⟨⟨Z682,Z3947,Z682,Z682⟩,(R u32 Z1543 32),Z2357,(R u57 Z3118 57)⟩,⟨⟨Z889,Z4025,Z889,Z889⟩,Z1784,(R (R Z2456 u44 44) u64 64),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3425,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4049,Z935,Z935⟩,(R u100 Z1846 100),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3724,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4150,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z2034 u36 36),(R u100 Z2687 100)⟩,⟨⟨(R Z576 u92 92),Z3886,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1450 u25 25),(R u100 Z2264 100),(R u117 Z2846 117)⟩,⟨⟨(R u71 Z730 71),Z3973,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u28 Z1593 28) 32),Z2381,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1001 u92 92),Z4070,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨Z425,Z3763,Z425,Z425⟩,(R Z1213 u96 96),(R u57 Z2083 57),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z616,Z3912,Z616,Z616⟩,(R u32 Z1482 32),Z2302,Z2896⟩,⟨⟨(R u1 Z798 1),Z3993,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1687 u105 105) u113 113),Z2401,Z3293⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3613,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),Z4113,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,(R u89 Z1301 89),(R (R Z2166 u105 105) u122 122),(R u117 Z2785 117)⟩,⟨⟨(R u6 Z653 6),Z3934,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1525,Z2337,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z863,Z4011,Z863,Z863⟩,Z1744,Z2424,Z3320⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3666,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4131,Z1110,Z1110⟩,(R u71 Z1988 71),Z2660⟩,⟨⟨Z507,Z3867,Z507,Z507⟩,(R u32 (R u28 Z1382 28) 32),(R Z2221 u123 123),Z2814⟩,⟨⟨(R u7 Z695 7),Z3951,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,Z2361,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z896,Z4030,Z896,Z896⟩,(R u100 Z1826 100),(R (R Z2461 u44 44) u64 64),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,Z4037,Z911,Z911⟩,(R u100 Z1831 100),Z2469⟩,⟨⟨(R u71 Z311 71),Z3696,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1126 7),Z4137,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u71 Z1999 71),(R u100 Z2676 100)⟩,⟨⟨Z521,Z3875,Z521,Z521⟩,(R u32 (R u28 Z1387 28) 32),Z2253,(R u117 Z2834 117)⟩,⟨⟨(R u7 Z704 7),Z3960,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1576,Z2367,Z3198⟩⟩,⟨⟨⟨Z35,Z3445,Z35,Z35⟩,⟨Z947,Z4056,Z947,Z947⟩,(R u100 Z1851 100),Z2547⟩,⟨⟨(R u1 Z379 1),Z3746,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,(R u100 Z2049 100),(R u100 Z2692 100)⟩,⟨⟨Z584,Z3901,Z584,Z584⟩,Z1456,(R u100 Z2269 100),Z2859⟩,⟨⟨(R u32 Z755 32),Z3978,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u1 Z1647 1),Z2386,Z3245⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3550,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4076,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u6 Z1918 6),(R Z2593 u122 122)⟩,⟨⟨Z440,Z3784,Z440,Z440⟩,(R u121 (R u89 Z1252 89) 121),Z2135,Z2767⟩,⟨⟨(R Z628 u69 69),Z3921,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1488,(R Z2326 u125 125),Z2906⟩,⟨⟨(R u65 Z824 65),Z3998,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1715 u36 36),Z2411,Z3302⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3625,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4119,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1952,(R Z2643 u113 113)⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,(R (R Z1348 u25 25) u59 59),Z2181,Z2791⟩,⟨⟨(R u70 Z668 70),Z3940,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1531 u96 96),Z2343,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z875,Z4016,Z875,Z875⟩,(R Z1769 u36 36),Z2431,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3410,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z4041,Z921,Z921⟩,(R u100 Z1836 100),Z2482⟩,⟨⟨Z315,Z3712,Z315,Z315⟩,⟨Z1132,Z4141,Z1132,Z1132⟩,(R u71 Z2004 71),Z2680⟩,⟨⟨Z526,Z3879,Z526,Z526⟩,(R u28 Z1391 28),(R u100 Z2257 100),Z2838⟩,⟨⟨(R u71 Z717 71),Z3964,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1582 u96 96),Z2372,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u28 Z953 28),Z4061,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1880,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u32 Z1181 32),Z4164,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u57 Z2070 57),(R u117 Z2730 117)⟩,⟨⟨Z596,Z3905,Z596,Z596⟩,Z1462,Z2283,(R Z2883 u64 64)⟩,⟨⟨Z772,Z3982,Z772,Z772⟩,(R u1 Z1655 1),Z2390,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3574,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u117 Z1043 117),Z4082,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u6 Z1924 6),Z2604⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,(R u121 (R u89 Z1260 89) 121),(R Z2142 u58 58),(R Z2776 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1496 32),Z2330,Z2910⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4002,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1724,Z2415,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3641,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1968 7),Z2648⟩,⟨⟨Z493,Z3858,Z493,Z493⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2195 u44 44) u59 59),Z2796⟩,⟨⟨(R u70 Z676 70),Z3944,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1537 32),Z2351,(R u57 Z3111 57)⟩,⟨⟨Z882,Z4022,Z882,Z882⟩,(R u100 Z1777 100),Z2437,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z4046,Z929,Z929⟩,(R u100 Z1840 100),Z2486⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3719,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4146,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2019,Z2684⟩,⟨⟨Z555,Z3883,Z555,Z555⟩,(R u28 Z1395 28),Z2261,(R u117 Z2843 117)⟩,⟨⟨(R u71 Z726 71),Z3968,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u28 Z1588 28) 32),Z2378,Z3211⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R Z998 u92 92),Z4067,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u117 Z1890 117),(R Z2567 u58 58)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3760,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1196,(R u57 Z2078 57),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R Z604 u5 5),Z3909,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u89 Z1471 89),Z2299,Z2887⟩,⟨⟨(R Z790 u96 96),Z3986,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u65 Z1670 65),Z2396,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,Z4087,Z1057,Z1057⟩,(R u70 Z1940 70),(R Z2618 u59 59)⟩,⟨⟨Z459,Z3827,Z459,Z459⟩,(R u28 Z1283 28),Z2161,(R u117 Z2782 117)⟩,⟨⟨(R u6 Z647 6),Z3931,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1514,Z2334,(R u57 Z2926 57)⟩,⟨⟨Z854,Z4008,Z854,Z854⟩,(R u100 Z1731 100),Z2420,Z3317⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3651,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4128,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1976 7),Z2654⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,(R u28 Z1379 28),(R (R Z2217 u105 105) u123 123),Z2811⟩,⟨⟨Z686,Z3948,Z686,Z686⟩,(R u32 Z1544 32),Z2358,(R u57 Z3124 57)⟩,⟨⟨Z892,Z4026,Z892,Z892⟩,Z1786,(R (R Z2458 u44 44) u64 64),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4052,Z937,Z937⟩,(R u100 Z1847 100),(R u57 Z2497 57)⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4151,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z2038 100),Z2688⟩,⟨⟨(R Z577 u92 92),Z3895,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1451 u25 25),Z2265,(R u117 Z2847 117)⟩,⟨⟨(R u71 Z732 71),Z3974,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u28 Z1599 28) 32),Z2382,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1002 u92 92),Z4071,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1905,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z428,Z3775,Z428,Z428⟩,(R Z1214 u96 96),Z2117,Z2753⟩,⟨⟨Z619,Z3917,Z619,Z619⟩,(R u32 Z1483 32),Z2304,Z2899⟩,⟨⟨(R u1 Z802 1),Z3994,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1693,Z2404,Z3295⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3614,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1947 70),Z2627⟩,⟨⟨Z468,Z3831,Z468,Z468⟩,(R u89 Z1303 89),(R (R Z2167 u105 105) u122 122),(R u117 Z2786 117)⟩,⟨⟨Z656,Z3935,Z656,Z656⟩,Z1526,Z2339,Z3095⟩,⟨⟨Z866,Z4012,Z866,Z866⟩,Z1746,Z2425,Z3321⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4132,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z1991 71),Z2662⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,(R u28 Z1383 28),(R (R Z2222 u105 105) u123 123),Z2815⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1553,Z2362,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,(R u100 Z1827 100),Z2462,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z4038,Z913,Z913⟩,(R u100 Z1833 100),Z2471⟩,⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z2000 71),Z2677⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,(R u32 (R u28 Z1388 28) 32),(R u100 Z2254 100),(R u117 Z2835 117)⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1578,Z2368,Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z4057,Z950,Z950⟩,Z1852,Z2548⟩,⟨⟨(R u1 Z386 1),Z3749,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u32 Z1172 32),Z4157,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u100 Z2054 100),(R u100 Z2693 100)⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,Z1457,Z2272,Z2863⟩,⟨⟨(R u32 Z758 32),Z3979,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u1 Z1649 1),Z2387,Z3246⟩⟩,⟨⟨⟨Z188,Z3563,Z188,Z188⟩,⟨(R u117 Z1034 117),Z4079,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z442,Z3786,Z442,Z442⟩,(R u121 (R u89 Z1255 89) 121),(R (R Z2138 u44 44) u58 58),Z2768⟩,⟨⟨(R Z631 u69 69),Z3922,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1490,(R (R Z2327 u105 105) u125 125),Z2907⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3999,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R Z1716 u36 36),Z2412,Z3304⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3632,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4120,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z484,Z3840,Z484,Z484⟩,(R u89 Z1360 89),(R (R Z2191 u44 44) u59 59),Z2792⟩,⟨⟨(R u70 Z670 70),Z3941,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,Z2345,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z876,Z4017,Z876,Z876⟩,(R u100 Z1773 100),Z2432,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4042,Z925,Z925⟩,(R u100 Z1837 100),Z2483⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3713,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z4143,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2005,(R u100 Z2681 100)⟩,⟨⟨Z527,Z3880,Z527,Z527⟩,(R u32 (R u28 Z1392 28) 32),(R u100 Z2258 100),Z2839⟩,⟨⟨(R u71 Z720 71),Z3965,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1583 u96 96),Z2374,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3488,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u28 Z962 28),Z4062,(R u28 Z962 28),(R u28 Z962 28)⟩,(R u117 Z1884 117),(R Z2563 u58 58)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3757,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨Z1186,Z4165,Z1186,Z1186⟩,(R u57 Z2072 57),(R u117 Z2736 117)⟩,⟨⟨Z599,Z3906,Z599,Z599⟩,(R u89 Z1465 89),Z2289,(R Z2884 u64 64)⟩,⟨⟨Z778,Z3983,Z778,Z778⟩,(R u1 Z1656 1),Z2392,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3575,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u117 Z1045 117),Z4083,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u6 Z1925 6),Z2606⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,(R u121 (R u89 Z1261 89) 121),(R (R Z2143 u44 44) u58 58),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z641 6),Z3926,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1497 32),Z2331,Z2911⟩,⟨⟨Z845,Z4003,Z845,Z845⟩,Z1725,Z2416,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3642,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1097 70),Z4124,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1971 7),Z2649⟩,⟨⟨Z495,Z3859,Z495,Z495⟩,(R u32 (R u28 Z1376 28) 32),(R Z2196 u59 59),Z2797⟩,⟨⟨(R u70 Z677 70),Z3945,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1538 32),Z2353,(R u57 Z3112 57)⟩,⟨⟨Z884,Z4023,Z884,Z884⟩,(R u100 Z1778 100),Z2439,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z4047,Z931,Z931⟩,(R u100 Z1841 100),Z2487⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3721,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4147,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2025,(R u100 Z2685 100)⟩,⟨⟨(R Z574 u92 92),Z3884,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1428,Z2262,(R u117 Z2844 117)⟩,⟨⟨(R u71 Z727 71),Z3971,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1589 32),Z2379,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z999 u92 92),Z4068,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u117 Z1892 117),Z2579⟩,⟨⟨Z421,Z3761,Z421,Z421⟩,Z1202,(R u57 Z2080 57),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z610,Z3910,Z610,Z610⟩,(R Z1478 u125 125),Z2300,Z2890⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,(R u65 Z1673 65),Z2398,Z3291⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1941 70),(R Z2619 u59 59)⟩,⟨⟨Z460,Z3828,Z460,Z460⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2164 u105 105) u122 122),(R u117 Z2783 117)⟩,⟨⟨(R u6 Z650 6),Z3932,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,Z2335,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z858,Z4009,Z858,Z858⟩,(R u100 Z1733 100),Z2421,Z3318⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4129,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1977 7),Z2656⟩,⟨⟨Z504,Z3863,Z504,Z504⟩,(R u32 (R u28 Z1380 28) 32),(R (R Z2219 u105 105) u123 123),Z2812⟩,⟨⟨(R u7 Z688 7),Z3949,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1547,Z2359,(R Z3129 u53 53)⟩,⟨⟨Z894,Z4028,Z894,Z894⟩,Z1789,(R Z2459 u64 64),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z4053,Z939,Z939⟩,(R u100 Z1848 100),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4152,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z2042 100),(R u100 Z2689 100)⟩,⟨⟨(R Z578 u92 92),Z3896,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1453 u25 25),(R u100 Z2266 100),Z2849⟩,⟨⟨Z735,Z3975,Z735,Z735⟩,(R (R u32 Z1611 32) u64 64),Z2383,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1003 u92 92),Z4073,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u6 Z1909 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z431,Z3776,Z431,Z431⟩,(R u121 (R u89 Z1246 89) 121),Z2122,Z2764⟩,⟨⟨Z622,Z3918,Z622,Z622⟩,(R u32 Z1484 32),Z2311,Z2900⟩,⟨⟨(R u1 Z804 1),Z3995,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1698,Z2406,Z3296⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3616,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1074 6),Z4115,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1949 70),Z2639⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,Z1312,(R (R Z2168 u105 105) u122 122),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1528 u96 96),Z2340,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z868,Z4013,Z868,Z868⟩,Z1760,Z2427,Z3323⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1993 71),Z2665⟩,⟨⟨Z513,Z3870,Z513,Z513⟩,(R u28 Z1384 28),Z2250,Z2823⟩,⟨⟨(R u7 Z700 7),Z3957,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1571,Z2363,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z902,Z4032,Z902,Z902⟩,(R u100 Z1828 100),Z2463,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4039,Z916,Z916⟩,(R u100 Z1834 100),Z2473⟩,⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2002 71),Z2678⟩,⟨⟨Z524,Z3877,Z524,Z524⟩,(R u28 Z1389 28),Z2255,(R u117 Z2836 117)⟩,⟨⟨Z709,Z3962,Z709,Z709⟩,Z1579,Z2369,Z3200⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3454,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4059,Z951,Z951⟩,(R (R Z1875 u5 5) u53 53),Z2553⟩,⟨⟨(R Z391 u25 25),Z3750,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨Z1176,Z4162,Z1176,Z1176⟩,Z2061,Z2695⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,(R u89 Z1459 89),Z2276,(R Z2880 u64 64)⟩,⟨⟨Z761,Z3980,Z761,Z761⟩,(R u1 Z1650 1),Z2388,Z3247⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3564,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u117 Z1037 117),Z4080,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u6 Z1921 6),Z2597⟩,⟨⟨Z443,Z3787,Z443,Z443⟩,(R u121 (R u89 Z1257 89) 121),(R (R Z2140 u44 44) u58 58),Z2770⟩,⟨⟨Z633,Z3923,Z633,Z633⟩,Z1491,(R (R Z2328 u105 105) u125 125),Z2908⟩,⟨⟨(R u65 Z830 65),Z4000,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u100 Z1721 100),Z2413,Z3307⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3633,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4121,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z487,Z3841,Z487,Z487⟩,(R u89 Z1362 89),(R (R Z2193 u44 44) u59 59),Z2793⟩,⟨⟨(R u70 Z673 70),Z3942,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1535 32),Z2346,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,(R u100 Z1774 100),Z2433,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4044,Z926,Z926⟩,(R u100 Z1838 100),Z2484⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3716,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4144,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2011,Z2682⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,(R u32 (R u28 Z1393 28) 32),Z2259,Z2840⟩,⟨⟨(R u71 Z721 71),Z3966,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1584 u96 96),Z2376,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3489,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,Z4063,Z980,Z980⟩,(R u117 Z1886 117),(R Z2565 u58 58)⟩,⟨⟨(R u65 Z405 65),Z3758,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1190,Z4166,Z1190,Z1190⟩,(R u57 Z2074 57),(R u117 Z2742 117)⟩,⟨⟨(R Z601 u5 5),Z3907,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u89 Z1466 89),Z2297,(R Z2885 u64 64)⟩,⟨⟨(R Z786 u96 96),Z3984,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u1 Z1659 1),Z2393,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3579,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1048 117),Z4084,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,(R u89 Z1263 89),Z2154,(R u117 Z2780 117)⟩,⟨⟨(R u6 Z642 6),Z3927,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1499,Z2332,(R u57 Z2923 57)⟩,⟨⟨Z849,Z4004,Z849,Z849⟩,Z1727,Z2418,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3644,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1973 7),Z2651⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,(R u28 Z1377 28),Z2203,Z2805⟩,⟨⟨(R u70 Z679 70),Z3946,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1541 32),Z2356,(R u57 Z3117 57)⟩,⟨⟨Z886,Z4024,Z886,Z886⟩,(R u100 Z1780 100),Z2444,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4048,Z933,Z933⟩,(R u100 Z1842 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3722,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4149,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z2033 u36 36),Z2686⟩,⟨⟨Z575,Z3885,Z575,Z575⟩,(R Z1449 u25 25),(R u100 Z2263 100),(R u117 Z2845 117)⟩,⟨⟨(R u71 Z729 71),Z3972,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u28 Z1592 28) 32),Z2380,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4069,Z1000,Z1000⟩,(R u117 Z1895 117),Z2580⟩,⟨⟨Z424,Z3762,Z424,Z424⟩,(R Z1210 u96 96),(R u57 Z2081 57),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1481,Z2301,Z2892⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1679 65),Z2399,Z3292⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3596,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨Z463,Z3829,Z463,Z463⟩,(R u89 Z1300 89),(R Z2165 u105 105),(R u117 Z2784 117)⟩,⟨⟨(R u6 Z651 6),Z3933,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1517,Z2336,Z3052⟩,⟨⟨Z860,Z4010,Z860,Z860⟩,Z1736,Z2422,Z3319⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4130,Z1105,Z1105⟩,(R u7 Z1978 7),Z2658⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,(R u32 (R u28 Z1381 28) 32),(R (R Z2220 u105 105) u123 123),Z2813⟩,⟨⟨(R u7 Z694 7),Z3950,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,Z2360,Z3158⟩,⟨⟨Z895,Z4029,Z895,Z895⟩,Z1798,(R (R Z2460 u44 44) u64 64),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3441,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4054,Z942,Z942⟩,(R u100 Z1849 100),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z2043 100),(R u100 Z2690 100)⟩,⟨⟨(R Z579 u92 92),Z3897,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1454 u25 25),(R u100 Z2267 100),Z2850⟩,⟨⟨Z739,Z3976,Z739,Z739⟩,Z1640,Z2384,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3524,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,(R u6 Z1912 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z434,Z3778,Z434,Z434⟩,(R u121 (R u89 Z1249 89) 121),Z2124,Z2765⟩,⟨⟨Z625,Z3919,Z625,Z625⟩,(R u32 Z1485 32),(R (R Z2323 u105 105) u125 125),Z2902⟩,⟨⟨(R u1 Z811 1),Z3996,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1701,Z2409,Z3298⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1950 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z474,Z3835,Z474,Z474⟩,(R (R Z1321 u92 92) u122 122),(R Z2169 u122 122),(R u117 Z2788 117)⟩,⟨⟨(R u70 Z664 70),Z3938,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1529 u96 96),Z2341,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z872,Z4014,Z872,Z872⟩,Z1763,Z2429,Z3325⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1994 71),Z2674⟩,⟨⟨Z516,Z3873,Z516,Z516⟩,(R u28 Z1385 28),(R u100 Z2251 100),Z2824⟩,⟨⟨(R u7 Z701 7),Z3958,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1573,Z2365,(R Z3183 u58 58)⟩,⟨⟨Z905,Z4033,Z905,Z905⟩,(R u100 Z1829 100),Z2464,Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469483 ok2469483)
