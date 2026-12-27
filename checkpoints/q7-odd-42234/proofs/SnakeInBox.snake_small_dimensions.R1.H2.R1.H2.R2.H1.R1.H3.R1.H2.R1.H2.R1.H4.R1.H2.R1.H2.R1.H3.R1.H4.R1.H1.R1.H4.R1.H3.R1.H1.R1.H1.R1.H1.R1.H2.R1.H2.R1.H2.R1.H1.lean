import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153061709118554334) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 128657491050586) (lf 99517145063587) (lf 99517145063587)) (lf 17114325151) (lf 53332690018337)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (lf 15771984035) (lf 13356277897) (lf 1892455)) (node (node (lf 7896026205551489900678) (lf 16644087928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170915) (lf 1080987069898670224) (lf 7584194637)) (node (node (lf 6375858207) (lf 100065759117336) (lf 6375858207) (lf 6375858207)) (lf 66524816023577) (lf 136904298930329) (lf 132507192107217))) (node (node (node (lf 172037) (lf 1157564758855778496) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 131956831289446) (lf 56628540137507) (lf 56628540137507)) (lf 17248559281) (lf 141302345474265)) (node (node (lf 5570224147) (lf 3195211) (lf 5570224147) (lf 5570224147)) (lf 1941677) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 101715631349897) (lf 14362001415) (lf 101715631349897) (lf 101715631349897)) (lf 30789882642452) (lf 981902380672499858) (lf 62129856929839)) (node (node (lf 35736342732825) (lf 123156577386536) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280857) (lf 9224371956933029675210) (lf 2007267))) (node (node (node (lf 9739988966106397196292) (lf 3260685) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8486322024707362447494) (lf 13624729795) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 7315497029) (lf 1925227)) (node (node (lf 120407060603027) (lf 17046683655) (lf 120407060603027) (lf 120407060603027)) (lf 252231819058266134) (lf 423386199232135190) (lf 132507192090855)) (node (node (lf 8265006124671624741008) (lf 136351522422836) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1126004372394033306) (lf 53332690001951) (lf 8121024568))) (node (node (node (lf 1417373) (lf 3162395) (lf 1417373) (lf 1417373)) (lf 6789194545579406164104) (lf 56630687948871) (lf 57731139018789)) (node (node (lf 47832447049751) (lf 12885426181) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 13893198023) (lf 9224444023324234498250)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 66526963769431) (lf 9372026984762366017742)) (node (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (lf 69823216672799) (lf 140202833862871) (lf 16846250203)))) (node (node (node (node (lf 1204357) (lf 1148555359906676926) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 53332622901280)) (node (node (lf 270353) (lf 3277107) (lf 270353) (lf 270353)) (lf 3020251173) (lf 14564335813) (lf 57731273252903)) (node (node (lf 48930482233367) (lf 1105937) (lf 48930482233367) (lf 48930482233367)) (lf 12282388627) (lf 680003) (lf 132507057873125)) (node (node (lf 14966595743) (lf 123155503644696) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 52232909905995) (lf 132507057660081))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 136355146301546) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 9445746397716005191888)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 7969822190145161576596) (lf 15033171975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148056213) (lf 5906251796) (lf 69826572574799)) (node (node (lf 87046200935750735069642768) (lf 131952670539816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136901614182553) (lf 9224362949183415074970) (lf 2056403))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (lf 31339370061863) (lf 15235375299) (lf 15504023779)) (node (node (lf 83417800140907063963435012) (lf 1106053) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781505959783715651750) (lf 6376005711) (lf 61030076801067)) (node (node (lf 14698143899) (lf 11274616849) (lf 14698143899) (lf 14698143899)) (lf 105015777091735) (lf 122610110881943) (lf 140203907735783)) (node (node (lf 2885984291) (lf 119858981978166) (lf 2885984291) (lf 2885984291)) (lf 1482925) (lf 69825364451415) (lf 141303956283609))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (lf 828759099802173576) (lf 14430036163) (lf 468429893160960036)) (node (node (lf 100615582834835) (lf 14630821978) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 16040714439) (lf 9224435015574619766954)) (node (node (lf 14832345237) (lf 15435874321) (lf 14832345237) (lf 14832345237)) (lf 66524816023607) (lf 6510288921) (lf 9372026984762097385646)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (lf 12953575599) (lf 122610245099727) (lf 8523726942)))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 136354475212896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738289111072) (lf 123710025212121)) (node (node (lf 1319057) (lf 3178821) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 114362498449544) (lf 495453140528414758)) (node (node (lf 3246879176145877778440) (lf 11274616839) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 31339638579237) (lf 5839151123) (lf 131957302051044)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 50033282596890) (lf 9445818464107209818288))) (node (node (node (lf 188423) (lf 3260675) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 139654620758136) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 9445746397715736690848)) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 128656686538946) (lf 57731273498665)) (node (node (lf 1269787) (lf 15435874311) (lf 1269787) (lf 1269787)) (lf 31339772796951) (lf 1761367) (lf 61030076833839)) (node (node (lf 123705863954585) (lf 105565196386356) (lf 123705863954585) (lf 123705863954585)) (lf 1564851) (lf 15034196124) (lf 1728691))) (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (lf 3837174995301750325284) (lf 55530505150531) (lf 15772475619)) (node (node (lf 702645114753925252) (lf 10200743941) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416605737) (lf 7449731147) (lf 486447590205374506)) (node (node (lf 2214830107) (lf 12214255633) (lf 2214830107) (lf 2214830107)) (lf 855785096552530086) (lf 999917878962176150) (lf 140203907735727)) (node (node (lf 3422871587) (lf 128655075131446) (lf 3422871587) (lf 3422871587)) (lf 105565197271196) (lf 69825364418639) (lf 140754200461528))) (node (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (lf 1342097980676988962) (lf 15503909063) (lf 125909316706469)) (node (node (lf 118209782161559) (lf 15301910628) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 62128917192783) (lf 7584194667)) (node (node (lf 2214846487) (lf 16107044881) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 15101272279) (lf 62129856913457)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372703) (lf 140202699612319) (lf 69826371108926)))) (node (node (node (node (lf 1597603) (lf 141303956250817) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 131956697071716) (lf 56627600613411) (lf 56627600613411)) (lf 17248559295) (lf 141302345490649)) (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (lf 1450157) (lf 1663051) (lf 495452590436827174)) (node (node (lf 119307817394327) (lf 12214255623) (lf 119307817394327) (lf 119307817394327)) (lf 30789882757156) (lf 14430134467) (lf 1957999)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 121510733439131) (lf 811059))) (node (node (node (lf 1237127) (lf 3211529) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 13356277955) (lf 7181475939)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 5167996997) (lf 66528037642341)) (node (node (lf 87421711769747) (lf 16107044871) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680279) (lf 423386749323591750) (lf 69826438291503)) (node (node (lf 123708011454617) (lf 125356405981236) (lf 123708011454617) (lf 123708011454617)) (lf 1466523) (lf 69825498701915) (lf 16443547829))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (lf 101716705222823) (lf 15369543875) (lf 15772442787)) (node (node (lf 47830433718291) (lf 12080021509) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 14027448523) (lf 131407546245291)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 855784546461073558) (lf 1777753) (lf 140203773485263)) (node (node (lf 11476967587) (lf 117660629778496) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 123710025195727) (lf 140754200232120))) (node (node (node (lf 1433735) (lf 3211559) (lf 1433735) (lf 1433735)) (lf 15772000427) (lf 127008023109831) (lf 1062975421309026468)) (node (node (lf 118209782210711) (lf 15704563818) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 15101206735) (lf 7315742765)) (node (node (lf 4228112411) (lf 17046683665) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 14564384921) (lf 508967238280806448)) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819292335) (lf 9371954918371161129118) (lf 141304358887615))))) (node (node (node (node (node (lf 548883) (lf 1153061709118554302) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 131956025983066) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 53332689952801)) (node (node (lf 927837191354318982) (lf 3178801) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 14564335815) (lf 61029942616163)) (node (node (lf 7896026205551422750854) (lf 17046683653) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170899) (lf 1728595) (lf 7584194605)) (node (node (lf 10805829787) (lf 105563317338136) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 16711884953) (lf 141303419363537))) (node (node (node (lf 303109) (lf 1157564758318907584) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 136354877866086) (lf 56628540203047) (lf 56628540203047)) (lf 17248559265) (lf 141302345474257)) (node (node (lf 3422773267) (lf 3244363) (lf 3422773267) (lf 3422773267)) (lf 1433647) (lf 12175256455500821782594) (lf 130857387704518)) (node (node (lf 119309428072601) (lf 14362402902) (lf 119309428072601) (lf 119309428072601)) (lf 12416622757) (lf 5973368853) (lf 69826572574823)) (node (node (lf 53330676293661) (lf 125355600674856) (lf 53330676293661) (lf 53330676293661)) (lf 106115288604825) (lf 8191345281055680184474) (lf 2007251))) (node (node (node (lf 9740061023700435124228) (lf 3326221) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8486322024707295297670) (lf 14161600707) (lf 6913024035)) (node (node (lf 1946361877) (lf 3219847) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 1695823) (lf 61030211084387)) (node (node (lf 14698127515) (lf 17046757502) (lf 14698127515) (lf 14698127515)) (lf 279253966913847318) (lf 119311441748167) (lf 140203907735787)) (node (node (lf 8265006124671490523280) (lf 139650057355316) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1581237) (lf 69825498701903) (lf 8120893496))) (node (node (node (lf 94568470151300) (lf 3195163) (lf 94568470151300) (lf 94568470151300)) (lf 828759099802173604) (lf 12027664488512300269574) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 12885991488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607917) (lf 14966972619) (lf 9224444023324234498218)) (node (node (lf 1319069) (lf 15033573472) (lf 1319069) (lf 1319069)) (lf 66524279136309) (lf 53332287348761) (lf 9372026984762366017710)) (node (node (lf 15235080355) (lf 128655746220096) (lf 15235080355) (lf 15235080355)) (lf 11732417495893667069982) (lf 123710025162911) (lf 2056427)))) (node (node (node (node (lf 1335429) (lf 141304358969585) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 126458870415456) (lf 125906229469349) (lf 125906229469349)) (lf 35738356228129) (lf 53332622835744)) (node (node (lf 401425) (lf 3277119) (lf 401425) (lf 401425)) (lf 3288703013) (lf 14564237449) (lf 61029808365639)) (node (node (lf 48932092846103) (lf 1187975) (lf 48932092846103) (lf 48932092846103)) (lf 1466531) (lf 679955) (lf 132507057873069)) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 52232909840411) (lf 1153054011731837136))) (node (node (node (lf 1351813) (lf 3195139) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 139653681234026) (lf 100616656707747) (lf 100616656707747)) (lf 4765294659) (lf 8302034753247350751392)) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 7969822186296669536392) (lf 15033491552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154597) (lf 48384015106068) (lf 69826572574767)) (node (node (lf 88521357631641) (lf 136350717116456) (lf 88521357631641) (lf 88521357631641)) (lf 7084382990303170461848) (lf 9224371956382669815962) (lf 2056371))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (lf 26940786647049) (lf 8338874188302428700867) (lf 15772459235)) (node (node (lf 86321931657363) (lf 1187845) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 7449747535) (lf 495455339820105802)) (node (node (lf 14698111123) (lf 11275477032) (lf 14698111123) (lf 14698111123)) (lf 101717107859607) (lf 122609976631447) (lf 132507192058063)) (node (node (lf 3422855203) (lf 123157516910646) (lf 3422855203) (lf 3422855203)) (lf 1482909) (lf 52232909938719) (lf 141303956283577))) (node (node (node (lf 647199) (lf 3211553) (lf 647199) (lf 647199)) (lf 828759099802157192) (lf 15503777987) (lf 486444291670442020)) (node (node (lf 118207768879251) (lf 15033171973) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320592) (lf 16040845519) (lf 9224444022773874507946)) (node (node (lf 1810589) (lf 15436226662) (lf 1810589) (lf 1810589)) (lf 31339772715033) (lf 8120901657) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 119861129461846) (lf 29139809902627) (lf 29139809902627)) (lf 12953575583) (lf 140202699612375) (lf 8523726910)))) (node (node (node (node (lf 1597575) (lf 141304358904001) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738289045536) (lf 123710025212113)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (lf 1417387) (lf 118760544960648) (lf 4058752127208773959718)) (node (node (lf 3246879176145877762056) (lf 11275395112) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 31339638579221) (lf 6107586627) (lf 131957302050988)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 122610379350219) (lf 1153054011731607728))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 5570617411) (lf 9445746396616225063072)) (node (node (lf 14161207443) (lf 3178841) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 128657491869899) (lf 66528037642343)) (node (node (lf 50029859676187) (lf 15436144742) (lf 50029859676187) (lf 50029859676187)) (lf 34638441930791) (lf 52232775721031) (lf 69826438324303)) (node (node (lf 123708011454623) (lf 117659824472116) (lf 123708011454623) (lf 123708011454623)) (lf 1564843) (lf 1826911) (lf 1126034062429536434))) (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (lf 3837174995301750325256) (lf 6778560579) (lf 15504007363)) (node (node (lf 810733704834072708) (lf 10201636888) (lf 810733704834072708) (lf 810733704834072708)) (lf 62126769446957) (lf 6375989319) (lf 495454789460115498)) (node (node (lf 1946378261) (lf 12215001142) (lf 1946378261) (lf 1946378261)) (lf 855785096552530070) (lf 972895731106496662) (lf 140203773485287)) (node (node (lf 3422904355) (lf 131953610063926) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 69825364418591) (lf 140754200461496))) (node (node (node (lf 1433745) (lf 3195173) (lf 1433745) (lf 1433745)) (lf 1342130966160048171) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 100615985488019) (lf 15435874309) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 62128917192781) (lf 7315742821)) (node (node (lf 4228128799) (lf 16107315312) (lf 4228128799) (lf 4228128799)) (lf 35737953542169) (lf 136904298930391) (lf 62129856716849)) (node (node (lf 55528357437477) (lf 128657222615126) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117047) (lf 140202699579599) (lf 141304358985967)))) (node (node (node (node (lf 873787397950718084) (lf 141303956119745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 136354743648356) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744801) (lf 141302345490641)) (node (node (lf 1812111379) (lf 3227975) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 50033081294923) (lf 131407143526599)) (node (node (lf 101715094462601) (lf 12214919222) (lf 101715094462601) (lf 101715094462601)) (lf 30789882757140) (lf 14430134419) (lf 62129856929895)) (node (node (lf 35736342749213) (lf 105564391079976) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184565) (lf 121510733373595) (lf 679987))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 13624713411) (lf 6778806339)) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 7315497035) (lf 62129454227497)) (node (node (lf 10671595675) (lf 16107233392) (lf 10671595675) (lf 10671595675)) (lf 30239992635415) (lf 3468384250458863616022) (lf 110620845065368920025317422)) (node (node (lf 7084274890716363292816) (lf 126455917625396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1400987) (lf 53332690034719) (lf 136355885383860))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (lf 97318121808009) (lf 125357547602052) (lf 8634112179769926238370)) (node (node (lf 47830836387863) (lf 12080685108) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 14027448519) (lf 130307900334251)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 6510288983) (lf 140203773485231)) (node (node (lf 12013838499) (lf 119859653066816) (lf 12013838499) (lf 12013838499)) (lf 69823350956079) (lf 140202833862875) (lf 17114816747))) (node (node (node (lf 1695879) (lf 3227943) (lf 1695879) (lf 1695879)) (lf 11745452195) (lf 8486466157489704943750) (lf 1099004218327990436)) (node (node (lf 6715326495144419672198) (lf 16107044869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11289650596080848748562) (lf 16174948559) (lf 7584194661)) (node (node (lf 6375596059) (lf 17046839422) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 136903762043033) (lf 508967238012370992)) (node (node (lf 88255274378863047984037892) (lf 123159932829786) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819292319) (lf 9371954918370892693662) (lf 141304358756543))))) (node (node (node (node (node (lf 548899) (lf 1153061709118423230) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 136354072559706) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833759) (lf 53332287299617)) (node (node (lf 1187857) (lf 3244337) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 14027382921) (lf 57731273482279)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 1499315) (lf 712787) (lf 7315693645)) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 1117015867454570648) (lf 141303419347153))) (node (node (node (lf 565253) (lf 1157561459784024256) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 139653412798566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115288670369) (lf 141302345474209)) (node (node (lf 3025491222364862709779) (lf 3260747) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719403) (lf 12175328513094859710530) (lf 130857387704486)) (node (node (lf 6789122479188201341064) (lf 14630469639) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622741) (lf 5973254165) (lf 62129856897103)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184553) (lf 9224371956933029675162) (lf 2007219))) (node (node (node (lf 11342651529) (lf 3162383) (lf 11342651529) (lf 11342651529)) (lf 1384489) (lf 15235342531) (lf 7181459523)) (node (node (lf 3556974613) (lf 1105925) (lf 3556974613) (lf 3556974613)) (lf 16040452263) (lf 5436465227) (lf 61030211084363)) (node (node (lf 10671579283) (lf 10200743953) (lf 10671579283) (lf 10671579283)) (lf 279253416822489110) (lf 119311441748119) (lf 132507192090831)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (lf 1581229) (lf 69825498701855) (lf 66527433523256))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (lf 792726454291169416) (lf 12027736546106338197510) (lf 486445941139456068)) (node (node (lf 84023517438318590189256710) (lf 14362001413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607913) (lf 16040714443) (lf 8781713157805590528170)) (node (node (lf 14832378013) (lf 15301640209) (lf 14832378013) (lf 14832378013)) (lf 35737953558569) (lf 66526426882073) (lf 8855513644349823500462)) (node (node (lf 15235113123) (lf 131954281152576) (lf 15235113123) (lf 15235113123)) (lf 11732696719070564040734) (lf 140202833862863) (lf 2056411)))) (node (node (node (node (lf 1597573) (lf 141304358969569) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 128657893703776) (lf 125906229502117) (lf 125906229502117)) (lf 292768064398032928) (lf 436900846807679008)) (node (node (lf 663569) (lf 3309887) (lf 663569) (lf 663569)) (lf 486415151055323172) (lf 118761216065732) (lf 61029808365607)) (node (node (lf 3246879176145877778452) (lf 10200743943) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1466515) (lf 6107619411) (lf 130307900350637)) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 51683154083914) (lf 1153054011731837104))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 136355548954736) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 9445746397716005191840)) (node (node (lf 14161191059) (lf 3211601) (lf 14161191059) (lf 14161191059)) (lf 4228243499) (lf 129207314768067) (lf 62129454243941)) (node (node (lf 7969822190145161576584) (lf 15301640199) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9002839869819446395028) (lf 5503483924) (lf 69826438324327)) (node (node (lf 123705863954589) (lf 139649252048936) (lf 123705863954589) (lf 123705863954589)) (lf 9150449853405433594008) (lf 123709890977949) (lf 1859795))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (lf 57727649128485) (lf 1613893) (lf 15369789635)) (node (node (lf 99516071190675) (lf 1089553) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 5302214727) (lf 495455339820105770)) (node (node (lf 981871590655615122) (lf 12080021521) (lf 981871590655615122) (lf 981871590655615122)) (lf 100617327796375) (lf 122609976533143) (lf 132507192058031)) (node (node (lf 6644080675) (lf 125356540198966) (lf 6644080675) (lf 6644080675)) (lf 12953493677) (lf 69825364451407) (lf 136905641107641))) (node (node (node (lf 647215) (lf 3244321) (lf 647215) (lf 647215)) (lf 1400875) (lf 14430101703) (lf 486445941139210276)) (node (node (lf 100615985504407) (lf 15033475168) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827363070096) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 1302559) (lf 15704342545) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 66526963769369) (lf 1974385)) (node (node (lf 55528088969251) (lf 123159664394326) (lf 55528088969251) (lf 55528088969251)) (lf 17114341567) (lf 122610245099679) (lf 8523595838)))) (node (node (node (node (lf 1335443) (lf 141304358772929) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 126459138850916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 292768064398032928) (lf 141302345490653)) (node (node (lf 1712273) (lf 3342661) (lf 1712273) (lf 1712273)) (lf 15906218155) (lf 118761216065672) (lf 468430992672604198)) (node (node (lf 119307280507029) (lf 12080021511) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 6107586579) (lf 130307833233580)) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 122610379350171) (lf 1153054011597390000))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 6644359235) (lf 1859683)) (node (node (lf 14161240211) (lf 3318163) (lf 14161240211) (lf 14161240211)) (lf 11879702699) (lf 128657491845314) (lf 62129454243881)) (node (node (lf 50029725442067) (lf 15704342535) (lf 50029725442067) (lf 50029725442067)) (lf 34638441930775) (lf 52232775720983) (lf 69826438324271)) (node (node (lf 123705863938201) (lf 119858847760436) (lf 123705863938201) (lf 123705863938201)) (lf 1564827) (lf 53332690034775) (lf 16712114405))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (lf 97318121824421) (lf 6778626117) (lf 15504007331)) (node (node (lf 810733705035423876) (lf 11274616837) (lf 810733705035423876) (lf 810733705035423876)) (lf 62126769446953) (lf 7449731143) (lf 138004750246123)) (node (node (lf 2214830101) (lf 12885426193) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 999917878962077846) (lf 131407411994831)) (node (node (lf 3615787041520735256611) (lf 136351656640566) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356211759) (lf 105784551419033653416149022) (lf 1153058410180837560))) (node (node (node (lf 1695889) (lf 3227941) (lf 1695889) (lf 1695889)) (lf 11745468587) (lf 127007486173379) (lf 1099008066820260036)) (node (node (lf 118208171532435) (lf 15436128358) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 12396644407632502292496) (lf 59930565189709)) (node (node (lf 6375612447) (lf 16643981329) (lf 6375612447) (lf 6375612447)) (lf 66524816023605) (lf 123709622509721) (lf 508967238281003088)) (node (node (lf 55528894308389) (lf 131955757547606) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 140202699579551) (lf 141304358985919)))) (node (node (node (node (lf 1089541) (lf 141303419248833) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 139653278580836) (lf 56628540153895) (lf 56628540153895)) (lf 12953526449) (lf 141302345490593)) (node (node (lf 3422724115) (lf 3342663) (lf 3422724115) (lf 3422724115)) (lf 1417381) (lf 58829979623499) (lf 131407143526567)) (node (node (lf 119309428007063) (lf 12885426183) (lf 119309428007063) (lf 119309428007063)) (lf 252230719546621972) (lf 14698569923) (lf 69826572574827)) (node (node (lf 35736342749209) (lf 117659019165736) (lf 35736342749209) (lf 35736342749209)) (lf 101716973658265) (lf 122610245066907) (lf 6577340466))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 14161584323) (lf 6778806307)) (node (node (lf 1677893651) (lf 3342703) (lf 1677893651) (lf 1677893651)) (lf 11745452199) (lf 5436448837) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 16643981319) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945638) (lf 423386749323591702) (lf 110621361578709332567638062)) (node (node (lf 8264866511433774596240) (lf 128654940913716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819259547) (lf 53332690001999) (lf 2039929))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (lf 101716168319113) (lf 1630279) (lf 1876069)) (node (node (lf 47832447000599) (lf 12214255621) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 14966989007) (lf 130307900137643)) (node (node (lf 1286299) (lf 14630469649) (lf 1286299) (lf 1286299)) (lf 35737953558581) (lf 8120901719) (lf 140203773452495)) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 123710025195679) (lf 17114816731))) (node (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 14027382981) (lf 9003074083391570215076)) (node (node (lf 7895918115861830975622) (lf 16107217008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405043) (lf 132506252353743) (lf 62129722662989)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 35737953443865) (lf 16711950553) (lf 508966138500743216)) (node (node (lf 88255274414891845003001860) (lf 125358956118106) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 17114325175) (lf 9371950412022486253726) (lf 140204578824415))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1153061708313116862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 139652607492186) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588483047582) (lf 53332622901328)) (node (node (lf 139273) (lf 3195187) (lf 139273) (lf 139273)) (lf 3288703019) (lf 14564253833) (lf 61029942616135)) (node (node (lf 18143619768341) (lf 1187847) (lf 18143619768341) (lf 18143619768341)) (lf 12282388643) (lf 745555) (lf 7315693613)) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 1794139) (lf 141303419347121))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 131957099724906) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933327044768) (lf 141302345375905)) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 120410416439491) (lf 127008761233574)) (node (node (lf 7969714099905612644488) (lf 14630838362) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443187381) (lf 5906251844) (lf 62129856897071)) (node (node (lf 87045020344130017658339344) (lf 128654135607336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136902151184537) (lf 9224371956933029609626) (lf 2056419))) (node (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 14161633475) (lf 7181459491)) (node (node (lf 3557007381) (lf 1089543) (lf 3557007381) (lf 3557007381)) (lf 16040583343) (lf 5436465223) (lf 61030076801099)) (node (node (lf 120407194820755) (lf 10201735192) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 122610110881991) (lf 132507192090799)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (lf 1581213) (lf 52232909938767) (lf 66527433523256))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (lf 828755251310133384) (lf 13893165251) (lf 486445941139456036)) (node (node (lf 87421443301523) (lf 14362386518) (lf 87421443301523) (lf 87421443301523)) (lf 7084346957107568115856) (lf 14966972615) (lf 9224444023324234301610)) (node (node (lf 1286293) (lf 15302008932) (lf 1286293) (lf 1286293)) (lf 35737953558553) (lf 8120967257) (lf 9372026984762365821102)) (node (node (lf 8338730055520019054755) (lf 136352327729216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953575607) (lf 140202833862815) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 141304358969537) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 131956428636256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738289111088) (lf 53332220182560)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (lf 11879686315) (lf 972891882010476680) (lf 495453140528414790)) (node (node (lf 3246879172297385738248) (lf 10201653272) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1482805) (lf 5839151171) (lf 132507057823917)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 51683154083866) (lf 1085498367919390896))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 139654083887216) (lf 100617059377319) (lf 100617059377319)) (lf 6644342851) (lf 9445746397716005126304)) (node (node (lf 10403111059) (lf 3244369) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 119860593516738) (lf 66527500755045)) (node (node (lf 7969822190145161560200) (lf 15301927012) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 5906137108) (lf 61030076833871)) (node (node (lf 106113677910169) (lf 100067638165556) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405299277976) (lf 14832844956) (lf 1859763))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (lf 2066251531580122365960) (lf 5167947843) (lf 15369789603)) (node (node (lf 99516339658901) (lf 1187973) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 6375989323) (lf 495455339819909162)) (node (node (lf 1286173) (lf 12080783412) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 999917878962176198) (lf 140203907735759)) (node (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (lf 12953493661) (lf 69825364451359) (lf 141303956054201))) (node (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827026571307) (lf 15503843527) (lf 130307497681093)) (node (node (lf 118208171548823) (lf 15301640197) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 1712209) (lf 62129722712165)) (node (node (lf 2214846491) (lf 15704662122) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 12691900407449987498008) (lf 62129856913489)) (node (node (lf 55528894275619) (lf 125358687682646) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372719) (lf 140202699612367) (lf 69826371108926)))) (node (node (node (node (lf 1597587) (lf 141303956250849) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 128658162139236) (lf 1368103) (lf 1368103)) (lf 35737886392352) (lf 123710025179345)) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 118761216049288) (lf 495453140528185382)) (node (node (lf 101715631349911) (lf 12080701492) (lf 101715631349911) (lf 101715631349911)) (lf 31339638464533) (lf 14698602707) (lf 131957302001836)) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 121510733439179) (lf 811091))) (node (node (node (lf 1122439) (lf 3178761) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 6644392003) (lf 6913040483)) (node (node (lf 7748434236364146507923) (lf 3342687) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 5436448843) (lf 66527500754985)) (node (node (lf 1270031589472165906) (lf 15704580202) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 34638307680295) (lf 52232641470535) (lf 69826438291535)) (node (node (lf 123708011454621) (lf 123157382692916) (lf 123708011454621) (lf 123708011454621)) (lf 2056383) (lf 53332690034767) (lf 16712114357))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 101716168335525) (lf 11953940561512599404548) (lf 15772442819)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 7449862223) (lf 131407546245323)) (node (node (lf 17594132414484) (lf 12886089792) (lf 17594132414484) (lf 17594132414484)) (lf 855785096552431766) (lf 999917328870719638) (lf 131407411994799)) (node (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 123710025195735) (lf 136905573990584))) (node (node (node (lf 1302663) (lf 3162407) (lf 1302663) (lf 1302663)) (lf 11611234467) (lf 127008023044291) (lf 1099008066820260004)) (node (node (lf 118209782145171) (lf 15704342533) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 12396716465226540220432) (lf 7315742797)) (node (node (lf 2080595991) (lf 16644186232) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 16711885015) (lf 508967238281003056)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 8265145767599913156766) (lf 141304358887647)))) (node (node (node (node (lf 73733) (lf 1157564758855909568) (lf 73733) (lf 73733)) (node (lf 56628003266595) (lf 128658296356966) (lf 56628003266595) (lf 56628003266595)) (lf 17248559289) (lf 123709890961617)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 58829979639883) (lf 127008828350631)) (node (node (lf 119309428007061) (lf 12886007872) (lf 119309428007061) (lf 119309428007061)) (lf 29140413874196) (lf 14698569875) (lf 62129856929871)) (node (node (lf 53330676293663) (lf 119858042454056) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280873) (lf 122610245001371) (lf 2056437))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 15235326147) (lf 7181492323)) (node (node (lf 3556941843) (lf 3252619) (lf 3556941843) (lf 3556941843)) (lf 12819226795) (lf 7315529805) (lf 66528037642281)) (node (node (lf 10537361555) (lf 16644104312) (lf 10537361555) (lf 10537361555)) (lf 279253966913945622) (lf 396364601467912214) (lf 110621361574202983892762670)) (node (node (lf 8265006124671624773776) (lf 131953475846196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12819194011) (lf 69825498701911) (lf 8121024600))) (node (node (node (lf 1417349) (lf 3326231) (lf 1417349) (lf 1417349)) (lf 101716705222793) (lf 56630687883331) (lf 57731139264549)) (node (node (lf 47832446984211) (lf 12214902838) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 16040730831) (lf 131407411765419)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 31339772813353) (lf 5973401625) (lf 140203773452463)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (lf 69823216672815) (lf 123710025162959) (lf 2089211))) (node (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (lf 15772016811) (lf 14564253893) (lf 1099008066820014244)) (node (node (lf 7896026202252887867526) (lf 16643981317) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482931) (lf 16175079633) (lf 62129722662957)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 66524816023593) (lf 15101272217) (lf 141303419363565)) (node (node (lf 95119098552483) (lf 126458467762266) (lf 95119098552483) (lf 95119098552483)) (lf 17114325167) (lf 1843297) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15644b386b912e615fc40e894712ae2f261c087c2978f2f143e48bc112ed2f165e2857d12ed2f165e08bb90f72253c5e1c5590afe29e659d8946905320a453c4bc18ab21efa5dfc57f128d2ef65da895297771e544b94bb98126259c5c986b912e52ede0628528976301645d84bb587e6109a5d9c0c506352ec62be85b096271f8428b8b12975f01bc39d884d116a22ea44fc8c1113d2eb621d845a97570e345d4c23304d12e9e11b86a6974b145c2d74ba38e9a08dc3524ba1871a0d425bbc47916ed2e7e28c8477173a1a8c2ab874d0e9603e40414b9d803211dc35186a70e9a08f25cdc5770afa27b25ccc74d0f252e5e048809512b6258c2b98630972b27bc35689f09727016c04a87150f292e4647a88f1171f192433d4b8d8d9616243ce4b8b87ea1d444034b898afe18c25c3c46f0d452e163a486a297070dd43e14b818f2a0aec3c54b7f84560d525bec7b106a52dee14c826a96f3177c236855496ef1d2c3514b75808a04b25b9c23906a92d1e022812a9663117410b86a896370f643f54b018f6e0e843e943358ca21a8a084c8ff16360cd41ad87d9021223442bd8b7711c90cd658d88ff16e62c04470881b101e23ac481833516ea239219ac35b0212234406b857b168e1f5c46e87a3066a2cc2580c35b01ae0d741b888dd11aa2d1c4728b010fae2dde2ac8b1896031e941a9835507a608cc4798b0116eb156c58c4b478212234406b88cb118a15ec5a387d696e7236458d835b11fe1edc0848b6711a12dc63a18aa696df1bb43bc4b6b8b7e2db258dc8ff16d62c6a5b6c3d90fd92dae08488d116d30e843db8b678b061f5a5a0c3a116812d9603783e3109622e44454b498fbe201259dc37b0f85132e26484ca916f0e6458f484f916e20d60378835109d2c06475880d1602240a59cc51716752cd60118021063904260848b0c96570e2c3eb41098abe0422579c14b078104260848b3882171c243c7410991ca156406b810911c22cd4579810b11b92bce1c88b48821715640858b3515e52c0e39b87e88213042446e810b16360e2c2ac87b70fad0426472810916060f4c1ec89030fbe20142f08b2a9607035c5b28b0312052d962ac80d7165a1e8c5984b2d8ab21f42084c10b021210441ec8b2d12052c6e58d88d895bf00940118ade96c70fcc5774b6187222d625afc72316bb18dc3474b5b8c6e1a525acc3e716392d5e11986a496ab0e2c3db87d296a716fc3f64b518be62d3e3ae8800969b11c43514b4b84662ba25a4c8cb118a1f545a3c7a30f4a15442a9835506a606542738b458586020a5a1c38b16831edc3ea44cb89961fa259fc7b707361f5259ec5710aa12cee2eb8550967315ac47f4b3788e2154a579caf30fa12cd62b5856911d6206c47f4af38f6e2bcc46c4b338e5a1a62598c551165f16cc3f64b038ab215a458188ea90c323044304b2d901a2cae2b488ea96530f4c2084b278fda135c3f54b258f521542431c8c310c52c8e29c84d50fd12c8639487e8963f0b942134b1d860a0d4a58dc02300420c8258cc02500422c5e282852a962b0bf41c58352962717a425585aa962311a42a94b0f874a1f4a586c025004214ba585c5770fb12c261c68356960f1d244014b058ae6206c3e84b038bc215443d187d0959b00940108acc9603205c3f5872311f52bfe238855495fb203c57dc39b0fa52be64058af78aee1f4257ac57715c92bce011802105e20c72578c5b30aa12bbe17e838506a52bb627f863095bb0e5456e4aeb85ca09a2574c2fd070e0d52573c5770fad2b963db839f0fad2b8e1cc820b04c52b862f5855695bf18dc3344add860a0d5243dc8bf10f52b6e1c887d295b30e443ea4ad788c214e426b868e95ab0e6c569c8190fa52b4623886a6913722fc44d4acf8a1a171c2308538959b141c2954acb8c921a9a564c2fd07160d52563c8170fa12b1623885770d4e1eb42a94ac385e20d7c18e4ac182d6018a55fc6370ccd2af61528270957710b425c84a308ae227c4608890957319dc55bc70f00c52aa62748aa8956b1d7c274808295670a043754ab18c721bbc3664aaf8e821baa556c7b70f652aae31c86f30d952aa61638082954f202c4004aa58caa006a551c71b14152a863d883b90b492a7e32787b2953b038406f8a989537262406289b6953308841118a6194c2001a54bc3b310112a5620085f510112a4e0a585a49523037419f4a8f843a0cf2546c5590a9e28ca545c6510f652a2641680bf150f20ac0034a858ab214a2539c00703ee29ca541c51f0a3a006a540c30b061a006a53fc6e30542018a53ec2c303cd211e423883d80ae20b441e4a7b8e361a4253cc827000d29de32b84ad0dd129d60038a7380ae209c460883a94e301bc27a8a6f908a23044554a6d895617bc2d04a6b8f5e293a534c4710a9d299e3d187a114cb119c531c4a708952986037882b1186211a52fc84700dd297621f843b0dc1296e3df87c30d660da44f24a59872604b252bc22d0d4d2956078855294a71acc3e04a5188e2293e11986a6949b0c143d94a4b8d721f02524ca330f85291e1b487c2948b1acc3df4a4393761acc4df4a4186ea271251fc9c5147b0dfc4cc4a3b947227141ba89ae94730d8c1b489b0946f28dc50d8a230d5a28b251bca37142a1acc50c4a378d5e1ae45104a33946628d62b3855d13d928ce4fb855b1421) (q (ReplayFast.packedGroup 6 0x1fac5eb86af0e3225bc085896695031ecc37084ad150132fe6198ca912e602c404a8091102232f62b886309977005c0578bc69973251c0788952996f1c8c38e896b0ca225ba65ac20b04c132a665480590ae216c2659c649195d32c63a98800995f0bf43dc87b29953329c28b80b118ca32a42a880f1128e32b62b587be9957233c48587b917d21eca654cca918ca329c28b80b10a9e254c049808f119e242c3e0835b06da0dbc1b1894b128e253c0758469003608041354ca9994e145c0588550994f01642d74ca592d61cb44b74c518e323142651c7190dc1328620c8350993f1c643f54c9d8c96326e3f187b299330f641a187eb042e1c6438e872312de25ac32586a498cb025404786b318ca125264bc649041619ea64ac44d0a4d324e3778c928a43005400c8520992718e43334849909201ba648c153026d2ef65de8956991f0ff44024c8d87da2012645c3831796252a644c01702962f1a643c6fb0cc93216407809301220fcc1c8842699070e241e84c8192de1d0c3c84c7f8e461fa263ec1f5063131ee3b486e098f3318c4b54c778fae0e444114c758122023c0788c73872e04b2638c71b0c7e1a3a637c2f1063531b61788318979315b45e44c6b83ea2afa634c44d091d319e2b387be98cb11c44b54c63812a023c630c4710aee125262fc567148931762b48c2a98b7031418e4c59843a1a4262bc2810dd13156078838f0259314e2b587c498a31c8c38e896b12de313e32886e0989b03c40964c4b8ad62f22624c059119e03c407b80d0816302c402c85b10bae16ba058c07500e231242fd86110161312602c85b10bb616ba623c05b119e076c1074c4585fe253a621c11f023a02da32dc015002e196a620c3ed100530fe04a808f00ea242c467847b08b61242552c90b119e194c5524c3d8c921eca61ac091011e0d6c1c0812d128d02c64ad8c3512ee02c461e894712b61574049808f0f860d6c1bd8383129e252c5e5826b12d6082c5f98966977b024c048835b06de2ef261ec55d0122023c09380b9065530d6058895b0122023c02c88cf1866185461a8c3d128e049c06980170fa2025404788cf0f6a116c24b4c3d986a253c61dc55f177130e63da8967186f07d41904c358f6e1f42129c2d504a530ce02c85b09857069430440b180b216c406b895b0a0a16cc0588c3312ed02c62d986151856035c4ad85050162251c2af853c8163253c048808f00b2233c05880e9072e034c09740b181ae024404780711216254c08182f1002a029c05780b1025e0d6c1d483a71296255c039805b06820cfc10e83d307b225ac4bd87df180a0f043a98282985702440478071121630ac61a8977168604041d0812e986b035c614895a9867157429e4c31889a125a617c44d185b025404784969857035c4ad80711216029c0818b4312ee30a62ae8c278a0a14f2612c0dd0a79112622484ae98470bfc3d94c2185aa1dda60fc7190f1d30763798666983714142934c198b6a181a604c96f0de6302260bc7190d1d3056049808f072a2ea2609c71d0fd1304638c87e8981f03744a94c0d87a61fb2194c0b90652251c2ac832b0af2256a605c39f0fa530264b786390496199a5e5c093011e0d6c1b78bca980f08e43554c0384721a9a600c095011e12425ffc4b10b412f1e25885aa865325bc3798bc712ee092c2ac83291676253a194c96f0c720ca4192866717fb024c04786bd04d6252a5e3cbc717f92fee32d87b297f312c42d44be78e5a1a3a5e3c0b917771564195440d8b7e1fa2195c5050a51092e4b7865d0656156404a809300b607a45e3897717f6255c5dd8bf9129607d44a782ff065a02e42bb871512b6160c4a3837d1806035c06e895306a60f4c1fe824b12f606943f589630e321c744b988170f21092e1be8113049610325ddcbc712ee2ffc4a783a1128e0e2c4a9839f12961f3c600895b01ba2eec2268be6980b1f7c4014c038ab204340d2857d12c52eee4b78bbb0c7219740498b9312e61aec3324c01978e15dc4bb4bff86b607a4049808f03ea252c1ca83a904ca254c4a3821705e20d0406e8bfd8aee256a5fdcbc712ee2fec1d2839b129607d44a74bfb83d22fe44a581f50786253a5fcc093011e09aa5fbc1a506fa105a5fac093011e0e541354bc78ab22f1a5f9c6af0f7d2fc63968690978f07a4049808f17de2f1c4a54bef8d7a1efa5f6c247081d2fae284850b14e92fa6180830300351bd631c86f508aa19925ddc09501261bb43778bba97cf14142ac8095011e2f342484be5920e232c04280bd018629d25f1c3c312ad2f861ec833c9057230c4154bdf812a023c543c471092120b64168453150d211e423806e97bb0254049805b0e922f6e38a878e97b30a2c20b44bb8da61b3425d84a297af1cb458d4bd5873e09aa58bc0c5162d2f4e1fe880297a3085c348483b9076015a53cc09501261ae45dd432b86561ed44bb87b9129e156453c8559012a0244047857912b614143e185290a4e0d6c5e7c0b9089a049424880d7179b117429f4bcb84d208cc4a94bc784d62f161ad87c2978708cc5d0432b865625dc3db894f0ab215dc2c1895b128e2ee62828bb68657259c02d871517860254049808f0f7a1eec5e08bb90d7a1abc35c894b12d625cc3c7874910420e64195826a97872f1c3dc894f178a1f245e18976978f2f1c5e287c912ee) (ReplayFast.packedGroup 6 0x217a037c8b500dd221e45a88a6908322e44204833917220ca418c8b9106121fe45c88a4905f22fc4174875917e21d242dc8bf10b5215645f88549087230c421487791862282439c8c310fd214e4618872909b230c429484b918221da17dc88905f5210e44382fa80df21340374841909601ba02bc84300ad20fe41f80569067210402b40079066001a418c831000d20be4178006956719643f18ab299ef1f8c67b4b9f80262e7a5cec01317392a760188a9c953300cc54c4a499492284265dc51f1975314e1bd8c529913147c64448278046209a5c9c09317252cce31f8b329abf0ea468e4cf38d5a33ca672c03d19c933b61838cec9a230ea4688467f8f6a19fa66dc38f19b531ae3588c6a97631f6c5d84d5d8f6e302a5c5c81317152e8e32a8ba2974f19545d34d518ac22e0a55ac03d1569039601880e4955f194455742d781160b5a0d3c089034d06a604481a883f3008c0fc41fd804607f20fdc02303f5038e01880e2844f00cc113422580660892231c03508c5119601a846488af009422b4abb804a2aea27ac08d09e929b63f08a6c8083195452b401f803e010227bc08d09ed010e00f8042819300840644aa18f562a8268cc2911a31325e0498d5098eb15ec63a4b718fb62dc255ec7b9192d11ee01e847a952b1f7c54a4501812a1402068c02901a1034e01480d285d3024c17442e781260b9a176c09305d906ee04881ba838302440e04047806e011a0e1c09103850a1e1438abc837b02440de4aa9807a2aa207dc03901f503f601c80fc820300e408040ff807203fa120c03b048108f601d823c820700e408140d580520352175c09305d508560158214837f02440df42438076090a11fc03b047d29de3f08a7688b700b422d42138056084a108c02b0421083e015820e9a3700a468d4cd98fca33625d6c02d1759356e3d1854e9ab315943e14d5786860cfc10b879b1aab2f3435448278c6e1904321800703f6209c46088709aa71e6417b81f90ccd354614782ea9a9f0c146784d4d82d616c26a5c4790d55352625586e09a8f13ac26e87929a8b1e3426f87949a870b2c3bb4d418dd61b8413c87169a7f011424a4d3d8e92301269dc3a519f934e62388571091934de022812e9a6b1e7c5874d338e2619da698c459089534be3858062908b21140374d2d8bc22012695c2b305620cf2694c3e10b8a1fb2693c5c91a4b143429c4d2382d218aa690c2f101ba0d841a04d1f8df61dd2415c82b000d224e45f88929a3b160c3ec4d1b8152056c0694d1983b2084a68bc045024929be27a872b14dd345638c8d1388ba1a8a688c0450b0604b2687c045092d343611086430d2119e633c87a10cfd342e39687e894df29bc0374d098aee341e3da87d69a0b116433a4d038bd62022680c44d09de123a67fc26d078133f63da87d299f7207467cc4ff0f2533de1e0815d14fd225e460889699eb1f843714cf38c6e1c8c3484cf184660d42677c6bb184133b611c835899d711bc3534ce987c2339e2e987ec980719546014ce587f62aa2650c41f1941338e40587d099c3156c60d4cdf8d5e1f0266ec32d02ce034266dc3f101da0d4a66cc7df140d335e016867a99ab080c33b4b4580762d12669c75107fe200a668c2dd0ea21e4a667c5170b49333620285f51009332e49f8082999306442ab4cc78b4a169c22384b0998b18dc31c8a1e908b23044224cc3887612c25e5c80910020fb44124bbf92d62a0c4bb89670216330c4b185050aba1efc35e894b0a4e1f0c2268bcb177e30b2661c0590bfe16c2660c06f01c6212c45c885c997f035c29f4cbd87fa0d6265bc0d7024a251a64cc10706552fa616a877c96bf1ab43324a838162025404880590b622fa40858a8312d614c404a808f121601d4310880d102e25ec4b98c9912ce18dc37d86ad16be1174247844d0cc9326624b849508b211ea619c30506b12fa62be863097af233c4858be8950730cc5418ca70fc2042c05880950122023c4678505176225ec2be8495092e11ac318844d08b6206c40b87b512ae25cc3eb835b0a4e14b42af80b9128e049c1cb80d71932254a5d8c80d19612a0e5d8805917ae2a0c40b85b097af02c404a809100b22f5a541c96f12e61bc402d8713194e01cc02c88cf121601d42d8880d103625ec3b389570e3a1fac1ec8953182a1f94182894b05aa1ddc35d89670f6a192433b87b30d4a075c5414a81888216aa085ca81021625dc4ad80590ae616c2655c80f0fa930e61ec8c30972f206459f4a818162256c0858977194e145c2a880d70a9e2e5c4a98095012201642d88631102e203440d897b12ae0f64618894f0f6e1fac4b9851700b6233c48587190e461c7465b896b12de11dc3f08a8119561c5a618c2f106ba0cfa5cbc95b021625dc0588c330bfe15cc5cb8c751036251c4ab8c310f6e253c0628373064230e40f48bf5129530c64ab8c311656253a618c095011e03141b9831b0f3630c42964ca98fca1eca085c95b00b2042c2d880b1012a024465e8ca7195225cc28b80b10c4220742a8895701e2312c4a34bd78c6216c2085c10b016202540488059197a16c2085cca70a2e02c402c810b0b621884534410b92a6330465f897b195225cc02c810b07b22f5a660cca912e601641b48bd78b6220744ab410b92d6254c65f897b195225cc04a809300b216c440e89570f82))) (q (ReplayFast.packedGroup 6 0x1e72753c81b15b12a266ff86471511324e1b98bb2909f1aec64945d5909e1752649c1f519253a9645584f49d47178c2ef8df89d430234045877a9d373a6c0488095016218ca74fc1b90aea315274ec6390f393a6e04880950c613a6601a80310a7d3a5e38e87ea8dfb115437e8df49d2b19245a64e9386f20dc44f34e91818a14aa534c57114d13a3e1838e5a993332646134e8d889a338272ac32b1caa309a745c37d034a1052744c5791bc53a1e32182190d213a162dc89b4898313cc26087749d0719144174e818c6e2892437c86f035139fe05c812a9cfb160c6834e7b86ee2eca73cc5590fad39de28785389b2702346c94e75825604b40b081be9ce7035c6134e718a0a14e2737c89908c531ce078857b18e539b62bb8a689cd7136c2804e5f9cbe1682734c7090ce9399e31a86909ccb147c18487b29b6f28a431c8a1a834f18243038171034e13cc6db4e6389ce17e2730c6590f65397e0c785a89cbb069c437c84110dd396e11a8350866b27cc19a89f096fb03c45be8de29cb315642b38a331326145c6f149238e0e248a72bc94f001e004c00888be9cab041c3044e539b8a384c3048dad908a05546d64e51871e375a727c1810b7a297a726c0111149392e00888c49c9315b459d4e478132144429e4e458f6a2b6a721c72d14453906078812a813f144404f853c9c7f05cc3044e3d8f6a19da71dc5170af6378a71cc50b017e14a2591c5d1164538de26a85389c6b17445814e138b86384a227c845089e297a719c6510d5538c64df8723137538be4de871d137d113e41d844f105538b631e863b105538ae2df8c269c5319243258a0b1c4f1cb45064e25941e1c745064e23976e3886284850b1055387e226867a95e30cfc3f680d715e1387628289f89b9315ec6e44e1b860e0c244614e1981e22cde2bc8b369c2f08e423c8df89c2b211441d84550a5d113e284844f0a4d36ee19f8d2b1b760392709c4cb0c0d38462b387c298eb254c4a38c7512b5383e39189e09c1b286438e8a169c17278c38e89e49c1318e44f94e07931627bc6f5c3a71bd53816279860a9c07160c3e84e018aee125a6ffc5090c8a1e726fec5050f3937ee063831a9bf3004c007803a9bef192433b4df583ea19b26f9c4e3198537c614e820e9bdf19043218a609bdb1d043514deb8af61f526f4ca0b0e46283a6f3c4c509492ede2b48bb68a2b14544174de592d224c44234de381e215426f0c21b043229826efc3790f8537762268ddb8cf619d414f820e9bb30b542074dd781e20d4a44bc8971121375616a8bf69ba708745f84dd189ca12ba6e7c85510c9373632486a29b971ebc1a94dc9872e1f526e3c0d706a5371604680890c1936f650489ef0b6a27f24afc95f0026003c00888a0912b115c0038894886b10d426385290a4e02fc25e8dbc9b87054409b4dc1872e1f4a6dfc6370c7a36d26dec4571122225c414864308c936ee42d88489b730c1c11f4db38c7a18ec31b8035065602fc6d94db7906621ba6dac035099a36ce2328007113936c622a85269b5f26d42da89b29b5b21a40d34dab90c6297a6d4ca5f109a03226d3c50d0a7936966d2837f06ea265a6d2c99b06f226c26d1cda306da0de44d74da3932e0d8c4cc4d9f9b3e36844fd85c913d936862dc85bf13d5367e50989f90b6a281a6cec5f30bea004a6cdc4dd09ce12526cccd83088a154a6cbc99b0d7627926cac28119ed364e27984f1108d3646244878e9b1f274437989cc9b1b063c0a64d8b85820b140f34d89846e1aaa6c3c2811a5e1b8a6c2cd2f0dc1360e01e80390aa536060d2860a9aff139c23d4bf18c7e2fc26beca2b0de628726bdc71b0d9535e666286f30cc935de31c86649acb359451386f31431335e0158cd69aeb01f42fd4d73805600a41964d7186021eca6b7c07b00ee17ea644c19301f92e766448b9c9adb064c0814d6b8ca61a8a551caa3141935a635d86bf1435359e6b3899906ce25f26b3c37d06ca26026b2c6f10df6285a6b1ca090ada262a6b0c98701ba2722644cc8913da15944c44d53895e1baa68cc0f706a5325e14786e2991315842b68984973f23342b0890a973b28444fb85631325250e01e803b0d55249e0ec8926927f1afc3e0493b92fe24de1cb89ae92671ab44d2492f939a0e5c4c54211865a0a74108492b895a112a14ac6e1052a1baa493c291041d248e0f98abe923f0bc46a9491b8ca62e7a48bc55b0655244e3298b9c921f1f94644401b91fa006a485c8e7122d2426471891291d3237c48748cd91da242a462c9011211230e48288c4918323e446148bf91b6230245cc8d3117d22d647a88b8914f23c445a48a591ae229a450c8e91149020e4678082911f233c4504889919a223a01bc027006d007600e8888919300ac68c4087856a325a023c027008d007e043801e8087021c021401f805e007a021c02f0085020e46480828027004c04140118022020a007c00f0105006e49d801a922f248c00d4913923e006a487c91b0035242e495801a921324fc00d48c59286006a461c9370035230648b801a917f243c00d48b99266006a45ac92f0035229e489801a914b249c00d48a19216006a447c909003501e603c801a80ef01dc00d403d807a006a01dc03b003500de01b801a9113231400d407b80f6006a01cc0390035015e4478056800f223c003485f911e) (q (ReplayFast.packedGroup 6 0xfdc006800b0012203c40285b30bce17d40c9818911da239c69588b91e97158c6124d2b8052009c1d3812491f3003400580091e9e098428183f700ba003400580090a0e141469588a112163b342d881490b49098613087510eb63d4c46f82610ea20fd43af82bb058a1d6c47c87df1e963d44006800900163d2445a4f5b8ad622e27a5c8f1001a0024005801b1e9634ae006800b0012141c2828d2a9e97009c006800b001200ac402880f118a292c1ad836d1e950986041874f0eb23d4c1304f5982460d6c1b18f579ae6236a7aac02d005619e27a9c05f005a00ac389867884c3020c27582611202323640787df19190986041875911f2003400580090e9e006c47886ef0eba22d435688df04861c641304f5185e23d32130c0270056292c1ad836d11ae350c1304f4f8fba141c4504f4d8786236a7a5c26111ad3d2631f879c9e8f0aec1744f4587a63d0e2d988089e7f12f460d4f3d882205541954f378af21542799c2d3081d34ae48585eb11410ec61678d2b0eed048e004800d00160c1446f82ff117e048c462836307613cae16584ef0ef933a62ed880499af08bc1f783568763003400580090762006c09188c50f4a1ebc5258cd687630ec479588ed103a238c674800d0016002409188c50f8613fc79b4ce9801a002c0048123118a0dd41b48ce89e573cf41d8800d0016002409188c50bfe208479f8f330f7e0d6c7954f4187be34ac3f54f3f801a002c00481230ace231279ec00d0016002409188c50762204c471830511be0da44088e1111d93cee13f86e287630ec41ad800d0016002409188c51e663cdc2b384ff11d93cde01680270ab2125a66bccd711e10ec60058009001a0bfc45f8f3707613ca6013802b1e513cae006800b0012048c46287a50f5e009c0158cd711e21af47954f37801a002c0048123118a00b40138f370f8615642b388ed1e7313fc24b4f37801a002c0048123118a009c01583791e553cd6485849308e223d2467c5e701050ec60058009001a0bfc45f88e3076224144678123118a0dd4799c00d001600240918f2d8f862312467c00d0016002409188c50f56233c0168029004e15642b5855d0ace234c48588ed09fe04bc69685e1091e06c45548800876300340058009024623141ba8eaf11a60ec4006800b0012048c46283d91e5a3cc62ac87c29e5f035c0cc81249e5b00a4013812f03321042795c8d71e530b941354efb8ea21d3c041412382463bea59fc81b167d3c9e35186a70e9a08f2792c63b0c7a20a2791c05f004e00ac133826b056e0baa790cee311493c6e39187769e3300a40138e409e2b3c6400d412382461e94006800b00123c6c1ad87d70af63c5445c4f1b8f4a1ebc66b88f102460bbc006800b001215dc3eb8f1b018a234c1d48c7d11493c7e40b8f178afa1f42091c00b0012003417f88bf024622e40628f171e370bbc18d412382461e942c087d10016002400682ff117e3c6c1d488a502463c5c3d287af102e006c66b88f11e3b1bec7874f1b824616040048029004e04bc09581b1060a040a78bcefb06b6048c3d28f1711a616043eb4f199d4222d278bc0090016003478ac36107613c4e2828f118abe3092787c1f50d763b6a786c3a111a53c2e097812b030a06fa782c02d004e3c062498e6b9cd6125a77ec55b177133a647482fd11b5048e091805d0b61231e1f6880f10090ec618288e882470c1447688e711be0ec447188c719d2048c4694e53818e35b622a845314e9048e3d287d30fa204740918f0099d3156c06e81a51df9231e4768009001600341d888e311ce237c28287ab05de1ebc02f8b6b0f3a241440588c711e21c5c31b863911ea23043a986a50dc21b8c35182bd09c2020c25784010be22022463c7a50f5e335a1d8c8df0012002c00688ed11ce231c20483b1101e2064482801b0b7e156c282832b184a33a4206872b1ca50ec647680090016003446f88e70f560ee41d88f05120a20146b685b3074e3c2445c4f058ab616fc78488d31ce63c126b6c8df0f6223b447387ab0052009c0068009100a200c2d98d6d09d63c244698125035e020c2fb875b17f13c262ad8f078a0a3092782c5bf0ab600a401383a7024a06643044f038052009c0d780ed02493c0601480271dff160c0934efd86ce04340628efb85fe236a77cc70d00c53bde10e86410682037c4174ef580c21c52779c45f08c22982778c5050abe3a42777c4ff09293bb621c847a9dd713fc3194ee985260f02773c2ab039e09c2772c7b9041619da771c37103ea3b6a055c7e30f6602ac185803c9dc31aec6bb4edf8342105a76ec33f1d8a0f5c4224edb8cce3b663cc83189daf258c008800f11992b063d1879f1582169276ac63d05e61e72539c1ef14e537b63288dec9d4318dc35687231d421a3a769c38b06a13a8639187e909a600d43f58ed303021ab431b86fb1d421dd442288351156227433284d3085612f423185bf09e93b4e1578cf29da317cc3ae88089d9f203c6f54ecd902a34b2765c18b01f53b26329865511813b1e0c08a5e9d8b0cfc15783409d8708cc1ca8266817702ec17a831a9c8b20647224ec1808a124a53dc63f14f53afe35e87c09d7b004400980389d7706e40974eb98b9a2c0a75bc7410d493ad62e687e89d6717244f74eb18a0e163a757c56b16753ab635c89a29d5702fc4174ea98c82) (ReplayFast.packedGroup 6 0x1e243da88c5173e006c3dc88bf1ae6238c1ba8f5f127e22927afc05f1eae0984013802b1e460d1c1324f5785720baa6b9c3e704c12e7e3c4800d001600243da88c51ae6239c2ae8b9f0f8535ce6b98b9f801a002c00487890f6a23143dc88bf06ea0de44848b9f11ad35ce006800b00121e243da88c51ae61f0a7aac38f1a792ce60788575167135ce3c4800d001600243da8d7311893c362ae87c29b1b0b0c11f48fd823203f42b981bc8f1323f43c489011b1a098402f805d1c8a0f426c6c261024600a4015838b065923f602f802d005619e433d864b0e25222e4078f2287cb222c1f24789801a002c0048789114a23f47b84d738ace3d8c4764b9187fa0982594c813165123f6091835b06f23d5a3c4c00d001600243c4890911fa2e7c00d8b910f7d34f60788b58973f09841c68f2896530fcc40148fd84c20e34006800b0012156446f8f191eb5237e2ac800d001600244738b9f0aca3d9c46947898016002400688fd117e09841ba87c30f120e4c7ad47898016002400688fd117e0dd43e18559005a009c01588df1eaa09ac3c4849691bf002c004800d11fa22fc46f88b506ea294c00d48fd84c2048c014802b070e0cb2157c2af11f907460e88f9691fb0a9c20748df805a00ac5c74261801a002c0048b29118a098447188df11fa15645234b299ae63ddc46d826111c6048c014800d0016002401587b7065a0e7c1d088a511722ca400d82d51a7a363447681a5082d34f613088e3001a002c0048f7711b6048c014802b0f6e0cb41cf88a51652006c16a8d73081d2ca6594890504c2238c46f83d9001a00240058f7711b6048c014802b0f6e0cb41d088b911fa35cc7868f5f11fa16fc69e4f5f84c2238c5b688de965323f4091802900563ddc46d87b7065a1f3c02f800b16520f4c3ef8c0519a6201477d87430506063c1e04b29801a00240058f7711b6048c014802b0f6e0cb41d088b911fa35cc13088e316523c36485857311da06942084b29801a00240058b29116a237c7bb88db024600a401587b7065a0e7c452821d1ae60e8445c80dd068534f62be88ec9653237c6b988fd0ab2048c014802b1eee236c3db832d0e922ca4473800d0012002c1d088b901ba1f3c6ab83d31a792ca6006800900163ddc46d8123005200ac3db832d074222e447e87cf1ae60984471857311da06945948d3c91fb3ddc46d88df1ae609844718123005200ac47e890507b23e6c4768f9f065a3d7c2088901034a3c327cfc009001600347bb88db1ae61edc7af88c495db205c57648fd91fa23b47cdcd731ebe24046c68f9a91fb0024006800b0fbe35cc7bb88db04c2238c091802900563d7c48087b7065a0e7c1d088a511722fdc0d2856905aa104430488fd07a616cc40588049b1b237c13088e307b224143ef880d1b19233e2f288ce9ae73ddc46d826111c6237c091835b06d235cc3db89009ebf048c014802b1eee236c7cf832d04c2238c006800b00121f047af88d7073a312c45c4f9f8f721f0c3e088f10ace1ae44768f3911f93d7e35e8f5f11e13e7628385289f373ddc46d826111c6048c014800d0016002401587b7065a0e7c452840f05aa2b1c47e4f9983e20c627cbc1c706313e5618c828b081d3e4e11886a8814b02fc0524f91900a20243a488249f1f09fc1e04f8d89a61a3a7c5c2bd0dc53e2643d82269f0f09fc3754f85858e101a6c6c12300ba00241e98805100617942f385db1b193e0e13f83ff07813e062e487ec9eff0bc41ae83d701c20cfa79cc02d004e3ce27bec453105d3dee3f68b270ba936366c680831ef30b041e04f7784c2017c02e830f07a13dce3da8f169edb16fc784426184c224047b68f7311a53aee2c08eba9ee70e9c2c18ebb1e0a3dbe40c87d89edb237c0058009001a0f0c45f8f4d818a3cd61b08c6e9e630314561c1f5158509861308f4c8f031c74558426191be00b4013800d0016002401583631e6a22947b788f11ee61e843cf87a31eda1afc35b867911fa23d413087811e62125a130c02b005a19e4384826102460174006800b00121a8c3528e9508de08f415b84b100fa0fa415e8cfb0bf60f042d885a102993db67b688de9eeb1ccc4224f7386c63dc63e08f5f805a00ac35b8f5e9edf1af47b6c3630f813dae1f0833f02fe1fb27b4c09b026d3d9e1d18e3e9ec700b401384ff0ae2125a79ac8df005a009c005802b1e6a0b947b188ed09fe099467d8491058a1a841214f639e6a3d942b68f6311a53d961b187c29e6b0d8c006800b0012006c01680270f86294c2ac855d1e693d8e1d18f289e9f18dc3ce4ebb874e38fe01480271d7509861f680090016003413088df1c7e1e7c4018815101e3d3c4624f59885a128a7a7c8ed001a002c00483c3117e3b361b18e109c7f0024005800d04c2237c71f88c51eb23b34409801b17221f02766c261180938fe4078c049a571f7c4044a878b8238fa47cc0e10a7909867a688df001a002c004826111f21f7c69588c507ee01fc1b18f4f12163b342fa88051026006c2808a870f813d860a48f530b552a1e01680270d662a1c47a4f4f91be098447c87df1e9d2e46016802b0d721acc5c84f5f971e23d27aec5f110093d4e36f83c09ea30fdc40a85e710093d3e298800d0016002469588c506c60fdc7a888050bce3d3a7a8c53106c600340058009102a3d3e5cf87c29a57)))) (q (q (ReplayFast.packedGroup 6 0x35ba67bc0091b0901de00480768073002401c407b801201ea01dc009007533760048d82807b002401e49438012250a65ac0091b312ade0048ab69573002467b4a7f801234ba53ac00919b929ce0048ab880c700240314905801229fa41cc9071196044e06281a5001a044c711883900852406448845691fb17243f448f585320baa471c0090f5e00ec01e86b311c523c63ff855691db1bec55f48e78d7e1ae4452820b114d234e00488d291c71a9c45a48db873232d246bc4c91d8d0a1e0378881050d234e38c8723128622d23c4c5d307ba1fc2130c5bf0c0d07ce22a845314e500b629f84d30a7900ae0f981ed14e900a61c683e71a9d009e004803b00720bbc1788cbd11d100360f782f30639002e1f98b0880130984006800b001200ac01688db004e0e2c1c48f5b1189009e01688db005615641308029004e003400580091f2e23142b5855d11a63904485402d80561564016835b0f12240447388d3120a23b471f88e306e2235c79c8f2291cf23c42af88e691e31e24480835b0ab2003400580091df622e4482837311da242446fc81b0fb11e261ad855904c200a4013800d001600241ba837906f6242446b88d31c82237a016c78911e200340058009005a2314015856b11a609842ac855d12163c641c988f4805b00ac2ac8261001a002c004890511da23f446b8ec3072a22d479c801b1e4600b43ec490584c2003400580090ad2156c469890b072e3bea47ec02b0ab223f43ec878911e2003400580091036203440b88e3120a006c35d8d7291fb1e2447881f504c20034005800911f904663f186510eae3cea02ec753100500ae004800b001a00ac08c826100ba236c1c588c50f1223c41c38f2c80bb01747a34fa5831603f27bbc5c918251f1e35d8ee280bf1ae43e3405d80be01741878f769e8f0024006800b0f1223c41308119005624241c8838d118a3cb64528f298d7a1f1a78ac1f706413c1628685b50a713a7e0e882249a6b035c1ac4b9181b6172c61348fd872e233c45c48f59d7e2292467c0c50641228607c8358911703041904119919e0984006800b001223d448283f31116046445041238a02124208cc80f024609841f98353001204643ec87d30aee1e7c7a3488b8246098446788f5120a0fcc1a980091d3e24044458d5f161634d47a348f5919e00ac006800b001223d4796878911e2003400580091d863ca478a48f58f1223c446782610246017c006800b00123e9c00d8ea111ea2e4448083e716b20d4406b823b05d223f440d88ed1e0a15dc7d24f8b9f1608fa7d3c8cf04c20034005800907ce2d6406b8fa7114322844624fa79ede15f42bb88ed1f4b38ac4734f8b858a3e2a7b1c50d1ec53e8e3cd831a91fb017400487d9084e061447e4fa18e5a1faa7b1c5c90a793cbe27e878a821b069408648cf801a002400588cf118a2e4601587c2919f2e44476800b001200347cb88bf11c61e2447888cf120a3cbc40b801b1e4635cc35d88a49e5f2e444768f218afa1f626b9c78911e2003400580091d421bec47a8ec31e41233e406826102460ff43ef8c0506a2201416288ce972317fc5c888d30b063cba5c8cd73120a002c004800d1f2e22fc13088e30056048c06281a517220d4c06b810c9e8f32244024f2f80ba00a40138f0a9ae7002c004800d1f2e22fc0158d7312163bec45c8f0397661e6c5db4d738052009c2df8bb91c56182479788d299e70ff460248a180561e24478826102461f1c5f986bd11ea33c446b40838a1a16d429e402d8f1223c44078ea1120900ae7b1890119e600ac01688a101062412015cd7300553bee781826099e7002c004800d06b63d8c4808f97117e09843c488f1024622e41bb837311ae24247618f291df622d400d890519e6085c1f383509e0715ec78c402b80160024006835b1f2e22fc130805d0052009c471837111ae3e84015402d86b60984091835301ae03c401688e68057009c01582669df709841ad83f3001600240068f97117e22e41bb80838106235a08cc2611e06048c1f98353101e017c3e987d90f3e046440184271df63d1a7d0c34f024a04ac0c38581037d3e7e750801a805b141401680271c5614fc476845d0afa124a041c12306b609841a980d70106239c4458c270fa616cc75dc79f1009222e405888a810709841ad812306a208bc1a9800b001200347cb88bf01e203e445c808306e617cc484880f1a6a2012450c35b024609841a980d7001600240068f97117e0dc41bb890911a63aec07888ed11ce38ac482880f184e003400580090b6616d440287dd11413e5e091802900561edc1964ec384c2009c0158ec29ec70d6c74fc78911e20984013802b17e623d474f878917de23c27afc0f10aea154a74fc8d70466099a5cfc5050a7d1e261308123001a002c00487890f721ed445f88c5173e006c7af8f631d3e0d6c1ba837906f60d4c48488d711a603c411988df148a22d274fc00d001600243c487b5118a09840138f9f0ad6159c2ae88d311da242c74f8f9711c53e7e006800b00121e243da8f2c9f37168427586e09f2f1e243dc805f00ba3dde20483d09ee31d642f788089ec73d7c006800b00121e243da88c504c2048c1a8835b1ec60024005800d0f123d7c130812306a20d6c1ac87b5118a03c445c8f678ad61f0a0bac17302ea1fb27b1cf0d11cd3d7e006800b0012) (q (ReplayFast.packedGroup 6 0x25da7f9cfcd0afa3a6a7f8c1df07813fbe28e87b2987f0d9c1788c3e9fdb1edc1c5857d0fad3fae2be8d069fd31cac1ef87ea9c6f135c71b4fe78a3e052c3f285a49f9b251c7e68973102e20747f34fcd928e3f344bd8815101a3f9e4ab8c4b12ed3f366538505128e157c04a808f1fbe25dc541857d1f9a12547f2c45d0a713f7e3e187bf19161acc4b54fd9889a19d2653c0950122256c0858ca712ee15cc7ec862b101a205c2d9897b12e6318c63f896a9f8703147ce4ca7928e15ac65389671ece2fcc645896a9f73052c4474cb98162308a653c95b194e15c474d4ca7928e15ac4ad87c3128e0d6c1bd838307020dbc4a7894b12ae254c3dc820b08320bf468c8a74994b132426b8774987f0f645484c35895a1682616c2d5082d2f7e04a809117be18aa604cb5712952f7e2eb8fcb12b5236e52f81c7105519c61b48c35070232e44ad4445865a029c53a424b888a11ea0cec19d082102c6338864f0c9a223c12580b1194e01d4325890e8ce319c44bb824b11b625ac4b3866f17e5236e3408649177d19be2ae810a8497236c125866f0f5a2f7c324864d0c9e25ac44780a70aa23f0a5efc24b1859236e338897711b6251c5ef837b07022f8c4a74bdf8ce225dc3378091012a092c3158bc19c22258a46dc66f01220254125862b12c619c44bb8567011e2f14097424b8cde1eb43d3807300e201d42ac824b0c96193425885a112be30244ad8bc1128e1434326864f111e19c44bb864917be1f0c0498091011e01cc1ad812501d2254c121836d06d20d8c4a5895711b6253a5efc67112ee18d4039807100ea03347dc8e569783092c33889770126023c5ef85591781302612585590af2251c5e0867112ee024c0478bdf86b60dec1c1894f17b7252c105826a978319c43e18976954b047c06a424b8ab2092c4b3867112ee19445ed4a798df625ca125ca7912ce18d44b7824b183929e64b3867112ee0254049808f0d721abc4b9896b18121e3c34d8fdb092119be33889770c6a01c403a8bc10cde2a944b38c3f0ca230244b7824b0de6199c53c86190bf63f6c5ef4c3f8ce225dc5e0866f0ab22a944b38bdb97e625aa552c97b0b661fa4324864b194919be5e0897b0b662f6c4b78c3f17b62f0404a809300e601d455289670c9219bc7ef4aa5954a258c5ed867112ee016c32e87151fca319a552cbdb178225ec2d98aa49fcb19c44bb80950126023c357878f092a1a6c4b54aa59d3625bc552881d187f304c4b94aa58ce225dc4b789571896251c61f8aa51a1625aa61fc67112ee3f2c4ad8091011e016c02c80eb024e03341e84bdb8c9630b25e0c67112ee2f6c604896b1fca19bc4b386af178230fc633896297832f6c604896b0cde19c44bb89670d5e2f02337c095011e19343378491092e151c6bf4fe580b61c4c32587169813016c32886490e292f6e6048fe517b625ca7f2c095011e125c2ac867112ee3f944b38649148a25aa7f2c67112ee15647f1c6b90f7d3026039807100ea113460485eb0bc2257c4b18bdb12e63f8c2ac85070a4d3f8e338897718ca319a604cc091fb530fe4088e9a981319c44bb843f012a023c324896b1afe2f6c4b986b3178212525edc09501261e3c3fb87948ce32f6c4b38649012a023c32680750ce215dc23d8491089a256c28285590a4d2f6e32e8671012a023c7ed8bdb0aee30fa5edcc0912e619743288bdb0d3630025edc0950126016c5ed4c098cba19c404a8093011e302435686bb12d6252c631858312b6251c7ed849117761a7c0628269073e253a604cfe31812197404a808f1fb630fe61f844509213026338865118113f8e2bb86709fc31f3c1354fdf8ed61e3a338c671185b30b47edc43f08b519c632586491fb60254049808f00e601d4338897310161dac3c7866f092d3f760a585a88ce3192c4b787a10fae19244b5871b0c9e0254049808f00e6125c24a867108ba3f744a58395048609927eec6350d6a1a3a7edc7a10fa1320604a80930dda1bcc6404fd98ae63a6a7ebc5610f853f56048808f00e23f427e5c55d1f953f4e049808f04660e4c13442fb90620bea7e8c12f025a029c0814fcf892a125c21c845a9f9b025404885b30b7e18ac4b14fcb812a023c24b8fc9889a306a7e1c6811f853f1e0be88489f8b15743df4fc3812a023c03a8fc1892a3bb424b4fbf85ca1e327dec3950fa501763ed805c9f771bbc3654fb98f3a14a418987c29b1b0d546c6835298af1f8c62b4fb39f660cb27dbc3c90796018a7dac7b90602193c19686771f67059c7d8c2a100c53ebe41a88bc94fb196436b829f14fa2ae27d6c30b061a23a27d5c3ff0eb6202228ac16b00c5144e28985148cd33b643344fa984621a927d3c3f710093e5e3af8f5b87ea200a7a3c80f161d3ce64a98011001e004c4744f2d8c9a193c4744f2389fe2074319466d804a008c3364f198d4a1a8c235823900793bee2ad8e769df3156c60d858f0b1a2b0409b887f894a21fc4334ec781663222761c9470022004c00788b89d7b0bc47a74ea385e20d7419e4e7783461822720c7b106a20d540c880fc9c7f1c6c4de4e23865a02b453a4e178822105c1548df985a6211a560c42b1ced00260048ac09b3300247514d9580123af26c3c0091df102ae00480aa9b0b002470b4d83801237e26b9c0091b0d35be0048d9480f3002403c4d2f8012) (ReplayFast.packedGroup 6 0x1a8c2358bd70d4a1edc32e82391e320e2c1088329015a02aa804c0b10d46318c4ad85050216258c2b49008a02f318c4ad85050216258c2b48c152013254c06e9008a02340444bb8c6312b614140858bb712c54046338897b20221d4c082865d0f7a405608580b1012a023c3518b4d08d61614809c45b092d4046062867112f619740858963201e25dc1bd8bdd00bf017c4b9500f8cba02540478c6312b62eec7e7500d85e20d027d7c63d038e199a39fcfaf0e7d402e1f98ba09f8f0ff41a84e49842e39244a9896f92de25dc645810b12c602c4338897b1b5a25cc805896f816219c44bd8dad12e6321460a895712961a9416a86bb0e321d4c4b786ef0eed392672480b1042e03747e34e498ce225ec7ff8e48a017017c4bb500988ba11c429f895aa00f02c4085896318c6256c353856317993ffe1b3836106d60dbc4ab894f129625dc3db8f469c93085c08589630ad23b4c72489769f8f2b444ad4ed38162318c4ad86a71d3714145e64e49816219c44bd8dad12e6042c4b1805f8ada017a6d6c7490d492ff608589630b7e241c04288cb0f360bd41798b530fd22c8c29e882f05663f1a5f1c10b0ace258a41cc4711bd919c603a807300e22f8c72b883912ee042c4b18e49128e319c5f1883912ee19c44ab865d00b61af44a583a31ffe2ff25f1c67117c520e6338810b12c6241c042883912d6318c4ad85bf0ab62d4c206832b0c12384c54382b3193236b241cc8390ce2255c039807100ea3a844b988191d360d6c1cd8391074a0e9c72b89531296251c17881f518b53a6e0498091084e30261e987ea907319c44ab809501261c64391897310321e4a338c83912b619c432e8095011e15dc7e748398216258c74d8947034a16fc41c86711812042c30489629d3720e4769867118121c64085896301623a6c4b58d13200b16fc7384e9b8ce214c404a808f00ea1a042c18fc09813042c4b1855b065e042c4b1856918e919c6338896b1da61c8c4b987e708121c6474d467192ee20e47698719181219c2801c5c51ff30f743f64fcb8ee6105a604c0b10d7a3022769c83902163fe4801895b1da625dc35e86af1f96252c4b58fd30b09400e32e805b200640144bb900712d61ac44a5839517ea3ffe7ff8212a00f40146318976a00b02c435e86af129629444b550038126023c80189770d7a1abc4a5896b070e2ea2801c7b707162b9a7fcced30ce225da7dcc6370d213b4e7dc8839065e3fe418280b10f66042c4b1807300e201d4801895b0a2e3b4a801c10b081a258a7fcc10b12c601cc03880750f6e395c2068c751e070dcc7814fb98216258c039807100ea1f94769c95f1c5716e43f44ccf872e03f265cc2fd1da531a628b8a4c8ce3042c4b187c10f7e15642b0867098a3256c5efc55b1c552efe1bf8ebe9073254c1ec809501262f7c41c86fb18d225ca41ccbdf1072252c4a983d9177e25bc6288cb912e5314638e8cee977f01c403980750216258c4a98fcd12be2f7c41c894b0cba02c43f08ff912e63a845df8cef0e32314437184ad1f722dac5b6895b0b66333a7fcc95317be0f6465cc095012631a664f878e97bf254c41c894b06ca0f6432e805b0e2a327c5ef8c6912ed2f7e4a98839129631945ef894e98cb0d940fa8c6c97bf01c403980750216258c7e6895f0fc21edc5b5895b0a2e32e241cc9530cba042c4b180b1012a024c039807100b601d441c897318ca1c647fc89770f1e1c545ef894f073e3ffc17f8fcd12be1f8455690018a3e14744474bdf87b22f7a7ffc093011e09ac0eb82689ffb09ac13481d704253fe64a98c650e323f561b48c689f730a047dc4fcd8b722db274dc10b012a024c41087929907146c3d94c698216258c05887c10f861abc2b0896b169a256a632cb1b12a52f7e049808f06ba0bc4751821704ca09a40f483a918b6251a41cc953107225dc1b48a4a90731db408584090fce2f7c41c8947075215ec0538823168120e65ef895306ce042c4b18569048a20e42bb8ae5129d2f7e4a9810b12c6256c2df85050ab62f7c612894697bf0ea42c18fd4977b208c3e8466f8de23082085c66f177a0254048807300e201d4282850712b6042c4af85750bae18aa337cbbd0afe19ba541c7ed02fa14f2337c66f1506255c5de8091011e3a6c40d881d12ee25cc29480b9025e0e8c64186bf129519be5418957177a0254048807300e201d42ac8e9b103620744bb89731f9619bc4ad862b17be257c632850718d2320e1ad87c098d30254048808f025e04b405c854d18d214b2541cbbd0afe3f344bd8a8312ee10245de80950122016c02c8fcb021618ac2d98ff916da320c4a94ff98b663f2c4ad8091011e04bc0968c491ff13fee226852c950702445de85811f9a25ec54180950c5616cc5b480a7072e3fe65b68952814f02440478059025e04b405380d29fef0e5c3eb4ff386d20d0a6fcc2cf1bf13f7e38182d30eed36e61a98db906ad3f367e68bbd1fbe20344bb8ff31f953fd635f87be9fe715fc5de4fdf92b615d404a809112b6042c2f0862a9f9b2ef42bf8e9a994f0fcc4024bbd9fbe25ec7e68947194e157c7f9897718962ef43e14fdf9f9a025404980911fbe25cc7fa862f0b661fa438c87929feb2a0c7e68ca712ee3f7c4b989470abe024c0488c4b0f86255c1ad842719f60f4c64f4fdf994e251c2af8ff31fbe))) (q (q (ReplayFast.packedGroup 6 0x16410380b100e601c403a808512b602ac3d987df12f63f345eb408580b6042c4b1834d12ae024c02c85050ab614a405c8b6b12f6017c4b382070216258c0588091011e01cc038807506461f7c3d9900112be16d40418c25196d01665ea894b12ae042c4b180b1120e021446580a70f66140c02c832d0742251c2b481a517ee14a4293860f0c12104416682d1018612f441e88d680b3017c4b38059064a02b473e80d0814f042c4b1807300e201d41db87df0fca25ec4af8fcd12a60e2c58a832d01ae3124628409380b60d6c4ab805f12ce024c04780a712ee0dfc5ed40a786b6255c02f896717aa252c1be8e7d128d016e039807100ea395c02d835b012a223c4ab8373014d223e04a835b00ea01cc0388e57111e254c1b080a7928e160c053488f86b601d403980711cae042c4b1832f190a25ec447894b06ee31d45ac896b81ae2f7a447cc8512f6017c4b38e4512e60cbc0858963182a2fd44b581e90e46103463a80c5176e1e6c18f409586b601d403980711cae042c4b180950122023c4bb856706f6251c053857912b614141958bcf19c1016e085896300b615a42ad8bc112b5016e447897700ea01cc0388e57069a042c4b180b1188e256c5dc832b19c2251c05c844d17fa322c3d9895b00ea01cc0388e570216258c048808f00b6016428f8da1188a049406b8bdf12f632141e84da180be259c058839712a60bc418c8ca983d219ea645c95b00be259c085896301620244047807300e201d44af808301ae04941d48ddb18f314843d94bfd8216258c4ad8ce10a0a017c48388cb0fbe1f944bd8da1200a2b045fe879d086a0982623c07500e601c472b834d0216258c0588bc1018a2edc7ce85031952257a5e0c531111e25dc03a807300e2395c048808f128e31d42bd82f1014e0ea44a5831b0172049c06b8341043a31e2447c10b17810d36085896300e601c403a834d12ee159c17f8e57060a3d944a9434d861a0bfc1a6894b111e251c03a807300e2395c1778e7a911f0164069834d188e042c4b1805f12ce02c4048808f060a311444781270af6256c746867a911f017c4b38095011e01c408e81030616223c22c8469091d311602c80d30122023c0388c44869b01640498091011e01cc038807517aa395c0698e2312ae0e94135826903d239244a3834d1915392617780c5063d388e03a807300e22f5472b82ef1c460d6c1d48bb3128d388e17780930122023c135826903d20c7c18c80c506ba251c4a9834d869a0492645c05917aa034c048808f00e20ea4622c0a7188a04925eac05f12ce024c0478bd49903170c5814bd584162f52631c3d91d452f5e3f2895e97270c1464e4a7983c208f2338c3a90fad017e5eb8c6300be251c33887b70fe70e843eb46718ce225ec5eb87f3101625cc631880f12ae29e402f894700e601c403a8e57014e0ea43e3894a8fe71fcc4b98bd718c601d403980711726395c53c805f128e029c1ad83a91e1e252a631cbd700be160c4a34b9397ae017c580894694f32e4c5eb867112f6202c53c4c458af6040a5f1c3fd06a52f5e5eb8be2985f03c45b14bdd85021b8a5ebcbd712ee017c4a3867112f6197435786b90d7a25ac4b9894b1fa62f74409874312a63f544ab4bd792ee2f8c35c8bd697c72f8c4bb4ae18a2e2b825f1cbe30f7d303e1158350980300540694be587ae10425ebc7f312e52e4e338897b0df632044b9494f8df631aa16bc3d31e861822154c411082e0aa416b43298e861f6c4098c4080bf0ca44b9867112f6017c40587f38ce225ec32e809501261e4c3a18b9280bf042c4b1856900be25ac5f9897686530ca402f896b0d5a23b40f486fb0126023c039807100ea1fcc4a787b70f9a395c1358c6b1295253e08589630ad23f8c4bb47f380be25ac35686fb0c6e30bc33243298ce225ec3ef805f12d618dc37d86ad0cca113447681e902161db40588095011e0ca43f98825129e1ecc5eb894b092e024c0478fe097af07d4622494f80be25ac356810b0df618dc33283290eda1fcc412894f00ea2f5c221847a97af017c4b586ad0df618dc332844d180125be3d88e22929f113404a808f1c011fce194805f12d61ab408589630ce225ec40787f28653017c4b586ad0216258c19487f392ee15b43df432980be25ac31b86fb0d5a199447681e900e601c403a894f1cae31ac4a587f306521f4a4a7c05f12d618dc37d86ad0cca11344768095011e302c4a5892303da253c1c58953092e113404a808f0ab215dc4ad849101ba3a6a4a7c7d50ab215dc4ad845508a62f941954329872a0ca23f9c093011e0992194c44d00be0254047807300ea090c00c87d10aee11ec24840ab8a361464447405f815625dc338897b020a19740858963191640543a4805e815719c44bd80ab0652392460a8fff12a502ae055900f0172318c4ad85052022253c32e82ef0fe62f5c350896f181e401a5ebc7b70162025404780730d4e124422d801917ae08f23f9c0ab2022253c3db867112f619740588095011e0e7c80b87d309221fcc22d843d15593926631895b1c920ca460a895301ba0d02194d00f017240444a787b70cba0ca44b7823905fa2f5e1c58210865302ac631895b0216258c2b4865d012a023c039895301ba3b4c350823d0922006422d40aba022253c32e80b1012a023c351846b08b6125c80b90090162) (ReplayFast.packedGroup 6 0x40b44de9031136a163424c8d40a067157c06450318f6e16cc2ec85dd1cae1fb41e98f42a05f1e943d0823703cd40b62d98c12a0571fa44e14d7989d616cc3db85050f4a1e7c60889c30bce176c3ff8e57136a0b046bc858ea05314141c883a7135e3c444bf502784fe395a812c2a10425408e02c84ff0afa3dbc1d383a5008e3f3a810c57d0919407e2d987b70f6a1e8c3cf85ff0b7e16d42e089c3136a3e0c80dd017202a406c80ec7c90919406e3db90170f3e201440082c720361d74540501b858e1c643db87b5137226fc37d855b0a0a253446c89bb0c6e1ab42008e5709ca1d64388879d11da14a47dc8ca30eee072c80cc09d054e32da80bc7b70f3e202c55388050ea21d3c540c4011cad236e02c87b71366156c28287a30f3e117429c85b30b7e16d446d89c3136a26fc4058aa7100a1d243a78aa908f6063454048db80b21edc2ad845d200a270c282879f0b6614fc46d87cb100a20042008aa891b7035c3b690150f6e156c22e87b513721bec80289c319c2141429480b9089a405c4d780dd12fe160c09580450fb2265c40789b111b633ba80bc7a517c540563db85ff0f461e7c2778fa5183226d2808cde5201f11c46ad4c198ab63062651c7b50f6e26e43cf87a1137618dc3568c710d1e328c4de48db8f3e1c64404848d11b640263d090078d4a11bc1618401076d236e3db85ff137e26ec7dd8de51366156c0bfc7b70f6a26e435686fb0c6e253446c891511da19942948ad708a6123422e853f0d1e14e434a817f01321c9c46d4fbb8f6e141428389b3136a15dc2f58de49ea727844ef89d91d3718dc6fe4e5b86ba0dc44cc4e23975a3e64246844108f537963da87b70f4a1e8c3cf87a11ab615447ea8de51f063e947dd84e10882125c7a988090322223c7118fc7057e0ae472d80eb008a33740f38215053e3a6c2584e5b80b2356c22084e10f3e1e8c2a88fd50f961ed43db8e5b008e25cc00a82630b4a084c7ecc0610b613d4e3cf87a31ab615447ea8de51f76110427087a50ff23f6403e818b1ea61d927eccfc70eb612c27eac059100a39244004de59ab637946ad8fab89c211042574e9b8f3e1e8440486e303220afc7e34de58f4615443da87a50f3e37943888fab1faa3a6c7e34fd58aa206440c588090db20f027e3c059001e36527d5c79f0f421d6c40482bf0dd5379602c87b7101e3eec3d1855101ae1ed43cf8fc7142a26e44ef89fd1faa141c6f180ef01d627341788c310f3a0f4c31f8de5142e3eac6ca4fc788ba1ed423684690a02116c24b80590f3e1edc40787a30aa2035c7ec8de301de03ac0228d951f8e40064dd89e1139e31944d24fc79fa61c647e34fd9901e1edc3cf87a11fb23f8431b86ad0d1e31c438c88090dc20f4c71189bd13c630c44e84fd38c6e3f4a7ffc63716bd3f864dd8a0b13c23c0c4c64fd9937e283c4f28f03132138fe4df8e3f13753f563da87b7141226e44ef8f0313153f4e34786b10d5a26a272dc0590f46365466e80fb0f4a388c72d4fbb8f463eea7e3c3ff10113eee3cf8f709f4b3dc47ccc4d90a013e0e5d68f718b5616847b2c15f0b6106fe0b181be968f08bc1a8410d818a0dcc08641c1837e07040b08b469e8701643d287a104fe2ae2787c16707a13bce2718d409dc30e541e081df047d3b4e2018ebe9d9717cc764c75910013afe3ad88029d3717cc73dc46d1ab5397622d84929cb320343cf8d2d00b21e8c3cf85730bc215444008d5b1c9306445544e33901a2002711c0590f4a1e8c2028403111e0044009800f19ba36543e683549bcb1e7c2f9880510121f242748d5a9bc311342494dcf808a09aa6dfc04504d136d616283b69b4303e42a843b780b20eda6c4c0590bea3674008800f1e7200ec01c83589b073ac46bcc131078134d63e389a4886b1e5c21a4d198dde3b8266bc6c11af123b635688ec8ec70c2468c47618ec202043b141a79b8a069a669c6fb0eed00ae011802a83e7008c0f94cb7806a3bca64cc55f193132d62b48e58991700cc6f04c8586f23afa63ac0891cb9315e4798de498a318e47dd4b918abe2e42624c3711f311bf635d86fc988f10c46da4c45886e36fa5f3c63f17cd30563d68cb495ab1edc56a49238d62248a5fec74d1f512fd63f08f7097b71f8c7c148d7811a235a5ebc7b51c052f5632a8d88979f1f7c6694bc18cb2315a5a2c7531c6525ee1c68cd692ef1ed43e84973815e3b2a4b3c6511d91258e226848c92b70164008800f002622d24abc0590022003c009890892a72e1c483494b80b21d7455a888f0d4d251e0578fa4920f016400780130022250a465c9ab0466288a447c05916890ede0088d82869b0dd470842d1872e39f2085c373119d02c6226867881570e2c68340a79a6a14fa04acfd919c1024e1ae8c6c81230c2c3d9408f81e22f8a042c30d0f6501d62bd87f280e716fc6094071860a3f1a02fc2fd01e20e241aa405b8af2125a02cc05f12ce01643da87b9012a042c4b1805f12ce1ed4038405980b60f0c085896301260164038ce1112ed0166049810b12c6255c02d830f069a017c4b380b100e601c403a8059040e02144a9808f12b614142ad852901221ecc800895f0b6a39dc3048eb1034a067c04d80c91b9e04da048c10b12c60edc3ef8b1512d625ea047c9530716017c6848966810b017c4b3805b0216258c1a689570126)) (q (ReplayFast.packedGroup 6 0x18c44d8871902ca23f44da8f6503061fac0dd83d9126d1c5638a8cff0f6e05fc4df87a30aee15446ad846d1cae06147428aed136d3a163d18cff0aee15443db87151ab611b472b818b1386403c4dd872d0f6a26e43f48e851ecb1e8c3cf85ab09322aaa5f3c147016d1c565f387b70e2a26dc7dd8f6513753eee3d090409ecb1edc4e187b513721c544db8cff0f461e7c3968aab0fd212642dc8f711369360e7b285aa97cf1edc3da89b90de6270c38a89b7054633fc0bf89bf0c72253446c89150e321d34366840d137626cc7d087e90302170c2bb8a5f1092356c43d845d17ce2ccc35881cf044a388419b879c8e2b1c5415d8d829f6315cc2a74d838f6e05fc4df88170d821ed427f90370f291c563db817f137e205c3da86c109fe1e4c3c582d90e2933fe02c87b7138605fc4df86c10f6a1e844b18ca30e5a26ec35286a3208a33fc03e8ba3057a0adc6c188170f1a3bd47d84d8389ce1edc3d2879f0bf617e423b8af3117d33fe3db8ca30e5a26ec3d089630d461f3481e89b68f9b1edc67c87cd1366177c72b4ca38b661fa2540c23b0d49258e2d98c10908716cc3d2879f1b051f363db8cf90bc626ca0bfc6c10f6e1e843b6817f108613ac3e687610ece01f416286a708e226cc67c85fa8f9b05fc42184eb0e321edc3da89b90f4a1e7c3ff87cd0ebe395c0c78cff1561210e0bf87b70f6a26e431c879f1946210c40688050afa2a0427484df0eba26ec3568963190d2a0616387b71501210e3db89c30d8205fc3b68761194615f480789b31f761174274876705460b0416380590f6e14140bf87190f6a26e431c894d122a1e943cf879d15621fa481f81d30ba2297c1e0887302ba210c1384fbb8f6e1b040bf876d0ec2328c2be900f136614143da89b90c721e8435382c50ece137c2468495089a321c29386bb0abe265c022897e994705fc3b687b70d821e8c4db8ca313861d840398e6d1365328e3db89b702fe1db43e6875f0eba395c0b682a51366236c746901a854b15dc808428795621bcc31c86670eea1ddc0e484f1054a0a1a3e6c7b70f6a26e40bf87191556126431c86c10eda1c4437989bb19461ab4476845d1f72321c3ba877703d2085c22684ef0596091c4cb82630f9a12320bfc76d0f6a1edc4dc86390f3e40e44dd8ea10d5a270c7dd8801101a1f244db8de51366321c282855b202a11340bf4fbba0721edc3da89b913763a844e186ad0d821db471f86f30c72236448a87a50f461e8481d8fbb190e1e74226845311da3ee4347877715562ac40f481cb0512085c22e8247093209b40f3844b03f222fc4388097105140ee3db8e5919f226ca81cc7b7207240ec4e150478ab6401281dd03b20871e7c8218803208b06543d086a50d46139c44750438f6e1e8440689b720831a8c81ecb4d11b540ee3db879f0f4240e44e188092013402435150398f6e1e845a686a3136640e446d8781136d40e63d086a30f6e1c743da89b90de61fac81c88db1362206c4db503999de265c1ec8b57135d40ce3db879f0f4240cc35189baa06726f4340872d1c7e2a9c4e1484d80b2052c0a181490f4a1e8425584ad1cae018c45f827d14fa33d414e8d8a8f0301643db87b513721bcc31c879f19f220044e18505129a24543d1879d0f021fa43f58aab0d9a17442e485d309320ab44da8a5f0b4221cc2d6903b10870a1403147818d821edc3cf8cf91002270c3d0871d0e5a210c4df89bb0d4a0b0c81c878090871edc3cf8cf91002270c39689bb0f421a8c22e87330e6a1ed44dc86390a0a253446c89150f3a40fc52f884d108640f417c82f700a220ac2298527206614b281fc5d30fda05f42a0503d80b21edc3da89b90c721bcc282879d0f421e7c67c880113861cb44dd86a50d461cd446c89150f46214c4398843065e0be417b882b04e2114c368866b093212840fc89b5048a16ac11e846f02920042421c0590f6e1ed44dc879f19f220044e1871d137e1cb44dd86390de614143ce87a1135e2d5c81e8843039619ac226857d09fe125c3ec86310242011a81ec7a1012e3c623c0c05919f21edc3cf880313861ed44dc86390a0a253448a87a3054635e42e885c90ba626d452f85a110e616b43ce8063050a1e044df82d905421e3281dd03b0d991e063c0903b83a609c281cc4990f6e1ed44dc89bd19f21e7c40089c30f4240e435289bb0e5a2aaa81cc7b5056e1e3481bc2a10e2929f602c84ad0286052c0318a7d00f135e63cf87b719f220044e187b7181a35e4818cf43137935e63db85050f6a26e43d086390f3a1fb43f4872d13761a94351823b08ba26bc19c854099f31edc3cf8d7919f2270c40685e50bce200c816c3ff1cad33e66bc87b719f226ec3da89b91d4226fc40b84ff0f2640b43c586ed206e40c472b50379d4226fc27f88170c6e139c2be9021092a1f64226825f206b19943588996a06301643db87b5137235e467c89bb1d4226fc40b84ff0f260a6c0c4857d0a2a18ca816c7b70f6a26e475089bf05be0ae416c878b1e861edc3da8ef507a133e66bc87b70f421a0481688170d4a1a8c22e84e72062177472b82b719f140c63db87e70b661414298894d0f6a26e448a89b50bfa05b481889bd0c721e7429c85410fda15642af833912761f62818c76d0d822ebe3f687e90b1a0acc2688baea05b1edc6bc85b30a0a1ed43cf87a1137e) (ReplayFast.packedGroup 6 0x1e044dd8ea113860a9672c82a48f031edc0a389b30e2a403c3db81470aee26ca0a3c0590f6e14143c087b513721e943d187a10f9a14a405c8bb113863a842e489bb136a29bc22e846f0a7e035c3f786a5028e26bc78c823b17ce003a0a3c7b70f021ed44dc88db136e15f428287cd0a522ec44e18ea1137617442e985c9136a29bc22e853f0f4211bc06b87ef0d4a05fc4de80dd12fe051c1618f428fdf1c543db817f137a1ed44dc87191b861fba537c7b70f6a26e475089bb0e2a05fc4de87a10d4e1a8c162871914dd2ec63db878111b626dc38a879f176238ca46dc53111b6407a5d8c7b70f6a26e437d850502fe26f44a688d90e32370c3a987591cae26ec0b686370d5a3ee4347879d0eee3ebc80c47cd8f6e1ed44dc87810e2a05fc4de879f0ab614cc4db87cd13862ec440689bb100218dc3568c168f9b1edc2af897f0f02156c2ac87b51372141438a817f137a3a842e485d10ba626ec4da87cd0e32370c537c7550fdf1fac72b83d30f4a1e8c3cf8f608f9b01643db87b513723a844dd817f137a1e943d086a50f9a0af41618ab88f9b01643db87b513723a844dd87a10d4611ac237817f137a1e9472b81470322039c6b7803c828f1edc4db87b513723a844dd87a10d4611bc72b81b108d61a943b6871502fe26f43cf8d11028e00f40ef86e30e2e01840698127025212143e58630828f1ed43db89b9132e1aec4db81b10df61c544a689150f4a1e8c00a8147016e08f40cb80b919b60f4c29689b10fd611545378be88f0301643db871502fe26f43d287a10f021f343f78f431ade350c4d985050d46117423788db08d614e42a08e57136e01dc2af80d7028a25fc0d881969a871e843c08b4d0f9933fe07380768fdf1edc3f78c0d13851fbe3e687810f4240223e6c7810f6e1ed44dc876d0e2a1e7c4dd86371d421ab44e18801101a1f244db8de5136614142ad90150f9a3f9424647cd8f6e1ed43e689b88f031edc3da89b90e2a05fc4de879f1b861e044e187591cae1fbc576c40110091fbe3db87b5137205fc4de8dc30f02270c3ac8e5702da1d4c4dd86ad0c6e1db438a880d0f9226dc6f289b30a0a156c29c845d20361f362268c868f031edc3c089b10e322db44d787cd07a61fba3e6c7b70f6a26e475089bb0df61e946778997072a33c23c0c7b70e3240ac3db87b5137205fc4de8dc30e2a1e7c3ac880f1f4e395a38ac7b702fe26f43da89b90b661c5438c84eb1b86395c0ca81890f9a1e044df86fb0fd2270c3a985f5137626cc81487f70d5a350c21347cd8f6e1c540bf89bd0b6626c457689af0f9a26fc3a18b6d13851f363db89b10f6a26e40bf89bd0e2a370c3e689b715da26bc2758e5702da16cc5b689c319fe1d4c2f885f5137626d44d986370d5a156c29c8c870f3a39dc230845505f23be26e1c7570eb61d1c4dd89c31b533a844df4aed8f6e26c438a84eb0e321ed44dc87a50f0226fc37d8cef132e0e5449b8db51cae0b1c1a849378f4a064c0ca8352908717c472b47818e2a1c642d987b702fe26f43a1902a8e2b1edc0bf89bd0f6a26e43d2879f0f421e0437686fb0dc21b8c57689bf09c6210c72b8193126e1c544d7835307220e543c68cf9851e0b9a38ac0590f6e1e7c3d0817f137a1e0437686e30e2a270c2d9827916da26c41e38062926f1edc3cf87a102fe26f43c086ed0dc2138c4218e5703261ed44dc86fb137e2bb438a89c30b661e943e5881906a626c45b689ae90871edc0bf89bd0f421e7c3c086ed1e751e063db8715138616cc0bf89bd0fda0f4c3c089b71e861f323c0c7b70e2a270c2d987ed07a6210c4d9817f137a24dc28389b50bd217b43c04cf7845e2e8249bc7b70e2a270c2d987e90fda0acc42189b3129a1ed44dc89150f4224dc2ac856912fe2d344dd86370e462c0c3ce8cf919ee182c2778da91cae05b42f68845136a22ac2c684b709ed36a631b84e71b361234022844d206933de02c85b30f6e1c544e187e90f422d344dd8723137e33e458187ed056605fc4de894d122a1e7c0ba8a5f10c636a472b84e30bd233dc4da814f1d62028c09b4da98b6617b44da8eb10146370a67cc7b70fda0f4c0bf9030926f1edc38a89c30b661fa43f682b3129a1ed44dc89150f42181c70986090a4e12f40ba884511562d3427b8ea11375210e3db8715138616cc4a689150a0a33e44db855b16460cac5ef840d16a61824723817d020e0acc0aa8da88e2b1edc0bf89bd0f3e1c544058803032a2bb4385884313660fb449b87b7207626dc2ad880b0b6602046a382e71abe39544bf4cff8a0a141c4d985eb13692bb60ca87b702fe26f43cf87a10dc21b8c27182bf1cad1c563db87b50e2a06540bf89bd0f3e1e8477987b72059210e0ca87b70be640b238ac7b70f6a40ec0bf89bd0f3e1e8440187c91de6410c38a85f50f033d0c72b47158f6a1edc3d0879f02fe26f47798e231a8105fe57687b70f021c54275817f137e1d4472b85f1136a1ffc38c87b513721bcc31c884304da1b32576c7b70e2a1e040bf89bf10161e7c4018195126e01643db87150f0205fc4df880b0d821ed426e87930f160a6c77a8062926f2f3c72b47818f6e05fc4df90170e2b1edc36089c319fe1c544d98781136e16fc2ad87e9200a1c6422e90328f031edc4e18715136605fc4df8cff0f6a26e440b84ff0afa408c3c087d90c52))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc83b504b8eba412a478c23308e22b446018a6b0d521eb485990bd11e143060768356a17f11dc01e50bd81f241ea859c8a106b2401483d9083216600e2450c405114142ee1828350a1730fe400850b788f233941fc83fb209142d66da86a6949f19245274aa5816e059c55250b388ee1aaa858c16701a542be1c69070a15b059c06a50ab9c922f0a854c2b90f21429e24c858ca14b003c00988c2a14713ac0ca82c70021428607b851b0aad427e1f8888f05fa0e141f78fc706a942763a5874d1f8d426e3c9878b05360b9a84cc5f501f2101403e8ced0d4241dc2ab851b00ed425e17e838719e1425623b8479001e00f2849c2390caa00443ae8d4aa123058c0dd508f8026003c008890a879f1d3c6da41bd879e06f2846c8370085340e3ee8d02a117011c24a508984d2099c14b82eaa10f1f6c3ac8808a10b0bf41c38b46a10719543298038a1031a9411d8952a0ff08ec2018f690f4e1a9283ec23b08063da43d386aaa0f71d743af8fc6a0f3209440050779b3a14642ab4abd944a26b44e18abd143934ae1fe8d2aa0131774804484b8e8e0b743c741c7838e0aac144884a85d30adc1744f758e6a3dd283ac38f16b141ce5e788030e9e3f1a838c23306a9102e2b085bf1e1a2d4c2058608879b0f3c1e68062a0df059c031506d8b4a050c0314f95855e103c18c8f95048e212e113884b03f51a361ec868d0fd541ae40c8af6a0d30e5c1ca8046a0cf419c4c183691301419e1c0836f13893906720822b0075002e11983f300162e8407687af14d62ad45ab5065836210140768196a0c7080c33d50619b9a1a947d581df0dd53a2e16a8e8a84fb09f4008505f9baa261282ec75f10050f1e1e383c500c5416e24e8846a0b31ea43d686e320af0a8438b50558c721bcc36650539f6e26ca828c7ad14d1145628a89a30d6e285228ac6af0d7a269202cc0590a293ed602c8fb4801301640044d9980b236626cac0591b29361e02c8d869b0b01646c24d7380b235ca6b7c0591add004602c8010801f0164007401380b2004a6cec0591b392ade02c8ab699cb01646724ab980b22ae253fc05914fd246e02c891a956b016455a4a7380b229ca023c059008d2aa602c8aa8920b0164482504f828227043dc8a1aa09b1d2c825c46f0d51412602c83b7001e004c008803d0d5131361c98c4ca0870dd45294c1d8c723072820c29d042540fe1e0815d029940f61c98dd681770dcc05d503b8c9a193c4624e4b80b2004c72550398fc21b82665c0590bde17c4665503780b240dc2fa85f3001d40de02c85f50be600446ce88c4a06b200c6da83589f67016410587b91f663b92819ca2f07b22792818c9cb043a282a816c51b01f540ae40b8af69f6f01647db5029833e1704304502780b212442468583008d407e2a785570af203ea031c05900c5393602c80131c99392602c83550d4e3924352501b8ab229143b687bd13c2291c4e7901b13e21f0c1ad838106fe0dd43df898d134a290c51b82fd0f72082c196857f0172245c505501b8ab229144f08559148a1f0c1c08579131940663d786a71ad6405e162823ca02b0f643f85011874a3dba804c05900c616b409e85a4a00b03dc1ac4fe58406362a7ddc30d061622fa7b4c75f10113d9637889bc9ec309e43714ef98d5e26ea779c2b90f1d3a16236854e9c671cb44de4e239d4226e26e1c2e519f535e605c852897cf01142484aaf94721f0a425c84b10e1213610e822103f11fbe0dc86308f9b3c344d947159c2226da26dc7a1170d05ee2c8858d02f63da2130c5e502ff1d3c40041478b66035c2a48c27136503d607a807682831edc0a389bf02fe26f413087410f421f3438a8b711386050440b89b70b7e2f9a0a0c7a10f6e051c4df826102fe26f43a086a51bda05043c982b709b611bc72b44db80b21edc0a389bf02fe26f4130874102821e2c53f870b0f9a1c545b889c30fde17242dc89b3136e15cc0d68630828301643e687a10f6e051c4df826102fe26f43a086a51bda1c545b889c30f461e7c26d884d14fe050455782bd1cae04ec2d589b50b922f9a0a0c0590f6e05fc4de8147137e29fc1308ded09b61c543d1879f088212bc6bc85a5027a050472b8ba3117d35e602c87b7028e26fc0bf89bd14fe09843a085ad1f7626da426c0590f6e051c4df826102fe26f46f684db0f421d0438a879f0dc21b8c3c68441051e21326a1c191016d1f363db8147137e09840bf89bd0e821e843e68be7969a26ca3f7c7ef13691f363db8147137e09840bf89bd1bda1d0438a87cd0ab2157c2ad897f136e205c6bc846f09fe395c0d886308f9b1edc0bf89bd028e26fc1308ded08ba39c2130c7b702fe26f438a8147137e2dc44e1894d122a26ec3e689b317ce156c5a9840d1c6a1ce41308a87106a22c479f84f6982f1e4c277860697cf01643e687b7028e26fc38a817f137a1ed44dc89b7102e15f427f87d90c5218c40b28a7f0f161e546e187451cae06c45d8cfc111b7016412f80468f9b1edc38a87a50f461e7c2bb85511ab611b423488db0f9a01642bb87b7028e26fc38a8d5b08da11a446d817f137a1e7c3d087470dc61bac385884d895e21340044a6f875234da46dc7b702fe26f481387b70f461c542a8817f137a03d41408cdc8fdf04f400447cd9cae1e060c581910781051e38a87b70f6a26e43b681471366) (q (ReplayFast.packedGroup 6 0xa741e8521b8c9a193c01c52198a3a004c0a485aaa42f336c8d852158fca1ec42cc8ee8a42734b4310916aa4231bcc4ef520f807a00e42aa513b8b56482c774830d227548362f785f120ba004a905c30b04ee0f02904c5e90bda004a903c4eb0ecd48162ec85dd0025480e9018d771379480e6bb8df5134d48062f791f1002547fe3d58cf6a3fb1fb48f98c1323ad47ee4ea83d913cd47e64ef8b6d139947de11782c8947f28fc8fac36906da266a8f9c9e316da27427cdc51d1cbe3e6c8c68012a3e3202c5e751ef8fca2f042cf91d2a3db059c05b51d38616474a8f5c9d107b2278a8f4c1490781479e5d68fdca3cb0c2c32a911b23c708dc00851e1861647628efd1790fd147761788f48a3b71bc436651d980f201ec03b91409d073a0c42451d7a066274a8eac9e107b2273a8e7c7b10f5a473a616ca2713c630b44d351d385020f0288bc9cd13be0f6488b51d193be1bcc4f151cf802208a488d51cd802208d488d51cb829217742d151c9a24a0a0a8e3ca2b227a457a88dd11b002147163f28bc100f6470e81c918d0ed146ae8d580fc9aeb02046ba51c180f201ec03b8f9ea37f08ec1a851bd8e461a5a8ddc99718b226ba63dc7e1231a3e6c63d421185fa0e2c89c87b303ba08428dcc2d519a546de1cb835299d31f744068ce8a36b03b47e351b38a2e175c2d051b1876e3f1c1ab51af8de21dda8d6c51f234102be05780389ecb3d944df51ab832646aa149c29303cd43f687e8a30a357062c2d14f9b8fc212ac7cd4b09807200ec58451a993860dd44f44e0f9c1e27928d3c0330d2d46963f084ab0bb216828d1cc1b13b146863d88359076e465401d519fa2aa27dc2af8992a33b278461689a4a33726744fa8c2d13b146663a18806a32f2cd446c51958f62464e11a8358a3231ec46c59124a23f37144b04bd5a23e268a4a1c90717aa250a8c7c22301be32da8c6c6e105821ba28c5c36306f626027cfc00f1f3d45c650e8e8122e13e7e4ad80111f3e42928c4c22903cd07fe0ff81e69b2b3654898c22f06a20d641c99130a2ff1e948bf5187939a3a844e951859d4227928c1c35306a200e411a8fc6a30307d44cc517f84760d626cac00f1b2a0edc1ac517d942215a44c9517b96a63e845065179a2f21c8c38e8a1ea2f328843968a26a2ef1764276517584f21ba28b9c3b50b5545c650e8c87145d45be186830b19b9382670489eea2db17ac8b58aa9100145ae2f5910ea2d31f942d3827922cf33d4374916589561da28b1c3bf0b5545864e886f113a5457e38d8c208b27164c81c84eb0ed1457650989c322b72edc4ca51598b5a018a8abc387227145562b5855d1309454e4d58a2d0cde279a89ac2fd226945466d28d6713cd42a616390a89a33269468c8a14a29f3edc72b5107a20e28ba8a6c3690f8144ce28b9132a297063403b851f0b49448e50d8a312246288a8a4c7e5152644ec2d05147801e138c7eec7e50a3e3f72634c7e518d13e560e88f94a28b155c2a7857b12e5450e2ae908ea2831d9c4834e2f9c5e270a89fc2fd088a0d5289eca2b0de228ba89dccc3087601ea89cc2fd065938ce71989baa26f275c1b189c2a26b0e1410851338bd2004c0078cdca26302bc07e512f99ba34ba896c00f0035290610e8a7a947328e44ea835d13cd28e651c8a40a25717bc2d091298a3a147c03d51279466306c4fb51258a3a147c03c51239d4228b2890ca1d138626b45128d7d18d5447e16a89dea23b0c2c161911b84f6079a88cc3ff0802004288bca151f42285a68cca211a32287a88ac9ad177e27a22d3c2c7057e1b8a2d1c5a30f52169a0b0c6ab03c21eca069c12b025a058406951138c7e1a42888c50513e940c681889a0a0f30fcc83c510f8a2e153a721ce431451443650b872d1429442e3df8a22a1f743ec4f75109941616fc4f85107935a2874512894f1385441651789f50b7e283a881c6550f6533166628a170c7e2852880ca130ab627e287fc9f919c2284a87ec9f70b7e284287dc5bf1411259e4b390f98ab6157c4c4496793da15a44c248d391a61c8c38e8967116943de54c833c9f3f3e7c4534b858586101a373c7a717091b9637387a70dc935ce3f18d728fdf20743f750f58ace157450985d713f130d63f0851d18692a4e28f8a928e63086c3988690a1e7178c2ef90a580224292878c3ef084d43be60d85270a0e27aa5c4c4ff171143b628685b50ac214e2873c75321cd0c0e3dc87b306020c0c01e50eb8f421ebc19650e98ca21d4c5a650e78fb62022872c6490d49438e23886a8a1c30b0c11e50df975a124286ec6550ca623a284ac6a3152a425286dc813100543663248952a1af063c182907787820a4c1414d8993421afc5074bd3a0ee17d42f98bd30ff61fdc86a8d890f5e241a86ac5f50be6430c11d90d50f5e0c1c85f86aaa1ab08ec1ac90b30a9a2f52861c309001e08ec8024bd397a641dc2f985f50ebe1ffc55a8db51b121ebc3535077a18641dc64750c3802a42848618403080a4252861d0a1061220243509004a0ef430c4048f69217a33b485f855720ee1ec4869c03b06b1430e20184050ff2424c84a904900f6194c861834f0d552c960788575164a15546968801080a2aa2868c603082d433686683c0a19f03c41c78356a19b0af41ac50cb845e01c2864c22f06b1431e1178356a18b11ac53550c38026) (ReplayFast.packedGroup 6 0x435e03e90d694fb1b7453e41478ab2051a6f2ce591bc94af62ee92bca5531f7c95452558bde4952532d12914c9484e3ee9212a4331f9490c520d8fba48328a5c195229545b63ee916ca35b14748d651cd860e473288dc30b22351cc631f8730a0db1f8c83653378fc24022086c5690219406600c9018814b142c0524cb58bfe32d214ac7e1052935c63dc8d70a53b1d6c94e52e78d024b9a918c79f246145d63f19174a477147491d52238fba488a0eac64303a942863d690a0a2571f748955147a28e3f9a832c5e720c94cd62838bb6980f19546034b258bc22c927f2c64f1fc93b2e3ed8ecaa04313fc8104d85847636126b9c6591ae54c4e2049312a61f175c98751ff87de47fa8e9c7e323a528e61878a38a3231eb48c850f38bc243ca7acc4b91eb13eee17f8fba9d8f152c7635333887612ba02cc2a100b1087e41e883b14be087c4144dcf8746373a998c4c108ad4cbe063832aa603067c3019300843f1c9c10f8690855f1c9c1578690a65b1c9452f532b87b61ce43f853298b7e342a912c70924494c9e40483530ea21d3c8da53258aee1542991c9b712fe3db44d75321941e44444fa8991220a3d2c4e9525d8aee154492e854ea63f15ec3eb531da5d2270a97ed2fd14153ed61038fb4a637203c3e94a9186c22a42537c58314dd4c662c09314962f03142af8b171c3e0c8298bc5811fed4c561d487d8a6274c141b3897ea6230e8473e4e1f83d2387a984c3a91cf93f3e40b84ff26121f625d8c8170afa1f647e78bb0a61f145c2b985511f621f744068fd4a61b206c2c083a70fb12bee3db8afaa6171174277848ca6133f3c318862902ca06140dd4fcf902e13fc5c481211f9d2ec640b84ff0c6218a40b29159037601fc03e8bb10f2a1e4c385876aa60f075c820530586ba0d844c1528d9412282c9468a12a5ff160c02287d70f3e1e8c7c18fa5092d056e4f492ff13850346054815b01a14c0e3588c1ca60332dc29c52ff9926265297eca091426268450689cb0d62374a97dc9ef1366267442789f2a5f326e44cb8cef13614bde4f98bdf14194bd651592f38dde33ba978c35f06ee2602337c9d90cde27ca977cfc7001e034a976c00f114d4bae50c872314394ba64fc8c3b132935c63278d70a5cf45e438d8a2aa25b004489652e5801e4a9a971c1d70075427e17e909f23054b864fc872d13e54b7e71989c2a5bb443450e52db86be270296cc5292533031c94c52d787ea0fdc72552d59bfa27da669c2cf0e4e334a969c9b118b6260a968ca0d034a263a8abc20b22ad4b3e4f1836913a14b364f8871b13e94b2e4e589af176e2602964c9b90c6e26ea963c07f00fa1d92962c815194d4b0e10181e6a58315d407d52bf90d606a295ecd870dae16b495e4d498fba1d646a452bd827a168a95dc1b50c55393e3208643105632dc72785389af718fc6bd429589560a5283cd07910114ae60c3819102594ade215868ea48b1f7492252b58fba100493c8076a44b192c91252b3932e08744dd52b18b2a3ba292ac7dd09564ab492a8a6ca55f3edc4e052ad94fe4892954c30525514aae1f68c04a5530ff48399034a54f004400988a6a54b1c64695433b8d2a0cec3ce52a38806200a950c1b70c5d4a7e1d18426a53b0ffc6b780789f37195c2568f9a92571474495529b81d600e28b1c7dd0ff6458a7dcc7271f720a9c3bb41a7834e309a94cc0bf03e54a5e0b881a8a52b18dc55f81f30cc94a4e0a5807aa52327841ba89ba9c83145c720528f941615844f8528d9d42283a720c51d0a3e3902945c28103cd4a262b38fe2a50f0dd44bf52859d4227d2915c7a124550a4e18582929daf004c76b40858cb60212584c38d181e1d8c5845283811a02243074c0f860e303a940c3c713612fae2978527018e2faa93fc657095a0a526a1d15902c618ba0b4c16900c52a4e1868a931a86003a93ec1430b5549d64569274a4f71f840a5830d15262c4c1e085ed04fe003a6b7c659061635ba93cc30d152549de1fd83f91c9549d652f84f7033e182a91dc657095a48ea939c08901161052726c00f1c99131e263868ea4e30a64173526f98ce2822936c8ab09ed447e88f856712c149ae7db89b09257195c49552698116022420b51c3806a00cc34a47058fca470a29bc4550e0a1992219c4d30a6e10cc2315267903a06e45c4526582ea1042931c18302b206ea930c4ff0ae218a292fc1f51839497607b84690079496e5108bf1144d496603f85dd198d45968b28cf4a4af03a401c52538c821a3a8b3cf8b24a608d48b3525582be16aa929c1df1f1549461bc838312fd493e0d08846a49b1fb43f491d70e464752925c2a10e2547ee8fd8a30a49312c47ee524782860f42911d223225549162f7817ea4871d3c403524189321b4a85cc3fb2171470e18583c1059205240085039895a112c81c84e9238548fe5e0828103ce12ac67a82c50ed148f64438880a47711a422552398a3a41b291bc45d18e12a4e0a58a931dd245646a6523582ba018a532ca6500f5108e31484230c5548ce533807aa4631e8c3d285a51dd20162725c00f1c950f2e1e58062a45f1ec41e04fad860a3eb2916c74704fe33d2915c5a7244d48a60a48d4d0b49489e3a38f42a44b12ac3a29038a43f3edc4e150a1a142487a0eac1eb05e608640ea5223894e01ea910c4a70025487e90d8556a43b))) (q (q (ReplayFast.packedGroup 6 0x14144168a0921f6156c77e898b19c214e422684fb0b061174246482d8a0a130c3b6882d141618dc99552ad8fca12ac3a28fef156601ea416c5050ab62a1c4f08ed510592a1e2ad92ad150e2d4a980cd4d1fb946de8bd87e5260617ec6ba818f0326065477091b7135e26cc4db89b116d6270a8dbd17b260635d42fd818f032606540b685b314ce46da919c30d1dd23c3c05b4ee1860a0d4c7708358a36f49d491989ed13b23c0c5b68985138e0c148db52338eda14149199365141148ce28293510a0a18dc91991d3255a4dac9b989caa55b4ab471a891d12aa2d4c20682b326022d929b9c30506a60d641ca823ea60745ec53387e5260626cc4db89b113862dac5a9840d135e0f4c38c8e33060a4ce445fcd6f1fde22fa8c7c35d1efe3a8c19f918f0a714c0e8bd8a6724ea4c0c9b3c959124227c44f689d913de18dc7818985014248044e340a185e20f641ae936b1a520cfc3f58b27014236ea981ca6722f649d42829303141243ec9b2c55b176e262c67085390c0e11342c1930aa60714143b6930326a3282c4f0855b1daa2c8c416ce3916a60f6c41653038a0a1db431b930326574dac99589caa68b1fb43f483d30e3235ba995cc3b24022622981c6370fca16fc91992ad16a610341e9871926024ce46b789c512120c147f753018a0a3af2956c5bf0ab6141476a8b0d1c724cac30393010c113fbe32b8feea4eb28944f48a1d0c6e49d293ed10113f20cac4bc894121fe4a6418c5275942638743ce8f0305e226544eb9201872e2d9a8bdca670fca47c4405924522f617c49008e57001e0044013934126a145ee40591f1100a10049b28e5694cf1e940a093672606020453385b309ba139c275917b24ea27c44f689d91e062db43f68d0b130a271c1e989f3072e0d446b79345047d49d60a0936714ce4c0c26e84e722f6138c2d984c30f461e843b687e524ea4ab40a18d4d0b5149d6662927d1416278450a8a1f0a0a49d293ed37b246748cc93e8d0b141949f69959374a2f727e45098e1d22ba160c746848c94cf4c0c9b381410f461e843f28f8326e649f49bc917b13e227b44ec89ef13e64b843798aab093231ac7818fa10b56299c4ce898507a6052c9bf890aa2f705049b393030f461f947c187a124fa4de49b9876d198a130c0a0850522f6442450589e1142a287c93ac7e90e6a4df28bdd17b246749d44ee517b82824dec3f287a3198a3e0c61d917b07a60f6c99c937526ee48cc4c4937f8752303a9bcd37913f149f63f284ab24fa4ab29bcca13143a28946be891709f603144ca8c6b0b06343c4d65373a606020403f936702821e84203923102864ab4662937326e338749b7c9d726d70bc43ce5303a6ce1e943d187e5260617ec6ba818f032606546a683c11dd216a41e88167016e4daa981d36702821e943d1876d24524dbc981937105460fe491592311b2a4dde9bc89f113b227bc4f9937713394de6662850526f2442450589e1142a287c3f4873326fb37f476a82f510594de6662937926f743ec6858a16a6f34dd44ee8a0d13424dde37986b11dc54dd62828e350f3a0bcc17a882d24eb4ca44f1482d8b7e156c2828db119c22c6474c8dc5105a49d29b8c3b71f8e3b5c84783590b7e3032981c7a30f4a48a451289f91426429470e8a1d07f248ac31b92311456245c6ca879d062a4c0c4d6536f8f4648a49b3814126de4dc49159373a6e627c44ec89c725c22c6a9b9c50526e60bc44e789cb26522742915c7a324561c2c6a6906ca6e733143ce537192ae3b5c8478b6b1e714dbe9b3814113f24294880832b25d202e49b681bf14dd4db650e8a25135a448463586ed245548a63f29228a6d74da4258801905054da6256828100ed4d9e0a087e523e2202c92293650be2003c0098011006e009c9a88d7f0b0639729b2c80b23e220145b89119080233140078013211e009c6fe5363a50a27ba9a3d18513bd4b5e40987dd26c6491466592d7268d4d8e3ee8813100a491496b536184163ed49afc26b04ce0adc1214e698c9639a29aec99b148227129adc40326914d6662886f509454d5e1c990c6a6ab0e943ec468d8d1a2f82775c57d1dd52e0640b84ff17014d4e4ef8c9313154d464ab8c931d854d3e63589a89d7f0fd475f534d874e160c7b7534b932a30944eb534990164d1e3a88802a68b160c0228d9b0bf6064c0c48d10a6870dcc4c053418b06338a99fc57f036218b299ec77d0d061de226bc5ad1b0d132626b84c90ef134fe2bf84ff1a7d4cee41d883f105221d405f831b063e0dc40fd4e4f818e14a237fc6ff03ee2afa3cbc7971c9d3bde3218ef695271f945494a9185e22a428f0c30d23c144ce2f69132a1ab100c86a50d7832a435a915c79f245548e63f29238a6731f9493c4a418d6a290283fc75f20fd41f63af907ca65f141c2c840a585ea0292973c76d25cd3b4e3ed8ed2a00b0c2480249078ea61f6c40688010bb619442f28803032a223c3558907057e3eac37550f7867e038406f90f682270dcc08941a78ab6069a980c089260147f63f391fc9527052c54950618caa418221ac035086944ee3f2913a9a8701846a142118f6e08425e5c7df1795247e336891ea13f156c9974cd38d5a334a1c2c385213d3ee63568fb8a3c31ebc8f0513180fa44c27cfc0131f3d43563af90d482c319540b050738fbe41ca82cc28120b1) (ReplayFast.packedGroup 6 0xd4c683921b028e4ce2021c1a50ab6141498980dd1e2214fc01681110b821a240218343106e0f5442240bd936e3384226855b0656236448a865d18862b5c4cb82d51d0e02f44bf89970f6a0b4473e89af23760d6c10e86351952094205ec0bd105222449984ad7936e3384621855b06561ed498482450ab6236448a897f034a02f456b89af2626343406e8829211a044254cc02700da2a646a486b5260226826a4cd49260230844d04d498dda1bc4506864b14da35242888ed6a6034c2496c4a998a0a1ed42ad8f0319c2113454c86b5260225f416892ed13314c0698485050f6a4bb4965830507fa0e54720835301ae486c61385b326714bb617880931ccf07a433d86350f392a662ad8e390a0a3a646708f03161a197454c8ff71886399c953c65d112a3a1c68690f785a22662733cc4312fa3a1c44a4c4388be10bc3474a99889a156c71c850526121ed44a28a9925962b5e1ca80711c82085c7334a999efe024c0f4867b0c6a1a3c3488ad708be2a62013c02725da009c03692a70a0a4d9c28287b519c24ad42268c430c964d646ed8a2f220a4d12621c40d145618fc3ce82d105e2275a013c06d0fca4a1487b8027141e47c44059245236e3b5a013c55b16324a1428287b51e06338471c844d26e6009c4b889a905a2274c7bf8093043a07a40f58ea30cf60f5431a8cb70d31009e3da8ce3101649143e993010c6a1eb43d7864d0c9e1e746218026a6e71f944c891f1101649148db8ec2a50b1f94942536794264d9634689cb05a24b629acc7b51cd14d4616889d2a6570f5465b53038f6a4d02621c14b18854c063f2867b0cea376c4938ab722320c2c97fc14307814bb64db840d13854a9e0369309254d1a36178835d0d1a4daa953d2a7256a4b6661d898897a318d45e852b59e0610344ca52a780da1f9487b9285937e47c440592451cae46de2f88aeca1ef4c243da90f7141e26244058c931f7a0bc44e550f78a0a1ed47818ce1132211344058e691f7a263c8ee92caa02b16fc80a4e418fca3902868c2f117c12f465e88adc9c8329341ca8e4089e713cc3034ff78e023fda80ec3a91a0d3fde27987749a6b43443bd485d85e20f641ae90f68cb7196c732482d859e1dda036c82d00da26ec4d989b7136226e44df8ea1138621745368a870a22395a42ec9bb137e1ab42ad8915129a26f471f9029050d01b6416806d10b914462008a6680db20b42c3851113de277c50485050ab634d4293806d122d34d65438d3480db40a40364d35925e299c9728a6d9a6a0c340a58bda94cf05248e991b6925f0ffc88c840100264bb2036ca1512ca23bc662901d0f3a01b42de82f314d914464168511125e24c44b489f1141627842ad8ce11fc20cac94c80930b063fdc4e7492f94ce24ba8dbc07d0be245c495a4bbb87fe10044ab4a678df618dc4768b5f14ce27644ee891d12aa156c94c832a94cf1bec635863716be23b453389ed125225844d091b725320e545dd87d694cf1bec6358f0314ce26744c2918f8b0619c2533c5050ab614a47278e391d32299a497c9f5141e2794888892ea2e312b490c492f8ab624e46708f030a522644900892e9a6b1f943ad827f253a195c25686ea950f1f942f78bf509561d645599129225616ac7ec8717077e1b92536c5391c8e32da288c82d0a222176946882310ba29b450a90fb25d61fa2536ca6d13e227845108efd0df626346af8d3494db2a1c942485d944a25044bc8e1d2202287451786ad22e24b644764511905a144453684c30b0e217450a89ef141214142ad901d0a4d29b63d187a114d9407650c8a171aca3d4e55d8d7a90bb1e8c3f285ef1f063e942c38f5310ba27c44f689f50df61ab47718f03133a26141d492fe9ea7130c4f088e1123a3d4c4f2863705e60bd417886ad190e271422983fd1a56001c843871911524d644f1485d90ba282c8db83fd1a562014274901c90bb1414261855b1daa33847818b0d1c9e14a471c8e992052114c0038831113a22a442e8f59231e25a423292990a7e024c071518f8c6e46dc53383fd1a56421c38c8a271aca1b2a533c6fb0d5a23b494a831724d124be4e989710f2f4a6404945118f4a4c044f789df141214142ad8f030a5238e481480b90f2e273449783fd06a601c406b8511058a309c2d98d2a8f2f28244ef8965125a23bc50a82f10f3a190c6628a67254e16cc8c783d50f2d4a9e3d1922915264a9a980c82d260227c44f689d913ea18dc37d86ad190e3b8c226899d11da3c0c0f489850b0601141d4826b1e56125a980c505260223cc4988969141627842ad8917017e031476a8ce12052114c94c80071062024c44e885d01c614fc0168464a6031414416930113ba24744aa8f5313ca156c17a86fb0d5a393c94a53018f4a46dc1fe9303141e1bec3568ee313420e549805303a36e0ff431b85050f4a156c76a879d19c23c0c5868e4f065638e46d88e9908a60c4c18a882f24d223b441f899112460e5c4d4930180e20d4c1178510a36f18dc28291b724eb4dac4e551b78c6e14142ad879d06560bc418a88ed13a529b65368d4922f73f6438b4a6787fe1d6c7a145118f463f1c2f892288a1f0bc47bf879d0a1e144465b882f0d1e1c94424482d94ce45ec8db882d136626dc4d889c316d610344d78e33060a12ac98092ac905b45ec533927526ce299c8bd9275236e)) (q (ReplayFast.packedGroup 6 0x1104755c9730b55164e7db8eab004e47b42c986570cb2470493d814b162629f48839253236d29f61fc83fb1f3d164e8f68eab004e15dc88b859323823eec88392530a2e1f9418587b3222e154473d91bb01de3f1c84f917b0b4229f42d2509f8616427a7ddc0270a2e1f9418587b30aee3eec8bd922d0fca145c2a88e7b0b42169407c8a7d1f8d459e14087e522ce2f0437190bb09560b1c3b452538b664932916c5e90bda47348f7c29f0429164e7558593004d47b64118eab004e145c2bb8d5f16161f441ca87a10f4a164c88b8cdd050246ec2f485ed002208a40ff87170fca169c8f751bb8a2e154491480faa22f1f9493d814b162646dc2f69117001d46de6a68fe6a15b42b405b51a3857609a28c6d04126bd458e1fc83fb076e0d522c9c7e50a2e12b42c9917b0b52457e0a182a185420f4288bd0570b4d2dfe0788b7e9f770c143f280270b263eec84fd23f211b0a7410a4fbb8aee145c8e0925d22660fe493d4e3b860a38ec07883971bae17a485c8d8c9efb1f941828c69072a3fbc32c8f2d0ec6052c07b83fb16263d7644783549e5b00e401d83549d57208c0138e998aee25da63dc64b0fca31ec73585a89d0f12ac89485a8804f0f1c0134e6b8286361a733c3a71cf939061b380e49c531e7429382f905ee3df26a4c7e5236d32a64058d5c95af278c9688c2c954f28544ef89a3142e22fe35a915e917b0ff4607489385f220ba110c2211449217688b8a1c908729b4008911914cd164e28e84ad18f640e48c685931f051cf635a8c208e73193c3268f2d003623044528a4111691a2e0308712898301841068a72844328bc51589d7148226b2013cfb7004d01b61cf8fb2804f1f94036802713b226cc1108739138e0bc4649898509821a2c8f8880b248a46dc847468b93e627c44fa8a4126122672260c7e50c9629b434584010982423a39cc9ed05a23c0c4c2468b94da2fd4533908e8443009c4d989d913da27c403687b513f23c0c4c2822125c21c8c32589f50e1219dc0f482d10126271a110c9ed1e0626143f583d905a2271a021c2d112cd009e013806d1376282c4f08ce1089a14143da804325da273a05ec6350cf5010e1688fe0804f01b43da87e5004e1c6402189b7017a284c1108a0f23e2202c55392450be23b5a110c9dd12c224a447587190fca1c9c3928aa30c9608844e5830507fa39947f78d6f1199088628282f106ba3dfc3ce831b109219043218eaa817b1c643da87e50e461cb47148a0f141a1c249128677245a1b843718ed7052205249b480630a3e0c34914819323d9010e0368027017a088442e804313ca1c6c4f1422193d21cb470789e31d1a4d6205ec06d004e1c6428287e50e721f9c05e928504420bc4158868b0b6616f42e08aa712e224e441a88bd1e921cf2158c2b305623a8a345c2f10ab6141429c868b0f3908863f282210bde17c43448efd23e24d449b94689876e004c7e38f391f5a32f2110caa71a56274a05ec7190cba1f9438d8689044226f43258a6d017a17bc42140bd94da1f9440488010802395c25580bc84431c94393871906ba49a4282855b1d323dfc670835d065602fc010909f1092224c45f85b310120f4c75182211e66113a45fc55b158213cc22b46898e361c643da87e50d1226f44d7864b060a0ff473288be8d131c94393871b0ab61c642828b1919c23c0c71c8e99089a1a2456b8ca90a7a192c2d98d2b13a11a26344894499533a6439287270e321ed456b853d0a7e16cc2e08d2b196e4b2c0e293091bb52b5e8148cc094bb037c29f473980da009c28287b50e72270c56b82f119c2024c2268e668e731c643da87e50e6e1ce46548e331c62192c384922526b248b437086e31cae29749b48fbb0a3e3272654c5bf0ab6141477e8e391d322f7c5b690291b8a330256bcf031886265242ec7e523e2202c9228bbb1eba255a021c7e50c96010c5dd84c18bde1d642558801017b2acc375912922c5010e5368bf514ce255a013c50500da009c4d889dd0ab6010c05e899b0d6a27948d1844d18764d644c189e305a2051e31f936b138902f64d893091876260a021c9dd0ab6255447089b10a0a010c4f485bf17be14e422e80bd13363a1c61d898305a22714178835f01c2087406f833d07be32da05ec9dd0ab630ec4c185831d8211348d14043953227742ad89b1123a23848d18c3b1c72260c984899b26063a1c4f2882911222a6432e9330804f141403687b5004e1db40218147136e270c2ad85bf17be14e406b845d017a1ad44cb8ca92646208c7de40bd936e1db405e8997098225fc16889af23760d9410e879917c113062ad85bf185502f628289b70b7e156c29c845d17be035c3da8ca9017a4c8a0a3c04300da130401381470d6a010c282806d0ab62c6456b89ad129216fc29c846108be217487b92b495af01b49848ad699530ea402285831a2212540e0807f0a01310e16889d697a301147358ec095af010c95a4147808601b40a384c1942614149b24147804e010c036814709812a6622f92528d130b444a844c1a56a14142ad8e991632149c71c8c4309824a9a0a3c06d004e1db4021814704a3208c6af41478f6a30ec2ad8b190a0a26544a285bf17be14e406b846108be21744c080bd97a23902021c02700da1ed454c894d122a26dc05e86b5132e4c244bf8043135e0c141fe83951c82) (ReplayFast.packedGroup 6 0xe5456e888f06a54d1e5488994a6634d8c4f85323931a2644750898a9cd730d47f3864b238a39ac2d15307a2b241b2981c4ad186a456402c9174a5fb47548eb83d925f9333e18283c104f6077c7708ccf21754c069a389e0a5fb3a844ef52a78fca0c147f78e612382052c93c85ab095629f291dd1790fd548ae7db82a0a3431ec48c191a1072e251a8d5c51d225246aa869d16f060a2934326921b21a546ae01c91a0a32719ec14f8674a30f275c8c389cea2e30bc41ae831aa2670c3464e4b17962e260284fcfd302924ce48e980769fa701f403f91709bcb05243f2925894cf1ec4774915924b119fe0a4807d0fca0c141fd8ee107823ba499c80ed22b246ac9b49258804f009c28b867f0bd61f744638de50aee45ac2a8845d08da11a47ea880b1f4a299c7e383ff14da340c99c871919760c2c8b78f831aca427c07d922d154e3f4c4f08a2119de2692890c9c513a633bc4cc4aa79aca2a9c50c50b18fae046c24b509f8aee0bb442e80471c013796013867f0bd61f7428b8de52452202c2bb916d100937962f585771bc93df62d583b51a05299e03f8a950802299c9634f5d89ca3dc26d4c9bb138636a44dc471780c21c5a71dc7d1083e1f5a552c30d02962a92423c8f7126a25b44234cd791de24b44b28846997700f401c855698b701146e7930704d12ffe1b08c5a95870e94569467f878e0282176c0f1072e3d746eb415b85ba08bc13440a185da009c0ad867f02821edc3da8ac3014216cc2f485ed21624bcc2f685e90b6648249989375268a2422050cac30cfe1ed43db8141004e15dc0ad87e505da145c915854f1ba64bf422e8105224202844f089c51336278c10e8b32814333142988af10142273c4cc8f7d13a12b0e33f87b50f6e05043d282ed004e15dc0ad85171c76011c5ff8cbb0b6644cc1fc909f19ae11a4249844d232628944d68a2b158628728c9cfe11a1628344c78f0313c5335e72e8cdd0a9a464a65dc7b50f6e1e842bb851724ba39ec914908d23992ffe65d9133245519fe7db867e95871ac466b467f97fe0bb401385770fae056c1d58ac30cfe448498185770fca145c2a7846d08d212c47b8467f8aee1f9428b912f0bd219fc8b78cdd0c9a489e22c8ddaa2df193c048467f8a2e0c340a580eb016e032c55b8d4d243a3f74661867ea25f15442a780eb08d2486c0488cdc9587009c2bb82ed0fae2ffc0ad83ab0fca145c8b78e61225e16cc9048cdd061a052c07580b701724dd44d689c313ae2b0c50e52098fca195c25692090e8e3e1a897c5171f06154491d929a97ff009c2bb87d702b61f9428b830518d20e2c834912f244e10fc042846d08d200f485c92a71a9a15345ff5227860a15dc28b864d0c9e427c66e512f860a009c2bb87e50a2e39847f7925d213e44ba858d36d21493df63798c6a99770fe491341bf8f2a1e2c15d82e682b70bb4013857715ca3df4858930125a2275c65d815b0bda06fa980c57715ca48b442e9350a1633df401382ed0aee2b9485892d126464d42858c57715ca4d927bec02705da15dc5728f7d26f24b4465d85b30bda06fc9b99300837f15dc57283a9008a06fc688812f01d642c265dc5770a2e32ec73d854f0aa20ea4914846901d63f1c66e82dd045236fa9bccf7d004e15dc57287e5245a21746e993010b664dce9b989e11a16278a9bbc6f313793df601382ed0aee2b947be92d126464c0491585b30bd217b49b98957181a489a915c517245639ec2a892291f8d4c8e2bb8ae50a2e0ea40229323245639ec91492eea64701142f485ed25de489c16e888f1b7d4b462bb839525a24c8c5a38e7b1f7703e47e34f7d804e15dc3f28517245a3df47308fbb0b6617b45889375981a49ea588ccdd01f62c429b9cb6d26cf26bc78189809f771f947dd91b7241d4d969168f7d26a3056c4eb51458a2e45142d54af185e20f641ae8af0814324b44b280a113994cc65b687ed1e720f4c9134e6186163982992c9cd13164bd44dc5323a5a2145c99252d1872a2d1c8998395168e4b420adc15b13854c0e2d992f3a5e647543f64dd38a2e153c2a88fbb08da374a8b7c5770f6a4d6464e845922dd4c064ee89cb131226dc97ac2f119254bce68591f2a45b0ea498f45018a02125203ac7b700e946ee1db908890bb0e543eb42ed804e15dc1764593872a33f2176c8230b261f9401382ed245a46ec42e85b3249a088242ec5170a9e1544236846910ba374e4b98bc690bb21746e987d8a377164c1768823004e357c57287d1028232ec2d9924d13ae056e178815a99771f9428b85511cf632ec8dd522d904625da176c59310461d840138b4312ee4bb417685b323be443e9168a1c85db145c887855124ba11b407c90b9002209ec11a82ed05914bb61ca8b0aa5c30f4c7d052d18bd217b42a483b715b94a164f09285143d044e2b48112a56b28944f48a1d145e26b497392f4a567287c4de8c6b134d4a9e60a81e306b110fe249843f1cb90bb614c82eca26717a42f6801122652d1e18283f9168d4a1651092f31349494e1ae8365132d374e1ad83a11ba648b64e18a2f222f26b44278a2a9ba747b488b89e11336278c6cb8dd2a3db26bc4e889d3109e266288bc3d90aa2035c61892b30685043e062810ea13f052c28b8e3b01ee42b245ac30d061623047d6801b114a230c45a86b51ba53eee28b854f0aa2)))) (q (q (ReplayFast.packedGroup 6 0x1e8c3d092310286346c7328e6b234a12ac8ac82a122e939ae3d08f9f1e8636d49c34e658afa1e943d183951b2a1f641a991a50c4a29bc4a34e6187f21e947a1827f1b6a2bcc1ac8351072e322232dd0570cb502460138091160a009c048902b1f6e009c04885d70fca145c2b985511f6239946d4846d08d239843b08085007a0c2c3d981e503c61e047e3870507a60fe407d922d08491c1618587e50e0a0f0414c92469cc3035c3f285171cc24a9c8e0918724f603ac98282f107a60cfa732c7e50a2e175c7d8857322de44bc234925d1ba644cc01e4af38fca2bca72dd33118764c8a048c3c7004e15f4563809084bf097c9be8794962f3e149bc8406916b357c12f93650e8e1e4a3b4cfdd0fca3e6c8e247398c7e1b3232dc7e50b4e45a499b840681233edc0484425a476441a048c02701221ce421288b50ed2461c8839331249a141488383d30fd638c470782f11872494c18d8319006214d460d865b24e64a62212c7690e7202441e98425268d1da639c809107a6009c58b8e5b0ed248ea72dca2513d2275c4e189ad199f087475147698c960f4c3f287690b4e1c348ac87ed0b6641b489287eb1fd644747188e0f06b607a472d47698c960f4c3f28407048201fc2ee8fd30ed2333c3869159201239ac8a587b10dba3fac0f3835b03d21fac7188e0f1cb7024c20789d305aa266258bc0270e7202441e988b5162e48ec9a34b17804e02441e98739116a1f943258b170b4e1c346c391590286388c2d285b30fda4dd2711c07d0102449410191ce962f192c013809107a61ce445a87e5080e01fc2ee8fd30ed2333c38691592012472c8a587b10dba080c7f581e706b6085c9a387eb1c62383c7518b17138d333e2ee916922b24da245ac57d008a0ea495c84070102189a39cc09107a6009c2be83fb07f2217445a8f9f0bb21ce491d92b48e730fec1fc8f9f060a0f4c3f28fef254e12ac39c87ad0a3e44a41a391c5050247bc0f348b5804e15f442e809107f20fec1e988b52476289451789e9135a44f4973873c954327cc778898e916b0c143f2864b1fde399445a86ed0e1a45646678aa12149333e2ec84ab1cd52a864ad801112ae393400d88d30e7922d63258677238a249c8b24739a54e12ac3d691291566459c38c86ed0fd6289450e89c3049731ac4d64101a30a2782048c1010122092c98e8425a662461c99192fd152226fc71189ba8497092c03e80810122040401391870c4e441c97e924d0b66109491d465b93be285434689b8884b4ce413f87e50cb6456402c921514ee109232dd339186a2a8403c92ff0cb2362c6b746278afa011498c83a91f82189c7e8424b812204041258cc5230e196c70e936b1385196e8c3917925fa1faa26bc4f908ce48848bb424b804e040430e8f9f0bb212ac99c824b2382474c8af8bc08497009c2ec86572605024608087e5004e15f442e809100fa4c5c02384d70496196c07e424b80fa0204013857d0fca46b4526824b087d135e03e8081060a1f9413f8fef0782052c8d084259cc201e2048c57d10ba0c143f293170cfe3e7c2ec84f9267203f477083590286498c11f83d10c56078c90a80908203009c2be84250202011c3e884d7010201f49c18fc10c46186c7f393630e71135e0808425004e135c667824122764d942ec93391169333e3f2867f199e49e42ec800e999f19fc3f2857d21a603f477091ad24c616642ce84f90c5519fe2ee867e89af040421280270fca192c30e8e5b149a0c1428f91ab199e4bfc0a18d87247d040621280270afa21749c4807d0202135c81c851f061a052c8565039a072464e326864f00f140e603e8081207201e41148203223540e622c87138cea464c3894c7b93b22714789898289af1f9413f938d224a135c579807889af192c3f284ad08b240e426b8c7aa71b0c2c7f28d6ea713009c2be885d084a396c89d93650bb24ce49c5938127114e2e326864f00f54e2666a9258a7031a2c150525994ca116403d513b8fca15f42ee8149267203fc0cb87d10c4a496272dc7e50c3a4d942ec93808c3b177484f4425804e1f94168861d2276396c04093830e72005c186814b1dd20f048ac84b108491ce63f2873927120c2c13d83c125fe050c9c2c2a10ced4e0e04087e50c9609fc9c182c5270a4e24579c30d15e54e266ed845900f14e0e13f864b15720c349c15387a67202049818079270b0c2c97f911aa70709fc3258d6f0dd6376c21d80789cb70b4412087e52276396c2ec9339116a4e062558e6b0b5a4d448ac48b58e7222d433d86750d16487245ac459116a01ec97f867705261c4a97fc7e5124e472697f921c9cb7395c852895b1e7239344ab8e5b07b20bc4547513b8bba052484f93391bca1ce48ac92152276464a30ec2d1004e15f402293190752472403e8fd10c3a4ce408180d2a3934224121820311ea09aa212c7e504f60eec8e485a885c7205c17191590c5e10943e9537f928e0f029b4c1490fca3f9c8e592590b4a4da43d686e2a423363c8f583d924214df677a82a0a473456491c522f8fca4dcc91785a4a6f701f404087e5058236d41e08265028648729a3c9f913ae4d1c4e1537985721e4a9bac9f913ae3c4c4ca53739fce09ec13a923900f14db690e8a72a6cb255c84790a51e723b0c61f8e56a6c71f9499c90d301fa46b29a8c64b04f2361c3744add860a) (q (ReplayFast.packedGroup 6 0x24435185ab08ea4a4a7b6c0ff004e48a46e94e65938628ac50e863926e12b5e5c7867504ae1dfc3e9465b804e196c56b86530caa39868db807a9cb7444428292fa95af196c56b8e5b1cc2009c28b85030f46020403f8ceb045a11bc4a984df204e11347328e6b874e2d9a732c9670a4d2d7e2558b5e9cc32b5c185865b0fca009c88187b51f063e940138ceb045a31a272dcad70cb6020403f80ff004e101c11c8cea96bf1d545594ad78cb6009c048865b22521f947b8465b8fca009c32d8651121e2d7a34cc7e5004e2ab4914801123ca47bc08c465b81fe396c85c83d3004e374c1f5882324521e8c28b87d10fa60d6c32d8b850d4a08b42c1932115ae3a5c33fc9e91bb226b232dc0271ba60fac03e90b911ea208c01387a30fa2145c2818fb71cc2416438c85830cfe196c34c93669cc31f4c3e88bd7075601041168203090e099272dc0ff004e374c9148e258a3a147c68c4dd38b36223c55486a4970b0b1c3b34101970a274207fc7e5004e040499c80ff0a2e250c5bb8dd306162e8c8818011029248c207fc1012672009c0e180ff14eb01fc040890b8e96254a0e1c6530caa230c466803b121600f42df8c110d5103fe1e39339004e1f946e9830b17461c140088741029248c477483c103b2077c07f816b198d03fe1e88cb914ea0e8407f81c3032d29d65b38a749ba74ce40138d190a3a353465d4d19807600f43534cbb8fca16842d281490b36110401e4c6988de409a531c47514c52d7e01387ad0ca619543248b5e955b0bfc5564101878e04025d8cbb713652eb600980111975299690e91e49287194c32a8cba82031f9401389430202194c32a927900f504064a1808100fe04043f2802708de254c26f933914ca00645d64a65a2523e0c5324bad8082116c8134b85937a278c8f58ea295bb26e417889cc928735340138add2462050c3d187b724524ce43d08943228229f49b9846b007a48748174add82021f94013933915ba1eb4329865516bf3e0c7d2803d006e124256ed33902021f940138add22f61da453e846b23c247643d987050b323de43b34769a672427c08c8013002200f43b44adda672208c3f2802712861f4c53e846b23c247643d987050ece464491781430646487253ec6a70d460b143b34943a672009c84f8c350ed200f445acd6f0eae00423b4d0b512851d867128a128e0b1f94352823703be47a48244699a63a40544d98bb7130919fe4ec89dd13d227147b689828cb7284c4f689b7139630fc4c44627872a353a2cdc6a71b6a1a8a080c7e5004e1ed432481010a2e31a48b787b3061a32ec85f86a70d46451480c823109ca12b43b34101804e19243da882326721f4c0808ceb08de2f5c92c80410472167a080c7b5004e208c3e98bd70202166c2cfcfb70755166e99c86490f6a4d8c78c807d213e1d9a080c82317ae1ed47de8c0b1a9a4ce401386490f6a1f940808cc702924d94711823122de1684353844100f1040699c909f186a4d949c680788123139427086a2804f024421287b70f46009c2ed8ce90fba203440088c7261e15f42cd840107fe3f1c00781011cca07fa2cdc4e522e510960488027101a3c5a1ded3132685097e2d5814b077a4e2c3d941ff88020ffc1e98e570d12423c5488ec2820310041ff83d31cae2eec344895b199e3932048c3c70122009c0ff85d70f4615cc2a887b51f9e07fc01385730122175c73d87a30aa2166c7e3825f1f6211a43da87b702821e7c3d0810107a62e1415c859f1ba610941d48dbe8b3f4c1c8b48061054104068c385d70f4615442cd8fc7267239ac65d876104f61c141148aa704422bc4080459b82920644918425f8f6e1e943d187a124ba4b4407c90b925fe47320ffc3c701221ed43db87a50f3e009c0ff88170b3617642ee859f0afa13fc3ec8fc1162e097c1d581211dd64ac48ac425f916a097a2cfc0270b3617640ff88170afa13fc3ec90691f81135e2ca84d68b3707fc04887b51762009a26bcfc715b9092e40b931883ff02443da87b70282009c0ff85b30bb217747cf824b0b3616548c3862705e2135c98e459ba3be2d7a2cac395168d092e3da85dd0bb23e7c3db87a50f461e7c3d08e6104fe196c1e081430b2a167c150876883ff02443da8141049633140ff918705e2135c70e879c89af33146fe933083ff092c3b080910f6a0504013867f0b360f4c1fc8a7d09ae07fc91d8b5e83ff009c04887b514fa13e42be87a50f461e7c3d0869902960efc5d691c109c208ac2d081ff22b11a663d1879f0b56116c270848c8b37009c048867f0f6a092c662876102821e9491893391f0a2d7c8bc859b0d322eb627c857d0f6a45dc5d6848c8b3705043da8b5f22f233142cd869988ba396c1cb90bb042e1a649428aa696bf28bc88b8a1c8b374ce4918867f0f6a359466287b702821e943d1879f0f423e6c2cd8e5b072e460c2258aa7089a34645af934e9f3745e46b285a109322a9c55592b29f0b0e546ca9131181e135c8e0424b81221ed43db87a30f42009c125865b1cd71e943d092312672050c98182a1243a48fc8e04e65808a034e1d480d28497009c2be80910f6a05043d1879f0f4219fc73283d314fa13e48d284ab22b235048b4871915521bb473587eb144a092c50e4e6b891a125422680451cb628945178a1d0d5a18dc6434e65804e024433f87b50f6e) (ReplayFast.packedGroup 6 0x194432a86530afa196c924803c8cb7125424691e7006d185e03e8077061a41da308cba3002103fe1e3803f0b661f9401380ff01aa184400c830b174600442ee85ed029206541e091d30e0a077c38c86a708ba185c28187e913f2440429c46178fca35345fc4611804e00fc07f80d50fca389455686110e8237b410a80630286185c2ee87c68c2f374c32d90488c23009c3f280ff1c4a2ab401f86110bba05243b48d190c2e11043c946178fca009c01f80ff0c2201f40a4819520ee1e942f690d71c4a2ab42ee85b30d461a9c6a68719047a16a46f98ad70fd23992308c7e51c4a2ab406a8dd30c22346400782e315e5184606a859b002e004c21c861717fa1d342cc88170b2e4df43c6459d93ea444429c40ff81fe00fc3f280270c221ec42ce8887116a01f40ca83c123a6077c3b386a4916b004413d8dd30781221e3088e25004d184607f803f0fca009c55686110616221c03e8149032a474c3b38704910f0c2c3f28dd30022479413d91c88c2303fc3f280270c221ed43d9830d1a3211ac22c892b14f9185e2fd90bf0b35184630880ff007e009c30b88870bf6166c6e9927b217d221e30b8611004e1f94556803f02921f1e3b48d19095a1e4e6a68e5e8ed3064c0ca92328c2f184407f803f004e29f430b807d1aea0b8c6e98af3217d185e01387e5155a03fc01f85b3228217b486b91fd1cc9184601380ff007e17742cd8dd30c2e184432dc7e50eae09fc3758af3095a00f230bc5dd240a003c68c4611804e03fc01f85dd1ba6166c8a082e315e61da22ccc2bb056e1a921dcc6170c361f42171c2bd05821a9214ac6110c2a1f4207fc027007e035627584e70d4500fe07f803f0f423c7c07f8027007e194432486550ca61e8406a881b161e0b8c14a802681ab009c01f86510caa194c06a82e3921e01e403b87672091035607f8027007e195432987ad0f421f9403f808100f6052c93c8fe70b56101c27284e10d520d1c3e986210fad00fe07f87e5004e035401f88170e9613f404887930f160a6c8ac85a10c5e18a42d187a30b020b8c931403f878e00fa11bd21522b100fe1dc87a3007e0c2c00c802701fe035411b808100fe1f94675822d0472075c0ef84070782166432d8fb7270219da32dc57d08de13e43eb8e5d0c56048402343b9804e03fc06a87e5007e0c2c88187b5003233ac116829588b613e4634403f878e00fa052d30d103615f424a9355008d00fe07f80270fca03548948237098602042c38ceb012216842d5915902960a1403d8905085211d422586a309be1a8c38c844d0262085c55683b9076a1ecc0a087b51aca15f424a803f052a011c11e839706a6035c05287c7110e196c3f54887945e26b46778a1c8cb71f1c72d852d07ba196a3e3c9df1b2e480a32dc02107b6196c49689651432268c5ea884906e2093c0f5882e8cb7008476a84a30c7224d44b68a60894719ac18a879c852b3594119804515420974555863920aa19ac0f792e90fd647f4156818104e2220443988870946013414a891d14bd0a561ec83dd123201ba12ecadd26a508de3f28b5f09561d5414a912922b2168206ac0ff0fca009c06a881704ba196c00c8ba30022052411b8bc68cb7009c06a8e2501fe09744878cbb1a3248e448287e5155a205c14c80590f1a1e5438c874d0c3e004c90c87d10292110491886a707a60fec11e824b1169097640b87e50e82085498382378f463c5a10ac2790e161b8a06ac0ff042a1e8c06a810190363c5a06ac2150f46009c07f87c701aa29f42be87d7046e3edc1ad830b002a097484691e500fa1d9c38286a51e320f4c10b865b1c5e1874080867f145d0406080871d23da3a8c4f2425d861608b435287670576362c5c2825d26f508de07f857d1f6e4e0433b8675040a487423e915902c618aa10ac7c701fe035401387e500322f1c0a48011046e479418591030f6a2ab453e8dd30e0a0aec485829d103608541d28269090e1f62485c0190fca12c42d085ab0b5a05245324905a17e3ec23e3c0d5004e29f4487876988d600f230ece0d1439165e3da8dda81ab009c07f80d50ed2187428b8dd307f60fac3e387190b2e3edc0138dd3030e06441e989050cb7196c3f589c2920b344445ac7eb268d165e01387691ba6061c3d192bd0afa2f0433b86750b2e075c315847d0d4d1f1e3b48dd3030e1e8c55986a30d4a41642cb81d7171e15f423e862a8ed3427c45a461d81aa0a0418580ff0fca009c983910300c205043da861d07a6374c1f58905053a1c640f3822d0cb5187684f8769053e479206ac0ff004e389498387c70c3a0fac06a47c78fca374c99c87691a321c3425680130eae350206ac02701fe38943f28aad260e018413c807d1fa6187403b8a9307a606440c3830d01aa1ecc48281410f6a1c64688865b8fd6180651789e9135a28740e1c6fb0f8d03fe01380ff236e1eb44a181c281ff009c32d8f6d174603fc03f890a81ff03fc0138dd3029218043cbc7e50d33353466346019eda196c01380ff07a61f947db8741050235cc5af86a50dc601840a18dd32172085c116870907d61a6400485030a2e18044f489c313ae287492982f124f918063cb85590fae0d6c3f68f710b7e180420889d88f2f1fb487d85290a4e3dc42df89591242271c4d9879713b13dc64ee89cb1d4626da7b6c0270cb61f947128f6d0e96))) (q (q (ReplayFast.packedGroup 6 0x437a2f8c4f30bdf1f7432d44f3824613ca2f5c6490b3513ce2f885ef09e624bc76b85eb211e332c5d1868912b6156c008800f076e30744ab8c5f0036308c97287bf0f861adc1b18e4d1cae0b945714f9f8f860d8c1e18e569847156c5f94c1d8ab6291a574ce5715d239325d1c4f3199617bc2f885eb211e3b5c2ad8011125e003c01e83b717463e6c00d4ba3801e004401e83b71fc62b2c97244f394da13ca55dc03119812a7632888c692870d6c8638da4916b28a44fb8a33145a449c3788a9d1ce235ec3568461157513ce1e384f28057114c35d802b183913ce3ee84f30ea222d4013934910160b0c15c90450fa21aa42418b98916b17ac45a8a33054616cc4a18a291422279c511863f255e288c4fb897511fe4b545d18e70928717ac519894313b22e0c82949439f6e13cc2f58a330be217bc7cf8f0d06b628ec9548f7912852e8e17a82f3205232da45cc7b9184522d627985ef174622e400b88b489e7048c2794d979b2e277a6a8c5050a7530ce33882310f421a92279cfb70bd628cc2d990151aa223fc49e8a29145a28444e089f71446141431f8c330d5a37f4279852705ea0bcc560889498670ffc5168a230b6617ac4fb8a9d8a0a14e422f846112ea23fc6138a7b01ae085c54e8c3313a935462f5902f141e27d44f28d51137d40be2f59015205e290c35989f1141635444f0502f8bd6406651987bea02b1d7c1ff88251809402661489ec9fdf0cac4f64fd380fa020487386511ba51e1e3c382b50dc53f3e28a87c09f7b08ac1ac4fb18466412a5e3cbc70b552cee5f98b3b13153ea620088089f4b01141324f9f9b4a1f0a7cdc7490d513e162018235060e0d627bcc393008a056a7b8c6f3143d3db616e91f69e3301147e04f118d7a26a277fca191412262c4d18bd517ee277a1d6c3ad04c53bb651c8a3b1381399620190c8978f13842208bc6831b4b1c0c6880896eb0e8c5ba4e5f8fba10040a48ee89cb71bc46bd4e3b944618fc38d91da9c4b193432786492326256c522801a9be712f4303444b88d6112a6c5c047092135d62888e4a9a5f0e241a94c1f89de307a102c64f040a19da674c305194132ee1ff880499130b84135829f0f1d2fe61ce8fb2977b100c9ab47138c9202446618712970b419c3e14b5f8ca6195403b4a638ca6298c0094b2b878e209258bc7dd0b423f9c58b42958ca60a5258bc0910caa488a587ca290de6286a579c23121c92b5e235848c956b272c63789b6955b202c3e94aa5928e41da550ceed0a012a7e201880895270dc44be4a65860e2a7a4a1c5ef0be21fec8d8822f06ae0d441848c88925f17bc2f8801292571aec643490ba37636d48d149058fba17bc5a748cd81aa02442d548c78eae3ea23e3c7b716551e5e11983951c9233c2382c7570dd500ee01e803b00f2346435486510ecd048e01380ff024617c420090e719d209760a485f100fe1e5a091c0ff004e048c40591f1248a1d248244123824603fc3f28027101e0fb44638c0520ba33a490685b30bd617bc83d908f0d123b5c008800f006e14142ad832b1e22182405c8ec303323bfa0ffc25d1371048e07f81230bde07fc01387050f8e005c0078a6d1169230e1d08b668e0b1954185801122321d7c38247c781fe048c2f787e5004e1f1c3248d191c4a166c5568013156a10e435282310b2d1f1e07f81230bde17ac2d981ff004e1f1c45cc75f00f211ac6b547c7a11e004c3448ed70ab63c1c68c803d006e3b0c2c1843e824707fc07f87e5004e196c8db81228cb70ffc7b44123804e048c32a80ff00221d744a9412383fe03fc3f280270a8e194c324803d006e01ec22d81228a8f346414a8dd31ed2004a14ac75d08ea1a8a0ffc0ff0fca009c40685db19d22d3c1ff91190026003c00d80ff19d21f9401385db101a2d3c5dd83ff2232004c483800f11821bc44008719261e34643d086490fa61f44497858103fe0e7c6778e4c81ff1f94013803f01fe194c32a8651052a05240ca8616852b03fc3d085470cb60a5440c8ada852b0a5432d8547004e03fc32a86530f5e00fc3e385e905da22e400783f9218522e632a86532106233401d8079121222e45648f031cad1f1e2fd8d751a5e139c26e84eb228e1aa47ec823305ce01643c7479384761aa232dc0270a8e03fc32a87ad0f4200fc3c9865b10322b0c56a87d30fa21f1c46185491549230e2fd8d75047a41323e3c6550ca6420c697803b1589196e3c9802701fe194432a86530f5e00fc2d987e50cb6052c3e38081116b353492448878c921eb43d084710aee10fc2a987d70236011a32dc6550ca6196a3c9c3c7004e00fc2a380ff0f420ee440b85d9162e1e4c0078af3056a2e623c9c027007e03fc32a86530b66196e86e88c316da24222a3c02701fe194432a86530f5e1f943c9854707ce0e448df8f2d029641da2a3c793004e03fc32886550ca61e8401f88870bd2196c2a38e3a910f0a543c9802701fe194432a86530f5e1e8401f87e50bf635d469784e709d6052c3549077047a106458747c7880e41da3c9c0ff0f4200fc14a879309ce17ec2a38bbc8f270a5401380ff0ca2195432987af0f4200fc3f2865b010213ac03d86a9029641dc20383470ed3208c3e9465b8cb6223c5c286a88cb7196c82486a900f20af4579465ba40e0b045798078852b009c01f80ff0f420ee414a85d90c92) (ReplayFast.packedGroup 6 0x3f944d243b5810a205440885db0fba196c1da8a27259e294c50f43b5810a204440a85db0fba196c03e825f07fe49e4181845d1a061c6428b83b5144218fc3478a370d6e464c4d488b907fe340c15d8517010a176c3ee89bf1d5e26442ba912f0f4a01149bd43b5810a176c3ee807d04be0ffc93c830308ba0ed43598c70876b021440888150bb61f7432d825f07fe49e468182c50576145c4e789e1076a0f2491c8079229a35c451b43b593c20da44dd8eaf131a024c49f81e91f4a2692181c517010a176c57092c10a9d097e3ee80850bb60c0c54f82c505821c64201825f102a2044182807107820d6c89883b51452288c51689e713561bc439e43b59e1a27d44f8899d0d6619ba181c25f0606288c514863f0a8e2752198c2f1255d0c0e12f8085102a204418189f513b2271c4f886b322990c0e18187dd010a176c1ff927904be2054408855d0662464c6c188b9224a081c8c84331946e3f12181c08507fe1f742ed880884bf02142ed85ee84bb06bc94f41dd8ea24a8a042c123010903ee5118a1b146e2d72042c08514220cc418184f30fba161c07d83fd1a5632d44028719165628a479b84c30e9e1d742748a2d104a288c57080f1132633a41e182171382031429785c10d5a444a08ad099114103ee042830309e603ec0ee81151ae903ee0428331060607746ba875909562c4c5fa8a871566050c0a583bf01f623120eec3310a2e13cc12e807f08da17c47308015203d0586387878e810b3cdc198851709e61f740428f5d1a5504563ac92251795021679b83310a2e13cc3ee808507da3d746814085866213cc28b8085076a153c2ac8f370fba045468188050e9e209208ac1150f72360a08ac51709e61f7412f916f094e3982042cf37066202143ac84ab16262fd45438ab30286052c1df807b01f729fc53b40859e6e01fc198851709e61f741da808507da49e480f4085810a3edc3dd4085866213cc28b83b50a9e2b8479b807f02c21f7404280fb022a04742ac8a6306161ecc0ee832d1b0728ec3e14a638fba01ec91184a71b050ed679b83310a2e13cc3ee84e909c23df20b0c7dd0662145c2798f831e6e01fc1818ed108f21d745318e6102c21eec1e483b5001139862798e609e6f0cc428b830309e6243c288825c97cf15ac2b38988975b03bc79b490f801e2eb212ec3310a2e0c0c279890f04ba2eb25ddc81323311a660ef823c86630cc418184f30fba1a645dd8d748d330cc418184f316561a625ddc75909562acc8948d8322552cae19783fd17ea427c3444699866213cc3ee86990eb212ac5e58ab3225249542d587a10f5e052c95646998d3210041818a331e720fb45238bba8d331f742798331101220143a18b2a8487075c1214331878e0cc2016c83f107620bc01680df1d890cc618184f30fba406c19889d51a560ff440288250e9e1a6472543318662406c5118a290c7e151e2a392ae8b831bc47a9454785e24b52198c7dd09e63e441e98a33203627dc50889e7060640a451485050b0e151c1fe840113aa392c26185c114363cf431c836706ca1e744c989ab0662306c29f844d08ba13ec5f34f3d945214144ba893d11fe286c58786391c52228c4248c1b1e7a36c47ac883f04de1b4281cc4051a5d40be3dc9156a037406c197830309e61f7469583fd100a20943a7825d0d111a660a48698a03728cc80a8f0d1f6e28ea80cc3691e1940564e38a4713b13f8e74684909e23389491145c18e9243622a3c7dd104a13cc4008b4f060635242a3800f0b810a4614882828b7b11842de4d2f85fa34ba766c23321c934be0768d2e973f00d40188b9f124100b6422882901be00b22a3c649001e00442a345bd8b7a39c2756cfc51241389632a822d19d5388e6118a2d1e222862611cd691d5a26aa2e0c75d1c96255c00980110d124b941b48a4b00350c0e091807d010213cc3ee85c1060627dc61183f5100a20246da8ce90fba4b5c51683f510121d6c5148f69144618fc4ea8ccb948226ac03e85170be21c64040890f00f2407c185845d1fca28dc3474c238fba13cc1ff880510121d4441245f1802e17c25e8c6af22990c0e2e084f30fba0ffc181875117162a7c68189d9146622d652389c686070c0c1ff85c100fa020427987dd17a2340c4028db5104a33a41ff85c106062f4428b87dd09e649e432d88b51846274c2b38c1d232622e476689be984722d462f830297a328cc5d1ca4513e922d618187dd07fe13cc50789cb100a20941e189b706c6294a181c7dd07fe13cc93c865b0b8201f404089f11416145c6818567100a1d446da8825144233a47f189cf142a389480f85f122161f0c1818363148517c6234901e8b830a8c27987dd0b0e17c45e88a2314da0ffc5d18a29142225d449e8531145a22d489386f10b7a170441a88a91eb235ea5e8c4f30fba0ffc5d185050a6217c45198ccb17a21acc35b89a9184627941e189bf0f860d8c1ad90cb13a5308e3ee84f30be229b41ff92791846332c2988a330a0a464c5e886b30d6e26a47118409170620944df88070f720bfc772820b1fca01648a4867a97a3288429386bf089a26943e1835b17a227841e189bb06c6432c4e74bd194421024625901b17a22632726ca0b0d66283a665c5312031308e2988a33183b28dc3df4ba38ea22022571c20900c523e62e088f8947b0da451e492f9f32)) (q (ReplayFast.packedGroup 6 0x4ba4296844d092e19ec1dc87ad0c9e4972533c57d10ba16543d192e921e615442a7846d1f75298e40c87d094b7283c5058c7f1425243e3d187a51bc60d541a985e30bbe223a482ca21120a274c487918e947f0f34411490f8a1a3af40a049098a4e11746f049058b6a160c2ad83a9120a21743d28e7306a524162ad83970b6a17fc61380d71abe160c6888187083607023cbc7a50f421e5a466c6510f2d23162c187c690df024425842cd881e1044166924e8fe3064c2fb4783906a22742828c270a723304001846485b719245ab8a4f07e22aa2109c7f102cf28c489b87c2824b11ac22c849081cf01141d182db05ca2bac6e783b7053a01141e682e507462bac6e7822d035e018c10980e725c611ac22c84910f0609740c8816702491e0e3c18dcc81cf0e8c06580e68bf73a8450145f78bee02142fd48438a521f76283850513d50b6e11882db04d11c4e99889f884030804115826681cf039c0d78d168e1f1eac3d38cf10466392237ac6490ce917be26f84eb0c61176e2838a068b831544077890e8a8f0e7c4e1839513ae0ea44ca80c5074a45c44f443b587b20c645f68be0867f05cc0b8833e81f715744ec4085824603ec1da808501f629b46ba408581f60ed404241d38e16325c3c6408581f602142ed8a6d16560f1c0e9451189f2343a1dac4ab0eb202142ed87dd156644a498385ab24fe4a4a181c01322590a567e383b715d108de3ad8a9e83a729b4421851100263f1c00789571e7200f45709019211d03ee07d81d300fe02142ed87dd046e145c69685ef100108de0e980850bb61f74647823713aa08dc51480fb03a624141da89f683a703ec0e985c103a6151c07d807f02960c0a0e9c237145202144088a2d0de220544f3829514461c6c0e9873d1355074e11b8a2901f602144088a2d102a279c4fb829514461bd4378871b0e1e275439c81d304da35ec17784c30bb61f742c383fd24f21c4c50d903b24b208ac96147138d5a3ffc7dc8fdf1eb248f4138470f846e28a44fb8295076b0ed451146f58c7e37f214ac08501f6176c3ee875d10120ff414a44f382de0544437429581f61d7411b89d5052a195471286a5042e0cc411b8085102a279c4ea89ab06ca1f742ed80fb0eba20241e9833c852b03ec14a80850fba176c3ae82372252231458b814b0c42188c5e388cd1b9a3f6c246402b8de21bd40158d7681f708dc07d8e4b1a9203ec11b8e4b09e605242a344f3846e27dc28284f301f608dc7258401010a20442ed87dd0eca2022279c237010a03ec7258811145a28a43ee85db08020524404871909e6286c31c8ab10f3a09b417783c0846f08dc07d80850bb61f746a48c8f0e1e145c6968801121e2aa48b684e515c215d4755470f8e2603ec11b870f121249141e389e492131c4c07d82371a92423c34489570aba3e7a389c0fb046e1c3c3ee80850bb6323c6a48713248a22f64fa901913a505660ac80628e27423c80c86888e1f22f438783c713b21c4c4f0470f810a176c45e87dd191e23041b489c70aba1c3a460cf0d14a627c245ecd49010a176c3ee8905100a423c3448013001e00441f6855d148e242211bc2370a8e145c04280fb0bb6052c0a4890f0b820c0e23683028b8302142ed87dd0b8119be009800f0022230211bc085102219bc11b8a2713e6287c389c55d148908de3378085102a204411b855d13e227644fa86b314a60d6c1b489c700e2085c53d42378cde02144088237174627c211bc66f010a2054408823713ca29144f042378cde08dc04288110bb61f7438987c306b60dd41b4837f137e274c4d483fd117a49e4894807b183a193445c4713810a204411b866f00fe176c3ee87c306b60dd41b4837f0e1e0ff4182835324f203f47e28a45146e290c4d2938b17f11c3e52289ce8cdf08dc07d80850bb61d74695866f0eba01fc0428815102215744e389d913ea0da486c8a4b13dd19be11b80850bb61d74695807f102a19bc31286210f860d6c8338fd10e1e271402291f48e1f011451e466f810a176c11b875d1a5620543e18a3f01f601fc8a38f10846f021440a881101f6176c3ee82370eca3ea4847868912b6157452d4237810a205440880fb0bb61f743378401029248c4387915520ca37948ac82371cbe16ac17f8a3b0e2525ce2ae89f28e2715744fa8a4b0e2627ba387c0fb0cde1f7404285db080249e45af814924621c3c5338a4c8e1f021440a901501f619bc0428811080205243878a4713a63f1435c84f313991c3e04284010292205440889e51f8a1ae427989de8cdf021440a908f0d1240644ab45ef955213948b68ae10b5615d41fe89728b830ff469584e509d2484c8d944f3810a176c91888110fba331c38982370b550ed6282863f06621e7212fc75f100103ee07d80850bb61f7465d40fb84be151c04283b5102228b451486f1102a279c2ed87dd07fe196c27981431a06288c59c87190c7e264c39e86cb1356126484291b3270248744e092131926031422e879b0a5a02c407d45478a2e02142ed87dd0b4a2f1c310854e89e70ed44ea8085102228b4514825f0bb61f741ff865b1a06288c31f8cca876b0ed412f80851672205440884f313ca312c4c844f3810a204412f83b50bb61f742018f69153e0b14038835b060a4014279452f85e607ec19044f38f8615648b5846914a61f0449f803d146e) (ReplayFast.packedGroup 6 0x223a3b3c6a519d61d9a28fc51f0a3b147403b4cc98d72280a03dc195199101e638e8a2c80ef01dc03d807900251b5e36b86a2827b1f8409e85a89e4f3c344fc4f1184663ada3a6c74d0e96004a76bcd990aad3b263cf90da982b193c90d8c149d6f194475b4ec38fd228c256dc80f15b5392e4c28dd5133934064fe86bb133d337650189f51322283c2b185b5185531363eb90691b352d8640a8f96968b17cc2fa84711f26004a1d6cfa507592c7e1c48dd695c3085c19e4ac98a0e276a562c7491699256e40885e1100d255e283879c91d327a404289da91c7100c2028fb1002507060228de301e231340c481c091a717d42f98012914f00c4019900d123122963d287d485671fa415987ec91130e8c58f48838f6a4c6a344c0130bca3b222fcc9d711fa271a212c80d0fa10e164e989cd0d5a273a181c9451292357c4ba429b880a004a14ac081080d03864c78a0113a2158c2868c2481a7245c4f5403d9b36140201dcef7109100de14d82ea803b220c00dc1a10551004e0078e4b06060a52008c7230fd5003e00e90a5007a255c008800f00260e1400d8fc7076e00dc1ec88d30fd500de4748fad06b2234c604401d80763b5c212908f003a16047618c3b229d007601d8ed7101a004c008800f003a229401b8e5702820e7c3ea40378026004400780371f8e0c3c07080d31d8503862128c3b211d007600e868881bf1f6c400401d8022003c0098385003617e44ad86b5084a423c01e895700763b5c4068889003a087445380dd01be03847618b411cae3a8c1e983d5180a1c6434b8cb70c863162453c5f912b6087401e895706ca00440078013084a423c042895f0a1a0c0c444801d0a7e14f42e5834106860be417b932a8bf300ec76b880d0bf205043e8403d80763b5c453881b0022004c007803d006e2d843e848a7807615f476b403b8bfe0e140088013001e00f401b803b0a0119be3ba8d01190d00ee01d8085002600440078425211e257c2da850d06063f1c1db85831d863c1c5db866e807700440078013070a006c852803b12b61c8c212908f081a4292337c8e91592395a2fcc0130022003c01e85eb114e0e1400d83b7168a213c33744258aee0044009800f007a3f1c2aa84250bc20e1401b8500884b00440078013007a3f1c2aa8cdd0a2e17e43d188e2870b2b141c28f39211e0044009800f007a00dc575842512ae3b5c181850515c2160c7618b6b214a0214777895e95c30044009800f007a00dc5758ed7084a255c1c28f391cba2b843da802719c6257c7e690a4958b0044009800f007a00dc5758fc7076e2b142bb80271cba15543da8ce30bf13bbe2da8c24884b0044009800f007a00dc212908f20d615dc5b0c7b51cb91096212808512be0e1479c80110026003c01e803715d64d3476b8ec315f316d47844425a29e03fc0088013001e00f401b8aeb269a17e47618c3b211e15dc90743859f8e2d841c28ec312ae3f1c1db8ac91cae109440b8f031dad10960088013001e109401e803715f2423c777802715d62bdc2bb85f91ab53bbe7e383b715892be61c28ec31f8e0edc5648e570a0a0044009800f007a00dc5758bb71dad2bae2be8eee884b202c9544385872e004c008800f060a3cb2181c3850ab20044009800f006e0c0c847855f1d8610945b492ee884b0e140088013001e0c0c847855f1d860e5c79c83a9074e255c01b803d0ab2156c76b8e5d0f6a3784212895f11ce42944068f7291cf17245b64303802615640078011070a33743d188e7060640ac0098559001e00441c28cdd0a2e1e8c9078af90bf1239e0098559001e004401e80370eda14040098559001e00441c28cdd241e1e8c01e88e3806e1f4430d8494870b15640098011001e392c1c2801b11c6483c2d985671dae43cc46987e891c7450c72543859c9615640088013001e00f401b849509fe159c76b42958f860e1414a8956870b1efc1ad80130022003c01b83b7070a256c52286b706062bac452438586b6004c008800f006e3f1c1db8385114a2bac133801b11ce238c72b836320e223a21c2c0130022003c6ef836d1cae0e1447442958026004400787c3148e0dfc1ba829511d13c3e3868f608487090c1354aff8ae22bfa755c16b0b5d39ce2388e5d087e006421e8d6b0d4e29a41628d989cc30bf47d94e5f8a9a064c2cd4e258aee11c457b8d5b0f421e8c70ec0d50b36064c2a94de588e231845a684df14f937863248dcd1b9f405c3534d75966e2d34077909c9a33293c23b82330c9233ac76690051a320c1c6768fe51f7535267e0807f1b3606ee314863102ca06ea681c4e9092933a61ca8d068e5f127c39786ca9997206c2be9354998f257404289788007000c04d932f1d62133c2524cc18b7e16d44eb8085139132d64c089af0abe03147ce8c9782462722627c7db189d31ce6be808516bd307660886a297eb3eac3704beda09a3f1a5f0c4e30fe12f2e32984391e4d2f1e28289ec9747387404287dc96bf27f43798a00965735844f54b1793920f644ed4b13930a27b461589d895d316645cc4ae19b9a1d2c2f54ab18246367a54fc5e10c512a1e117900a94f73ba47874a77938631bc4eb4a6da3ae27944df8c3113a5299e0918a06883731cc20d8dd687730dcc0828f4d192603144eb879b064207a407f8a07266a284c2be8a67135a011c0fa8a1d0f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc51389bf143218e48cc83970fb142fe178908386be31f22cec0850b393446042880d0b3b1aac5018a0f13ea16d42ad80830b3a182430380d708ba06642778c1b089a344481346ab8d562b8659b917b01d703ac84146ab85da15ec3d1922d0d560d6c1d083a70f461eb44e98ae120672d34212912695c326fc17887ad20662aa62388ae10d4d1aae3d18b6685db0e5c07882ed0f622dcc7f342ed872e15ec6f18a5508f22aa40ca86ab0f5e0bb2554c763217d1aae2bd8a5508f2378c0ca82ed15520c1c18486aaa17f42fc2a68ceca32306546e951858fb6333220dc471110e300c7f3917a84a346141878a2f0bfe0ea42bd901d0246280c2dc825116162b9c02287a10f461e9420d917b1442342c513918da68a4632731cde307f6398a8c2c991266a3cb607f8a02822702145018f2d2322289c0428a03230a24e447d82450fae1f64683880f1432279431c81130a0e26448c99199a6d6274a8c9c7a30bfe464a8c8c0851406461449c88fb0bfe09143ed91910fae1f6468387a10f46203c50c89e502262644022892f03d2024c4e991938f2e0704482c90513e924be1358267010e0adc01b86e91f5624ba8c8c08514063cb61d48f2ca30b160c796d3351321023e6b2808f1c7e4be2047cd65198a2a9c33286671e5a07d44cd89111292044c94c897d22e2245c4cc92fb060a023a713ce271425460e3a686a8a29345244c089af06e627128bec9b107b2270a660c9cb1982271a8bdd12b16990ef61de8318a2ef0e543cb87d6a2eb11dc6b54b4f87521f4a12fc805169e097c8b9c401002545ae4d882f122d545b600980ef0aa945ae7a489e2a2d30bc41dac3710769150e7f387a30082150c3eb5005a70238f214acfe70f621ea43d6923b0fd60a0438c9005052a2ae28b3d32313293c6e3818f1a9527459c4c18a9312fd459e8b3837706e6266a8b3c9b106fa265a0bfc5f302fd45964ee915f976e260a8a3d1471419455e04992caa2ab272c8ee8a0c84fb3f9c3d4827d2009453e3ac875b0025452e09d83c09623146400c801715ce15dc23483950a9e154c0c98b10a2934c4c98289b0a28f263c5009335137945164c68a0b176e26ea82dc49f20b541ce6478397060a0ff41a9819320e5450e28389fea283141c4fe513d8a0e267a89dc507130d44ce4fc850d140d03ce03f807d0ed502de05b8076807303cc01c512f88b61232896c9f10b9227fa759ceb313f944ae2bb84711cda44a62758e5ea24f15dc57b847110461fdc3eb8555217a41ec07783aa98831f7c4078c40a23b07748795117934e1bcc4d15113a14a200a885c3c71b4943c616f90f0a1e7329c7a890f29b9f373c3515103808e40b2879c5e5002533367658ed3199a004a6d7c9b31b5e16fc04289c2a1bf07847d250dd8ae6109286dcd070fa615cc411502d807a14042a7855500fe40b2869c57718c211c474a84df0a0135c62908d70a19706542fb50c785ce1e3a847c5e5211d430e290916ea1830e842c08d06a15b201440192c7214b13ac2fb4afb90362bea84ec64b0e1219da847c5e700250c361868076a10b139c0c980129c3708cc8428e1b211e0d647db908d06b60e541c98995214a420c51880f72139429670d835914621a943a680f9213b35644fc508f846641341fd83f9002542361198cf120e20644724909d0caa08cc354904d00260b740ad8263090a40943c750858466194c23586a6a0cf0e4c86050658e12361c517867f20bb0f4c82cc15d23a5414e00c801525c619da81dc7450e8e004a61ecfe71879061e0c3818506b1407e1ca87970fa61f5c80dc57d1045131e3568725098e1dd280bcf8113e90a5603f8294a02b26d44d889c3135e239c4d9500b9056114441e44e58f521eb437184e50dd1352e3aa8d4aa00b1eb428c85171aa53f9e28d851900ed3f1e4008803179e06540094f8f8a7214fc2da8d609c2f0e345ac4c158fc60fe47c74a6b94d641c23b4cc150ed20504091891511b225344da89bf1372270c283918f15ee2b9c4bf880f06b615a44d885291b623ec40d280c30b6e16ec70b4c15828248b43b481231f8e0e541cf89af136a270c4bf85070fbe15a42bb8c1519063f9c03b851908d22c442fa854e9fcf141c64a906299070c346414c15937e236448a865d0c6a192c3248c15137a26ec04b85271cb61e7425c842d05ee22527e3c14115cd1da60a08769074a2b9a3b4c14102461da47e385b91fca26d23b4c7e7028226c41cf87689f8f05047e38fe5873e2b9a7e3c1411f613ece1e986269f63463c62e897e90ff1c8c47e44c5a052181c09b84c510fd3eb64ec89c51e12260a7d4c30b1f4b14848814f9f936e3e4696c89ec9a3726d44fd8bb7130d30d620083ff00252d465a8880520ba17d40094bff85e22ffa254cc351fce01da074c81723be1f8c18293170f421ed43f687e9268a0f4c38c83531e8603a4076801300ee12a46a04a7b9a3629ea7c1c2fd0716363403e8191047e32e2120c24125150c9605c83251cf214a27bec81d254133d667a8fab0dc9098640887a904c1242e844807d12153d8632984771ebb153c2ef8e5f8aa6397c2a74f59830a18aa7a9c9950e3a263a79ec56b13212f9e5f3917c9e73192479bc0d50b3525be3d1896e999333244fe46d78ca23eac36b4f2d8cda23ba675c7550eae004a1f5c3eb00251aae85f86ab00f6) (q (ReplayFast.packedGroup 6 0x1c247db803b03b703a44df899113a64bd44f2403b8e123edc0078d870c961ed46ed867b03b641743f1803b0277436c3d9835b052a19fa01dc0090c5a275c4f4925320c9008e4db8989018a2ad2007ca4914ca1a243ed8fb70f6a002438486ed0c961f5c3e8835b101e0eac0748aed0f66140c007867b089a116409d802316822772011c241004600ec67089f1133a466c87786050a3900ee49489b712c2282c4e589a113da0bc435a8dd918421e741eb83d50e4a00ea120c241136e31b44e5424184822d025c9c9f10d6a26725a0cce113b1090667089c7012626ca09dc7db0f66320c7f3929d0481003e3ed87b500121c346c387090ce6083c861800f0eb211b45598f990919003e00a8019253a003c88c813a95db3edc325830b061a11642cb4ad99b3a153a56bc8d315da003a550c7db101e3afc5508ecb0bea003a524c3c714912a863ed880f1d7e2004402875907ee003a524c5770b06156400486890fb63edc3da87090c9629248618fc91bb5299600487db1f6e1ed43258aa10aee29946ed845900ee0c243d980b31b1a1f3c769823f19792a861688047154129962908a6495432b5c34487db1f6e1ed400487090c960ff48618ddb154231348434ad79b0e2b5c7f383fd20b12b5e3da8b92955f203c56c413b8276474a536ccdd13c929264fa89ed1c962762487c5631ddd1e0e6b3898313360dac4e246898fb620343c1840107fe1a22463c20703cd1e0e40687db100a200c3ad908e8dbb17244e383d913b118b600885a9939e27848968b6c877b0ef4517451d8d6a2fa2244c7dd1b3e259c926934b16250ef680b8a0282fb46647014175918e23120b3c763181e01da01fc2032311002609180091f6e361c0a180850e1a00fc2eb91590bba17640098175095a0c3460a8167146227e489b8f0c82cf002401f85dd0bb2361c0a1870d22b2004c0ba85b302cd05d63f083bd224a16a201fc085001216cc6c38175146205f42d981430fc24d1401f816b1d0d05f60428a310fda0f1c8fd4175810a1c247db80090b6605d43f68a2f21ea284c63386b30d7e1f0c51289ad226e00a48d441758e123edc00485b3010a05d44df89c3136e159c63384890fd105d63848d871f6e00242d98085029e05d40be8a2f1426317c512417d8fd205f43e08e111c9905f61ba83c71c1d05d61e985b302fa1fa438c817482fb021487a87c31bbe0d6c89b8d4f135905d675787e9056605f449c8a0f0ace2e0c3048e1302ea31d20bed11f0e5205f42b38c6709131dbc303417d8d023abc4948e95146629244f6900906c605f43c143bda3a6428c55941678fc212b436e830d181a0f0209ec30d193900fe0a187e1060a305400983fb02d60f0436e813d1fba1472004cfb71b0e050c3f08085007e243c8e983d3078e05ac2d285a30a2e12ac85c81671b0e050c48791d302d6168c25590b9010a1c24386803f078e207c0b180091f6e192c6a1862d0ab212242bf90630cf645440f487c31382279c4ea82f10779059e51981670fda43f45578cc0921f0164254430d86160c32482c45915ad2316009875512a522962b88b788b3b1e6c2b38528855314c42ff85b505524412251c0f1121d126e17f8c9a878b17842a742a9810a280a07fc7e3149903a607f84a301d20e9c68e80e90552399c50c42a9a24e0aa44e982f1078a420c4d443c58cba03a41d39127061e108462d42a981d2160c17482a9118a26fa174c3a71956203c1f9879f0f4a0d44402880319b613ac6da42a981d20e9c517849b05522d6406b8a0f17be27d2154c58301d20aa41d3881b037222941f38351084e0f14174449b874e34f2154c2d1143203a407f8d5f1996203c5078251120903a62c180ff09360ea46af82a913a6217416887a31432009c5019193141e203451780e90b6617246f189f48553126c2c1901d09360aa40a0918e855303fc5108a190c6e1674501849b048a279449c88fb05e20d748b88319017207dc0f7879d14de144c0cc88850551167607f8026893726a424d8a1913ca16744e98c6514d9126e4f2859d13a62d041ea83d71a22021450189a906ca03fc5108971127223ec32e9311137e0bc48b8831903e207ac2838dfb017e1e74320933b105e2194424817b893605ea5a0c9a901fe28842ce89d3043a2d044f24d11935203fc510859d13a608744f291d716833a8c536cfb7137d16764d489e501fe28844b8893911f60b4450c86b1118a26fc1b881f51246009c2ce8a028d571f7c03883fd101a201460285e70bca36d22cec50706323b5433482f50a6b394c19044a3804e280a07fd1a113ca34442ce8a2f0d5627d43409111224e0c3c53687b5143203fc3cb853481ff28bc4b8893913520dc40fa80ff06423b645018525094617247c086f307ba2eba536c59d145e468435589f51a22449c1878b4110464c5c29ad1d714da14d43f651a19a222d0435589f51036156c50751999cd6208a893c9bf1e5b05044614d1196823444355859d1036441450783a7145e27d4670832b089a02e42c18e6b0f422f7c73880d708ba04a4351848d035e137c2cd4d1193ca167451786ab13ea1a04082897112723cb428285c91f020f641ee83db16461e0a5a0cb4118fb0e5c68e4b4197ae286468e835b07520e844e989bf05e231f44d44907874e34722cec0851406344435589f50a1a16742c089071682) (ReplayFast.packedGroup 6 0x39669bb89b89ca7263c379898a9c93423c4034e0f89f61e2a700c8130e924aaa6f7cdef031600526f7c0af0316005a5dac8151769377e170879496072c0c39b8f8c9b6739241a84d9d839607e26c6c36305e23daa6b3c5cf1ff122260dc881d1111350e3d08b4d08e21e8c894900e979711c43d187a11795344627a877c98ef31dc3e848df8722237a673c4e3219533762bb8e2508e2206c81680470a870e942a187d70f4245ea65ecd0921a60e94023420f83ae083a65ac51722f523360a688cc964317445904caf8f6a2b1a655c5b51ca9326e0dc838f084d22de7f3805f17c608bc6cc406b8aee2b9402384710f8e124c739902c8007141c2c7858d000604dc03584a4837b204c1f98b63116e06140de4c838bc603bc57f4c6d87ba339a62dc72b07b61faa627c7a50f460e5c176857b01e2375c0138e630aa50b6e16d8bc2989b0e4c2bc81c0863b0bd405f831c982b423c4024be99cb24372332ce2d0cce19940f7900a8da31b3c36887210e3e3a0a5e9c7a90f4e11c45e5c5711eb904e601c8139016d0cde3f28a050fc628a43ef8a31145a141c7bb89f717962f4c6098e970b6616e45088be913aa1f8c51487df14621ea453485711446153c31f845d0f3a0cdc5994be98fc628a437887df14621c743d587a90f4e29a42b88a230aa2153c39c86b501f211b4234826d1356004c01f80f697c715d46f14bd38fc628a43f28a050fbe28c47bb89f70f522f4c2d985b9142215c4534854f246e288a5e9c7e314521f7c6098a3097971f8c5148a2d0fca28143ef8a311eee27dc3ef912308e228b43f18a2914621c743f28a050f521e9c53e80d514d238ac508421fa386087a166c37d05992ec63cc8ef696ff2c646d944c78c6e131a596ca3310852c7e7f38ed695b30dc46ec4a3b80322f2a0c6c18f0319250e1978bd28a33146456c472f8c7e1cba2dec55b0b791e1e4a18a3a85770aec3c345f18a3217c2564cb2d14652a861838b7e8c2f051430b46ff8d5a1bfa463c301118d296e28c8f60814302140504a59860a30523b1c2fd163d0c263a98c4e829b431409fc307029901de09f8076827304e403b4145828a01da07bc0f700ed032e0658076819b033403b414b829601da05ac0b500ed02b60568076815302a403b414d861201da059c0b300ed025e04b8076802f005c0a64015802a053207ec01501f9040e00a81028a370bf428d8a590bea17cc44783530ec6486c52d4a5985fa2964536835301f236d46954a6d880a223a52cc51b14b203dc9c58a5b8fbe32ba52cc2fd17c5233e17e83fd163d146e3d8851b17c521fe23685790aa9146e7f3851b0f621ea404280f907fa01c40ef903e84fb15542a985f50be609f242fca530f821adc4d4476989f211b4246470d8bc22092344c0590c5d16a63ed808100fa17dc11b42438fb6205476990f28483011452c40438012361c38687090dda192c3608fb7001e04ec02180e30f6a09042c083a9261a4c5c0da804504850bae4eb809313d1090e7e8807d05d6090c84442418afa332c67481db202a4ba42d487230482260c302cc3b13b109063f583d902ef32d44e3411393d626147ce80c51365038e32586ed0e1200247db800f0d8204ec344804380864c243ee89670a522a6c6d78bb7130a36bc5db85b5130d010e12084890fba044c021852901c626dc06293091311038e3ee8043065e181c27882d10a4e37cc30485291a362c4c2c6858f0106391c5608c99094a05dc071885f115112260748a6c8227044c9848f9e822712243da930918f6044c7d844899046164c6af848884830e9444187b50fae1564120888d1cfa26344c3898510fe2652120cd9f0fba296c6cf824119322ec209dc00f02760a562bb8ce88277002409d800f0f6a48b47db87090dda192c14a8aa12292008c3b48113a292008c12287b50226233c3028fe0919f2b248b246059e06243489d898122ae0bc463781e90f3a02fc33d8827089a2f6416985270c0a4cf214ac7b5052a12f61d28d08852b208c57b413b801e1ed46c3870921ba2c142b990db19d2151c09d8fe720ba0a5209dc7b5001e48b4588813c801f2ad47db87090dda003c4df89bb1c62265c39e9280801f2ad409d800f0f6a0024384864b05a22fa425e89a9132231344674be98f6a450c4d2898d119f03141bb852d089a19ec0f488ce897b0b443da80091b0e053c376864b0e4631345f4835b097a1ad44be80c50642303670f852c897b1c8c1688047181a30843bb877512922354488899f12fa03142968eb90fd612f41ee8df8989b140c07f4c0d8e460b445f483911306276c0628f9d0eea157c27789d91ff638025f4cd091fd6367c3f4488d81d226421f1ceb90fd61fa40c083e3111a01bc01a91a695db0f1c4ed4ab58276003c7db89c314cb0b444ca867f14930ee44f4467f85a20e4468492e88483182452d413b878e00ee384800f1f6e0024376803b089a076c09d88d7048219fc8ea48d7a2fa26ba33fc7230cfe2474470899b138a2b2435a83df05e208741af87e90f3a1dd4321864111ae20ac2968099201919fe39183d90c5b1cf44cc42419282240c4bc8a25138626b44eb89e90bb61ad4178917107ae30841ea879d017e1c946f7413b8e123edc00781db001204ec31689ad13ae27a49298dd882771c247db800f03b600ec22c830d0fc61ed4325813a8077))) (q (q (ReplayFast.packedGroup 6 0x1f643ca878b11b6340c3b54c298ff62c3c1e391d1169e35f4016802716be3a5c2dc8c2a97930f1c8e88b4f1afa1fec587802d004e2d7c6b28e730b922f2440b8c2b1d2d2f2673983c723a22d3c6be87fb161e00b40138b5f020a35943768bc91d2e3f0c5b58e5916aa363a5e4c4ff0afa1e543ec88db1a912d3e3fd8b0f005a009c5af8fc30ff62c3c6b2880b005a009c5af85071cb205045aa8af71e2e363c7398e97169e3d2a3fdc02d1cc6377c74b85670ff63afc6be83fd078e3cdc8e847fb8ff60f1c8e88ddf1d2e2e0c72c8bc91ca6359479b839d008a3de410082fd1a5e004c1a984fb24ae119c24a47fb878e474475f8d7d1bbe3a5c5c18e591792394c1ce8d650dda3bf42bc8f5d1ce617dc2d990a509f61e2c52387fb1b1e0bfc1a980d718513d761e391d11d7e35f45c18e591aca0e745238d8f05fa0ff43ef93269dfb0f1c8e88ebf1afa2e0c72c8bc91ca63bf481c8d8e97930f1c5e491d09bbf0f1c8e88ddf0afe312c7294ddf9d7e35f46b2881109fe334484786ed0f161d3c0098ddf0c6206b40314ebf805a3afc731ce631f9d3afe6b28ebf0ace3a5c27f8559078e47446258e53008a125c2ae8e731a7e3cbe234845a9d7f0f1c8e88c4b1ca600b46b287bf0f86291c28a835b06ea363c0228e590402368474b840b1ce639262bc8fe703813686022820109fe15fc69f84970872033492b812a9a3b02cc056812a98e7178c6d04c5587ba49925dac80b23e21f7c0bf8ad6969f16fc2da8c7296030e342bc804515423de462a8fe7035e378c6cd8012879f207417284ff0f290e660168d1c815f0e6417283f3223a47fc17e8bb51c920d440d983ce805b3f5c0578d8f1aca00b43a48d7d0e322c6a016cf2f161e359401688171d2e20648e880af1b1e3d746be81231f1900b60578d8f1eba35f47978b0f1ff23afc5808e59005a1e843528217169e1f641d38f6123a12d3e7978583161d00b67978b0f160239640578d8f0fa61f445a783a7222e4744632802c9d7f35f47298e97015e363c7978b0f1c4a39cc75f8f089ff335943768fdd89fe1e2a7ebc3c723a13d766b28f2f161e1bb4405878b10161f7c12f84dd1f8d3cbe6b28f2f1d2e3d746be8fd18e923ec640887df179e3e4e84788009ee313fc52d845b1a713d767ae83c7015e48443f5871923a2363c5b685b31e5e3a5c7b8855d1ce53dc68288b4c9ebb0f1c8e880af1e6f291c6c74f2f878e47440578d8f0ace291a77eca4723a13bce3e583529ad7177c2f180128f27301c8ba80f70f2531f611986a8963f3acc3f447938d5208ec58f40af9aca1bb479b8f5d1ce602bc03f80810e9613ec3c7879318fa3cbc9384c7d961e398c7eb8e968f273594057874b170e1e8423786ed1c1e3cdc7db8c7d1032480472c8e9723a23c0c72940af9eba39cc79b8d65015e11ac6b587190e9235f43c98c7d081a3a5a63ecaeb18fa011a3c9cf5d1ce63cdc7318f92815f35940578ef30e9a1e4c0094ef398063d7473983fb0c2e1e9c3f287df0d462d7c6be871911f9374e1fd8352815f04fc0578f371aca1bb477e8dd309fe3dc41c78ef306b208ec3508f99a4e21e3a779cd6509fe1bb41fd874d1de6004a7b8c13f015e458c1a94c7d902e31f26e9c0af1eba39cc79b8e631ee248041cb87a106a60fec6e94f719d2e3f5c5874efd9ca63dc47ae8e731d2e3edc77e8e589ee3359479b80471ca63d747398e631f62356458740af9eba39cc79b8e631aca02bc22e846f08d63dc472980471ab22c3c7cc8fb18afa13fc8094f9981ae39cc74b856302462d7c2da850d0a753dc6076861124ad02be7ae8f371cc6359460180af01da00e40238d6b0e92394c06b8e731aca3dc45758f939e1a2c3a7b8cd7d1d2e158c7b187c316be048c58740af9aca300c3a686a30d5235ac3d387af04760d3c05790769ebb35942388c031ee203e47ae4f719e6e11c46018fe71cc6154c2b885771d2e38445874f379aca1bb4119814d1ee23cdc73980f914a211c41ac87ad00f53cde6b286ed1e6e0e5458783931ca60d6c6ac4f719e6e0e341ca8233209a004c3a682dd0f1e1e3487184ff104217dc83f4f37846641340a68cf120e20644009874d0572056c7c984850f1d3bee2f685e9002534767b88a14805b156450b86f70df22594477892d05e245c45c180c5161e394c2c0857b1d2e39cc79b850506ba3bec6ff879d1efe191c01647d58f7a35942c187d51b1e3474808824b262a277c74b880b004e35f47c6cfcd16bd1f562c18397004e3e341cb87d49f1b35f496e87e90fd616cc75983d316f9347688b8b0f142a33146c78d1d043a0e9c1d08e5915ba3e346be808522821e727c6c9df1b1e3d869088ea28d8b1b142c647d59aca202c2c187d50f3e41ca68ecb0f1aca3d846be880b1a393d865878d65269a443490887ea9e6f16fc6de80851af93cbe40e874d1e5e3cda7aec74d22ea03da79bc74d00260b7c3c64ef794ae154a777c3931ddd03ae52b85530a9e03bc0758f3694af1eb452b8fe69ddf03c453590711daf11dc09f4e979d2e282275fc5310b7e43ec74bc6f314193a0e2bf8f229507174c5414e7393e61bcc4f74e639d06398c7398d65222e39641bc934d161d3a1e1f783f100253a0e1e68e73a22e3a0c73989de9d07445c37989e31ce70dc47db8e589cc7445c729837d23a2445c72983770786) (ReplayFast.packedGroup 6 0x310464989e4950b203c1f98adb0f3e200a38ec84120b6219c09b85908833035c09880b6877b1edc57e43a7910e2d32108c3a7111a1f9c1088e2f01d245e41de8419187633744fa4419877a0e441d3888d0fce084471780c522f2048c1828b5907ce3afc1a891bf0472106430ec5591f3910668bc87190fae1e843cf90770316254a1dec3a7111a1f9c1088e2f018a289c39a91791c16076c1b981231d7e141c18d82f50a52042c2ac824722ee26a2108c7e7074e45e438c821108320f0c8eb81231d2a0ef220cc3a7111a08444e9841913ea03742af81231ec63afa20cc3a701d201ac8bc42118f8e15dc20c87c70ab20e9c8bc87190c3a1a8c35487a70f5a08cc10880b91f3a048c501461d874e27d43e3845d208e15f45074419874e1f9c3db838b0832436c88889f50f8e45e438c8dcd08ba156430e8cbf162918761e981231f023afa20cd1790e321924540838b1f6a2d5430e841915de00e44a9461da2f21c642358dcc874f2a1438e91790fce1c6470689a71e6e27cc6ee8f53074e1f5c68387a10c3a1a8c0e1845d1c16411c9868a0c874f1c747068a851bba3d4c4d383a7072e382c8f58ad89ea71f9c0a087f31c5d3cde54291790e3234b2706ca8522f21c646968a8507521c748bc871913e637743eb91770f42048c3518ebf08ba17248238a0d199647ca6eec583150b1c7479b8a0d150a3fb48bc871d1e6e28345428afb1c16274438c81231d7e2db42e489f31d2a01aa542c7e71ea638bc062871d22f21c64542824506ee3d84705917103860c6c4e88e0d0f361ed432486a50a5a08e46ee4f618fce38bc542871d1e6e28347a9881b1ec21f644bb83910c3a3cc44e84f618e3a3cdc2be8a0c950b1f9c7a9871d1e6e28348bc89a7150a332c7054a85818a0dcc8b8831b13a21e6c54291769e6f1c743f38f530ad23cdc71780c51f3a048c5004f378fce3d4c79b83c31c153d762df8e549e6f17fc38e91790fce10244118f031c5e2d544e88b6b1c4a27ca77ec45d1a4d3afe501871d14013ad64f289e30e36278274bc9fb141a28244e589b70a1a39ce31c936a9cc7285450b871b143139669738a249ca70f0c54d4e1b881219743df8bf3148e445435c8a2513ae386c5174229810208a488d4ddf902a3e5c60a4dab87b61cd43f5419d87ba0672126cd67108a3dd475a424792e223ec49c81f5143207c40f4837108121b041878d671b56053c76f8247049a496c3e08649145a1ed49c24daba0b616442c681370b9a36aa474c5b50b7e23a2696cb4d0f5a2b8267cc2e319f21e3a5c2cddb0cf619d40eb877f0d49084e2388d2d0c923a5489586a7042e2cdc1098a69151a155c06b8b849b1f1f7c1e04d778fca0f025c2ca39201a2e144ea4213966e19246e78ba71d2a44ac38c85b311a6035472f855904262e148fd4b37966e15e40778f390a9d34b632485e5166e15e42388e9501de153c27590b4985b200440183ff11a529c63d68b4c92db423c3ea45e592da17944e0443f88e210fa4b6c3ab12fe26bc0a087d70ab215dc2be89b3136e36bc783490f976a26fa47bc90f136d179e46b87ea8bcb25fc62589b082e7280c4469335137d023e3408409061e1db40b986f10bde1c6c4a48911133e363c55390431d421ab44768d77135626b494c85e522e23e744d091210ad2023c1cb897c82e71db434084091402269c4b6893506e22b6416a86b5185a05cc2f392e71a5a1cf43bd8c5b0fd23ae438085b914e1179e3b689a715b20dc42048a01185a05cc35a87c114520c3c34081c3154e141c49a896d11ee10948a38a0d03460b444e882f122e2024c624879d017e07ac320933b1056179c7fb4d8fa0861bc431f85ef1af623544a48911133e44f44d5849f0942363c4d6842513422edc4be936b21ed363e62d879d1ace0bd41798a609afb3a840e189a49a5b27a44d691c714492fee5fd89c51332273c4e89161117d2fee91d91d507b24d748f548b7942a4bac3f547fd954222da212c57d0bca1ed421245ef8de222fa2f3c727265917962be84250bce17bc847875b0ebe331416087fd0ffe16cc5f480850fce1e940a08ba30f3a0bc42f283c1139220360988eb08d5702d45fd45ef8bce15f440680850d560b1c200801309f217bc5a4c62902ca16ba355c80d1691179e40687df180a20041ff908e8bcb20343ef83fd0d56323c6028d2d072e179c84785e5058235f2180c7b706023e926bec7df060a4dfc81a4d49a5e225fc1b589ae9a5f03144c34c298ae63a9a5e4c65301ed2d3e286858d0d8e1e7249dc3e721751fee3a787d5a2e620121ccc10507520e844cc8ee3127500b61e391d1179235f401687fb161e2d3c7298cc5004e2d7c283839907b24dac72c80751f0239ca1ccc7fb161e00b40138b5f0a0e0f1c8e88bc91afa0e645a78e530faa1bcc4b685831aca33146c787c7072e39643eb87d9102e1e7474b8c4f25ee0bd48018c810b720acc55d4bc98ff62c3c5a78e530b0600b46b28cc5010a202c9a08b5f0fb20504283839726d6363a5a7c7fb161e2d3c5e48d7d0ad2157c74b8be91ce52f265e48d8f078e47445a785590ff62c3c6b285690abe3a5c739902b0f462bc40a04bc98fce2d3c2ac8d650ff62c3c01686ed0ad23a5c40b84ff17021f643c590690ed613a45754b4f820a35943fd8b0f005a1bb45a78bc90aee30a440b84ff1702)) (q (ReplayFast.packedGroup 6 0x109440d8afb19963dcc88741078056109410889d7020e0ac61c8881b1e41041e01584250422275c3b981071fda270a083c42513d2275c80f8601188602561dc8994805700ac1d3821113f227b43b98aef0e3231044ec8095138e1b4490086271c9502561d3802b042227e43b98719012a041c3ef865b05621a9482586550ca6004c200861685630cbc11e80850fbe0c02083c3a70056276404a899d06ca2bbc3b989b303860bc44f7831901c319240f49004812b0e9c01589d915de1dcc38c80950b0619c41d4804518661e840a090890d46254c8b8822d08d633fc73f409593b227b44c281a506ce259c7e5860e8057025410887190ee600ac07089d7120628ac08383a70d021a7a070d01f046605345e186a908de3a1a04ac10700560e9c3b98719007a189c07083a9012a27144688980812b1c643b9802b01c20e7c1d4803d010a041c3408211012a0ac42b18a1713c623841cc42b1810a1c641588095931e261c4bf85b501290ac657c8cd905ad03863b9802b0c4e021408383a70d022bbc108871917461cfc15886c90282463c3e989670fea297407085b5130e0b5e1b382d68e7f1dcc01586270e3200f404281070d02084450b89e311862712364c0851746189c3408719056205048c7896714ba03842d985b519b22022158c0851746189c340830f0f9e0bc41ae8f7f114e465c3ce92690d920ac4500873f09e23062364c35d24d2229c18786c90c72156468388f68f9f2724965855b183630642c18761808a11342778496820f00ac1d387730ec2041c313c8e30c4d041e0428719007a2774083918f131227ec28689cb06ce03744b387df1521041e4fd850d141a1ed40a08797141239cc4e5403d901e382c7a3402b8e3200f4015876118822772015c21115de1dcc1d3803d0f9e1c6446a802b14562a144f1402b8e322e8c08391010656048c015476f8722181c277902718d211742358e870a7604fc6e3402b8a4e25e44a0871f0e421c6450b8d9f0b1a30646f9858f0c1212843b7809b02a605bc0154107974602143688a85142e4804474898312ce2d04226832b183218242778107204e117429d48d5807a084446a8085078e27a246ac03d074e1dcc1088719142e299c46a8a2b1882278a533c9d71882271250bca071882276a46ac5b50a1a1a0438c8b4f05e205044618c411cd644049a548c38a1a238450b47cf8d021c6446a89a7135a266c042880f150a267c7058ac913320e662868e0c807b1dcc1088719007a269c4d689a1010a267c2da839913321b44900897d0f07158c61543998b6a2be44be8b69132e02561788b4e807b2bbc1d387730e3200f43e780850f062da404a89b7038628243da90e50fbe196c861823c812b1dcc1cc86ed1aca1ed4324809487330e9c108803d0f9e02143c18ba30ee62da457783990f9e02141d387730e3223dc3da864921ca3a342cb43998d02070c35d866d02822d9c4618399136a26f450bc55b1c1923de4fe8dbd15ba2d3c50b48d18ac6297216bc56301ba069416b8d568f07102401e87830f9e021457783a70ee6084438c8ba312ce1f7c32d88d112c223ac4948a0d139627ec4c486c901ba23dc180823d1aa92346042896717461a0438c8a5d01c216cc2da880916560f4c6ab40e181c23d2c4688e0d130d196e3ef808100fa17dc32d4a5d998230ac4c047cf874e1dcc34082111456240c3b089d70d3f2e8c8808e0d14cd00f60918409074e084401e913310462bd45aa858322b900f61fe87df0ee61c643689201008e0e9c401880914ba1ebc32a803d0fe202041d38aa4807b1ebc1ac8dcb0d3e1f3c01e4a5d8e321a9454089530472435a368c7a10f3e382c54089530f96101449b88088d931bc438c82f10f3a18d432386c70d923dfc35186d108ba2972706c5b5169e163417c82f7188e14e2548c53d1e8a355a480c9ed139626dc54889888057211401589009c171e7c4019045100129c63248ee48b2f19ec0eb8596922f15dc6a18ae6874f0e9c48b87a115cd245e3b9871916990e9e3b9871914e20e9c3b98719122e37765a28e6c922f245c1d384250ee6011c2388577007a39b21d3c2110ee61c642a383a695eb1f444bb860102812a8e4118e24922f1c64696877395de084472c87190ee6310457a47738e3208445778e5918823ad42128aa3010a3edc71f871b0fbe1dcc4c78a01011e141c1d4918f0b0639f43d18d65198a398c3ce86ad0cce0bc418a89d1122e07044f94af59d6a2bbc1088e59084a2a8c0428a1f13fe37744c68af5034a27c42b185b50c11377657782111cb2109404287191c1637741d49143231e160c73e80450f4a33143ce82f1139e0ff42ca8d2b06a6421401e4e0b9e5a38fa6eec9a515de287c38f8721126225a475a82111cb21094551871903862b641b88e6307a646740d1819f10920b444d2893112d223cc04289ff139e0bc404987df189207ac404905b0a262c562d9858c95eb3ad41088aef1cb21c6c2128aa3131a2bd46ea89a495eb2bbc38d898d0422396404289ff084a2a8c57a8b14997f1eb47f386a30d4a11e48f14b158e3215a499a8e3f13620694304857708e22d342d987ad0a9d1dce4de89e306e61c640d28411082e0f4c3b9880915fb16cc3054aef84221c644468a2f084a283c7db89bf15de2a1478189e495df08445178fb70e3226fc44689d305e2) (ReplayFast.packedGroup 6 0x784235864b0b061d5c00981b1024604f429080ad1bb633fc240812683c3192c3da8de10d4e37342f581e120a61b5495e8fa485d708843258e99104634b42388c830eaa42d216bc2210427192c3da800f004e19dc33a87e300d7249c22c84a2801333842ad844d0c0e4c2c738400380061ed410980e10c96002433b867508b23edc49381230fc6128a004c06b0006084c07087b514262ad4004817d0bb6011c4ca90d30ad227e46cf8bb721fe4d2c4e1844d16aa1dbc4114213a43e000c3da821313d2298c9a6906b0ab226545dc89f884270c3c0018409077226541688c4305e20d9c2818ba30bb6084c0134003935a28747db89c3000601ac51281f511da28bc4a0890312f228943588a13004e04844f485db269a456a090c1f506e23b8c18c870705ea0bcc29a8668800726b450e8fb7138607d40358a1312061a0400189e906e2319418c89d70f360bd4179812322b6281c17689f92202367c16b400380d6000c71284710aee20646a1817d18ee440a001c9ad143a3edc4e181f500d6240c4a089f902424d3451780e122022e8c35d86c10df61bf43338e4f1c720cac76a863b024620bc5038d9f10ca228c00141219f6e270c0358a13132a2e8c5db411193f2309c30480d7033235e409440a58e8233d46f64095834a0df4088406b812a01ac40d88170c02487a035c06b144a15f40908b3f261a237c2b189c2812b3dcc3da806b0afa206c40b89e901c2192c55a867703d20254175921e812b1f1c1688095138501ae2be806b0cfe25da035c0a50afa01ac24d88df0c01126e337806b814a15f407086510282270c5b4806b0f8e265424d81230a06275c4fc80dd0a42157c5e68dce8cff487c40d89e90cde0b4404a466f814a0384328857d135a275c1af830f0cde206c4f486010f6a341c1d582eb03d245c433b867b017241946c384591bc206d409e84810166049a337c9ad1ee6048450e930d03ea2ffc4ca40a58afa06fc27f934d195e0294023863388d6404a2b1c99513ae26b43408563102e3dcc7988a1c8ac70c3c0709107156a192c3da8f730cee206c0f482ea89471b8c6e886e8860317244ed41218afa1f44251812109de15f40df84250f421e7c18085631a86048c57a86330cde280c47e89f48cdf05043da866f1a02365c33f81c3163d19fe47e899c8cdf1dec68f8bd48c671c641088bf50d45158e0a087b522ce180498085630bf326a450c81f50215158e6be8a1513462f5439186b50ef50c060df842502821ed42be87d9072e03a418091870c024c041ec8d7d116d0c060df80e90afa1f641cb84250f6a1edc3d2879f0f42128c09084ef1a86048c57a8eab0ac600ac016877506024bec7bb8d008ac713e408c801303624cfc0c791910326474c53d8127090a373a251c57d0fa206fc3da9056824315f43ec84a3008e048431981231d55128e2be8497092a10e478b87b508b506fe0df84a30afa205c3ec84ff0ac63bac3148121036206d46cd8aeb002610e45c08ab708b5158e2be8ac7037e15f440b87d909460e5c3da845b1476158a0dfc4a30afa205c3ec84ff2042125c09086330c62139c78f87a10f6a17e4574909b00261d042ee85af00c23bd40df45f9902e13fc2be87d90946125c09086330ac7009c75544a389fe15f40238aeb092e10e422d857d195d0d9e2c18caf269a160c3da8ce313d2487c3da8ce30fa20d741b3909d03d20c621b3c35d0f6a28ac18c81e90f3a18d431f86770cf628943bf844d1d2a43fa110c22105a2399c64b80e1044200ac0918b1b13b508863da82210bfe05f2110c0e101d20d9c9888f7704420b4407485830f6a19c47338bfa84430384015858705a2160c3da86491cd6341c3388221202a17e44ce916913b10d9e01582d1141a4c34180d1eb0fd50b5e7388c470b1908862388de514fa046c06a887e820f455450540e185ae041c4e18a2b145e0384665881b135a3dcc4278a1c81c303844fc82d70bfe041c4e18a2b145e27a41dc8995044226b430082d506e2310c168841714ee0bc47bf815506024afa110c107138627a41dc899505ae15f40708ba3145628bc378802b008a463c3da8a1d0c724dbc3cb8a250d5a31c422e866e81c30b5c2b98a2b020e270c09185db06ce128c50e901d14ca399c11080e105d5128e2b98a2f0c72213c4d686710a8e128c9b74367945e270c4ca8367143a213c4d68ccb14910d9e4e18f731fd629941b3881b07550b5e16b89ad1426041c4e18a2b06ce28740918639140e176c99a8995231e160c1cc83a793f243fc3b08c188733313c9b743678f6a4c24974854715cd0b5e08389c3145628bc4278a1d14260b5c4f488231e062f5c4ca42d7945e19fc73389d725d2290465e8a24820f28ac517802b020e26b416b8a1d0dde1aec1e18a2f184227a216bd311132a041c4d68a2b145e0b5c51280271482275c3e385590aee15f44fc8a131b3e395216bc1072622011c4ca86490246176c6f289f90abe0b5c57d8a131b3e43fc9a5844d0edd0b5e16b87c720362d5216bc9d713f2157c78980dd1b3e14fc2be8908820f0e7c3db8ae70246281c4fc87b715ca463c2ac857d132a32ac50940db873e341a06cc0db01b22982015c2110056109457783a714561c8438f810705ae27a490f842513f225e44a082f106ba0c6c7bf8a5f0603240c4a08ba315121e7216bc2110056)))) (q (q (ReplayFast.packedGroup 6 0x1c3e0458961082a25a43248ad112b215862b0860d1b89022e045806900ce01940268049011a012c3ba89710f9e1c6438788d1108d1c3e20a89690ca22b4438748d58222292a468c6f10ef11f3e20a8969022201a40338065009a012402590e51496335a3bac41512d21dd43a690e30e1f25642ae870e8eeb0ee44a4841512d21f3c4bc8775103a230e1f189548eeb0ee44a4841512d21f3c4bc84ff02220f8c4aa8775036615964a285650f8522de06b8afe8acb15642b286310bc625621f1c3e312a204441ec92728f9f13fc4088dad0e9233443d38f928d1313fc668908f1b860f3c3a7801303661a2220ac7cf0ec2201c20a8954914725e444bc7df10223ec45e7874f12d910561f189510222022c044841507a60f644bc87df10222f3c60a480792e2044452947cf82221f3c52989708f9f0ee44a48775128a04447b3477585ca0e8c6df43e382220f8c3e1466f86a219bc1ac43e38ee60f8c2b5894487c71d841e3895502220ee44a4839301e22a847f383e317c6177c009935707a649ca3b0c9610ace1c3e08887c28c1b16d42df8cc684032d1c0094111822225842b3820112aa0da44a8870f12f20dd44a68381128a183446789588c1b1c3c663811112c2022404685b50c191c3e08889610112023438789590b7e1832387c20112aa0da44a88381128a04441ad83b912922a847244201840225c40888961079a25341b189510e1e319a37ec8d3214908061e6894d06c625441bd8945022225841ad820112f21bf42df87608dfb04444b083cd129a0dec4a2836312a237141dc89490ac22c044ac4493811202342dc860a84030224046881315fa1bf2088c20112a20d8c1b48110840308044a2837b07020442100c77506b608044a6837512aa124c4b887bf0e1f0ee44a486b90d66259416d896889270d6c3ba8201129a0dd44aa83b912920f9c44442018772252438787cf0afe011410080cd087a110c249470f8f7e0ee44a48da112e21acc35c896912ca1c3c65947cf877225243fe895900d2019c032804d0092012c8178cd71f8a1ae46d089708eeb0d6c1dc8949078e25541c0836906ea25144a8894d0ffa1dce2ae89588edf1adc3e047619a7a25623abcc1912c11cfe64186ef8e9a3a522edc9590ab64a0a2a3c12312b90ee67db894d011602241e3895507330dc420b40a58e121944052420d9f6e2532088c955079a2532070c64b041a1ee433b40038006044466589e9073215f42ed83b9132a011451785471fd6287437d80e1144a1ab47ff88ed089a07a46878f2b04d50386088857d0006332c4f483990bb60ee44ca86710f42038454e88cd118a275c0d89171017229ba1ccc003022215f41cc45db8222000c40b86ee874f367c00441118e7e284c00181230bb604448ad839995ca270a088c73f0006048c2ed854714260e644e180752202367c08843998e7e000c09185db0a8e0e9c98f8d070f421e8c50e839922f63a021d3c73f0006048c50383a714251cfe50985770b062e8c8ad921e825315fc09447318fb620543a983f48e4318dc4f7471f927a23fc53043f5900620041fa908e8e3b1f6c32587430dc519f627193330cf91bf61c783f31716329c40387ab0e9e485a377c5470fb11b7606a91908db30e9468346d5861e35244cc836112f91b464ed8e4513911b2604289248d3f0b7c40e81b9084e0164854446580c216ba217c42f0b1a39c425c8c45099a115c44b84648cff3f9c70c466f8726251a16dc14d05b513c627885b70c0d18061e38a31145e284c4f486010cde287433f85271c22317c523850306b60dfc51289d7135a1c3c65991a88cff18044f48a31089a1f0c522837506fe2af2337c60113d2386c5184601946217ae2b38a128b2f325433c45639f6a1934066453588c61334269858c89471f7c02e90d7191d126e8df91b506a50f8e2ba8fe718e50d9e14e906e842308443f4430193b20c0463d40ad8fd202b43f542eb9d66262c4e68f1313dd091e7598ea12259084e3f487ed05661ca40bc8a5f10ee084c25c84530949084e495852d013638b20cecea113fd03fe4468c3b13e902461e380911f6e03fc68483ab033a192c1098221a2f611c46018fe683c3003c3f1806a833b03fc7db80911a120eac0238003042207840138221065e2a4c0ce89a91322280c4f28a271b560314283831b05ea091c085419d85d60674047c9db011e27fa175c9e3011e287a0cec19d12aa266c4f086b50e620f8a0cec6f10a0e023c93489a5131a23cc49882d515b2042c05d819d1dbe1de41ed81f109961c72110c9b1132e26fc7b289bd117e26ea07fc0911f6e1ed400180ff0422048c11089bf136626d47bb89bc8443088461d88fd130d08863ee89f513b2261404789f10c920b5c70f810a81ff048c3258221065e02447db87b5000603fc18287e30a4201ac6ed80431b0e113422c8077012e02cc52c88c502da0fec1e086d902c637340cb845d0b660bac4bf89b30abe39c2175c7dd0fd20acc16b8945130a26442a0872915750b5e062852c84433edc04883ab19fa3fac411406b8c9619dc035867483c319246f240ad8dba2c5a048cfb70442192c3da82d702fa02b427c80d5012211bc3aa84ec815b1ed416b82d105d605f4110864b03c211ac05686a50b2e04f43d4864b0f6a048c86193331f0e08f2056c2d705a2088417587b502fa) (q (ReplayFast.packedGroup 6 0x2c04488413b812a24f42a38939006a00cc599893502761e8c3f3825112421adc3578911125a1c24757890d0af2159440e8d3f09fe2474236884b06ea004c63988a68acb24f4757890d125220847088b0108430d8c48c413b812a24f4128892102762474210835b06f60d8c4868d3d1231151e01980350d6646f2210c13b123a159449c881d12520254708893c82771f9c0198035027624a42108547166624d22b2c09514a624f22a3c095127a0dd4204881f012a24f466f892d0e12192c12889210f861f042ac86b71cd219dc488820309fe11647f3884b01ee31cc45280128843025449e8375114d04ee04a84090fce17fc4104095812a24b409d894108423a8449c4421841a04ec4a08095125a09444908819102e247449484210f461f247818af1121a313c48c4421925224744a08033006a2d6c12889210d622444573918f072a243448c81a50ac904ee04a892d006600d440589390d5a2d6a04ac033005e10844888095122a04ec4a0880b101e24e448e86b506e2094a09dc095084224443da825112421a040198035097a24e45998935027639a484e87e3124e192c37186e90e8a10ec9998517027912f60198035097902562108911006600bc04a89411016203c49c891d0d6a4c44486837d04a502562108911006600d404a8929102e24e425ec7230d6a1a5a1cdc90d0ec6246204ac42112220944490802f006201d44868569097a0e6c04a891c897b0944684892088431ed4128892108423f9448a442184a2248421089410a8e12f448e45478f6a48b448680311e0630e449489190ae633a2210c7b504a22484916890d010a2fa4492892908424cd448a44218f6a3f92128c031006a0944492850d084215042a1c5c90b6a000c212892889270f1c48e425184a2108649e8531077315745cf430386ea2452128c681004d08367db891482ef0bdc449411195d22e643d382b9160d041e2ae89c681bb041c4db40ad9b5e26da046c42104d209ac116904080cf0f1c03340898282094450740678112194403386a30e321e5c01e807b0005019e01e87970f6e050432880670112000c03d87190d4a085c091830118c605da044c7a30ca245ea03dc1230159019e1d4804508d611bc03387410d42242a033c0450752160c54e8651118a4ae43db87a50f3e1a941168cff009b29ec095404b91924094371403d809a0ea45b3804d0ea60ea40328a9d007a1f6c21280850f4a1ed43db8e0b0f92194402288c500964ae44648ab880cb202c7058aac809b019c3a9865116ae1a9410b8a9d045a0194042804d13d6272469080699f6e26d2026c067084a1d4c01e865116ae1a9454e822d00ca013466089c513961e0c4e3404d884a1d4c32886a5153a08b403280850fb601a44f6850d009a2a743a986510d4a08b4032842513da019c06e8bcd0d4501a603384250ea600f432886a5153a08b40328af912ce2c4c2d990e708022312033c4250ea61944351845d0d4a2a741168065010a26144c489870b6a259c69240658ca21d4c84a404d8ea600f44ee86510ab22b944db82f106ba45c418c8a9b03d20ea480e87d91016012e022892e809301ec4ba81110092009c4ae4049841a2564044808d00922584306860a809301ec4ba857d00f625d4212897900ca019c0258069009201340888c57077225242498951072a33a43ec8cd7102e0c0a249c493041a256403d8975084a25e461d8f81129a0f6459f895489270194033804b00d20124026811118ae08344ac807b12ea0ee44a48945004e257424989790b92150c4b0824b18fe25c22a1c20d0bb5124e03d89750222009c4ae820d12b202342128756841b124c1ad820d24d22552249c07b12ea0444013895d0a8e25842a18089011a2b9c249897910162bf415245478a8601ec4ba806500ce012c0348049009a044462b8425102e15cc4bc89711a0e3a8466b454380f62c2c4ba420d80f625d41dc8949074a08344bc880f16150c0e7508970841b0ee44a4807b12ea0e9410689710aee4042106c07b12ea0194033804b00d20124026811118ae3a846848964822308341dc894900f625d42a1895122ee15f403d8975077225242a189510606256408889611f662d4a2a1c07b12ea151c18189590a86255403d8975011a30ec4a2930d0ead150e08880890ac90c0e1818961179601ec4ba83b912920c0c4b0857315ca25348bb8951160a48b44aa92f512890c0e03d89750aee01ec4ba83b912920c0c2a18954860704441dc894900f625d4044830322ee2b944a8894d0acb0f641f1c35d08210c0e03d89750af625147db8f0312990446088895507c60c0a20ac7491c150f8e1ad9268860701ec4ba8979084a258448b85da822325e403d8975101e01ec4ba83b9129235744a68979084a25846639335060501ee3b0804b009a019403380690092105466b87750d7225c4357896900f604441dc894909fe0f8c4aa881d1b861d3435081b31a7e15921f1c04b009a019403380690092105466b87750d7225c4357896907c63f444bc477582221f023b9cd990aa1105608887c300f60ee44a4841512d208b42b589450ee61c3e7f3856188e22cda20ac8070ec2228c1e388c281171eb43d190531fcd01ee034806700ca0134024804b082a25a404589610e1e335c2b0895915a2438c23887a70f5a194432a865311aa25c43a6807b0c2d) (ReplayFast.packedGroup 6 0x26744ec9169138d0e0e4dc89cd15ba277c1da89a285f700bc17d436f8ea2256a1b6c57f1b150ce637584e31aa505d63288174812b06e42bc80951e4500ce409817f0065094e2bc8d7508e2244c2a98655253509462ae89f484271ef43e28c2313523ca450c41c18f3616fc5a983390a7904ee786899d127e27d2087c049005e141c2c68c130426163a04ac4ff0fde1a7c6b5403583723a0a019cb8b002500be019893d005e1592018c471071a29445358c03179100be0178911006624f404a8931006224e407589211d5a3c3435c892d021e247416d80351231043e04a89310c920d6c019893d06ea0da448a8e61123100d601981c1127900c604a8931005e2444019893d01d601144908f0d006224741e682e5122a2eac2104031812a24c4019893d06ea0da448a891904662d2c7bc904d236900be0878033127a00bc4a08035123a00c435e892d012a24c409d84711d2a1c3c38c8c030fd60f6448c410f806624f401a891d1896243201ac033127a00d40878f671219043e0188033127a1af449686bf127200d404a89310c92043c3d18d751e1a2482087c095126209140188033127a1af449686bf12720f3448a80350c92229c0878307244e04fa120d0530d4d04ee019893d07722482087ccdb01eb1d348404035806600d449e4031806624f47568033127a0254498803106da0e0c1bc8919121a245402f82390cfd00c601985da805f00cc49e802f122200c448c836d01ea248404a8931021e24a42f09051158a24fc49c410f81ea248404a8931005e2444019893d0ace043c4968649158a3fd449c410f806624f42b3802f122200c448c836d1e5100c60188915005e244407a8921006624f404a89310276043c494856704423ca4496422188e2192474a875d0d4e42642cd413b806624f409d837f07e62472087c5e108e229a457f907d1fce03e48494031805e244407a8921006624f404a893106f2229c3ef8942805f03d44908033127a0254498802f00623edc48a82211252159c47880eb121a462c087422181ea248404a89310bc208362388a5714d103ae238857901d503d62988033077224f2020c3f30fbe377a01ac37906fe0e6a019c031006a00cc49080f5125214142ad804081eb00cc4908425128200c401a85050a82172412040418a762f7c2a186c9128100ce04a89311c4a15dc0198939101620644a0891d048208344948095126216e45b6891905da45dc48680471b0213bc6304033841a0254498876d006624442388d4315ce03ac52b8ef700822c441d280f5104641ec6ee40338eda083404a89310066247440780af9a8639ac63b8cdc806702bc49686bb0df602544988033005e094c610837d0e3234b4486420d815e24b42128817103615cc4a08939123a088448881c30419088604a8931006245dc572891918722452057c0951262192411080af06b63edc4538914815f02bc120c123124902be683857312521ed498f890d266a083204ac0af012a0944490836f048224b4358891115ee4bb46af857726aa2c2c1cf81412292229a1b7c251124202bc04a91c30c6e3a6449643438fb6200c40085a711a50906057809504a23a6449040af878e02ba0e0c363088902be057890d127a09044a08251124224740e0836906ea24644678914838324f42a3893d0382090444b8940815f24f40e08241128202540578343112e24a21a1c56d0f8506f62f99242815f04141b7837b07020e0c48c8915123a244405781bc838324e40e0890d09260e0452941c18482250412889210382244442f837906fe0db448a891d185e24620e0c9390d66094449085790482250404a87c106b612f448c80f10ec22c947f38551038225ec4694241848224643068033048224640188343201a0f641cd460d86c60da41cdc39b122912f68a6849286070e4c1828dd6848312f412889210aca03c42bc8745114a0c0c3068911048206c437480128e8b0944490856501e21d5c3d88fe70ec2244435b874510fe09444908fe700662fc427184eb156624d23b0c39315411d5e2b28251124215e452a846908da04fc3a28911072640f474381c08e8b12f42b28251124218341ad837f1bae3a1c48e44bd897a159c49444bd8aca1564128892101e202544528745002606c42f182411712244425e89388e8b15942ac83030dd31f0435986b712723de4488430386b6094449080f1012a229418181b10bc604b431884850aa90c0e128892101e2025400983030ec61e1c86782b719350c0e743888f123a017c181460d8d6e1f122b2c90d0aca3abc48a45658ad61f0c1c0839b879a247209dc38306da0e6a04ac095027611161e68914812b025449e8033006a111431b86af0d29111648e813b122a025449e8251124211141ad838106fe0da448689111232233c3fe8820888b025449e84450aca1f02222c92d0c1a246404a893d10421f0409d891505fa094449087b9012a24f435b89110ae2082c1c387fd1f6a44fc4b78445045e1dca306c095127a247401980310c1a15944a083d91fe5183604a85db8f8224f22b2c095127a1acc49c88110a8f3844494413b812a24f409d89410a8e1acc49c8811102624a41a6891c8a8f025449e8547123a0dd43e04547827625044098939102a24a404a8c5f127904ee04a893d0a8e24e4128892102761f041ba837b06c60de448e890d1232))) (q (q (ReplayFast.packedGroup 6 0x27fc98a87d722ee206c0338b1700561faa021c069007627f406280430ab2157c2b489eb13f61094665800313b645c44e492ed22ee205c2fd89fe8087010c05e803b13fa023c1b089c90f2e27fc61d89eb25da332c407881900063a84044408f818a023a05ec0c513b60dcc047cfa30a51010e0628c3b0a5227ac3cd8ae706b60c6a01dc7b50076276c02183a5078626d47338ae7130e30ec4f54043808600ec4ed880f1032024201dc06900860a6c001880b14060f8c4c380bd13d615ec80e82ed13920bc41ae84090f6a0c640f4803b0cf62e3c325808e80770a6c001804310160c3c1f18987017a27ac17689c914060d742bd901d05e20c640f484090f6a116425187ad1c7a40cc01d44a38536000c021880b07c6261c05e89eb140615ec80e84090f6a2b8409e808e817b0a6c00182ed1392024c0f4853105e210944fd87b50fba33843ce844d017900ee01d808e87c70bb497a89c885db0a6c001842513f63c0c16889868537102402187b507c6128c36e8a03102e27ec3fd86d11f6e26d414d844d0ffe27241768ce113d51ffe75187eb042e1c6487246d189460f8c4cf87b513fe1ffc03a931f136a0e5c36847ff8086102425186dd1406205c4fd87fb16a627aa3fdc7b507a62c5c1cb8305263e0d4c4b589ea8dbb1b7420480430fce1db441184a30f6a1c6401587230c9627fc86086a5262e26d410b89c9162e3a8a36ec40900861f9c3b68823094610243da9317162e1faa251c0430fce128c40b83e301211b4620489c9162e333a251c987094627ea2b9c20b073e099c47a826a87c71ed48c78573136a1b441f189c88da315cc4da87b5231e261c1ca8feb1e0627ea2b9c7b5231e261c3f3839f01b63fac573855913f6367c61543e39a5e45c2021cbd7130e0f8c02180030da2276c2b989eb1f6e21222b9c6d112ee15cc4fd8bd70b3f261c4ed84a39e0601a21f1c9c90b26010c04886d10b261ed46e08b55130e26d41f181bf13f50f8e3688f0313b5010e02183e30fce33648f887fb10010f8e485842513f61b444ed8bd7130e0694021880507a6280c25189c91d16267c6ae83e31369128e64780439216128c0218cfd0c921b7421289fb0da2276c5a889eb17ae35844c3859f1aba1ffa251c0430c92035436e84251216200c5a890a50fe233b4251490b8fce3362021c7e719b216cc0218e99084a24444e447ff821a26d2021c9ff0086280436889db0b26267c1a185ef14050d0e1fe8c0509d64d6c48a92a8808710943ed864b1216010c1a18ccd1da6244c48690a50ffe24560c9818f1dc1244e3ed8c8e8687242c021864b0fb6272448983431d961d6c56b490b8c961f6c4858cb0922710943ed8913100220143ac840111bd244e21285b3122327ac5eb898712ce3c1a486c7db1006339c370490b8dba0172368c6d117ae3a644c389eb077a30ec4da46d188121ed44868a030da23c5c485490d9a761db4048490b93f62f5c74c898713d6367c7844909810201f42fb42258b4e21ec112433b8f360cea481c75f21c9220e1d2888291ef261c2da8988869f28fc5a14293937a38fc8d74185830a058c1e8801505260d3c90548f5856e23d2478c0810e9e431a154c2a913e923a64d889af16d626ca46fc5f71976004a225c6530895235646a86bb126523564d486b11441100e7db89b686972db44cd4333827e0d2c05b42a780c2058414b8a72853719245c2424988060a6a0e7cb770e9a2a0400940118d6600443918ca50fd1004660986b3054e00440c085a710f61c8c39c8bf10f821ddc19981cf04920892153c7230eee0a9c5f84079805601e2066c64d0c9e03322b1c3870ac63982468c30500260fec83b407980f228a244ec2f1230120b60788bbd206d04d6393882c80af227444c86ff03de015c09a869e91931be437b84bc918728444fb90fd0b6a0214502453f9b4626ac96d89d486770cec29f48a789be340a035c04300d5219e286879c8d931b2443348a3951e1112390c72113e122560878a1491270bdc418487f8c1a12f2424c3d9187e3e044da48478b3612f2422d00114291c7e8b889b2848f269475089a282ef1c4c2e48247140500be01781768093012438f40d9805e012406c4841805e01247bd424d805e01241264121809200bc090483f809200bc82d4665809200bc332483d805e01245b2483b805e01246b642cd805e012416644f3805e0124279483580922aea419c02f00924cea10fc049043d20c601788948a1f00bc024850e905f00bc714482b805e01246fc4829809200bc94c4827809200bc94a45d5809200bc2ea4807809200bc5f547ef805e3c92143c049005e0a1a3e7c02f00922eba289c02f0a2507ce017804903e51f260178bb08f4f01240178edc8f0f012465b4783805e38823bac02f1c591dce024802f1c291d5e0178c74889f00bc024844e8e8b00bc6c946e9805e01246dd4007805e001a364c02f10611a7e017882a8d0f00bc417460d805e20a22edc02f0092297a2d3c02f009221222cdc049005e21122b2c02f009220d22a3c02f00922102037c02f009201ba2a1c0491065015e02480568a83012441f453b809220f225ec0491075124e0248c8a888b00bc413442193ba23a44ec43cd84964d340df43b9809200bc71a85c911fa342c1598d67106a22a473886370b921a1c22f8537076b12942c6439b9366) (ReplayFast.packedGroup 6 0x404e82d5011e048c6cf880b00561de404c83e30c06036c05680e3a622417a06dc2d507310266000809d08421bc416a84c90f6a048c01d88eb13da14342e58099020a2da49008e7d015a33041ad8ad905e245c420b83d518920554279883f0b210266091803b13da172c000809d08421bc445f825d0c920b5426487b511ee0df476f89ed11d6259c60d8f3f089a13d433d88ab115a07a42cd853b04de0a32000c1230076367c04c825d000236f43da81fd0b6a143407180ad073e082c06d81f90ab20fdc31f879d05de0cb405c8fee81c7108404c825d03fa048c01d850d000236f46cf80e319820bc4049879d03d218fc0fc83f681c7023c0918d9f101600ec0fe85b5141e026412e850d000236f41ca8ce901c600ac1fb863f23b61e7413682ef0fbe0ff41e08353051305746f740e38ab21ed432580e31f9219d20fec099024600046de87b51b3e10840fe82890c96038c7728675015a11340498cc119d21564877428983fa048c01d89ed0b6e16ec0478d9f101627d44728099000236f43da825d08420fdc3788d7b093a16248c78985051602b41058288851706941b98417111620aa144c7b5073e036c2b9848b064a43ac33d41fd811e048c6cf880b13ea00046de809903d207e41fb86f10246367c04c80011b7a07a40fc83f7011e202c015803b13da16dc2dd89f50f6a097421082450e72072414481fb231e21c44c2859b034a0b3c156841283f31ed432580e30ced000604c825d048a048c01d808f1b3e202c21086370002122405686fb0d5a334c7ff88ed15be32940f781f913da16ec2d385db0a2607f49b5825d0b66330411292a50d2507f6215869f05ea1e720fcc50d0b96143c3ce822505ea1e1c34a400591da27d2000c09904ba0914091803b011e367c40584210b6600042da850d0b96171c4758a0f000a330435686fb0c6e334c2d3859b0f3a21d401788ab1ffe23b448f845105163442002c6ad061e18dc122879d19a6169c43a88ed03fa3672000c30f0132097431b8245024600ec0478d9f101610842d989ed13ea16ec2db86fb0d5a23b409a85a710ea226c0008cc103fa07e40028faf1a561c6434984330a6907f69528fde8003048c01d89ed0b6e16ec0478d9f101627d437d809904ba108435681350b4e21d442d88ed0c6e09142d981fd07ee1f6c1a0871910120f4c000828b0efa180c209400183f2247c4268001068a390419e43418d223f7c42641fda59a34340fe40999f6e02620fec1f903fa0a2482a4099811e048c6cf8627198200f41fb880b00561a041228421091202b4378835d012631bc1788b3509aa314436586cf038e19143238289068207ec04c860d10e113560f483f7011e048c6cf880b005600ec210849f09422e3431a86390c8e36f43da86770d16018c14281fb10e2183404c87a6894702fc063887e850f1f7c647408f8246023c2d9825f1b3d097650583e313e102764d083e31339023e09185b31b3e00ec047825d0fbe20144008c8f0802330446f875907ee02744f68a0f1416143431f879d05e226dc5208d5d1341027601d82a907c616ec47289f10c7e0a1c32e87b50fa215643ee884321de396c3ce809d093a1284449428793de2e5414343f7941a27cc1f1c5bf0b6a000c042803a84bf1f7c402880108021d3c46f425d8fbe097a0d5c3f704b904ae1c6814d046642aa081c0451a6e04ac0d5810285db11bc27d8494852f060c0c5812c84cf099c14b82688537366c3f885f7031204b2088c3931a6d02f61bf83790536276a021c7490222426a01dc0bd07c60bb42518a030086267c01d89fd078626d46208753129e27fa176c4a31406010c4cf89db05aa0f8c21289fb17ee261c2c184a3140600ec4fe8043133e276c0e181410fe626d205ec4a3140600ec4fe86fb017a010c4cf802b05da30844ed42ed8536128c50082ed1405128e05e8043133e00ec4fe8fb7136a13544ed84a316be3b8a251c04309aa128c1f1880b0e862dc45e78fc709ba426a26ac3e309aa0ca450044d59f6e26d4021899f007627f405e925e8947242c1f140bd80d200ec0218d0114060f8c4cf89fd10161ac44ff87491c164d044c38e25084a2b2470080bc87c70f1c4ed8043133e00ec4fe80d313f63edc4da81c3037e280a1d3c15d14b10d861e189da85db00ec4fe8043109e267a14dc3c31369067639485da81a7000c06989c9007627f42ff819d13d61f746cf855b1f6e26d4823936b0fd213545bf419d8006034c4e48043133e06744ed916900d1067600185ff007627f414d8a031d42067214dc0d320d62724021899f007627f485f8140833b27fc2bb80ae81a717fc001803b13fa034c14d89870ad20bb40a080bd072215dc7b78a03015e0672176c0d305da0e4457342ed8bfe034c2cf829b989e092e1cb931e81a727ac2ff8d9f0fba034c3db85ff1a36037e2c1800881a748042ff87dd1f6e346a047c71901be00aa021c043130e357c0698a031016000c40c808f13f6010c4c383a90b062d9c3d1814104960e9c4f5424b93b6313457889c881a7023c4fd8043130e00ec4fe86fb049627fc7508003101e160c33889db0f4605044768fff105245c40698c4d1391092e0218987049603ac4f5424b807627f402189870a0a160c33891770282019c4e48e731401023e02189870496280c21280030b020ea401d89fd1d42)) (q (ReplayFast.packedGroup 6 0xec06c8883261227744c48a9b1f8645c42ac885d13950366042803b0a0e3edc01187b50086283c4d080d9141601ac50680dd0bde2b6c4ee406b810a1ed43ed806a81b305f44e580db01b228320bec08500763edc01187b52402088454d89671f3903660218a0f004619244d080850076141c7db89b70f6a23ac178835f01b2160c73389dd206645c456c8001018e0c641ea83d70b1a07c441f40d99f6e26dc0118a9b064a45c44ee402f85b60aa2011c0431412008c0138a0b251a00ec31b850701b2272c01783bd03f900be0218a0f0d5a18dc37d88eb13ba321c3ce845308aa0bdc17c802f0c1a22bc263887109ea14743be82d3123d036601d85070086283c356863711d605f43db838b0f8e0ef49008ae70ab22e6c4ee8989190e0004229879d19a623b45678c27039603620bec043141e1bec4db817d0aee26dc63589a110ba0a942ca88d282fb141c0218a0f0d5a18dc37d88eb13da000461d89890b060ba44ee879d190e334c17982f508a61a1c41384c70b1e04cc2d3402380462e6c2c189891f6e30ec4db4023824600ec0218a0f141223ac01189ed00020b0c001810f13422b947bb8a0d1f3e019c0be42c39412010c50782c30f8e189c4db89a1038627741c8880f0fb10b0e5048123004600044f689cb01b63a5c5b48f13131107f69b589b681b700f40fe40238086283c37d8e25015e350c40790e915ce2774015835b19de268431380eb073e008a036c577015d010e021857700da41ac57380db20d20b0c0508027087e32d2161c06d008615dc83580db10ba2684573838b136e0e5c54d898920d227743e8803b0a0e14b4085844d03d207d424b8a090f0a19e206dc403008615dc0368ce3000641ac4ee89cb07b22b9c1ad830f22e20bc47518a9b231e40c44438aa880db010c2bb81411a86009c01d850700da262406d8f4d1395036e3db80430aee350c013803b0a0e01b454d89890f6a28240a0876d11d6036c40c89dd06e60c6c17982f50a5a042c78a845303ea07cc00ec60d0039036e02185771a86282c3da8a09028223ac97687d913420e44358812113b901b62bb8d4314161ed450481411d7a272c1cb8c4f10161f62021cbc70086282c0368a131016036c3db87b50282282431b8f9f0b061f641cb927481b701b4509880b008600049a080db131227b478989ca80db0b0c036934d24022d9c8c789dd13960e844d09169136d01b63f3804314160b3c71389ed004e00ec5e380011312259c1a289dd1f8626dc17f87e3068e0ee47c0934514120f4c325870900da3e2c65c4347984a272a1a2cad51f3d0b0e00081411f2230440218a0b0f6a282431b81410f4a1f9c4f6802700762f1c00088eb269a27747c08b6d0fd20f4c1ee83db1396389c39b8ed50f3a0e5c6b785a705ea0d4c92b84290d0d010e00089ed024600ec021855921f24d344ee806500063e043f483d307b21c644e5830524020e5c26d849a80cb202c3a48e0b19c5010e1f283451426202c3a48e0b0fa2380c0328483008632a47cf406590161d247058e0300ca1b9c7cd86a3100619541e9834705862404605823c868b0f944ee812300762f1c00089ed1f6e26dc7e1834487cb048c01d934d15aa2a6c7ce43e38f6a2b4a1cccf9d00750df63da8ce2868b00ec7ce8f810fd202fc1ee83d907b638dc41a8f628683048c01d42a98552284c192c80f1d320ef47cf42a98eda1f9c6f4809105520b3e00087e88553009c01d87b5245a1b642ac82a8859b0e2c28d80708553141c7298528815f02bc55142a18bbe39ea137c4cb0b3649b212fc7170541028628b80a10c9245ea12ec7b514c61b64048421b8d5a2d7468684c70d3e39ba0fec0850ca21d4c3ed86a50d4611bc2358d53057a1a62071c8872065036e21287df0686097a056c1d7047d02765148e3b145902664848808811f1f7c03e840120ed0146326843b0ce9000655880010b663232000c08f0246367c40580db0842000404e803b01321f6c2d9821b0e3220241e98ad9015a07f413780e30b8e172c12e87270b3621a42da88eb00a20b3c02982cd05510b3e16a82ce80a30b5402882cf881e104c1be81a884df192c3ed87531fa61a948308d2b0479086e091809903fa192c6cf87db011e202c06d8001013a16cc10d826f0d6a09743a990e71fa61a946b890d9080a08f2137c21b01c607f4091842100020274137837d05534c4447b426f8436048c071809903fa367c2108001013a023c40580db05aa103c01d85b511d6171c2e58d9f0fb602742d983d321ce421c404825d0eb609bc0098cc11ae23e0a10dc1230076038c2da88eb0b8e172c0fe865d01321084000809d011e367c40580db05aa1f9c2d980ad06e22b641e990e704ba1ad43bd826f051a086c15786970a6610d2146c54707c909be62c83d50f92169a071c0990842000404e808f0246367c40580db05aa27b413787190ea62e4c07180ad06e234d2071c08f0246367c40580db000227b40fe842101c60272137c08f0246367c40580db0842000404e80990fb616cc137428b90e6176a0fec001013a048c0478d9f1016036c2108dbd01321f6c2d981fd0e3209be40483d31bb20d946958cc083fb048c000809d011e367c40580db08421aec8dc4099811e048c6cf880b01b6000404e842100560fdc378809919de36f206dc2a9141d02661fb86f10842) (ReplayFast.packedGroup 6 0x8c05080890ab215a4674888d131a25f403585ef131d0286166800e811300bc00780850076141c14a80470aee3254780406d83d207e2017c00f004f202c3ef8343050d003e044800f0006008c01781230076009c1c58e79061e16e41598d67009e2144709859a809f141c294858f18ba39dc04d80c8804f008c001802f024600ec2dc8089001e0284013800f0046000c0178123007616e4182850701122edc03987e324022634685898e804f008c001802f024600ec2dc8507004e1db4340806d0566359c05787cf0b1a163c36384a1093e1e742ed82f505e6218c34f804f026d02be00780230006048c01d85b90112028662e920112fd01b67158002805f008c0178023000616e4283800f065e01b2044c00f065e008c001879f0f4a0504091803b0a0e16e403680738b72141c3f487ed0566359c2c6858f07a61344098859b0bb63ba4448886310ee018c03a814f0a5a04dc21684b905ea115c74e84a480db1fa43f682b30b1a163c0bc84d11079009e011802700061e7c3da87a1024600ec28385b90b1a126410887e90e323502013c0230006003c013800100da208c6e08ac9024600ec3ee8489108643bc2c6858f0c1213c45898df3085a054c04d816f00e6131464c82b30ead01b60078003004e3edc1c887d70ab239ac0918b590076035c7b18112804f003c0138577069d009e036800f0046000c013803b02e6141c2dc808918fe4512044cdc91eaa208a03ac09b192100be09180d2801f01d40078023005e0224057876d0006009c01d85b90a0e1fa43f682b323f216342c791d509a205e431b85db0f3a218c051813700a60544137860a80eb003c044802700ea008c01780af000600ec56a934d0b720acc4b38507228a4b2c56682eb1c2618dc694882f0b4d003e011802f011202bc00180270076003c12e881907c615642dc87e90e32107460b400f80ea008c0178089015e000c013803b0b7202840fe88e901ba1fa43f692f305fe1c641e99359001e192c0708ab91b2209fc17340dd8006009c01d85b91a0e1ed49798323213902863da8003004e00ec2dc931101bd01d6011802f0112000c013803b0b7215dc05087b504ba037403a80df83c24bca06ec57701420974684802f0756008c04487b50006009c01d85b905fe4bcc9a28fe7193902862bb8023005e022405780270076000c06e80a1139a268c4c5836b01be2b745d989b881bf2e5c7e689de8143008c017808901ba15dc0578003004e00ec28380a1139e26345db814114c63f344f040a1804600bc04480dd0aee02bc00180270076141c31b80a1172e037c7e688e11306266c2b489231b6214a441780c30a81037e011802f011203740578577172e000c013803b0b72260462e89c48143008c0178089015e000c013803b0a0e028483581411d7a4b2a050c17d014103760578003004e00ec9a68075108a0e0c06e802111c223748b888d881bb18dc2dc85070fda235c3ce82f1133227143588120815f000c013803b0b7202447db8da9015e03a41238c7f11e62252057d18705e2459c36a8bb28113022406e85771a8641ac05740dd805e000c00080dd0422194409187e301be11bc23587e9268a1c643528d5304fe08f206fc6511839037600080890046000c7db934d12ce048c01d87dd01ba37b408992cb228e1fa40e08b4e81bb11748238112811300bc0118003011202443248fb701ba00041cd855b024600ec3f48d151a4d037632487b51d3211c474a8de10d4e1dfc8294089805e008c0018089110e32d45a6803b011b1c6471540898d0200bc011800300021ef47db839b0706156c28281230076349c04181090b1a40547ce80bf1daa311a017c221061e022406f802f01ba160c8c783a9008a357c3d0879f0f4a019c4118bfd05da004c14b92b91dd241dc53d810307a100be06f80230006048c01d85b904420c3c01783a50586084403386510fa61f5c3f487190d46121c04640df8112008c0018123007616e4110802f05520b0c9988c3b01be4c8a161c0230006048c01d85b920220b9440c85591822305a154c0890046000c091803b0b720884187802f01ba0ea4022918d25e5022615485770046000c091803b0b72141c110830f005e1fa438c82c30fc64d14167924d074a2b9c3d0808900961c8c9af804522890b3e00185b90aee0b0c3f48719061e40440be922d075201143d0804b26bd05f6283817d22bd0b0e8ef901125e50aa62bb81230076141c1108023000603ac6a180af02fa2b0c8b24221824605048c78023007608841d28ae712ce0f0c4bf8cab1365088601d8141231e008c0018fb7014316e44bf8c5d136100be01180030f6a4c240178ac303fa0884050803b0b723f3462e8980814302847db88e884431ed4561926a83fb008c00180dd014200ec283916502fb0c3c7e6936681bb0c3c001802300020372017d3090f6a000c011802f10463a64605800111d203767d68f0326ce2dac4c2402fa612008c204825d0ab215dc000802f07860362017c003005e03fa06cc97f008726cc78989ae805f00bc4c08f5d138d00be01780c5018e26142068d2905661ca43ab8608805f3cd419589848047010c50780231f6e26dc06c80912612262454d802f139645c44ee825d055232f45cd80011e2500be011804301b202449848a0f0b2600bc41140d99f6e26dc01187b5010a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c021855b010626bc4dd88d9259226e437d8e9b0d5a16344178fb90676133447c85a68107156c2838b0d0a52338471c80830b1a163c3048ac100da05c43ce807505e61b22036c55b1ce238e46228056804f01b401380e9005e0014004800f011202649a689e08133021401d8507269a277c75e89c4811305049a0406d805e0014004800f010a00ec28380430046156c000800f010a00ec28383991a4a18240cf8ce10b1a163c60c8df3099a13dc06f88aa8087271c4d9872126d500be01789b3000a271c178800913e21ed4013800f010a00ec283879d0c7e463c03589f2805f000432e800f010a00ec011855b005d00f64dd899700d61ad416a8292804f00140008027007a010a032cf4d138d00f600780850076009c99a8022804f0014004800f010a00ec2838981131a25fc17880271e9e262a013c02712fe00144c082f10012259c000800f010a00ec32e888322920c6403680dc804f25fc004898d000a260400780850076141c75e898b004e18fc035898e804f021401d850713024dac4bf4009800a003c7db803d0012009c4b38001010a00ec28380230a4e181c22684ef204e11747c78985266a26ca01ec009004e259c0008005001e021401d8507004600f432e8fb701b23f0c4c0898505e2015c3ce403d9f6e003c004802712ce000400280850076141c011803d1f5a4c942948527259631744bf8829012500f6007803d004e002400280850076141c0118f4702824b2c8a3933505e22614044898a804f003c0138e250aee11c452b854f0fee2d12013c00f000a00240238e250aee11c4405902c8013003c5b4858300ca026400480eb1a86038a004c00f0132160c03280270012463c1d480450f3e0a6c4048f690eba422435085008133203c48340098002008c007858300ca03a400280db16d202643da800881330004011800f0b060194074800501b62da4042803b0a0e02643d687af0caa194c32492fb0ab60cac670858f183202e4226813109de42c405b4099813e003c00280db004e02643ae875f002602846e7846b0c2d0286007809f010a3ea204cc08501321a9411e8a7918f1027e3ef800e811318e46fe4027804e1ed43db87a3000a003c011858315c2036c032800101d202246af800980124bea044c7a10ff2401c3514027800a003c042803b0a0e008c701880b0fea1fe40748b691a5a463c06d8001004e439435486a525f6117423587ad0f5e19542ad85291aa2163c05c8418804f437c8704005801e0ff40448027072e001404f87a10f4a035424d409fa402009a044c005004e0e5c00780890eba092404dc30509350226695800e804f00140078027011243544694089801e00140138d2b0eba1d7c85e8249002633b484c8fe711423b5c2ab4027801e02bc011896700022c4c30384ef001e0014042803b0a0e149c2268e7108ba189c8134005865e003c042803b0a0e008c0448001000a156405580af004e202c05085290b1e1824589809f09e2026c0b78c99184e20d44c6898b0df63ee2050c65d000a003c04485590002021401d802f0045009e007808901420e2c1ca80d300d61f7c1fe8027215903762838b0d0a52149c7f091470b1a163c04d84b9085a115c31f8153106222443ce886105e625fc4d98b91026d034e1ca838b001e022405580af004e034a050c00f07fa003c04480a10fa502be1f98391101e028456d40ab8b060012017c5070c1214a4293858d0b1e37cc216816f08ae037c4484005801e022400080850076141c011858f000a03743ce80a3015e02ac01740af8cba000400780850076008c99a82f3015e156c58c8ce1158237cc41840dd800a19740078089010a00ec0118001015600bc99a8057015f0b444c240578ab639c458c8435183100be00489b2800b008c0448001005e003c057809f00ae00143e392c8813f223462e89e4800b003c042803b011200042838023005e02bc2c7879d0146015c2c680e1065e027c1c580dd0ab627c447289ef10ba001437d8fff133a07b421682fa81bb141c2c786090a5205bc05c913903d20374027885101bf218403a409f936626c44dc89bb0ab6309c655902919a616f441a4057801e021401d80890002141c011802f015e163c2c6830f0912027c3ce82ef07fa037c02b409f8e42156c7388b191832027c622843481c300bc0078089015e0004042803b00461e943da8141091203841fe80578a0e163c2c6835306a2035c10b81030ab61c844f888e513de2e545ad853711da10c402b85348207141c3048b0d0a4e38e472780830b1a163c2788df3085a1c844f889ef172a05bc37f821e81c31ed43db800f011202bc01780df872e0e5406940af87e60e444078aaf01433aec3cf8937222502260078027015e003c2bb8aaf0142022442e87c701a503764f289df11da2782069c0d313ca277c4f089b1129e266a069ca93001e0214011817301a63c0c77f8f1d12f9034e4bf8dd5132d02be05085770f461e7c00780af01a6153c7ea880b0549034e069800f015e1e943cf85f311a61534124935b06a208bc023850081a7003c057879f0f9641a41a48ebb0be6234c2a6935b0a0102be3d287a30f3e15442f985f504923bcc81a40a1801e0e5c2bd80f104961e8c3d28de31bae0d542f98a6c81130b443da800f010a00ec01180891a122b6c1c58983266a26c2044c02f001e) (q (ReplayFast.packedGroup 6 0x22611183d5067901ee2b8807a81071924052874119f101ee2388c0314b63f9c07b855280d703348754067941615b4947803d131901963ad88d280970bc476240438f72033c0668a72807b313401bc7611fcd00ae4d28d0b134d008e1ee8fa0803b1f8c9a8400f85a63c6a004c0130bbe06ea003c1b101da04b2000c3410002109400180070f6a15f4657809104ba21747db918f0012003c28381db1a0e0d6c00e802305e20f643ce898325a618d40628c0c80470004212857d000e32bc04887b5231e000c12e885d1f6e00240078507138a2604062810b0a5a07a4226867b0cf2192c9c0401d8fda1fac2d98723041a273c7a6898c801f235c3f687eb0b66083471840098b0e00244d889b312fe21244d74009801226144c188e713010026062860522e230ec4e340078002048c004801d001e206c665802300560ac4003402b82823c5a003c001084a00ec00180ff0a0e001c175802b0b9226144ce8f31138d00ae087899d187625f2011c001261a003e00084250afa002400e8fb7024600ec2838003001e010c01183a90ce201143d0879f005605dc9268211268a16342ca84991822012c370803704d500ae001917700ce00ac03d402380021094001803b004600f2021c001084a050442e9014807b0c048bb93008047000421280230e2626148bb80648047000421280030b9230ec1088b6d264623344c0400f800210940018009003a3edc091803b0bfe00f46d49301001e03a4011403d8002002400e8fb7007a010c011ca93137e008c4f240438002109400181230076141c02185c911fa08442c687190fc6194424c825f0dc1010e03589b2807b00042128003001200747db8123007603a401e920100860504035c9ef133a070c4ec4043a4021e841cb83050002002400e81230076109400185c91f0223f410883d30e323d0c24d807f118900f6283800707360e0c2e4810f06962662011c0231876042c4f781f51339008e446897d1e3a262a00ec1230afa13fc40b8f170f6e408c00e86290c6211940b283d0803b15f41e688170fb2007409184250bfa06247558eea803b13fc03f81bb1a8e236c6cd4009824600ec00080092046000440b8425004615f43ec835b205605043d183cd0eda3edc00181bf048a00744e28f4d130500762838af1000e07fc4c08ed5018a042c05d852d1e2a07cc229801c804715f440b87d925da0e440df400980023edc2be84250006002466580231b524c0401e87a305422bc48c38c7309ad00f642e922d230e3d348b340238afa38942388d43041a296c5e98a570c360c343d98fdb1a710026000857d0012350c0048141024600ec0008425000617fc1e39301001e23ec50c89a911aa0482004c0011f6e048c01d85070afa109400185ff0012008c6d48cc5007a3a9c9b59186807b36a40169301154e003c46a8ee31351008e2be842508e2040420d888715ce296c53e83ab1cba046c5bc400980023edc00484710202194420d8ae7169a1a9c1d58755190636d2004c0011f6e048c01d8425000617fc6d4800918524c0400780e90bf22642007c24705aa35f456c8a1525d60f741ed86b50e7a3ae42cd877b0e023a92004c0011f6e10946d48003230e0024123800f142a21140fa881b1bd62ffc8b3400f86be0004212800305e23edc2988ea10706206c5d98e06801303a44c88a191e6226a2003c025004214b2000cfb7000100161d986e48003003c0008bb50012010c00387b50002003c4df80050af63b3c80e803d136100160118043137e00144d7800913762364003865d0002003c042803b0a0e25fc2b48e991a12203c1d5806b137a18fc72d85270f3a127425082f705f220c2035c7b5162207e41018fe70279010e0038001001e010c4078e98808700040078bb50086001c0008009000a003c042803b0a0e34241ad806b25960bc4004800f010a00ec28380230f3a4cd48b280930c7e07a40fc898e80d71ed4074930900d600ac04189c522c218b2041c2f122d60c643ce81e90c6a18fc33b89a70dda1cf2021c0070f6a00040048005001e021401d85070046273c479804305e227841ae917119260c64063898d0f3a07a42bd863506fa407407489a5233a2b6416a81f1033e0f543a2806b0cee00ac5b74043800e1ed40008009001e021401d85071d9e4512003c023001e021401d800500120004298800700860224407809f0106273c4798a2113c20bc437d81c306ba45c464980a10632269405c80c7017e263431e863b0cbe07dc53786650946066404c8e048107008c00780850076001400480010a62001c0218089101e027c2838637010615dc05082f105ea0e144e988ed190e07a496581f3075201140a7935f18023c2a050c00f010a255c01d409f8a0e285447789cd15ba277c1ae9171192602fc3ce86410c861a7c34388650132163c03a833f17c9026642c85b70b76176c0728ec481130004021800f010a00ec57b879f0f4a0a942d988d3185a0ffc160880d1b1d020e002800f010a00ec2838023010603a45db8990810718dc476889d0f39010e0078bb5000100be3ef8027979e05fc46987d4800f00042988009000a003c042803b004626bc4dd88d9259226e448785070df61ab4476879d190e072c7dc82f908a61154003869f098e086c45485db0e3616ec1da40018012001400780850076141c0118001005e) (ReplayFast.packedGroup 6 0x1e3c33c8d9108fa154a0f8c3231be1072e44b830507fa0d640e581ed058a242469541cb8002225c18283fd0fbe0f041ac80850032193c67681d7002a01fc0c7847b0cf219dc22687a3151a072a0f6c7df047e1d246e68d2b09ce435c824412d8002057455b8897060a0ff41a983591cca0e4c11582570cf211340968b9d03971f9c5d18526825b234c7f381178aa211fc2ab405f87fa0c143ef8085025a017c1fe83050fbe021408b8081058234ac0e58fb1121203dc2a5854d0c9a12cc69841cb80020c1404287df07fa017c08b82c119e60af4650807106b634ac13688250bc2072c5798393013a07868cf87c2839700041ad8903027602720e0c0850b1e00ea08ec00122a628a208bd077050601846f7405f87fa0c143ef8085010e09ec02f40878f02005202fcfb70fbe017c84792c51a5609dc182808507fa047c038808701da045c08e81c10025021e136805f112e1f7c84792c5010e34ac0ec8277060a02141fe811f00e20d6c0e58001060a02141fe811f00e20ebc83d8acb04ca048c24284870131072e000864f258e1d9404e80fd09d21f0c2ac8d5b1a65017e0008305010a0ff408f8071039634ac14381e101f2004c3a7805e83c3076c182808507fa047c038835b01ae1f0c0008085007627dc4618da683b7000451941cb860a02141fe811f00e2064c469801301fa046c08e8d9a802b00541e041c1824605420dfc6790cea1ee46f840b7819602da0dec30507fa065607480db8002301406d880880bb000402e80db21cd064613f83f91ed906264ad81bd02ff1d44009417d810a13fc2bf908f169218c20bcc3d30afe15e41fe89dd13b22d4c4f44177846605343248db282e7021401d4171846a35aa0b7c1d9052105961458270823319443f1827f02321b5c38241538f3a16440e684370d0d054627584df0c55050638f89d8826f0a2483b412382d60f4208fc1df0512363a055c6590155044e03f807d11a1000e0018a3082031c2477240e38cb22f72034c0f1060a378c2ab8477216e375c1ac8ced023e0ccc0a28d84807700ec03440e188da004a06fc08104fe1b9422486e280870bd4343403b8076281402189fb078e0d344ed40cf8d221a5c3208462815f17c494d4033902600cc46987511eb500ce4098fa70065023e7f3828109c900560ae801480d7063c047405f883e2092021c12300be010c057803b140a1afc359899f041a27fa02fc06b01c5010e035803b140a1f04021805f1392038406f4043819e27f40218a0281c301ac01d8a050d6e267c07083c70076017c4e480af13b6281401b8c4b130d00de01b8be281bf01ec4ff40cf80d600ec02f89c9140a04042ae89eb00f6337c4ff405f878e276c06789b5007628141b487c3007628142ae89eb078e276c2b5805f130d033e1e389db007628141b48a03015e044c2ae89eb01be0f6406789ff116e30c2089c3c713b600ec5238a048207074411241018076281403587c281d309fc3258ab8815f00ec50280af13d601ac78640af9ad602bc501806b007628143e0893f14a603a408040af8bc2281c1e389db0b6602bc5b689c881a71e3430d878e815f048c2f08a071ad602bc08985b3060a034c2a681030f261f8c4ff8d0b1401034e01d8a0521920d644cf823b01a5040e0918d6b015e044c2a68549027a04dc13d89fd01ee13fc081412380d6048a09ec305025b0a241e040af815e0ffc1e98b2f140d02be0ca8113078e276c01d8a05211e35ac4af840709ce04b4501804313fa04dc0578bbf133d02be1e380af13b504de01d8a050d7a1abc4cf8c7d13fd010e1e3804313b504b601d8a0502261db403581230d7e3324359899f1d9a27fa091c03b0f822812089c03b140a258c503908f0ea21d7c50189ff0d6601ac3e041099d460bc47ca410388b21232080ca03007628143598cc913fe1924568409b871e026a07fc2f11e8103a64ff8231133d02f61f483ea817720545b08f5107ea1d74009406b81d20d6c01d8a0505fe02f403589fd0f72082c1e1832d13b60da41c089c90ac6261a035c0e90076281407f80e90076281408180e900d602f41ad87fd0176368450140bd807628144cf837f06c101ae01d8a0500d602f44cf406b807603a4502810301d204044fe820b007628141ad82fd0786276c1c0898700d62fe2080c0e906b600ec502865d02121abc66489ff0202272484b8b4b046606448268200820300ec0808a04821300ec5028c6713f5040e4e4810186d20d8207fc98707020d82074c9b5007628141ba8aec808700ec50289eb0086267c1bf8f0c8087038c01d8a0506ea0da41c089b51392261c1058043205d038e01d8a0501c33c344f540df940e3364408802681bb0f5c2ed40dba11e209206ccf890b4d034e35b89fe81231f7c1fe83050e9e42943f8818f0121033e63785230d19017e01d8a05019e1f0402f80d3133e0114075839d13fe4d8435789fc81a700ec50287c1177e24fc35b89fd14061cfc4ff405f80762814078805f0ec60e243fe88a5133e223c35b8c8313fd033e01d8a0506b60dfc1b4899f0ffa2722066c3751e1902ee01d8a050d7227ac01d8fc5140902be01d8a050f7e1f048a6835b06ea0e044e489b5130e1ff42ae89ea81570c2c94540a58c920294200894a814b2bcc20090d881431d34872409f8e821e3a04cc1931eb1024686b8ff106b1))) (q (q (ReplayFast.packedGroup 6 0x27600b8a7f112e021c01987db146a02743d786590cae194436d807707820ff406a409d802e225c51a80870066027405a80d5948e27345f989ce816b005c44b8a3500661d0c042803b0d820c1469583fd0b5216cc05a87c306b60d4c06b8da713de2fcc19a40b587fa0c1484280d4813b005c44b8a35010e1d0c3ed80850076196c351845d013a30d48248809032616cc05a830501ab2f141a940b5946a349445a409d8e862e1a00bc0010066286c04e80170c6a18dc51180d50e86225c05a40d5800200cc50d8743010a027400b8637144618d454a80a982322ddc009409d810a141c01d4017800229fc3a1879d002e0274051cd2b074e234a00bc00100661bb444b8087010a1e74177803b1422286c53f814f0e861b044fb88c300e2163c09880a3015234ac1fe8d8f1f6e1b6c4e080b5144631ac4d580170c0e14e425b845f0989005e0008559002e2e7205ac001118627dc042803b0d4611745198d24815300043ce809d86622752043c001010e0ca44f34087810e0ca401989df0ace2fcc4f086511072021c19480850e8600ec4ec8d1321d9021e44b832913b901ae022857f1f81019e2bf90908067225c3ed864b0e861c243708499010a00ec3f3803300d6021c03387b91746027458a8808813b28d41fe8d8280cf019c1d98e690fb61d0c384864b0dc2021499984e3210d021e3a187090fb6038c32586e1010a0fb44098fbf07862eec7648df10cf901ae3a187db00ce2a5c0358066806700043ed87431422027401989e7010e264c0d287090c961b84054878f00021d0c32587db0066279c03382b5051e234c173880902020f4c4e08373082102a600089930cba021401d84d9095e01445f38fc3209d02763ed864b0e861c24048c6e1093201c2043c7db0c961d0c38486e10932019c0388085006615e404384d91f5612bc99980511d8219e43dc8926810f15e43c782b5051e0b9c0228495092e11b499940718002021401d89f70a1a230c2c6406b84fe234a033c7090e39005e1c9804505350056000805f002a1eec182808507fa005c3ef8067026e047c03883270029019e00b801507fa1f7c042813d057a01c41938001002a017c3dd40178002017c18283fd06a6005419387ba802b017c1fe83050fbe021400a807d00ce0d647c282bd0476005c1e04067802a017c1fe83050fbe021409e82bd058209ec0388d2b06b601ac85980f10bc2021c7e78a8700cd021e000805f002a02143ef83fd027a09ec15e830500d642cc66282c11a56178407885b304da28a45878a2313262844366871b145a2ca462e89e680d7000400a80850fbe0ff409e82c11a5609ec13683051212225c03587b3010e27dc7db89c1013a194c92b8c3b1325021e0008015010a1f7c1fe813d057a01c41ad808707260782043c7df002a02141fe813d058234ac4848897057a01c41ad813a80d702143ef83fd027a0b04695890900d6186430d82bd00e209ec059843d08863b1c08d848e80d701f404083fd060a1f7c0428cf3206a0b0409e4015802a01ac67982870326423c37e406b860a02141fe80150fbe04dc08f8071010e07943d9806b01520e247638d2b016a024400940b5808e01fc27484df01fa151424a40a980020c1404283fd002a1f7c09b811f00e2107c04381e50f6601ac1d780f10a4101ae1fe8c0f07263b1c1438d2b070e0c14042811f17421f7c04381e503b209dc0c2812300d6024607c852080d7000488d80fd0a8a1d3c0a88824802b017c1fe83050fbe02141ac8015046608ac83b806b031a005e355815d002d01ae3ef830507fa017c1a983871c2e0d64115937d04b2225c03590d711a6024406a85f680d7385c44b830507fa0d4c1c9835904660d6c02f832f1a561c643a7801302da01ac033c7c30f82358c357806680d70004042803b0fce28a450d8b0f1446279c508899320aa069420882ad0e5e0a3200ac30507fa0d6402f87df010a01ac38880a903be00541e0818f1a561dfc14340a980be01ac3888ef5060a0ff41ac823f1c0248aa035c001060a0ff41a9835b06b2017c3ef806b0f66078c83b823f0ca61a7430b80a91a56412484788d309ba02d471180db226a41d45ce8213022b00045148a1b1356497c4e040b59c023e62035c001060a0ff41a9835b00be01ac7e78a291436288c4d586b124be4aba035c30507fa1f7c67690771fce02d421e923500020ff4676830506a60d6c02f87df010a018400b806b1a561c643a481151bbe41d42c280471e0104560008e230f82047206ac4dd0f1d017e18283fd00be0d643ef80d503be0af41dd907681ab045c9258117060a0ff43ef83c102ba017c1a98359010a035473282330726385c1158257031a036c33c8017002613ac274844d016a155c00087e71746467c29340d5822e0c141fe87df078204c402f8359022a0354096818d1b6a34ac2d987e717460702096c30507fa017c1ac80d50fbe0f046768649047606fc0098459028903561fe83050fbe021403f8081002a08fc3ae864901aa34aa08ac30507fa1f7c1e08359010a045400a812d01023b4411f4115860a1f7c0c68115152904b6000830507fa0d4c1ac87df1b6a40d4695841f0e19045e18283fd0fbe0f040ae805f06b22adc09681cb03e207b446981d70cf2022c08b41f180be04b40ae8ab7060a0ff41a983591f0a0b1415b8fe703e2) (ReplayFast.packedGroup 6 0x2d605a81da804300842514139827e04e2150c36d09190096012883a853715fc2884297804a20c214ac3ef19ed0246183809081373a1c04d429390261a22114c07d04510a463a58e0e807f193c01f428f8ae21da2146c6511a9508563f1821485171ee426042898ae20a82141c74921c9041e08381168503193c46342779e7a040211bc7db046d09ce726812081f703ec08e4271a352000a137cd89024109a652180a884cf442c096425f88b23b0212ec211060a08446d289b106f6260c117804506b60d4415c8268829b26c41bd898302b63694108835b000f01142bf8007029909663a68222829b08cc022814c82b73694108835b009a0dd41bd898302b6278412c824b808a092a12cc2111b4a01341ba815b13c208cc1bd898306b6088c3a6823f87f6419a043c087002905e62d1803a82b73694108804d06ea0dec4c1803d04b2056c0268da504220dd41bd898306b601fc0228e7502f22c720adc15b1b4a084411783b706b608fc58e415b809a0dd46d2821106f6260c1ad815b1ef209741ab825f07f6004a12fc35b04223694026837506f6260c12e8357008a01fc0bc8e7484bb00f412cca3501ae108461389d882b700f451a8a4513c901366d2821106b626c41c0897f04be28d44d9825d04b201140a6804d14861efa0a6c14d20e2092c0ad8bec84cb238c678425f93620e044bf8da5007a084212ec5310422369411989b1070225fc02689bf252228d4522425984220dd41c0897f01da0d6c1ab823f87f6084210fc5ab007501364d88011000a46a4026857f0af208fa026c011000a46a44d88da5042201344db803d081626ca026c011000a46a41088da51ef201141ad8085000e13fc69f821f1366395c644846709c2139c0268ab307a634747c093070075092e119814d1752099c7ab8cf0848f087c1088231a11e34aa026c7e3042204fc1ad8d6f24ae013210fc2111b4a26c41c0897f06b601142bf8007114e395a0acc01113620e044bf821106b6453c20280ed1639021607887611fce2f8c7af8d6b045e4d5c10f82bf058e1ebc3d5813f08821baa008c9b1070225fc6d2821106b600440ac87611fce2f8c5a38d6a802308440428011007626dc10880151c5646a20acc011042208c4042c01525bd00464de9291010a056400891a8846326cc108803b11fa00544e1417d9ef220440be4011937e3d94008415993620e044bf8da504220d6c04291a9046208fc0228d3f09fe15fc7e085d909c213a464491590b460564315423f9366102c4db4231967200f2111c23321ca2d5c110c7af2119087e078839306a9086e326864f01ed084e0789356816f4a6c05b40018002390a108c0011dd9082e000853e8403000471141ff8002230a0fec00110590126000804883f3000430041f1800236da0f6c001066d07960008ec283c700045f341e180020eb20efc001161d076600092768397000496a41c1800241e20dfc00123f5064e0008a3883230004891418d8002467a0c2c001119505760008e9282a300046b4413d80020eba09bc001103d04b600089aa82430004508411f800223fa08ec00113cd04660008a28822f00044ea4101800228b207ec0011041038e00087ba81bf000441240d5800227da054c00113810276000899280ef000451140738002286a02ac001146d013e000804f00aa00145f38559000610243f180770002284401d85b91f9a1fb44ea83d3060a1d8c03989c080ef000400280030a2e02746f1807723f6327a04ec5b31df648249a287ed04fe052c18683d31aed0156000804f1422001400180550b6616e401d809d0e3240ec604909e813b000400284091422013c02a80030b7200ec2d98076812303e45b940778a2e3edc03b87e10cb2038c10a805920d901de2548fd902450156000800500061b043b68b6d20061fa43f682b313aa0f4c1828e1300de176c44088bb0e7601dc02a8273000223fc30481a5132637cc81e87630a4e26ac4e081d50f0501de159900304de181a027c001142200140018a3313ee230c00b4033a0060acc2cd40178a0a18240d2819f164614a429e8e4716da0acc41a400580021b043a18033112e021c00b809d000a28cc03b804f13ee3f24048404f8fce2e8c042803b000228cc0278a09012f2fcc505404f809e36f42da8bf313e1013e5c18607009e2144877858d113e37cc2168de6812300045198085007628444fb88c30002181c62e84ef13260114248845d1e0901de0008a330fce2e8c04287db007602a447f8a111436288c4618091135601dc73b86b10242248c2a0885501c6025c00088c314222cb462e80c88153000451985150f7d02463ed8657012101de2c684b70c0d00167db8001000a02a404e8897010e10240198eed00ee1f0a05ac001007a2f9a054c001013a00cc042803b14363edc00280011382288c31b89d501470bc44ab4005800a1d0c695819111a5001600b87430fb6021406f87db0e86234c4048017186a001400b808708121d0c26c878f053223c204ec0170e860c2432880851f561a8a03bc5671412272c5e88a0a804f197c76c401794fe021c01987430fb6021400b809d152a009c05187850152035407e8c35002602d46b7827f0f5e195c03b83c081fb2a542f9855908da17c489740b58ab21d0c54a87db010a30d4009880904fe0ce4375844108761232054c6510151)) (q (ReplayFast.packedGroup 6 0x63c28185070572075418687b303d602f4105814905ee084e437821e84170c3415c80130c220b8c12f41d58562246c17b81ce831f01cc0cf8121031e16e415e8bb70ac202720e4c7191d29067e06a81ff0a0a063e3ce86c30fd103f607e8230831708cc3b340fd878e03f2086c79f0f4a185c83b84770316063c2ab40fd8182068c03986ed14e202a4324811d01fa2d5c08b86a5042e318a07ec07314e202a43f387190e9a1d2c1a2811d024208cc18281d920ce0d6404e80d7021903463248bfc81831f9c01981a30242046408f86ed00ee00040ea81c9023a0cac07e82310df21bdc06082a305ba1e543c684ef058e1fa43f585c3037e067c10981e30c1d030609087e70002046403b832b00e6082c17c82b90fd60f4c0df8305207a41dc04e81e301a240bc06042f980e604743f381a5209e3c0c3f5809d0ec206fa166c2e102c1072601981d50416046403b832b057a0f0c05482b9000204840e48117060a0f9c1c68353168e303c07c80f7061241dc00982fb043b050c2d8803a839318fc08f8fa1190234a41ef85650b36176c45488c9018e37fc3ce831f0f06072425d420b823201dc166812083ab01dc08c8033034601cc090812d03aa0cac10581eb043a0b362dc8d0a83d7413c37c86f702ba0c6418d81eb1bfe008210ec2bd05720c14526916f0c9a086c0a58d4d05fa0b3418481d92199082e09687e7022e06fc10e82f883ab04b408c8077000200cc0d1807304163d24685832f081204842e285c303aa20f47d041d58a16047c09085c30a121714249832b03aa0ab43f541d5966616cc28382b90a12142c281811f08ba10cc850889911721a7c0ea80a8865707fc685420b80ee082c08b803306560f7c1f081190242047c1e180a91bf62324640859a865704b403b8117043a0cf4105c3c304150be608b811d065a0cf20d2c64f19a905961568164818304740d2811f01520dcc3048411063617142e183db0182211a019c033013a0f1c7db80a902423c0c08e403380660cac19b811705e20be219bc1db0192233c054432b8dda068c03980330ab2076c120800300020cac3d1904f05e21fa419b81168657000c37681a300e600cc2ac81db048200041958ca3015f3f9c6f18551175a02ba19bc5b3066d0cae37681a300e6193c82981a300e61bb4019855903b6090403b81190c9e000c1778677040e02a4178811701e24b841ac42418c921c3c2388d430481097e0a583c080670cac0018033078e04743cd81a30242046408f86ed04621be437b834105e60bd4727900304be384c1ed844e8683000c03981190152413c1a0807700020d0c1a2c1bf0fd50d0e9708762868337dc103870e8657032417ccfb7015103261788015022d00ce0ff80d5078e04740908119023e1be437b8e771192150c42b803305e2045c00b8015000500ce73b81050066045c17c80c9065500ce08c801500061034399803286770bc408b43398da6126401d425f861e3e8412f8076866f15646f181da866b0af403480f122fe0c2212fc11d023e1fac59387190e6a067c12f433184a6078a184c2f7059a004a13fc377013909960548117042231ba0d1c65d03bd067e0d1819f108d097e208822381520d6c0c9815d044604b20e0c1c10029091e3dc8df684630464378810083831bb40bb87db0ca21d4c371827f0dda0c243a980050fb608c467980df03822d8c4698be084631d4c118417782ee0f1c02f8331137d05de0bb804d08d60f1c02681770ca61a9c119821100be26fc0548247149626e43af87c30ab2097c28c818c848f01340bb86530d4605dc235804c80bf013402f8fd1136d05de02f89b702ee225c4df4177848e26e4132804d078e26c405481771e1a312c4d980eb12fd017654e805c82ef0d6c0bb821084cb02a41e38265132d0cc64cb80a904cb369449f4247866201341e380a906b608446d2813f04c905662388c030cfd017e1e380a90bfe056c70880a8809b02a41e3805f06b608440268da5168e091a02fc05f1372056400289bf0663292c0544159815226ec02f89b90d5e05643e041bd949626fa0acc3c7002202a202fc159000a0f1c4d880a900be26bc44b8331148d05661e389bf02b20cd44de415981520f1c4df89bb02b2084452941598fbe02a41e389bf137606f40ac8a52866b02a44dd86c10022294a198c9b70ace02a2196ca3d022e0d9409640a1911e0282192c655047236ca12ec777097e1dea0a6c9b102b608446d2837b130609740a689d902fb3de4193414d82b608446d2814d13620dec4c1825d064a0d6c29880451a7e15fc27f8fc109d2119c6bf8c8902fa27a4196853101f639c2196c98309fe15fc2e48063065306d4168862a864b117469f425d93620dec4c18da5042205340ad825d064a2764193cd6b006d0c9629889e113ca1acc07d87be80af16d402b427184e229da129ce1904a50076030801c8617161c2fe43078b0e16ba180c58709690bfe2c384ae8077168401d42fd8b4a00ea0a5c14b00750bee253803a8287050c01d4149829200ea17bc5ed00750bae2ee803a85d3176401d42db8bae00ea168c5ad00750b3e255803a859b17a401d42c3895a00ea15fc51f00750af628b803a85731f9401d42b38fc200ea158c653003211dc6e740ff86c603fa041c70901050aa63cc88a2854b19b4332425381d6094a05bcfe7016d) (ReplayFast.packedGroup 6 0x154c10d8d0501ed008e01680330162020402880230ae220446398a9f031213f4124402380f6000c0008033005a0f1c058808100a2046437c806700ee047404c80ad0046091c5994023857200ec24c863f01661b4c44082ab004601ba056c119005a0f1c08e80b100f601dc04081df0dda00cc028806717c602740018001013202b2059cee705720ce2056c4c30cba04643f587e907a6134c18282b9166600ec10b8cc306b219e410d81e90f66042c827409997c6027404c857118e603842a740998006047431f811f054607942e785cd0342166c59988c908ba030c30e854e80cf01dc08c85b30bc2342c0014051817a000c03d80510b66067c08c405180f60464019802d078e02c404081df023a019c408800300020144001812d01aa01dc31f84ff015a117415084591f42000c37c809911fa071404540ad80ee03540018b3304323e8437c863f0133000c1ee88fd03ca0ae42e8803b02ca4902028c0030dda035447e82b9007602640d280510115026615c82fd029200ec182809901160bec0ec8d9481331e84182822b0406079c1df866e80cf01ec3768033005a0f1c058801509fe3f74317862901e6019a045c2b902960bf2040c1df021a1bb4019802d078e02c403d84fd0102026400180010f461eb408e86770cea07a421e808b016608140d2820705ce02a43c784eb00c6042c04e857f2575022e3d187ad0cee020404c80030f62044404580ad03ae035412b82bf06a60f4c7c041118132000c3d88c0906b1043603d8033005a0f1c376810d002607643d887a90f461eb433b816f0f020a740e88162821b0fe43d887a30f5a13fc33a843d021a1e3c15a82b706b20d4405982410afe03c408d8fc0821b1ec416082c506b20d4405982410afe03c408d815481831ec47f3827b232a08d474780f1048102663d4881104c207741248c1480f7077c05883c7005a00cc376807b1bee19e43cf87a30f4a0054001811100fa0fec06080991806043483b80d502d6052204cc47d0d420d6423f8098818319245ab8dcd24e2030203dc1df005a04443768033005a0f1c0ef80b1027201ec06a829d00fa05bc0b1830f1966081c0e081ad057d058e03f83d1060a07648a541398f3e1bd414e8649027210e452786a71f6e083a09cc29d0f3e1bd408887ab0f5213fc1b3806302c604e41038c03034a0c9423f8481027a026409341d186460d4a088c64901e902c605881df0222020403f874b21b104460198119078e02c40e88077000600040ea86210c4a046403b863f03a2000c00086f9078e00cc05884fd0986047401685ff060a07ac0c782b9079202a40f287eb07a60f7453d823b07b617540888c3b013908ee2618081023a047c3768dab24e217542cd878f0a0a232427480c71ff612320f5c4c30a0e1e747db8003023a02a417a82f303ca1fac2e783db02ca012425086d283ab000c37681d501aa351447e8299031d075600184c30bfe07542988003023a07943f5802307b617520eac4c3023e04746b38fa107b6166c464814f060d074601980b10dda20443a78fdc82bf0c0427640b1806602c42d9815f0bc2178c001802d0232077c0e7819f9a1601da0afc0b1005a00cc0af819f211e1d240ef823b21c9067e019802d016216cc0cf80d5035b000c0b5c16b0231057e01980b10c2618542d9802d02be067e0b9818f035a000a0afc6ed017a0c2c079878a816300b401980b1033d018603083068163057c0ef80d5006604640b5818f005a04640b581ad0ba2174c282811f0dda0c140ec82b91dd2052400982a30b36232414e8fb70152031c05841ad8fce0c140ec82b91dd20524009827505b2079438c800104760b220b5c5050b921b1447e415f83be00b41e3811d0066046437681d5031e057c00981cf0546074403b800300020c140ec81ad01e2086c04e81eb02d6047c11e824788ba15c42a74241850200fc09e416b80263f9c13d91cd02d60a0490e423d8c7e2ccc3f481a18df217342e7806f0b3622044648ee7018606840ab858b0da507ae16282b703d6188c3c741eb858a3f720d6c359046a0b1415b8fe70aa2188430f879082bf00b407c80330dda0f1c0f581ad02be07640cb41eb83aa0c1c0c741d580c22e945f1809d023a0a747db80a9018a0dcc18d879b016302c429641cf8c92073a0e8c24906dd067e0018811050d063e168806282ab12542748fc0805b0f1c01640fd89fa0ba4317402d83be045c7db8211005a05cc08c80030cba02a4178811d023e1be437b8c6322e237fc0e880c7106500b61e3819f025a03f400181190de600b42838117023e1bb408e81bf065a45a4827818f00021bd422681d5119210440aa852c83ab1cd4126419f81fa000c0168507022e0464376819f00021b0c538936b0151068e1e3811c833f03f41e3818f868a000a07ec231017b225c019c119017a000c0b980fd006601dc31f895681fb02f400181730066068c03986ed031e1ee482780fd0462141c3a484151026088c18c81e90b2d063e0d180730c9202f400186ed031e08c46fb82830e9219d46e6847d054e1e3c12a820e831f068c03980bd00061bb418781c1046229c4324824705061d2433a8207047a37342cc80c188fa1e3a05ec1a300e602f405480c10462192414583ca81fb15640f1824103b502f611880c1034601cc3248119006603f4096819f16ee)))) (q (q (ReplayFast.packedGroup 6 0x2a403b863705e6047c29b8806805f007c0738173000a141c662802f0f3a005456e402f803e039c0028cc502e6141c0bb802f0a2a1abc14989e10f3a2e0c178856b0aba092c4e7402f81ce204401a802f02ee07540c6403582ee314c5c1803513060a4c14387c4806b00d43e2413f828629fc0cf40e7827e007c07384ff03a6145410c8571049e15ac11e898a8523148c8b8424f843215c400f80e7027e074c28a84ff142a08f459d4219803e039c09f81d30a2a13fc50a8219047715fc02c421993de157459d41d38f7e15ac0ea898a836f0af416d857109fe498431582fd103a498a09fc01f027e06dc10c86af0d7a074a10cc0e7027e075601a87c083a715fc27f823d134906de073813f006a15fc27f801f0f82145402cc0451a7e3c6424b846708b500d60d68067006a01641e7413f81ce007c09f81b7144a26543578cac836f15c40db86af1d5e26320dbc4ff0f82053414383cf1b861c643f485b300b2108a0a0cbf3144904fe0c687bf0d5e26344f8837b1ab1039e00f823b01ce04fc04087c0827f15c411d89c3027e03c41638141054e079c3e0414184764b2471989570f821fac177801107a6394209fc97f0ad603f611d87be81cf3f144d9401f9fa206dc14580e7015201cc0db80d50a0a007c2ac84ff01fa045c09f8219022e04b40a08c6501f505063a084ff103a00d402c878a827f0bc407fc1f10f3903f607380d5003e141400186810eda038c07e86c10ca21d0407f8a810b92254c0b687ce81fb039c0548073036e0aac09681f5004607c40a0866b0a4a30da00fc1d301ce035400180a900e606dc071813f01fa020400f812c81fb13fc16f401f822e0354001811f003e319408e401f83ea0bc43a0810501fa33ec71c82cb1bfa1fbc41b801f049e2cc469341d381ce02a40db81d5010205061ad81d3025a05040ae41d581ce07c408c8023015201cc0db80d50a0a0754155829083ab035428281d505234dac08b41d581aa04b40018141023a07d42828a831b563b54591866b063a114c0244141903a00d404d80590521039e7e881b705160b742ae81d50562039c3a089ef190a26747888dc3020e0504178852306321e7432f87c085bf15fc10c413f8e82194407f8efd0d4503fe15987410ca21a8c75b846b047204fc15f8a8a81cf06dc0ea82dd051615742ac85ff13de27e47048c85133a011417680e701f60aac08382f11b1a03fc1ec895710810b760ea82b10f850b1e16d82bd0aa10ac60d6808104b2019a155c39303a507560db81d50aba26cc145cc8304a61d3465f41d5836e26e43e18bef06b6265c04081d38562001a0dbc1b703a615647b841d3836e11c42b884ff03ba34e42838c9483830b6c0ea41b78556020416380a90516045a07ec2b3103a1d0432884ff19f6074c16f8063031e06dc7be80fd03810b1e155808105690aae15582c7059f02a404e8c3b01a90b2601c8dd2858f06340a687c28557063415580a9013a2ee406a4259903a0b941c681b304b10aae15882aa856b06343e142ab831a0aaa158c81d05ca08cc095838d1b8606cc34d918285570a1c3e142a7871e0252150c63d0ccd0a7e06a850d03b614a2145c09d05e22eca0d9c1b307e2109a12fc7a30ae20a2a048c67f0122097a14ec2bd1d1104464c48c53136d02460488cea81c303c414e811112f6038214ec7610af23f9c52a403b857a0c2401d82fd0292004a145cc730512004a143d25104cd09f6075898a811f2f0404782fe80cb09f403285548507141c090811701aa07fc7898c190a720274277845d008a3f8a140c575013909ee9638a9484eb159c4e542738ace2832130c0030b7206fc3f6425f88e2301c33f417f82fe182212ac9dd141e282c139914d148a093412a89ca84af159c4ee4255816a2682126c37f0edd092e4f8817d131909261ad814d1b4a41c40768258848f2d5c119874d06b2419c06b818d1ec5090639986e8847b011469f8f2f092d08ee77c89b8843301143198d3e842b052417582fc841f0b6c01b4207937e3abc4c84203860a40f41fc832683d711c46018c3c810b04741b9815d013a021409641e7829a02146d241df863a1dd20eec2bd05b6153a0ebc4f9092904e62b88055040211c4328813914ae397a0c9c11d06e6064c0ae809d035e04b20eac2bd14d10746282811d0f3a0bc408b81af013a03141b98ef1038b198419040d9964e316c6b380d918c507061758012831719247668d19058e062a045c2bf0115010e1798042833f067c0a4903a829b05341c09286835f0e4c12541ad86ea05320d2c0d70362049a04cc2fb013103761ea80dc80770b3c01d41a19c3a153a0cfc143033e35cc0a5419f85660b0c32b86e0822306bc088419d8a263aa4343416f8aea05ba058c203045a02aa00ec7e3059e00745e080b083131cac0ce417f9fd234a43f487290ead05c610a806282df35ac2e0416b8fd2307c303416390ce03520aac0451ffa0a7c13541398bbe11e4146854f045a3f9a08dc5c90a1a1fa42c6871909321f8c6a0411181de15e45ba410d8ebe2bca02dc04500b5030e02284f90afe34dc6cd8d22817b07fc3f640b390260b947df8d4502fd02c60c782bf015b0b3c04cc2e9007502061e3821080f71ad4359812c80cf0c3c1bc826680a3046408081ff1825008e01182308067154c1ac855502e23f9a016c1a51fce) (q (ReplayFast.packedGroup 6 0x2a408f840900ce0804014811705e234a47f48dfb005e03ac04e81e3018a2ffc70981f70ee500be09081ff03b601640bf4029800604ac018865100a100960fa82a10049007e00f808106b6001c054800d00520804119893b032500a600f808100520104013c0270053001c00681930151009e003808100e6038c013802901020d6c054812d24be0ae449d830502322a2c11c82be804f001c039800d010200a4001808106b60404054811f025a043c1bb8b590b92027407880d4803f001c039800d0152007c0b98027040207b405d811d016602740d780eb022e0354049865f03a1009e00380730152003408086fb003e05cc07385070d02047c76a802f10f2009c39886510ea604740e1812d16ae045c13282f10762031c05f8957044e1fbc31d8ea3097a1a1c06e886502f5009e0f880c90f39007e00680070202007c0a88201000602a4039808701b2070406a802703a1036608e80030d0204042838ed5016602740d78117037e0362059c507018a042c330852c810f01cc0808201023e021c0e080d50a0a2c84014811705e23dac7f4879d0bb6197c0ef4087840200a408b82f112ae18d40f881390236035200fc007000601cc00681010df602a408f8067023a3b6c0f781f7005e316c62a801e805f1e0c01780c71bf614b417a84530d3d00be29d82a508aa00ba033c007000601cc00681010df602a408f80e70036045c1788f6b1fd237ec00f853b054a1154285802f817e14b200dc00700e602a4006801b020100960fa8df5063a009200fc5db0312132c68f401b80523c740964007801a006c02a800724de003400d8055000e021c059815b0102019c63387bf022203840ed401b800e006c50489b90ace2e0c4ef801f005d006e0068007010e006c00f815a80370034003808700361f0a059ca4b1c22283a00dc1e303b6159c075801a810f26dc94489be800f00341e38007137206b404380550f81021e4ef87c1170608042b5855d010d001e00683c7000e0154059809702ed02ce02a80971b51001e00683c7000e06b404b82010d72279405981af01d622f2059c6b904ee1f0a04bc1ad0f81001e1e3809706b602040a680071b49025e00681bc810f09f44f7401f810200a4033400d803e003405483c7023a013c0f88087011305cc0648956810f007c08e800d024202a4781809d009e046401180730006021c03b800118d64ca41a2812d007a0352043c01f001a02a408e81211e06027404481db010e056419d4089823a048400b825302b2098415e4017800604840ff801701a9021e19888390a0603fa02cc12103fe3c2406a401f803e0204006815b06b6016450489b90302019c1bd82e501fa262c50a8b010112021c50e8813035602ca043c9ef141243ec63387e90d0637f202cc00d003e056c204808100b2019c0a08087012d05060f18b0103b5025e006801f06b6056c040805900ce03f40a0801f06b600340ad808100b2019c07e837b012e038459d898c812f007c006805902b60204033837b06b603f404b8bf305ca2634884808902d50606189859c81fb08840954059936e159c07e805f138602040ad8181060a01620c0c08102b200c41434059936e159c0ad808113662fbc5ef899701ae42ba00fc00d003e00be7088a08803f003438a83c70f86159c12b81db03c632144d080eb016a282c13a863705e205548b8401b990a2682006c4ff003602040068559005e007c05483c7023a05741b9812d00b2027200dc01f005e01cc00d80a9000a03240b985071e9e01da00dc01f001a00bc03980770c6e006c054831b02ab148c3ce414f85ca370c40e838d0366098c117822b1b6a35ac7f38e848037003400f802f015201cc00d814f0a4a07120a7c02f003e01dc039800d00361ac409680a905e2045c3cd84ff0ab2053c02cc20300b1053e05482d70139006e05482f505e613fc2ac80770c6e047c2ff8181089a114c30688b3033e006c082856f0a62053c08e8ee302aa04b20a7c2f1022e0f9c444812d03ea199a00dc077033e047c2298043110a0bd43b6818d013a2afc0fa81f703e6053c00d811c829f0bc408b844d05ea0bbc0fa81f3025a053c1e78dc3052a0a3c53f876a833f14943318320830302a40c0879b0a59060618a8668806b02741b981a2801b225c00f802f00ee02a4039800d06b6020401a8f4f0a06141428380d50ae20b6c63981dd058e378c234846d013a03dc00983731d1e0fbc08e415585363c6201ac79b062614a2006c02f00e602a40cf800d03ee0c62006c19f005e007c039800d0069022617283a302a9003603b86b1025a000c31b80a903a61e74283800d063604742838531000617fc062809d02fa045c0df8f6b01122102006c2db103a0f3c6e1926724c21bb438c809d031e03143f5870b02321fa45558739001a0604267816483a701dc31b81ca833f00bc00f807700e600d4358812d09fe18dc054819f0e0e07dc3358321089a031404e857f1a1d067e01780a905e2045c17a82f30f36007c03b8073006a1ac409681d3004a067c0be8e910139067e0cf81d38f36393a0cfc2f505e61e6c0968073004a14ac27f80c50476027201ac07700e600d4054819f0c6e14dc0548dfb023e3d3c28585090a821a1c0f78318806b02a40398035033f1c1c073c1f71db500d603980a90f360bcc01a845308aa0084294403580e6) (ReplayFast.packedGroup 6 0x241e389b1003a4b7c015803f989625fa015c03b02fa179a004c03b000e0f1c005802b005a0024019cf670f821adc4be402d93c226342b58b828013007412285710a0e3d9c4c1898f0e5a1a343f5898107a60f6c1ee800901823ae468585a70b6621ec2a7845d1d3e2cca004c57109fe004c6b5800904be11b4147802d08b21dfc0af401d8ae213fc32587090fc6007481d884b0dc21e3c00984e104b61252015c03b0ae2001c1e3800b007e00ac4f089a50a0e45a44e7830501e2229400983f9018200cc1ac8de308d20b1411a82b70b66034c2c78ab7026202da015c0070076002c1e3803f0ae2141c3e086b713361a344cc830501e2229400983f901820d646f182c50b6603a4015403f820a13fc298824502fa34fc22e846d00260a8c01f804f143e27848ea89cf05e245c420887eb017e0cfc120404f8f86141c02780510d1a18fc3ce8b3305e63ae46b38224809f141c0a389e2807f1c24425401d89fe192c384903b0cee3f743c7879f05120aec009400b8076001c00e804f0152000c15c81c1078e01ac01f80d5023a027403f8149187e045c18281d91dd2063c005404f800e007401d806b03820ad2005c14905d60ae4324801f02f20afc223886f0e1202c4005403f80d61d341e3864909fe013c01f818f02c20b641709270809f29d4039403f89fe013c0238125007d013e02782b9209a0ba404c822d011501ae03581b102920bac03f82b909fe15fc48283290c562adc0c78299013e12c410f87a3040a0afa039c611057d01ae27f857f120a00fe3248a75007d016669f846f009f0344009403f8c920284105401d8076001c15c803f0152000c03b83c7023a013c06a85050d1a045c182801d0232008c000863f03960bcc39c8c6d1c6a1fac0b2826d07a60a141e0814307a1007618282b90c961c2409f801d00e207640098ee923a6063c15f801e809f00fc1e3811d00ee000c01d85ff000e14c402c81190046000431f8c550fd61fa436583db009d00fe01f8a25078e3c9c4f489c30076001c16d82bd0f863abc1268559132a26b427f829d065234fc55b846d00c60b84104878f03c20b140b7403f807e1f3401f803b000e0b6c1e389b100b238cc625897f053a179a01fc03b000e00fc03987c300de1564035818c810f3c344ec406b89fe019c69f82e909d20ca41668062807f0f1c01d80070cba00fc4f082db1d5e263414e805b8036273a01fc00700760f1c0358531057217fc27f87c10f863abc35b808700b606dc4c7897d05a2063c39687eb0fd22adc170820907a60f641ed83dd0baa1e3c33c8981098603cc6da876b058211641828359007e03da02dc57109fe0af416d82b9053a0ca4028872d0fd60f6402d899880a301444e840878ae213fc15e82db0572260c4cd832900b734fc02d846d08d2330c031821f041205240a580130c9e08a2035c03b000e016403580739e1a27c2035c03b000e0164035806e80e31d1c79d406f8f823c3435b899c80d71c2400e82b500cf13fc0354059827e192c15c82db057a0bf410f82d1031e0b0c0b88279061a40ec3c08b3c809f133c2ea403b800e013c02c8003024200ec2dc83c7023a005c0e481e48077016400180a9009e1a04003865d078e047400d81170076005a02cc007009e1a0432e83c700b226dc50989dd1706076c0f181590036272a02cc04f000e016400680670f8500ee15e86490076073c17b806e80b30164027406f8572052408980190425019e2f5808d1d2901663e181db03c60af4129404f80b2000c0908077078e047402781190046000431f8e2b0fd20ae42d981ff0d960af424c806680b30f1c02c8e111416277412689a0807704fc01d405980b202a40018121078e04740278f03000202743f587e907a606fc18181fe80cf087410f405980b238445094059878e384450589b70f86277405a89cb00a30a44346403b857229646a6803a80630f9c01884731611010615980ac80630c1470b82951f7500be1fe913117b500a60e382270d9e21f424f806e804f05d4200805c804b0acc3288233149a00941468ceb00260fe47a14025860a052407c82f707f6061c0cb401f8572085200dc3d90211002e328874100161b8a006ca350f85002e27f8cf8800f0034003807301520404005819100aa006c040835b02e601cc03b86370df623b46358311062e04b40e58f9d003e04741b9809d03fa00dc01e401f8ab20fcc0708c0f02ce078c7f384690789006e080817300ee18dc37d80a9190e114c4768c6b03de20a4096801f0036047409a831b05ea131c4138049033604cc0ab401f8146045a00dc3ed02e63e742ac838d002a2d1c121829f03c6234c5be400b800e01cc00681010df602a408f8681003e048400d835b0102064c01281730a0e4cd404e800b025a080408a81f51bea024433381ff03b6035471c842e804b001c006801f0152006c0c98081004e00a4100401b800e01cc0068101003e0484054802f02e64cd404e801b023a070c09680eb035e076c141401b800e007c0908073001a0404054802f02e64cd404e811f0812006c08b82f1004a080407581ff01aa01c40368162804b045c1788dfb013a1bec090811f01ce009409680eb03fe069c06a402f800e01cc0068101003e0484054802f023a3c0c0e1809d025a03ac00bc1db002d00be003800300e60034080801f0242))) (q (q (ReplayFast.packedGroup 6 0x2c0268011006600d6000800b009a00d4018c25117050046005804d078e06b4018803b005a0044004403b8062002c0268035878e06b45294031801601341e381ad000228847b3899110be004601e85e1006d003e1e3800b009a06b400089e114a62792005c001078e0044080807700061c8c1a280110006000408080770e4606441e3811d015200d4005835b02ba0dcc096809d03da01142bf87eb07a60c1453d812f036a018c1048b7a801700440018001020201dc3918ea103220f1c08e80a9023e00d42ff8137060a002c06a88fd057200c435a807b18b61e243f58b21001e0f4c2cd8a7b10d222ac01d8053187602740d48045072615fc20b812f059606d4571826a807713d401d870305a61de201dc8530a7637ec063852e8063004406a80030002040403b8723078e0474054811f1532316c3c48b210b4e010c0e5831b0c8602fc343400f98b61e2459085da80170c1400081010e460f1c08e80a90fd21fac62a85b307a6002c03d903d0ae20274027810b037607a427c8013018243242a7821b08d2473407b400b80020f1c08087230fd2047462d8531065e02a408f800f0016141c75c85db0b4e00c429d8dfb018e1e6402192b70a5900c62d3889b0e02308408180ce801714c42ff800b0baa027458187991925004600083c70076004402c805f00b200441e382110062001c32e904300b5017e1e3821114a6278202cc011078e08440188001144227944e9868d22e2148c3e1403b93862894517904313d1004601a8001078e00ec00881ad136609a47e2403b80762304020c0011e1a27d201dc03b001200ec01a83c714a627841018c4b131900ee01a800114421f0c13b820310bd00d600083c703f200d408080770e460d1400081f9006a040403b872302420f1c08e80a9002e3c0c04e81e50b6616e414e403580020f1c12a83c702b63842018c0011376294c4df402b83b607fc06a85070242047c6708e390b1a12e4036842d1bfa0bcc14b401f8fc63c3a00ec20d08e2178c79c400d8e1e3a542388579174e1d74469916c80170af416d8be2801324fc52989a4800b007c02080128003001404080010d02002400580a9023a088c0ae83730e9a04b40c2823f0139002e002800901020004182824880130024000800501020964133800b24a209fc054400b800a020400080090056001a004c0010d02001404083c702b6047411180a906e20dcc3a4874d025a061404e800320ce3bbc1e980bc80030014040800b001a02a40028035000200340548009000a02041e3815d003a04b2006c005001a0f1c0a6400d800200240028081078e00746d24009800200241e38017023900060028081001a00ec05480030062057408e8085025a0dcc000820f013900c6054800501020d6c04a809d06ee00c4096403b800a0d6c0068011010202541438031800e13fc2b883cf0062053c339848c802302040f381ad00210036004800d001202a400280811eaa0574011c03d0259003605480350009002600283c702b500160048173000e003400287491b9a11740118fd101aa04840ed8f048047001c0028649158a0022002c009000a003408c80770c7e022402f400d8012225c00680070012008c3248ac480470f1c004805f0046282c1a689e08047008c1e3800900be001401d863f008e002402f82f112ae05ca023c9c504ea2e0a01dc2730f85008e004800b800a0052004c023008e0f1c004800313d227e480c89d680130f1c02380230016002406a81bf1f0100261e380470046002401d8061000e1f0c2ac80fb020e15741ec871f13660e6c61880b900b201140d24061856a0b3a023c0230012002c01d8007078e01840c6806700d604f40238305064a192427f80f5024a0b22035c3050c922d5c5278ce5048e1f0c001406781aa3d9c4c24061878e0024003803b00a20c1432484ff14ea15fc041890501ea03b41fd8ced06b2126c30b81450f3e1ea419980cb26d901463248b57149e0e4c6728d4e805720740dc838f21e200ac03f809a805719243a680130d4a373427e823908ea1e2c92b8ab7019604a2011c0090076008c2f1828b09fe15c4238820d2115008e37780068013002c01d8007001202a400183c7023a000432587090fc6008c06a85c90a1a23f438c90a70dc1008e03b85070d1a045c3f1864b0e1201c412f8e69149a11640478fe6800301dc08f81190046000431f87390e5e1b2c6b38d0b1f420ab425085a700862e32004c009078e002c01d87cd005627a401fc0cd13f100ae043802b006703344f8402b810e01bc2838b83031a157400e868d138d007627f80671a7e01141c984e91912018c0da80c28013002c01d80090056289427f87c11ece1adc4ca801d135900ae00483c7001600ec01589bb00c200b2015c03b09fe002403e83c7001600ac4d8803300c2179409e806a8067007401f402b807613fc00483c7001600ac0288061006501ae07c83fb1b7101862b884ff0bc606c43158061024501462b884ff003a013c2838f670d1a2602027c30518e603e41fd8fbd1fcd00762b885e3036203bc022862b00c20072015c5710bc63d9c4c181b101de18ac030801d008a1dbc4cd401d82d2049a004c3c7001228944e189e90076001c7b387c11706265435b89ad003a05f451589d704e218fc1788154801300244dd802b0ede265a015c03b000e) (ReplayFast.packedGroup 5 0xf1c0d680070c9211c43e1893f0ab2068452b89ad001a312c4be401d804600240078019078e06b4003864908e21a9c10b800b0d7e4344023801d1331008e00380090002008c517800d040d008e0078019078e06b4003865d00121a04000801b13a5003e00c80070012008c0078305007e00561fe80150ea600da007c001001e008c1e381ad0276001c0048ecd00a21c6447e80668047008c1e381ad000e002400586bf004205647b3897c80470f1c0d6800900023d9c0ac899080433b345278ce51a31003e1e381ad0002003c09d800f001200640038051031a2e0a008c3c7035a0102007c0190012001c3248001057a002c01086bf05720044526800f038225f4781826e80430af400c8009000e192400082b9149a003c0e089911e06283a00cc3c7035a021c1e380090002279400586bf133603ac757898280230af40b98009000200940c5400f857a01a419a83f90611002e1e38096801300041e3800b02e6013400882110012047c08e810100ee045c17880070cba255c6fd91710632190432180bf018a0674306869f10da21c442c800f00321ad43428445067a40345ec83d701ba03942de92968033190c01081fb0552006461040219e663f7c00cc72501b9003e38087030041002600783c700220844003800b009a05cc00080231442273c01682f122e22e0c18c8957017215642b381e90c6a00244608255008a17840578229003209ec009846d03ad006600c830d001601341788011078e08440558217067a40341e980d7006e474c0938183229d008e1e380110422294c00780350a62002c0268011078e08440b9800111f6274c7b382f10f8245c44ab80bf0c82190c342869f067a403442c83d701c90046005804d078e004408e8023006600ac1ad815d06e604b404e87db078e00041fe8305005e0d4c06d80ed229d00ae00580330fb6004401180d500ee000408083c7009a05cc01d805500f61ab41fe8305187600ac53d8037013a453c1c980ed0362345a01dc0330022008c06a8077000204041e3811d001601340b98007187602741fe8305006e1c648a78a991fbe05b4076803b06a6255c18d83930c86008409682d504b900ee54c879905e60bd4157868f08c2012201bc7db078e00040ca4033802a002a011c01100ee000408083c7023a002c0268007004600cc2f081730a0e01ec01b809d0216031464981e90a5a032422682370c96097c33d40338016005400580230bc20f1c008804d023a01dc1828d2b0e32453c45080f9042e1a4434b879908ba324c1408064804700041e380110016013408e817300ee040406f8121230a4cd41188119013a22fc0114011801e)) (q (ReplayFast.packedGroup 4 0x274003800d0011003e00580050006001c0088008800b0f1c005811d00261f9c000801503da001c00780170bfe040409682d501aa02a45908c5b081e105c1e98199000a172461d84f31d61001600083c70016040408e8c5b18da2c842b288b10bfe0c143f38137001200643f485b3000a08c43bc84ef09ea18c42ac8f3e800b0c14324800519d605240cb91d3078200e415f86df08b2112a00cc0090c92002c0008719000a01e200ac0070cba002c3f383c7023a02a40048681022e06fc0844005803e03a46b7818f057e0012007c00900160354028818d0a0a003a009c3c70016047405480090d02004c08b80070cba006a009c00b00020f1c0f68101023a00240038013025a0564182809d03d637545e581208017002400083c7001602046d281af0299002e00587cd0016002400083c702ee001c4df87c10d7e265c32489c314a23a5446b8c9e802700840044011860a0052007c3051d9a08cc5278ce508ba029a005c3c7035a001c32e80090d02000400c800f003a00445d1803100161afc79381730f8604ec2ac818d020e076c08680a5008a0bc402e89730de20c6c05c879d0126191c3ef80db0e321d74009816d0362049c06b900d009600a2008c01d001e00641e381ad0022002c3e1810707b21fac3b8840e803b007401180190012) (ReplayFast.packedGroup 3 0x1f6e00041e38009001602a40c98001001604041e3811d0152047c002800302e6003c08b82f10a0e37ec8b88319018a02fc00885ff001a03547bf8007025a0b5420b81a910d221b4430807502a5001e005800500060f1c054800f022e0bc40008009048a001c6ff80270231001e00580a9001e045c17883c7000a000c0b98319001a255c0e6811d01aa3dfc00885ff22e202fc0628dfb000e197408f869f0c1a21ac43881a917b207ea008c00b000a000c0b980070cba02a4007811705e2048400680d500ae255a006c00b078e02a40078117023a00140019171018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h42 h46 h58 h59 h61 h62 h64 h93 h94 h100 h102 h106 h116 h123 h126
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u190 := (R (R u62 (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z4135,Z873,Z873⟩,(R u93 Z1576 93),Z2442⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u93 Z1048 93),(R u100 Z1829 100),Z2594⟩,⟨⟨Z525,Z3934,Z525,Z525⟩,(R u121 Z1251 121),(R Z2061 u102 102),(R u62 Z2767 62)⟩,⟨⟨(R u7 Z706 7),Z4017,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1394,Z2268,Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3313 u126 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z4154,Z913,Z913⟩,(R u94 Z1628 94),Z2473⟩,⟨⟨(R u1 Z383 1),Z3663,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u94 (R u70 Z1103 70) 94),Z1869,Z2639⟩,⟨⟨Z570,Z3959,Z570,Z570⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),(R Z2112 u106 106),Z2810⟩,⟨⟨Z751,Z4040,Z751,Z751⟩,Z1417,Z2323,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3376,(R Z163 u36 36),(R Z163 u36 36)⟩,Z949,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z433,Z3866,Z433,Z433⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2700⟩,⟨⟨Z613,Z3977,Z613,Z613⟩,(R (R Z1346 u59 59) u155 155),(R (R Z2196 u59 59) u171 171),Z2833⟩,⟨⟨Z790,Z4060,Z790,Z790⟩,(R u93 Z1480 93),Z2389,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3441,(R u70 Z277 70),(R u70 Z277 70)⟩,Z998,Z1763,Z2557⟩,⟨⟨Z493,Z3913,Z493,Z493⟩,Z1202,(R u71 Z1997 71),Z2747⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,Z2229,Z2853⟩,⟨⟨(R u65 Z832 65),Z4096,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1553,Z2414,(R u121 Z3148 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4140,Z884,Z884⟩,Z1587,(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3559,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),(R u100 Z1836 100),Z2604⟩,⟨⟨Z534,Z3941,Z534,Z534⟩,(R u121 Z1258 121),(R u57 (R u42 Z2072 42) 57),Z2780⟩,⟨⟨(R u71 Z721 71),Z4024,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,Z2287,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3318,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z4159,Z925,Z925⟩,Z1640,Z2482⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1890,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z576,Z3963,Z576,Z576⟩,(R u94 Z1312 94),(R (R (R (R u42 Z2140 42) u46 46) u58 58) u170 170),Z2814⟩,⟨⟨Z761,Z4044,Z761,Z761⟩,Z1421,Z2327,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,Z956,(R u65 Z1685 65),(R u121 Z2516 121)⟩,⟨⟨Z442,Z3898,Z442,Z442⟩,Z1158,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u93 Z622 93),Z3981,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1354,Z2203,Z2837⟩,⟨⟨(R u1 Z798 1),Z4068,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u94 (R u93 Z1512 93) 94),Z2394,Z3090⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1002 u116 116),(R u100 Z1774 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,Z1212,(R u71 Z2003 71),Z2751⟩,⟨⟨(R u70 Z677 70),Z4003,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1382,(R u42 Z2236 42),Z2857⟩,⟨⟨Z845,Z4101,Z845,Z845⟩,(R u93 Z1562 93),Z2419,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4144,Z894,Z894⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),Z2462⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3632,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),(R (R u100 Z1848 100) u116 116),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),Z3945,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1271,(R u57 Z2080 57),(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,(R (R (R Z2301 u46 46) u61 61) u173 173),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3323,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4166,Z931,Z931⟩,(R u1 Z1653 1),Z2486⟩,⟨⟨(R u65 Z408 65),Z3696,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1129 7),(R (R Z1901 u69 69) u102 102),Z2651⟩,⟨⟨Z580,Z3967,Z580,Z580⟩,Z1325,Z2170,Z2819⟩,⟨⟨Z772,Z4050,Z772,Z772⟩,(R u94 (R u93 Z1455 93) 94),(R (R (R Z2381 u102 102) u106 106) u126 126),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z973 u148 148),Z1699,(R u121 Z2525 121)⟩,⟨⟨(R Z469 u106 106),Z3903,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1174,(R u7 Z1974 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u6 Z635 6),Z3985,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1370 u123 123),(R Z2219 u123 123),Z2841⟩,⟨⟨(R u1 Z806 1),Z4072,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u94 Z1533 94) u126 126),Z2399,(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3488,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1025 u5 5) u29 29),(R u100 Z1780 100),Z2577⟩,⟨⟨Z510,Z3926,Z510,Z510⟩,(R u57 Z1220 57),Z2019,(R u62 Z2755 62)⟩,⟨⟨(R u7 Z691 7),Z4007,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,(R u100 Z2254 100),Z2866⟩,⟨⟨Z856,Z4126,Z856,Z856⟩,Z1566,Z2424,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4149,Z902,Z902⟩,(R u94 Z1617 94),Z2467⟩,⟨⟨(R u1 Z370 1),Z3644,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u94 (R u70 Z1097 70) 94),Z1852,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z560,Z3949,Z560,Z560⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),(R u121 Z2104 121),Z2806⟩,⟨⟨Z739,Z4033,Z739,Z739⟩,Z1412,Z2309,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z939,(R u65 Z1670 65),(R u57 Z2493 57)⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,(R u71 Z1144 71),(R u6 Z1912 6),Z2658⟩,⟨⟨Z607,Z3971,Z607,Z607⟩,Z1334,(R (R Z2191 u59 59) u171 171),Z2824⟩,⟨⟨Z784,Z4056,Z784,Z784⟩,(R u94 (R u93 Z1460 93) 94),Z2385,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,Z982,(R u100 Z1722 100),(R u121 Z2532 121)⟩,⟨⟨Z478,Z3907,Z478,Z478⟩,Z1193,(R u71 Z1988 71),Z2730⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1374 u123 123),Z2223,Z2846⟩,⟨⟨(R u65 Z824 65),Z4092,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,Z2410,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3500,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u93 Z1039 93),Z1789,(R Z2590 u116 116)⟩,⟨⟨Z519,Z3930,Z519,Z519⟩,(R u57 Z1232 57),(R u100 Z2042 100),(R u62 Z2762 62)⟩,⟨⟨(R u7 Z700 7),Z4013,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,(R u100 Z2258 100),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z866,Z4131,Z866,Z866⟩,(R u93 Z1571 93),Z2432,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z4136,Z875,Z875⟩,Z1578,Z2444⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3545,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1053 u69 69),(R u100 Z1830 100),Z2595⟩,⟨⟨Z526,Z3937,Z526,Z526⟩,(R u121 Z1252 121),Z2064,(R u62 Z2768 62)⟩,⟨⟨(R u71 Z714 71),Z4019,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u100 Z2269 100),Z2893⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3314 u126 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z4155,Z916,Z916⟩,(R u94 Z1629 94),Z2475⟩,⟨⟨(R u1 Z385 1),Z3665,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1110,(R Z1874 u5 5),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z572,Z3960,Z572,Z572⟩,(R u94 Z1306 94),(R u42 Z2121 42),Z2811⟩,⟨⟨Z755,Z4041,Z755,Z755⟩,Z1418,Z2324,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3380,(R Z164 u36 36),(R Z164 u36 36)⟩,Z950,(R u65 Z1681 65),(R u57 Z2503 57)⟩,⟨⟨(R u42 Z434 42),Z3868,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1153 71),Z1958,Z2701⟩,⟨⟨(R u93 Z616 93),Z3978,(R u93 Z616 93),(R u93 Z616 93)⟩,(R (R Z1347 u59 59) u155 155),Z2198,Z2834⟩,⟨⟨Z791,Z4062,Z791,Z791⟩,(R u94 (R u93 Z1508 93) 94),Z2390,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3443,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,(R Z999 u116 116),(R Z1768 u36 36),Z2560⟩,⟨⟨Z495,Z3914,Z495,Z495⟩,Z1204,(R u71 Z1999 71),Z2748⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4000,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1379,Z2230,Z2854⟩,⟨⟨(R u65 Z834 65),Z4097,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1555 u29 29),Z2415,(R u121 (R u93 Z3149 93) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4141,Z886,Z886⟩,Z1593,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3610,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1069 6),(R u100 Z1840 100),Z2606⟩,⟨⟨Z537,Z3942,Z537,Z537⟩,(R u121 (R u93 Z1260 93) 121),(R u57 (R u42 Z2074 42) 57),Z2783⟩,⟨⟨(R u71 Z723 71),Z4025,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,Z2291,(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3319,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z4161,Z926,Z926⟩,(R u1 Z1644 1),Z2483⟩,⟨⟨(R u65 Z402 65),Z3689,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1122 7),Z1892,(R Z2646 u123 123)⟩,⟨⟨Z577,Z3964,Z577,Z577⟩,(R u94 Z1313 94),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2815⟩,⟨⟨Z766,Z4045,Z766,Z766⟩,Z1422,Z2328,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,Z963,Z1687,(R u121 Z2519 121)⟩,⟨⟨Z448,Z3900,Z448,Z448⟩,Z1163,(R u7 Z1968 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u93 Z625 93),Z3982,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1356,Z2209,Z2838⟩,⟨⟨(R u1 Z800 1),Z4069,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u94 (R u93 Z1513 93) 94),Z2395,Z3091⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3470,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1003 u116 116),(R u100 Z1775 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z504,Z3923,Z504,Z504⟩,Z1213,(R u71 Z2004 71),Z2752⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4004,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1383,(R u42 Z2239 42),Z2858⟩,⟨⟨Z847,Z4123,Z847,Z847⟩,(R u93 Z1563 93),Z2420,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3299,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z4146,Z896,Z896⟩,(R (R (R Z1611 u30 30) u64 64) u160 160),Z2463⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u94 (R u70 Z1091 70) 94),(R (R u100 Z1849 100) u116 116),(R Z2617 u179 179)⟩,⟨⟨(R Z553 u140 140),Z3946,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1272,(R u57 Z2081 57),(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,Z2304,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z933,(R u1 Z1655 1),Z2487⟩,⟨⟨(R u65 Z409 65),Z3725,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1130 7),(R (R Z1902 u69 69) u102 102),Z2652⟩,⟨⟨Z584,Z3968,Z584,Z584⟩,Z1327,Z2175,Z2820⟩,⟨⟨Z775,Z4053,Z775,Z775⟩,(R u94 (R u93 Z1456 93) 94),Z2382,(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z976 u148 148),(R u42 Z1701 42),(R u121 Z2528 121)⟩,⟨⟨(R Z472 u106 106),Z3904,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1178,(R u7 Z1976 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u6 Z638 6),Z3986,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1371 u123 123),(R Z2220 u123 123),Z2843⟩,⟨⟨(R u1 Z809 1),Z4073,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2401,(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3489,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1028 u5 5) u29 29),Z1783,Z2586⟩,⟨⟨Z512,Z3927,Z512,Z512⟩,(R u57 Z1225 57),Z2025,(R u62 Z2758 62)⟩,⟨⟨(R u7 Z694 7),Z4008,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1387,Z2255,Z2869⟩,⟨⟨Z858,Z4127,Z858,Z858⟩,Z1567,Z2425,Z3239⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3309,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4150,Z905,Z905⟩,Z1623,Z2469⟩,⟨⟨(R u1 Z373 1),Z3645,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1854,Z2632⟩,⟨⟨Z561,Z3950,Z561,Z561⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),(R u121 Z2106 121),Z2807⟩,⟨⟨Z742,Z4035,Z742,Z742⟩,Z1414,Z2311,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z942,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨Z424,Z3824,Z424,Z424⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2660⟩,⟨⟨(R u93 Z609 93),Z3972,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1336,(R Z2192 u171 171),Z2829⟩,⟨⟨Z786,Z4057,Z786,Z786⟩,(R u94 (R u93 Z1462 93) 94),Z2386,(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,Z989,(R (R Z1744 u102 102) u106 106),Z2537⟩,⟨⟨Z481,Z3908,Z481,Z481⟩,Z1194,(R u71 Z1991 71),Z2733⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u42 Z2224 42),Z2847⟩,⟨⟨(R u65 Z826 65),Z4093,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1543,Z2411,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3501,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u93 Z1041 93),Z1798,(R Z2591 u116 116)⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,(R Z1237 u29 29),(R u100 Z2043 100),(R u62 Z2764 62)⟩,⟨⟨(R u7 Z701 7),Z4014,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,Z2259,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z868,Z4132,Z868,Z868⟩,(R u93 Z1572 93),Z2433,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3260 u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z4137,Z878,Z878⟩,Z1579,Z2453⟩,⟨⟨Z315,Z3547,Z315,Z315⟩,Z1057,(R u100 Z1832 100),Z2598⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,(R u121 (R u93 Z1255 93) 121),(R u57 (R u42 Z2067 42) 57),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z717 71),Z4022,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,(R Z2272 u106 106),Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3316 u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,Z4157,Z919,Z919⟩,Z1630,Z2477⟩,⟨⟨(R Z391 u137 137),Z3666,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1113 7),(R Z1875 u5 5),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,(R u94 Z1307 94),(R u42 Z2132 42),Z2812⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,Z1419,Z2325,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3382,(R u100 Z187 100),(R u100 Z187 100)⟩,Z951,(R u65 Z1682 65),(R u57 Z2505 57)⟩,⟨⟨(R u42 Z437 42),Z3896,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u71 Z1155 71),(R u7 Z1962 7),Z2703⟩,⟨⟨(R u93 Z618 93),Z3979,(R u93 Z618 93),(R u93 Z618 93)⟩,(R (R Z1348 u59 59) u155 155),Z2200,Z2835⟩,⟨⟨Z792,Z4064,Z792,Z792⟩,(R u94 (R u93 Z1509 93) 94),Z2392,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3445,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1000 u116 116),(R Z1769 u36 36),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z496,Z3919,Z496,Z496⟩,Z1207,(R u71 Z2000 71),Z2749⟩,⟨⟨(R u70 Z674 70),Z4001,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1380,Z2233,Z2855⟩,⟨⟨(R u65 Z837 65),Z4098,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1560 u29 29),Z2416,(R u121 (R u93 Z3150 93) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z4142,Z889,Z889⟩,(R (R Z1608 u30 30) u160 160),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3611,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1079 u30 30) u150 150),(R (R u100 Z1846 100) u116 116),Z2607⟩,⟨⟨(R Z550 u140 140),Z3943,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u121 (R u93 Z1261 93) 121),(R u57 Z2076 57),Z2786⟩,⟨⟨(R u71 Z726 71),Z4026,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,(R (R (R Z2297 u46 46) u61 61) u173 173),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3320,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z4162,Z928,Z928⟩,(R u1 Z1647 1),Z2484⟩,⟨⟨(R u65 Z403 65),Z3690,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1124 7),Z1895,Z2648⟩,⟨⟨Z578,Z3965,Z578,Z578⟩,Z1319,(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),Z2817⟩,⟨⟨Z769,Z4047,Z769,Z769⟩,Z1424,Z2359,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,Z964,Z1693,(R u121 Z2522 121)⟩,⟨⟨Z450,Z3901,Z450,Z450⟩,Z1168,(R u7 Z1971 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z3983,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1362,Z2214,Z2839⟩,⟨⟨(R u1 Z802 1),Z4070,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u94 Z1518 94),Z2396,Z3094⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3471,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1004,(R u100 Z1777 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z506,Z3924,Z506,Z506⟩,Z1215,Z2005,Z2753⟩,⟨⟨Z686,Z4005,Z686,Z686⟩,Z1384,Z2242,Z2859⟩,⟨⟨Z849,Z4124,Z849,Z849⟩,(R u93 Z1564 93),Z2421,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z4147,Z897,Z897⟩,(R (R Z1612 u64 64) u160 160),Z2464⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3641,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1093 70),(R (R u100 Z1850 100) u116 116),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z557,Z3947,Z557,Z557⟩,Z1277,(R u57 Z2083 57),(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u71 Z732 71),Z4031,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,Z2306,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,(R u1 Z1656 1),Z2488⟩,⟨⟨(R u65 Z412 65),Z3756,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1139 71),(R (R Z1903 u69 69) u102 102),Z2654⟩,⟨⟨Z587,Z3969,Z587,Z587⟩,Z1328,Z2177,Z2821⟩,⟨⟨Z778,Z4054,Z778,Z778⟩,(R u94 (R u93 Z1457 93) 94),Z2383,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,Z978,(R u42 Z1710 42),(R u121 Z2529 121)⟩,⟨⟨(R Z473 u106 106),Z3905,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1181,(R u7 Z1977 7),Z2728⟩,⟨⟨(R u6 Z644 6),Z3989,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),(R Z2221 u123 123),Z2844⟩,⟨⟨(R Z814 u145 145),Z4074,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1539,Z2404,(R Z3101 u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3491,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u93 Z1032 93),Z1784,(R Z2588 u116 116)⟩,⟨⟨Z513,Z3928,Z513,Z513⟩,(R u57 Z1226 57),(R Z2033 u36 36),Z2759⟩,⟨⟨(R u7 Z695 7),Z4009,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1388,Z2256,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z860,Z4128,Z860,Z860⟩,Z1569,Z2427,Z3241⟩⟩⟩,⟨⟨⟨⟨Z35,Z3310,Z35,Z35⟩,⟨Z907,Z4152,Z907,Z907⟩,(R u94 Z1624 94),Z2471⟩,⟨⟨(R u1 Z376 1),Z3651,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u94 (R u70 Z1100 70) 94),Z1860,Z2633⟩,⟨⟨Z563,Z3953,Z563,Z563⟩,(R (R Z1293 u58 58) u154 154),(R u121 Z2107 121),Z2808⟩,⟨⟨Z745,Z4038,Z745,Z745⟩,Z1415,Z2315,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,(R u65 Z1675 65),(R u57 Z2497 57)⟩,⟨⟨(R u42 Z425 42),Z3825,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2662⟩,⟨⟨Z610,Z3973,Z610,Z610⟩,(R (R Z1344 u59 59) u155 155),(R (R Z2193 u59 59) u171 171),Z2830⟩,⟨⟨Z787,Z4058,Z787,Z787⟩,(R u93 Z1466 93),Z2387,Z3052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,Z991,Z1746,Z2541⟩,⟨⟨Z484,Z3909,Z484,Z484⟩,Z1196,(R u71 Z1993 71),Z2736⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3997,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1376,(R u42 Z2226 42),Z2849⟩,⟨⟨(R u65 Z828 65),Z4094,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,Z2412,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1043,(R u100 Z1826 100),Z2592⟩,⟨⟨Z522,Z3932,Z522,Z522⟩,(R u121 Z1246 121),Z2045,Z2765⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1392,(R u100 Z2266 100),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z869,Z4133,Z869,Z869⟩,(R u93 Z1573 93),Z2434,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3262 u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z4139,Z880,Z880⟩,Z1585,(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3555,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1060 6),(R u100 Z1834 100),Z2600⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,(R u121 Z1257 121),(R u57 (R u42 Z2070 42) 57),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z720 71),Z4023,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,Z2276,Z2900⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3317,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z4158,Z921,Z921⟩,Z1638,Z2481⟩,⟨⟨(R u65 Z396 65),Z3668,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1889,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z575,Z3962,Z575,Z575⟩,(R u94 Z1308 94),(R (R (R (R u42 Z2138 42) u46 46) u58 58) u170 170),Z2813⟩,⟨⟨Z760,Z4043,Z760,Z760⟩,Z1420,Z2326,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z188,Z3384,Z188,Z188⟩,Z952,(R u65 Z1684 65),(R u57 Z2506 57)⟩,⟨⟨(R u42 Z440 42),Z3897,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u71 Z1156 71),(R u7 Z1965 7),Z2712⟩,⟨⟨Z619,Z3980,Z619,Z619⟩,Z1353,Z2201,Z2836⟩,⟨⟨(R u1 Z795 1),Z4067,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u94 (R u93 Z1510 93) 94),Z2393,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1001 u116 116),(R u100 Z1773 100),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z501,Z3920,Z501,Z501⟩,Z1210,(R u71 Z2002 71),Z2750⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4002,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1381,(R u42 Z2235 42),Z2856⟩,⟨⟨Z840,Z4099,Z840,Z840⟩,(R u93 Z1561 93),Z2418,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z4143,Z892,Z892⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1086 70),(R u100 Z1847 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),Z3944,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1269,(R u57 Z2078 57),Z2792⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,(R (R (R Z2299 u46 46) u61 61) u173 173),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4164,Z929,Z929⟩,(R u1 Z1650 1),Z2485⟩,⟨⟨(R u65 Z405 65),Z3691,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),(R (R Z1900 u69 69) u102 102),Z2649⟩,⟨⟨Z579,Z3966,Z579,Z579⟩,Z1322,(R (R (R (R u42 Z2143 42) u46 46) u58 58) u170 170),Z2818⟩,⟨⟨Z771,Z4048,Z771,Z771⟩,Z1427,(R (R (R Z2380 u102 102) u106 106) u126 126),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z972 u148 148),(R u42 Z1698 42),(R u121 Z2523 121)⟩,⟨⟨Z459,Z3902,Z459,Z459⟩,Z1172,(R u7 Z1973 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z633,Z3984,Z633,Z633⟩,Z1365,(R Z2217 u123 123),Z2840⟩,⟨⟨(R u1 Z804 1),Z4071,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u94 Z1519 94),Z2398,Z3097⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1008,(R u100 Z1778 100),Z2573⟩,⟨⟨Z507,Z3925,Z507,Z507⟩,Z1216,Z2011,Z2754⟩,⟨⟨(R u7 Z688 7),Z4006,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,(R Z2248 u36 36),Z2865⟩,⟨⟨Z854,Z4125,Z854,Z854⟩,Z1565,Z2422,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3307,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4148,Z898,Z898⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),Z2466⟩,⟨⟨Z368,Z3642,Z368,Z368⟩,(R u70 Z1095 70),(R (R u100 Z1851 100) u116 116),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z559,Z3948,Z559,Z559⟩,Z1283,(R u121 Z2102 121),(R (R Z2805 u102 102) u126 126)⟩,⟨⟨Z735,Z4032,Z735,Z735⟩,Z1411,Z2307,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z937,(R u1 Z1659 1),(R u57 Z2490 57)⟩,⟨⟨Z417,Z3757,Z417,Z417⟩,(R u71 Z1142 71),(R u6 Z1909 6),Z2656⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3970,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1333,Z2181,Z2823⟩,⟨⟨Z781,Z4055,Z781,Z781⟩,(R u94 (R u93 Z1458 93) 94),Z2384,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z979,(R Z1716 u36 36),(R u121 Z2531 121)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,Z1186,(R u7 Z1978 7),Z2729⟩,⟨⟨(R (R (R Z656 u30 30) u46 46) u142 142),Z3990,(R (R (R Z656 u30 30) u46 46) u142 142),(R (R (R Z656 u30 30) u46 46) u142 142)⟩,(R Z1373 u123 123),(R Z2222 u123 123),Z2845⟩,⟨⟨(R u65 Z821 65),Z4076,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,Z2409,(R (R Z3102 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3498,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u93 Z1035 93),Z1786,(R Z2589 u116 116)⟩,⟨⟨Z516,Z3929,Z516,Z516⟩,(R u57 Z1231 57),(R Z2034 u36 36),(R u62 Z2761 62)⟩,⟨⟨(R u7 Z697 7),Z4010,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R u100 Z2257 100),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z863,Z4129,Z863,Z863⟩,Z1570,Z2430,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3312 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z911,Z4153,Z911,Z911⟩,(R u94 Z1626 94),Z2472⟩,⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1866,Z2636⟩,⟨⟨Z569,Z3954,Z569,Z569⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),(R u121 Z2109 121),Z2809⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,Z1416,Z2317,(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,Z947,(R u65 Z1676 65),(R u57 Z2499 57)⟩,⟨⟨(R u42 Z431 42),Z3854,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2665⟩,⟨⟨(R u93 Z612 93),Z3974,(R u93 Z612 93),(R u93 Z612 93)⟩,(R (R Z1345 u59 59) u155 155),(R (R Z2194 u59 59) u171 171),Z2832⟩,⟨⟨Z789,Z4059,Z789,Z789⟩,(R u93 Z1468 93),Z2388,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3430,(R u70 Z275 70),(R u70 Z275 70)⟩,Z994,Z1760,Z2545⟩,⟨⟨Z490,Z3910,Z490,Z490⟩,Z1198,(R u71 Z1994 71),Z2742⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1377,(R u42 Z2227 42),Z2850⟩,⟨⟨(R u65 Z830 65),Z4095,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1552,Z2413,(R u121 (R u93 Z3144 93) 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u93 Z1045 93),(R u100 Z1827 100),(R Z2593 u116 116)⟩,⟨⟨Z524,Z3933,Z524,Z524⟩,(R u121 (R u93 Z1249 93) 121),(R u100 Z2054 100),Z2766⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1393,(R u100 Z2267 100),Z2887⟩,⟨⟨Z872,Z4134,Z872,Z872⟩,(R u93 Z1575 93),Z2435,Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
