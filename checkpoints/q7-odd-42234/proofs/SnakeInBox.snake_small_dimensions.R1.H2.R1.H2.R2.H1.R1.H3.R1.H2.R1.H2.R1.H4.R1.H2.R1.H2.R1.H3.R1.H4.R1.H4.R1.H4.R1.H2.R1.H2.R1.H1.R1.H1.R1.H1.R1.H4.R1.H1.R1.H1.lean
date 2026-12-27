import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2435812 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358904001) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 10268893331) (lf 3309873) (lf 10268893331) (lf 10268893331)) (lf 7449468971) (lf 125358017413317) (lf 59930162274341)) (node (node (lf 10537361557) (lf 109962437656616) (lf 10537361557) (lf 10537361557)) (lf 101717107859607) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 3615787041520735256611) (lf 1835104) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 33539064504365) (lf 6107586579) (lf 110620845065368920025317422))) (node (node (node (lf 13423149193) (lf 3260675) (lf 13423149193) (lf 13423149193)) (lf 8560118009301034123400) (lf 292768064666468384) (lf 140202833862815)) (node (node (lf 88520954929301) (lf 3162439) (lf 88520954929301) (lf 88520954929301)) (lf 62125695672361) (lf 15503843527) (lf 495453140528414790)) (node (node (lf 4228112411) (lf 123157382692916) (lf 4228112411) (lf 4228112411)) (lf 3825655833) (lf 14027432133) (lf 62129722712109)) (node (node (lf 99517145063587) (lf 139653010145376) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 14564270233) (lf 132507057856689))) (node (node (node (lf 13825851550) (lf 3244303) (lf 13825851550) (lf 13825851550)) (lf 837765199746654370) (lf 141300197695665) (lf 436900847076180000)) (node (node (lf 7969822190145161560200) (lf 3195235) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864788446912544936) (lf 128107668906183) (lf 62129454243913)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 14027448523) (lf 139104396091627)) (node (lf 56628003282983) (lf 1564735) (lf 122610379350171) (lf 2072757))) (node (node (node (lf 1243008891927830546) (lf 3211553) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12684992683) (lf 13624729795) (lf 9445746397716005126304)) (node (node (lf 120409073868947) (lf 102264782405656) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524986900) (lf 58829979639883) (lf 128108608659625)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (lf 270248416591036442) (lf 12396644407632502292552) (lf 62129856929895)) (node (lf 127005338427555) (lf 69823216672799) (lf 12839366271999406604316) (lf 69826438225983)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 7084410014100092207262) (lf 69825498701855)) (node (node (lf 10671546515) (lf 3277117) (lf 10671546515) (lf 10671546515)) (lf 11879702699) (lf 56630151012419) (lf 486445941139210276)) (node (node (lf 12684894365) (lf 125355600674856) (lf 12684894365) (lf 12684894365)) (lf 101167352037526) (lf 6241755211) (lf 495455339819909162)) (node (node (lf 93469629776035) (lf 1966192) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 14899937478) (lf 62129856946281))) (node (node (node (lf 147339658756124) (lf 3178761) (lf 147339658756124) (lf 147339658756124)) (lf 58827831861283) (lf 106115691421873) (lf 140202699612367)) (node (node (lf 88520954929289) (lf 3162443) (lf 88520954929289) (lf 88520954929289)) (lf 11216124826914795126824) (lf 44535120453641) (lf 495452590436827174)) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (lf 31339638497305) (lf 15906480325) (lf 68726792478797)) (node (node (lf 125906229436579) (lf 138553766936676) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021037) (lf 52233044189267) (lf 141303419314353))) (node (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 9445602264933595545760) (lf 123710025212113)) (node (node (lf 50031738707987) (lf 3342701) (lf 50031738707987) (lf 50031738707987)) (lf 3959857203) (lf 128107668906181) (lf 7584161893)) (node (node (lf 35736342732825) (lf 109963645616186) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 14966972619) (lf 130307900350669)) (node (lf 56628540137507) (lf 69823350956091) (lf 122060556427418) (lf 68726792364093))) (node (node (node (lf 99516339626131) (lf 3309861) (lf 99516339626131) (lf 99516339626131)) (lf 15906250925) (lf 55530505150531) (lf 7181475939)) (node (node (lf 981886983952621714) (lf 119856968712216) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685090997) (lf 113813212455107) (lf 132506789388489)) (node (node (lf 1008894837821505688) (lf 131954281152576) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399583387) (lf 123709085573325) (lf 69826572574823)) (node (lf 1035923583082487970) (lf 106115691405495) (lf 139103322218715) (lf 69826371108926)))) (node (node (node (node (lf 1122313) (lf 1157564759124213952) (lf 1122313) (lf 1122313)) (lf 128105521160357) (lf 9371810785588483047582) (lf 15101321435)) (node (node (lf 1253401) (lf 3277119) (lf 1253401) (lf 1253401)) (lf 12819226795) (lf 13490512067) (lf 128108474179749)) (node (node (lf 14832607389) (lf 138549740404776) (lf 14832607389) (lf 14832607389)) (lf 35737953558581) (lf 7315529805) (lf 15839617226)) (node (node (lf 55528894275619) (lf 125358956118106) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311917) (lf 14899789974) (lf 62129722499121))) (node (node (node (lf 13691617436) (lf 3178765) (lf 13691617436) (lf 13691617436)) (lf 129204361732267) (lf 106115691323553) (lf 9371954918371161129118)) (node (node (lf 88520954912905) (lf 3211601) (lf 88520954912905) (lf 88520954912905)) (lf 132503030849709) (lf 3837319124235667931144) (lf 127558852591782)) (node (node (lf 14966595743) (lf 105565330604086) (lf 14966595743) (lf 14966595743)) (lf 4362543145) (lf 5436465223) (lf 62129722662957)) (node (node (lf 125906229502117) (lf 138553901154406) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 52232909905995) (lf 1153054011597390000))) (node (node (node (lf 5570256915) (lf 3211543) (lf 5570256915) (lf 5570256915)) (lf 3288703013) (lf 1597507) (lf 123709890961617)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 3691405347) (lf 8560262142083443769540) (lf 7047258153)) (node (node (lf 10625612834976808796184) (lf 125356808634426) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 864792845495894168) (lf 53331750412365) (lf 132507057823949)) (node (lf 10847144912193109418018) (lf 69823350956079) (lf 1810525) (lf 17249050861))) (node (node (node (lf 98966516703378) (lf 3162411) (lf 98966516703378) (lf 98966516703378)) (lf 8707709976289488486564) (lf 112713432342723) (lf 6913024067)) (node (node (lf 4093878299) (lf 128653061865496) (lf 4093878299) (lf 4093878299)) (lf 1499191) (lf 129206375243971) (lf 1080992019110461640)) (node (node (lf 1335331) (lf 123158724870216) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 132505178579145) (lf 69826572574767)) (node (lf 1384489) (lf 106115691372719) (lf 139103322218701) (lf 17181958334)))) (node (node (node (node (lf 145140367032329) (lf 3187075) (lf 145140367032329) (lf 145140367032329)) (lf 6789194545579406164104) (lf 35738356162593) (lf 15101321423)) (node (node (lf 3246879176145877778452) (lf 3195205) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 35737416622121) (lf 15503794375) (lf 1892455)) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (lf 35737953558553) (lf 14027432139) (lf 15772237994)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 95507501207548606221221916) (lf 6510288921) (lf 508967238012370992))) (node (node (node (lf 148439304618014) (lf 3293453) (lf 148439304618014) (lf 148439304618014)) (lf 102816082649251) (lf 106115557171361) (lf 53332690018385)) (node (node (lf 7969714099905612644488) (lf 3277149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766697) (lf 128106595147973) (lf 62129454243941)) (node (node (lf 12819095703) (lf 123157516910646) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 7449731147) (lf 68726792429613)) (node (node (lf 1026919682631073957) (lf 139653681234026) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401697948) (lf 423388948615217178) (lf 811059))) (node (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (lf 7315234853) (lf 5033746499) (lf 141302345441441)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 1482805) (lf 8560262142083443769480) (lf 7047028777)) (node (node (lf 106113677910169) (lf 138550948364346) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399003) (lf 53331750395977) (lf 9298240007368016167116)) (node (lf 100617059377319) (lf 69823216705591) (lf 68725718605901) (lf 16980484317))) (node (node (node (lf 30238650343447) (lf 3309867) (lf 30238650343447) (lf 30238650343447)) (lf 4228259887) (lf 112163609419970) (lf 106993846205060452603936802)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 279253966913945622) (lf 129207314800843) (lf 1080992018976014504)) (node (node (lf 6644080675) (lf 131954818023496) (lf 6644080675) (lf 6644080675)) (lf 35738222026805) (lf 1080978823360118984) (lf 69826438324303)) (node (lf 3837174995301750308872) (lf 140200686117023) (lf 1135030266232520860) (lf 141304359002353))))) (node (node (node (node (node (lf 548883) (lf 141304358772929) (lf 548883) (lf 548883)) (lf 101716705222823) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 100615985504407) (lf 3195187) (lf 100615985504407) (lf 100615985504407)) (lf 4228243495) (lf 1630279) (lf 486445941139456068)) (node (node (lf 12684861595) (lf 1376296) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 1053962173398212802) (lf 61030076801067)) (node (node (lf 11208532131) (lf 1867876) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 1522266157645053970) (lf 110621361578709332567638062))) (node (node (node (lf 368669) (lf 3293443) (lf 368669) (lf 368669)) (lf 8560118009301034107016) (lf 292768064398032928) (lf 14967070927)) (node (node (lf 84122774184073) (lf 3211591) (lf 84122774184073) (lf 84122774184073)) (lf 62126769446957) (lf 1035941177416278210) (lf 495453140528414758)) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (lf 35737953542185) (lf 14832771277) (lf 68726792478821)) (node (node (lf 125905424130211) (lf 126459138850916) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 123709622395033) (lf 141303419347121))) (node (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 141300197630113) (lf 436900847076114464)) (node (node (lf 1269787) (lf 3178857) (lf 1269787) (lf 1269787)) (lf 1080961229026328744) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 35736342749209) (lf 138550679928886) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 14027448519) (lf 132507057873101)) (node (lf 56628540153895) (lf 35738356244535) (lf 121510733373595) (lf 1876149))) (node (node (node (lf 1243022086335799314) (lf 3277089) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 15906218155) (lf 111063963566275) (lf 9445746397715736690848)) (node (node (lf 837756402579759250) (lf 105563317338136) (lf 837756402579759250) (lf 837756402579759250)) (lf 252230719546621972) (lf 58829979607107) (lf 132506789404873)) (node (node (lf 123708011454621) (lf 125357211287616) (lf 123708011454621) (lf 123708011454621)) (lf 279255615845777434) (lf 12396716465226540220488) (lf 69826572574827)) (node (lf 127005875298467) (lf 96111964126363120197550110) (lf 12839492372788972978204) (lf 8523726942)))) (node (node (node (node (lf 1597587) (lf 141303419248833) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 9371810785588751548590) (lf 69825364451407)) (node (node (lf 12282159251) (lf 3162431) (lf 12282159251) (lf 12282159251)) (lf 11879702695) (lf 1468216364308684866) (lf 15906709733)) (node (node (lf 14832378013) (lf 126455112319016) (lf 14832378013) (lf 14832378013)) (lf 855785096552431766) (lf 7315497035) (lf 486447590205374506)) (node (node (lf 1351717) (lf 2064508) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 14899937430) (lf 62129856946257))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (lf 10994520702001000833058) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3195211) (lf 101715631349911) (lf 101715631349911)) (lf 11216124835161333678124) (lf 44535120437257) (lf 128108608413863)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 3825639465) (lf 15906611405) (lf 68726792478765)) (node (node (lf 99517413531813) (lf 139653278580836) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 52233044189211) (lf 1153054011597586640))) (node (node (node (lf 5570207763) (lf 3195157) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 9445602264933595480224) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3162479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3557187619) (lf 128106595131529) (lf 62129454227529)) (node (node (lf 53328528777241) (lf 1523770) (lf 53328528777241) (lf 53328528777241)) (lf 864792845495992488) (lf 14966972615) (lf 130307900350637)) (node (lf 56628540203047) (lf 35738356211759) (lf 999920078253801626) (lf 8389492828))) (node (node (node (lf 99516339658901) (lf 3211559) (lf 99516339658901) (lf 99516339658901)) (lf 12684992677) (lf 55530505183301) (lf 6778806339)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 12685058213) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 1008911880453079196) (lf 138551351017536) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911211163) (lf 132505178595529) (lf 62129856897103)) (node (lf 1035927981128999074) (lf 106115691405487) (lf 123709890977949) (lf 69826371108926)))) (node (node (node (node (lf 40134926082057) (lf 1157564758318907584) (lf 40134926082057) (lf 40134926082057)) (lf 128104447385737) (lf 9371806279240076607646) (lf 123710025195727)) (node (node (lf 13745439023113) (lf 3309887) (lf 13745439023113) (lf 13745439023113)) (lf 12819226791) (lf 127007083520195) (lf 15906676933)) (node (node (lf 8117414157133615939732) (lf 139649252048936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813337) (lf 6241755205) (lf 15839617194)) (node (node (lf 29140078370853) (lf 126458467762266) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 1777753) (lf 508967238281003088))) (node (node (node (lf 385055) (lf 3195149) (lf 385055) (lf 385055)) (lf 102815948431523) (lf 141300197744817) (lf 1843297)) (node (node (lf 119307817394325) (lf 3342673) (lf 119307817394325) (lf 119307817394325)) (lf 106114751783081) (lf 3837319128084159971336) (lf 127558852591782)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (lf 4362543129) (lf 6376005711) (lf 68727060930637)) (node (node (lf 810742502202319010) (lf 139653412798566) (lf 810742502202319010) (lf 810742502202319010)) (lf 139101174472861) (lf 52232909905947) (lf 1153054011328954544))) (node (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (lf 4094042157) (lf 4765294659) (lf 141302345474265)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 3691405331) (lf 7969930299079227113608) (lf 7584161865)) (node (node (lf 10625756950164884652056) (lf 126456320278586) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 864792845361676440) (lf 53331750412361) (lf 132507057823917)) (node (lf 96218610196643) (lf 69823350956063) (lf 53332555817037) (lf 17249050845))) (node (node (node (lf 98966516727957) (lf 3195179) (lf 98966516727957) (lf 98966516727957)) (lf 1433647) (lf 125907571876035) (lf 6913024035)) (node (node (lf 6241361947) (lf 131951596797976) (lf 6241361947) (lf 6241361947)) (lf 30239992635415) (lf 129207314784459) (lf 1080992019110461608)) (node (node (lf 2617548835) (lf 125357748158536) (lf 2617548835) (lf 2617548835)) (lf 103366643761306) (lf 132506252353741) (lf 69826438324327)) (node (lf 3837174995301750325284) (lf 106115691372703) (lf 139103322218653) (lf 140754602934462)))) (node (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 35738221944865) (lf 17114603743)) (node (node (lf 3246879172297385738248) (lf 3227973) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 62125695688745) (lf 13893165251) (lf 61029942616103)) (node (node (lf 4228128799) (lf 109963242962996) (lf 4228128799) (lf 4228128799)) (lf 4362543159) (lf 13758980293) (lf 1941613)) (node (node (lf 10773132750418941878306) (lf 128657893703776) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95509714830349899919622172) (lf 5973286937) (lf 508966138500743216))) (node (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 141300197728441) (lf 53332689952801)) (node (node (lf 7969822190145161576596) (lf 3342685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132503030833321) (lf 119311039013063) (lf 7047274597)) (node (node (lf 14966579351) (lf 125356540198966) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 414381199000682522) (lf 679987))) (node (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (lf 7315365933) (lf 5570617411) (lf 9445746397716005191888)) (node (node (lf 102815008776339) (lf 92369177608216) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834789) (lf 8560262142083443753096) (lf 108807456308923179341512744)) (node (node (lf 123705863954585) (lf 139650460008506) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115755) (lf 62127843418185) (lf 9298240007368016167084)) (node (lf 127005338443943) (lf 69823216705583) (lf 68725718605853) (lf 16980484285))) (node (node (node (lf 1252017190694215698) (lf 3178801) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 7449485359) (lf 1026932878649893058) (lf 1876069)) (node (node (lf 6241361941) (lf 100066832859176) (lf 6241361941) (lf 6241361941)) (lf 252231819058266134) (lf 129207314768067) (lf 1925227)) (node (node (lf 2886000675) (lf 138551887888456) (lf 2886000675) (lf 2886000675)) (lf 35738222026797) (lf 1080987069898670284) (lf 69826438324271)) (node (lf 97318121824421) (lf 105015911309487) (lf 1135028616763637916) (lf 141304359002337))))) (node (node (node (node (node (lf 548899) (lf 141304224686305) (lf 548899) (lf 548899)) (lf 128104984289447) (lf 140200551833775) (lf 53332690034719)) (node (node (lf 10671562903) (lf 3178813) (lf 10671562903) (lf 10671562903)) (lf 7449468967) (lf 56629748359235) (lf 486445941139456036)) (node (node (lf 14832345243) (lf 119858042454056) (lf 14832345243) (lf 14832345243)) (lf 104465954168998) (lf 1679437) (lf 495455339820105802)) (node (node (lf 11476967587) (lf 1884262) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 14564253847) (lf 110621361574202983892762670))) (node (node (node (lf 630813) (lf 3326211) (lf 630813) (lf 630813)) (lf 1400875) (lf 292766964886405152) (lf 17114587355)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (lf 62126769446953) (lf 1646665) (lf 468430992672604198)) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (lf 35737953542169) (lf 15906513101) (lf 59930565189709)) (node (node (lf 99517413499043) (lf 128658162139236) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 123159866572952) (lf 132507057660081))) (node (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430763) (lf 7121298999747529801888) (lf 436900846807679008)) (node (node (lf 50031738724379) (lf 3195245) (lf 50031738724379) (lf 50031738724379)) (lf 1080969475564880044) (lf 128107132035269) (lf 7047274569)) (node (node (lf 53328528793625) (lf 139650191573046) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703129) (lf 14966989007) (lf 132507057873069)) (node (lf 30239724199971) (lf 35738356244527) (lf 122610245001371) (lf 16913301684))) (node (node (node (lf 86321931657363) (lf 3195173) (lf 86321931657363) (lf 86321931657363)) (lf 11879686309) (lf 1613893) (lf 9445746396616225063072)) (node (node (lf 981871590655615122) (lf 109961363914776) (lf 981871590655615122) (lf 981871590655615122)) (lf 270245118056103956) (lf 12175256455500821782594) (lf 132506789404841)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 12396716473473078771788) (lf 62129856929871)) (node (lf 127005875364007) (lf 96114251527134608856825886) (lf 12839492374438441746460) (lf 8523726910)))) (node (node (node (node (lf 1597603) (lf 1157564759124345056) (lf 1597603) (lf 1597603)) (lf 97318121808009) (lf 9371810785588751548574) (lf 69825364451359)) (node (node (lf 12282224791) (lf 3211583) (lf 12282224791) (lf 12282224791)) (lf 12819243183) (lf 1468229558850871362) (lf 15638241477)) (node (node (lf 12684861589) (lf 128654135607336) (lf 12684861589) (lf 12684861589)) (lf 104465886920854) (lf 5436448837) (lf 495454789460115498)) (node (node (lf 29139809902627) (lf 2080894) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 14497136790) (lf 62129856946225))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (lf 10994736874783114616866) (lf 141300197744829) (lf 17114587343)) (node (node (lf 119307817394327) (lf 3342667) (lf 119307817394327) (lf 119307817394327)) (lf 11216124835161333661736) (lf 3837319128084159971396) (lf 15571148998)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 3825639449) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 125905692598437) (lf 128658296356966) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138605) (lf 51133398278219) (lf 1153054011597586608))) (node (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 9445602264933327044768) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3211631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187603) (lf 128107668971721) (lf 62129454227497)) (node (node (lf 53330676293661) (lf 119859250413626) (lf 53330676293661) (lf 53330676293661)) (lf 864792845495992472) (lf 999913480378728646) (lf 139104127639757)) (node (lf 10846928735012546469922) (lf 35738356211743) (lf 120960977551514) (lf 8389492796))) (node (node (node (lf 85772108734610) (lf 3227943) (lf 85772108734610) (lf 85772108734610)) (lf 15906218149) (lf 1459208065542299714) (lf 6778806307)) (node (node (lf 2214830107) (lf 125354526933016) (lf 2214830107) (lf 2214830107)) (lf 12148056213) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 1008911880453079192) (lf 139650862661696) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 104466222637226) (lf 132506252353743) (lf 62129856897071)) (node (lf 1035927981531660455) (lf 106115691405471) (lf 139103053766861) (lf 141304358756543)))) (node (node (node (node (lf 145138219417609) (lf 1157563658807279808) (lf 145138219417609) (lf 145138219417609)) (lf 128105521225897) (lf 1581121) (lf 140202833862875)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (lf 855780697969082534) (lf 13893181639) (lf 15369543845)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (lf 3825655861) (lf 7315497029) (lf 129758144315562)) (node (node (lf 55528357437477) (lf 139652607492186) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 6510288969) (lf 508967238281003056))) (node (node (node (lf 647199) (lf 3244301) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 141300197744801) (lf 53332690051153)) (node (node (lf 119309428007061) (lf 3277139) (lf 119309428007061) (lf 119309428007061)) (lf 132503030849705) (lf 3837319128084159954952) (lf 15503769766)) (node (node (lf 12819095707) (lf 1490998) (lf 12819095707) (lf 12819095707)) (lf 3825541145) (lf 7449747535) (lf 68727060930605)) (node (node (lf 1026915284316102818) (lf 131957099724906) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7084401006900703232156) (lf 423388948615282762) (lf 9445818463007429755056))) (node (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 5033730115) (lf 123709890961569)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 3959840787) (lf 8560226109437932765320) (lf 7584161833)) (node (node (lf 10625756967207516225564) (lf 128655343566906) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1531963) (lf 62127843434569) (lf 139104396091597)) (node (lf 100616656707747) (lf 34638576148527) (lf 68725987057755) (lf 17249050813))) (node (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 125907840311491) (lf 7181459523)) (node (node (lf 4093911069) (lf 138548666662936) (lf 4093911069) (lf 4093911069)) (lf 34638307581975) (lf 120410416439491) (lf 1049465172316979368)) (node (node (lf 2885984291) (lf 126457259802696) (lf 2885984291) (lf 2885984291)) (lf 104466155389082) (lf 132506252353737) (lf 61030076833871)) (node (lf 3837174991453258285064) (lf 140200686117047) (lf 1135030266232520908) (lf 140754602934462)))) (node (node (node (node (lf 11275534473) (lf 3219847) (lf 11275534473) (lf 11275534473)) (lf 8560081976655523119240) (lf 292768064666533936) (lf 15101321375)) (node (node (lf 3246879176145877778440) (lf 3293509) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 62126769446959) (lf 127007486173379) (lf 61029808365607)) (node (node (lf 6375612447) (lf 1474612) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 14832738507) (lf 62129722712165)) (node (node (lf 10773348923201055662114) (lf 131956428636256) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187765) (lf 15101272265) (lf 141303419347177))) (node (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 141300197728433) (lf 53332555735073)) (node (node (lf 7969822186296669536392) (lf 3277151) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132504104607917) (lf 128107132035271) (lf 57731273498665)) (node (node (lf 14966841503) (lf 126456051843126) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 30239321546787) (lf 139654083887216) (lf 30239321546787) (lf 30239321546787)) (lf 9298010295745849426076) (lf 423388398255423514) (lf 6577340466))) (node (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (lf 11879686315) (lf 13356277955) (lf 8302034753247350751392)) (node (node (lf 120407194820755) (lf 98966247473176) (lf 120407194820755) (lf 120407194820755)) (lf 33538661720085) (lf 1663051) (lf 132506789404901)) (node (node (lf 123708011454623) (lf 109964048269376) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205636650) (lf 62128917192781) (lf 9298226494919463764140)) (node (lf 127005875314855) (lf 69823216705567) (lf 68725987057741) (lf 1153060608667254972))) (node (node (node (lf 1252030385236402194) (lf 3211569) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 3154468903) (lf 125357748953282) (lf 59930162520101)) (node (node (lf 6241624093) (lf 102265856147496) (lf 6241624093) (lf 6241624093)) (lf 279253966913847318) (lf 981897982156300482) (lf 61030211084363)) (node (node (lf 3422871587) (lf 139651399532616) (lf 3422871587) (lf 3422871587)) (lf 35738222026781) (lf 1080987069898670280) (lf 69826438291535)) (node (lf 101716168335525) (lf 105015911309471) (lf 1135030266232406172) (lf 141304359002305))))) (node (node (node (node (node (lf 141841429446674) (lf 141304224686273) (lf 141841429446674) (lf 141841429446674)) (lf 128105521160359) (lf 140200551833759) (lf 69825498701903)) (node (node (lf 12282175639) (lf 3195197) (lf 12282175639) (lf 12282175639)) (lf 7449600047) (lf 56630151028807) (lf 468429893160960036)) (node (node (lf 10805813397) (lf 123156577386536) (lf 10805813397) (lf 10805813397)) (lf 104465954168982) (lf 5167996997) (lf 495455339820105770)) (node (node (lf 11476983971) (lf 1917034) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 14966907031) (lf 1974385))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (lf 58827831894059) (lf 106115691421881) (lf 14967070879)) (node (node (lf 119307280507029) (lf 3342663) (lf 119307280507029) (lf 119307280507029)) (lf 11215908654132681343016) (lf 44535120453701) (lf 495453140528185382)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (lf 4362543157) (lf 14832738501) (lf 59930565189677)) (node (node (lf 125905692565667) (lf 131956697071716) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 1794139) (lf 141303419314385))) (node (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 9445602264933595545776) (lf 436899747296051232)) (node (node (lf 50031738740763) (lf 3309933) (lf 50031738740763) (lf 50031738740763)) (lf 3691421747) (lf 114912455598217) (lf 7047274537)) (node (node (lf 53330676293663) (lf 105565599039546) (lf 53330676293663) (lf 53330676293663)) (lf 101716973658265) (lf 13893198023) (lf 139104127639781)) (node (lf 56628003266595) (lf 35738356244511) (lf 122060556427466) (lf 2072701))) (node (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (lf 12685025453) (lf 55530236715075) (lf 6913040483)) (node (node (lf 981886983952629915) (lf 1245208) (lf 981886983952629915) (lf 981886983952629915)) (lf 270246767524872212) (lf 12175328513094859710530) (lf 128108608430249)) (node (node (lf 864779649745649816) (lf 128655746220096) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559963) (lf 114912858317001) (lf 62129856929839)) (node (lf 819750800968704162) (lf 96114251522628260181950494) (lf 123709890977997) (lf 8523595838)))) (node (node (node (node (lf 13020446866) (lf 1157564759124345024) (lf 13020446866) (lf 13020446866)) (lf 128104984289445) (lf 9371810785588751483038) (lf 12913153249393756454942)) (node (node (lf 819742003801809042) (lf 3244351) (lf 819742003801809042) (lf 819742003801809042)) (lf 11745452199) (lf 113812943986883) (lf 15638241445)) (node (node (lf 14832345237) (lf 131952670539816) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 6241787981) (lf 130307900137643)) (node (node (lf 55528088969251) (lf 123159932829786) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311925) (lf 122060287819926) (lf 62129856716849))) (node (node (node (lf 1679533) (lf 3326217) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 141300197744825) (lf 17114587295)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (lf 106114751783085) (lf 3837283095438648967176) (lf 15571148966)) (node (node (lf 12819112095) (lf 102266795671606) (lf 12819112095) (lf 12819112095)) (lf 35737953443865) (lf 1695823) (lf 62129722662989)) (node (node (lf 125906229469349) (lf 131956831289446) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138589) (lf 51133398278171) (lf 1085497268139327664))) (node (node (node (lf 5570224147) (lf 3277077) (lf 5570224147) (lf 5570224147)) (lf 7315234859) (lf 9445602263833815416992) (lf 141302345490593)) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (lf 3959873587) (lf 128107668906121) (lf 7047258185)) (node (node (lf 53330676293657) (lf 123157785346106) (lf 53330676293657) (lf 53330676293657)) (lf 833265998702641304) (lf 1712209) (lf 139104127639725)) (node (lf 10847144907794660253730) (lf 69823350956087) (lf 122060489179290) (lf 8389361724))) (node (node (node (lf 98966248267922) (lf 3309863) (lf 98966248267922) (lf 98966248267922)) (lf 15906349229) (lf 1459221259950268482) (lf 7181492323)) (node (node (lf 1946378261) (lf 126454038577176) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 120410282221763) (lf 132506789159081)) (node (node (lf 1008911880453062808) (lf 1638472) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 104466222637210) (lf 123709085556937) (lf 69826572574799)) (node (lf 1035927981531652258) (lf 140200686117051) (lf 139103053766813) (lf 17181958366)))) (node (node (node (node (lf 145140366901257) (lf 3162371) (lf 145140366901257) (lf 145140366901257)) (lf 128104984289417) (lf 35738356260897) (lf 123710025195679)) (node (node (lf 18143619751945) (lf 3178821) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 35737953558569) (lf 7315628109) (lf 129758144315562)) (node (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 53332287234073) (lf 508967238280806448))) (node (node (node (lf 647215) (lf 3260685) (lf 647215) (lf 647215)) (lf 129205167038635) (lf 106115557171377) (lf 53332690051105)) (node (node (lf 6789122479188201341064) (lf 3195229) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607919) (lf 114912455614661) (lf 1908841)) (node (node (lf 14966579355) (lf 119858981978166) (lf 14966579355) (lf 14966579355)) (lf 106115288719541) (lf 6375989323) (lf 68726792429645)) (node (node (lf 1026919682631049378) (lf 138554169589866) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401697964) (lf 423388948615282714) (lf 811091))) (node (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (lf 4094009381) (lf 5570601027) (lf 123709890896033)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 92484965266054652776169490) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 106113677910173) (lf 131953878499386) (lf 106113677910173) (lf 106113677910173)) (lf 34638710399019) (lf 62128917192783) (lf 139104396091565)) (node (lf 127004935774371) (lf 34638576148511) (lf 53332555816989) (lf 141304224653533))) (node (node (node (lf 30238247673875) (lf 3260715) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 125907840344261) (lf 7181459491)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 279253966913945638) (lf 129206509461699) (lf 1080992019110232232)) (node (node (lf 3422855203) (lf 128656283091016) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 1008921229322191048) (lf 61030076833839)) (node (lf 3837174995301750325256) (lf 140200686117039) (lf 1008927827197264028) (lf 17114579134)))) (node (node (node (node (lf 13423018121) (lf 3227907) (lf 13423018121) (lf 13423018121)) (lf 8560118005452542083208) (lf 292768064666533920) (lf 140202833862863)) (node (node (lf 3246879176145877762056) (lf 3342661) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35737416605737) (lf 15503777987) (lf 61029808136231)) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (lf 3825655849) (lf 15906480331) (lf 68727060930667)) (node (node (lf 95119098552483) (lf 138553498501216) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 15101272217) (lf 132507057856721))) (node (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 141300197728417) (lf 436900847076180048)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132504104607913) (lf 114912455614601) (lf 7584161895)) (node (node (lf 8191210140627843104918) (lf 128655075131446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719513) (lf 7449862223) (lf 132507057873125)) (node (node (lf 56627600613411) (lf 139654889193596) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 122610379350219) (lf 2072805))) (node (node (node (lf 29139004497941) (lf 3178785) (lf 29139004497941) (lf 29139004497941)) (lf 11611234469) (lf 13624713411) (lf 9445746397716005191840)) (node (node (lf 120409073901723) (lf 100065759117336) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986916) (lf 58829979623499) (lf 128108608659657)) (node (node (lf 106113677893785) (lf 1572928) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205636634) (lf 62128917192777) (lf 9298240007367613317292)) (node (lf 100617059360931) (lf 69823216672815) (lf 68725987057693) (lf 2089087))) (node (node (node (lf 100615582834835) (lf 3244337) (lf 100615582834835) (lf 100615582834835)) (lf 4228243499) (lf 125358017388738) (lf 55531981545509)) (node (node (lf 10805813403) (lf 105564391079976) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 6644129827) (lf 1785946) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 6107586627) (lf 69826438291503)) (node (lf 92919941079177) (lf 140200551866551) (lf 1826911) (lf 141304358904033))))))
set_option maxRecDepth 524288 in
private def p2435812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb40818a0097af0a2c1478445074228025eac30f062a24741ce84448eb71c6c38947518ea61d423acc759005e1d6a5e9c327062a257c1f4893497a3122c43d88a191ae22825e7c6850d1219ac2364bcd8cce1da43514bcb83ba0c125e4c6cd16752f1e16783d906bd2f164f387e517870f24498440d83c60c32205c40d0076102a5e0c5df0f9e03d43204bbf8be217cc0184bbd8c062cfa5ddc43b085a0c121dac02d005e0ed25dcc13d081d2ede2af87610d821c7c3c94bb58d761a925d9c3f301060c1a5d8c95506fe259a5d7c5250aed2eb616783c305ed2eae20087f097530b24163892e974f04e42c84ba58cce19a44d64ba391ae20f25d0c45f09fd2e7e18d82f8973b1fdc3f783ef1029232e46b88ca97370b2416f4b9987fe0c325cbc2a50f352e5635c8682972719bc3b98b4a97230b1c18a82f8971f01d42c84b8d8016127c047859097170d242224b8987821f925c3c08f170b015c1b74b83832e0b8a5c0c1d70d5d2dfe00981f496fb180c3f14b7b890616225bcc3c90fc92dde1e08a4896eb1ba43da4b738cd21a125b8c84100712dbe33b87bc96db1dcc3f14b6b87b21f9a5b4c7fd15b52d9e38d8b658ba21f2a5b1c72d0d052d862e887ce96bf1c6c3d84b5d8e5a1f2a5adc7610cde1a825acc78b0c7d2d5e2af85950c7d2d5616382de967f166459f4b53832e28ba5a8c1970d0d2d3e38d8682947b122c51e8038969b1da43f14b4b83861a8a5a4c19705bd2d1e043833f017d2d1604380be96870de41af4b41858e1ef259fc14f0c812cf60cb82e696770a943ca4b398ba2198259bc7630fc52cd6334871d0d092cce01484e5115220c2598c1e30d692cbe0f186b2965b1dcc3504b2b859e0be2594c55f0f252c9e2af879a964b1dcc3514b23866e113a590c46b0d052c7e2ff85c6963b1c8c3e64b1b83861a9258cc6690e3a1b243414b178292017c04c481b91b2206a58ac14d13ff27fc01c4b1384ae09442124b11858e0be2587c70d0e0e142c2724b0d8ee62aea585c147079a108a584c05f05c12c1e19382c906f20b7a582c6e70d592c0e418802896030ddc3e749d9870a1f3a40cc9d91065205e40c881695ff1c8c3e54afd871e1f3a57dc71f0f952be601c8781108a22fc4684af78bb2176c01448a991ae22a21dcc45f0a3611fa1dbc3b900560eda551c57315452bd60ee8220949b0ecc5264af383c21aba578c33d06092bbe0b185f30cbd2bb625086ac95d7149c23c4ae9893e1ab2573c52708fd2b961948ae38026027a25dc58b09761642570c12d0272112a501c5ef14052b7e24d846295bb15043d94adb87ea1fca56cc34902ca02fa56bc5a30cc52b5624b86ac95a7186432d4ad18dc61aba567c4990b192b3615f84469597074c10f4ac983aa0c22563c1dd06112b1630c8ac3892a163a560c1bb0d692afe0f18308957b06ec17b4abb879e1f9255cc3cf0fcd2ade01c83e31123210c4678890956b06ec353488791b2221a559c3c90fcd2a262998a8894a70d0c5294ab185661112423c343057e1112413c039104e211a557c38506bd2ab62af86449557117425147518ea200c2554c77d0fc52a9e30387e8954b1d543da4aa38ea21ed2541c75515052a861fa8a58953f1da454ec6670d412a6e33386a495330fa41834a9783ba1aba54ac3ff06dd2a4e3bf87e495230a4c0204a8f89061a82546c60b0ef21faa545c6070c8a2a2629a87e2950f16742c54a858c22162a541c75700611aa63b986a895030b3c17b485791ae215a53fc5ff0fcd29f609e841094f71f9c29f87e494f318942e44a778c5a010242cc8d910b129d61d1836e94e70f043f34a718ede1f8a537c2bf089929b633786a294d70dfc3e74a698c4613e42e74a678bfe1f8a532c49f0b21298e31287f694c30b1c1714a5f87de27a252ec6030fcd296e2ff858a94b30cdc1834a5789321ab252ac6270b21294e15f844e94a30de41ae4a4f83761aba526c3b10061292e241858c94931da43f24a478c4a1642522c5d50f9d290e24386a0948323544364a3f89321aca51ec841147723544524a398cde1ef251bc7730fc928d624c86b49467200c2ce861b0cc521de42e88cf10ed28c6164838505bd28be3338684945b1ccc39a8028945709d41154a29847e1c62513c6690e3a1c1a512c6690e461c12511c0d901c2037c511800f046608e401884eb0081288e06c80df09de13d4018822f00812886334870c943f1d844cc4a1d845e0dc250dc7f90fdd286614b8794942f1c743414a158ec21e4a509c0d106dd28460c582de941f100c31787f6941b016c1714a0b81c21722504c1c305ed281e2958710940b164c2c44a038bda00c2500c7130e3209bc28f803093ff20fc4fec029103b207441949fb83b60a524fcc7610d45205e40b800693ef13ec38b49f5800e00a440b88d7106127ce364868493e320f446b88ae93df1a944cc474d8e9e1d3401849ed89f227ae31485c693d30e741b749e787b21f924f2c38f0f99278e24c8588891f123c4f0c4f508c5277e1b585c893bb07240e589db800e00e440d88d9107d276640e89d7907e00e24eac45f0e21274e26c84d70a4215ea4e8c341017d273e043858c939b249435f892893970c9c49849c992620cc447d49c7930a1afc4c449c5938624c4193891493870c5418d8918938327044d186bf134d270635d86c9135d) (ReplayFast.packedGroup 6 0x1f343e58683072e0e542ee8457186b00a423688351137235444d4bf7985a0c4c1878add126a0d0c48e843b058e129420a81f117ee26346198c351012260461b8c3b17a2261424c8c1b187b06ec3594bd1979a072c5e84c3b986612940f8827317a2261424c8c3983b61aca5e8cbd1153d30de5be897f0e3a261c1b6823714ce280c2e38a230b9130d63c3898b0e5a1e4c5ae89f18a1e27c2619c7691863295c4c24c2f84f209dc17b4c2d8dde2624373898506262b7421d834917ee263454f87690906299c6058590985708f41b64bd18cce28bc34187950f26066422982a70aae2f425edc44717b6088a614c8d91131309e1d18bbf0fb9309638e8986984701540808070984306140db4c1f830e0db260ec2c71422088a60dc2fb00ea16446048a6713190c4e1898bf3930a2fb624c8b04941b06ec17d431395ba24d40f88313141a19ec37687c3123a0b1c18a8bf30fe22634607844708920a5c15f82b913121da43cc854f17da239c60b87bf1315305e18a876918320b1c3f283e107be305a60cc1c90ce61a8a5f6c6ed0b42006c0af8bed09b5303e1bb83a307420e7c16f8c1913152fce56e8935094a2fcc14b82bf1312303c4c687690f2a1e6428887bf13e3263440686330fc61f94544856102520f7c4f84bf38dda1f0c48e8add126a0b1c18a8bf3183630744c4880b17d60ddc1d0839f05be1d44018818b08ee1a5a60ec7bf131a1da43c3880d0fc617fc5434c1b8dda2b7449a87c3123a0c5416387fd1006262c5f5837707420e7c16f8c198062062c23b87cd0e361a5a448c76b0eda00e444883e497e7168400d80bd017e016c22182e30316088a506c983141a2fcc3f8898d1822262415f86ef088e30561bb83a307420e7c4c580310ae21f3438d87b498231da4609898b0746111c224829705721e5438d87dd177e2ffe5f7836e97e728341898bf3182226345ff8989057e26244058beb087e2f7a4f8c9f100712ffe5ff898298232fdc4c14c0f856630265078c0394ee1fda5f9c9830dde26245f9898d17ff1da454f8bfd8906299c2c84bf9847e0db25f9c6ef1312260c3fe880313162fe44c04beb86de2fbc2224a0d93060c4c2d0801b17d602fc4c08159141a303c4c58c1117fe2fe44c64a0d8b42006c05f8443141a1bbc11082230376062c3338bb50906300a506c5a1003602fc2218beb13022b7449a8415131228345f9898c97f714942694bf38ed2199c25281f117f61cbc3988bcd153e06ec0e584830432062c343846508a611b4269889b0a9e23543cc887f054d28363fe8bf913150c4e56e893503e201d45f9867b0dda1f0c48e82c717fa2634189831505f20bec1f083df0376072450688e7182a262c6048297182e0afc4c44c178ed21e543cc8735151200e441f88d9181b20cc4328a2d033a017c1714c09888e086c5edc3771421283637680850b42006c0408221043e0acc0d18041001e12545ed43138dda2b7449a87c3123a0b1c03a8a0d11ce0c4c17d81bb181128363e1891d0dda168400d8315058e0bec0dd8221043e110c0c58a0d01812ff63f88add126a1f0c48e82c70dda01d44018801062a0bec0dd8bfd18133024605cb85011e04cc1b74c0986ee10f46054bfd8b42006c3fb862d0b0e274a5f9cadd13062ff44c68c0917e630544c58c1713120afc3778c0d088e04b41bb83a10f9a05a438d85750f69305e3b48c12982b0e8c2248b85025a023a609c72d0f2a1f3414b8377088d30464c482bf0dde111c1118221073a0e7c0c181b6981f006c2d083a3088e112415982b902be010401884950ace134c2388ae70a521f72604cadd13062ff45f98c0913122e1c606c6ef057e2f7a605c2df0316086a5c3c12d087e2e1a604c98d0f0e1da454f8483181220244c083a315ba2e140478133027604b43f184450c060ae44bf8a030b9130264068c078fc61674602c5ff0b112fce4c186670b42006c0408bf313120afc37782230442062c0c1800f0922300e26b84650d0d2ffe3b48bfe97e7260c5fe898d130616845f94c018ed2299a5ffc72d17f52ff63f88bf797ee1fda5fdc6670d0a1e54351818b052e06ec10c4bf78ffa262c400898910062fdc4c04bf98fee2fde312897f17eb17545ae4bf38ed22fc63f185ff0b12120c54f4bef825603fc0b44bed88ee00c25f5c01b02ca168c05f4be58ba22bea5eec3770f992b7619e830503ba261456e896f0d8a0cf418281bb03ba261454c808d03b201045f1898d03aa022c007849b17ba1a8c333866f1306261c27b87110d26118a5eec33d060a075454c808b001e0764046804103ba26143b487731312261c15f84f717ba1c4439f87410f892b7619e830503b22a64046804103aa022c007849b03ba26145f286b7138e1aec15f856b130611cc23184d115ba13d42ce87af100e25fc4c0871b13162fa62ea87ca97cb0cf418281dd130a07540ec8a99011a0104045800f09362fa40dd8be3131a2f943514be98cce19bc4c1898708e62f9e27b846297cb0cf418281d91532023402081d503ba26143b487731312261c15f86ef0ad62f743d987af100e1cfc3e24be38c5a1fda5f0c80b0aea1eca5efc44d088a201c1bb83a1073e262c3e680310e3615c43d74bdd873a27a4222836d026603fc11b804117b200c43a1871097b711cc26b4bd989da13dc018800f074203541b74a0186ea)) (q (ReplayFast.packedGroup 6 0x114c2374c3f8e6e1ce40144c3d8bbe30ee1cb87ce986f1f343e58397072a17740144c33850e0a1417b4bd987c22f4630487e688a3260415f8add126a0e7442387c30282260c54584510e361c8c4c3836d17d608dc11f823d02b201045ec871088a30e744c087cb0ba217742ea897f17d627a41b681591446038411285c70bfe188c3f3804107be0f8411e82390072261c007883f0cd2114446c870b11561392420c819145901c65e882f512de01c41a488e715ba24d41a1891d058e10ec187841503e22104404898b182a0c4e3f283df07c20c4c39a8c31145a20c441988d711b220f443e8039054e15543cc4c3180be0e5c1704c1586861da406d89850dc21f12420c7df0b361e1c4c0880d0abe210460a486d87be27fa420c55f058e0c3c3b887690ede1d8c4c28987170a051401c884111aa21b461886af0d5a06ec24182fb012a12ca618c985058e0c3c0f882070dc21ad44c184830966025404b82fb05c606440e74bd197a226325ebc2c7062a2e1e1cb8a190f9d28465088696943303ec170407197a2263403882f512de28644c583a3101226042ca855f182a1da43b18985130e1ab45c286af0942127c0a08c1f17ae2bde6068040943301c45e8898d0f0e1f1c40680db0c662b7449a82f512de07c450c872d0e6a260c3e1891d058e0c543f287e307be0f846188b87052e1e642aa8039107e210c46c88cf106622f4516860f072e2bdc3e74c318bfe1cb44c1871b06ee0e841cf87cf10720b7c01885d102f2062c3de86970b52146c60bc5c712fd28660388bd1131a1e1c3e3880d01b62b7450c8bdd170d036e3b489850d5a1abc250849f03b6075c020800f0c3a057406d8c0b811204fa038c2f512de2f444c6807113160e8c40489810abe302c60ac793186e303e3df898298170e8c3b489850ec6261c17a896f0b2a157c5c2814118161112606cc0906dd2e1632286470bfe180c2e8897f0b8e17245118a0090731cd43e782df05c2067407d8869107228b2189c7cd0f260c4c1cb83950ab6207256cc029107322fc41c407197a226343e38787101a30346078297088610f410b80710dc2260c396879480e31e1c56e893505ea07c44c286f10cf61f0c48e8c1711ce167c56c80c1170a1e643f180710a9e17fc087865c981f2f444c687c70f0e20346068add126a07c45c38377073a10fc48e8bd5058e1f343e782df05c21cb439a80fb130628b43708835130a235460c88670339303656e87690ec626144c386e1180e2e1c605c2b3040a1ad4250849f008228041b7823f1813036c0074c07873a1f125c3c4450c9e19640b28b870b152f463fe880317a2262a602c98717ff1c7c3e64bd185ea25bc4c087f70bfe18945ab89f18baa25fa292c7ad0a4a1eca220c7c312390c4e3ca87cd072a0a9a17ac3130692110417a89850dce27c44c482bf182a2f8444749f186260c3c1a1891d15ba24d4163834908821fc44c68bd105ea2614373849913e22ffc603888e97ff080c359489d971e0bea17ac9f106260d2422082f513120afc37787f1131a3054447859d0aea22743da4bf187462a0c0b1844a913b1c6c44e8b5986ee0e8c3e6898a913b112c5ff81630d421d4422dc66713050bd64f881f115ba24d42528313061e0d244738343123a11043f8898d058e30646028bd108b616745ac8bff17e21a844c186710fca0bd43df889d1316050460b82970895116e3f8898d058e116c6064bd186ee0e8c4c587cd0e5a260c3768c0e88b7072c20a88e70fe226344c0845b13061efc4c58c17052e223a22dc667153e2f4422d8c371315301656e893506260c3c1a1891d058e0d2422087f1131a27c42c98bf113061bb460787e30bfe302c2c54bff890630143f1445b8e5a1f34341839508a6116a5acca67186127c656e893506260d0c48e84410fe226341638bf3114b12943b98769130e262415f86ef17c21eb44c0871b0e7e1d044c1898b0cce30ec3de489d813a026400c805d1056206e40d8006911f2ffc225445b8f2a1e4c153850d110211b445f889c88830c4c1a488e715ba24d41a1891d088210ec18788a513061bb45ac82c7094a07c46048985111e26344f88989101626042cc87e30fca182430383df0072303441e82f511ae20a400c809b00ba277433886a108b61ef24f8c983094a10543df89f0981b0bec5fec6a700ea2ff24f8c98d18320b1c4c58c170fca09e44f88735181a0a9c46c887c93e3262c3c3879313e21f2a618c2fb0d4e306e03a84830b1d223e20a88010ffa200c4c4898b111e2602604c6ed09321acc0dd81db1835223e163888f03763022606c7351819302660487f7052a189411e897f130e30b62ea8afa911f30643ef835505f61a8c17b86a7024a01dc3388483000e207c46a8c1b111e09cc1f24b5996b2263461989891862284e3b989870e7e1c4c11b87af047a15c42b58031142601025acc8010ffa200c3fb8989131626042ff86250b3225fc2ea8b590f952fde153881d8052207443e48a5985a0c4c1878add126a0d0c48e843b08820b1c2528bf713122004403880b131a262c4c08c3f0fca1f8c1ef83e10bfe181c01c884111aa229462189850932164403a8c3d05f5310e33386a10f7a310622d848a987f30c425286670efa1dfc3b987bd130e30ec38d87370e721ebc2b8856b06da08f411b80410062045407589fe9877) (ReplayFast.packedGroup 6 0x30f45ec8a8b186600e441f884511b222fc41988d1186e1e04358c72b0e5200a231ec96f087226244058981100e262c400898d057e01c435b8add126a18f44c387730ef61de44c286db0d621ebc40c8c1f03b6309c1b648198442006c5f546b1857e1ac236dc1f1068624745ec8039107e20f446c88d71066230c61b87230db51ac622881db0d6212fc110463d80e21adc31e8819130920c60af8bea90330db411e84508c7b10e44c48801131a0afc03886b70d76284c4c1456988e6118a228c6af0d5a307c228449386da08fc3568451892e124c57b443980e21e245ac80710d6e0bd44c680db05ea1e1c038880d0d92303a17ac78700e21adc4e386d312de1fdc35786ad03b6125c0208203826e0dba038c0710ad20d241018989057e0bd44c583a30896223c5f8816302ba210217ac8310406262415f82f512de15a41a488e70686247456e8935061e114403887e30bfe18f44c0881906ee0e8421c839f0f9e00c42e888398ae6198240ccadd126a0bd44b784510ad20c3c1a488e7068624741018989057e20c431e89810fc60b1c038844b02c6057441c8841130a1c6c3e588191132261a04cc05d013122662e885ff0cde28e438285a910fb137460b48418f621eb42b9856d042200c4020822f04e118f631e89889063080c4c482bf0ad20d24038883113160e8c225888f17e21ec432b87dc9063080c4c482bf05ea25bc2b4834911ce0d0c48e8add126a0c3c228807110820ddc1d0839f0f9a00c438d88310f6215cc4c048418406262415f856906862474228807105ea25bc56e89350896050444c898102c6057441c89850ee620644c348398dca1ecc29287ad0ada00c4020826313f5206618987b106da15cc2f9c23700610c4e3a187450061080e17a896f0ad20d244738343123a2b7449a830f08a201c420a81f104060c4c4c583a310fa260441c89871032058c2f9844b0fba0a5c38d879490732cdc3f2812910721c746074839858e1e543c98c2f0aaa00e441e88d710f60a9c129825105bd20663a687dd177e17de11b836c86270b1c18942038ad20d2422880710ed21d8c4c289870bee262c40c821504061aba40cc3a30896223c0b1874d0e261f7411b8bbe8bef11442b48343123a2b7449a87c70bee30544c045f78ede1dc44208bd9103230da2b4c0710bee26042b48989057e111c1bb83a307420e7c4c580310ae62d7c3e645698bee2604228807115ba24d417a896f174624742b48839052e0ae43cc87950aaa1c6c5068315058e1f941ef83e1007220fc46c8833170e28b241cc56915ba24d45d1891d062a0b1c2fb898100e20bd40f88447089a0ddc1d181651316007c6098bdb0f9a260c41c86e1183226122b4c5f7130211440388763130e304415c856913160e8c5df84490fba30fe0b1874c8ad317dc4c08c1105720acc2288769130a01c42b4872d13061b8406d45698ed21f341bb844902c605740188569008130462288769130a01c422383a301b61b846034ba38bee26042288071073a1f0c223844913060acc15c816302ba05940208031182215a460987c1131515a64c285690ec6261c2768619094215322fbc45100e22b7449a82f512de16542fb8989057e111c2268377073a0e8c1d0839f028224744c58031058e0c5444c82df0f9a141412c8bd9187a1f94545886c970b2e8c01c45f795ba24d417a896f0b2a1144038855f187e247416383150bee1e4c3cc8297185e111c22683a30282262c3228607108117de56e893505ea25bc2ca855f187e2474319845100e21dc43b78763130e2e1414b82b90f361c6c388884113160e8c3ee84490216147450185f690832f6461e8840970b11340a08b84987f1144038839d088e112414b82b305721e643cd89e90ec61c6c09580ff130e010401884ed0e21309e131824288a311444c6487d8c660b1c47384150abe1e4c3cc829704aa30bc153887d11b220cc613898b0746223a613cc3114592836613898a8fe7186c3f944518fe201c656e893505ea25bc0388989057e2004403880b131a262c4c08451061e0d241a188e7123a18f631e88318b2a30f41638bd903e220c43f287e307be181c01c883f11b220cc4328c3f188a1f3c1ca80290a22145432384b5012a025c17d82e302e60672418c2c70b2a2f644c488991062181c29a853d0c7e12cc3e4809705c120c61638c330e3630f44c48039107e211446c88bf1066234461f8c4513061f3c37583950f5e00a42a785150e5218fc25687810fc21a7c17b463d97b230dc41888d7107a18f43f287e307be181c01c463d8b2a30dc41888d7107a1f2c1638bd9113230cc31e80390efa14f44c284b30dca025450686ae88a32b7449a8071131220044c6880b1302201c4c582f512de16545ec82bf18861f943f183df0c0e00e441f88d91066114448e82c7062a30f461b8c450f9e0e5401483770a2211140a08646988b17743e4802904b20b7a621cadd126a01c44c48801131a202c4c0880713160bd44b7859517b20afc20a8451123a0b1c18a8c33187a22640a0844506ee1f343e782e105be177431e8259005220c441b88d7119e20f4431803902a214f404b84b29133165461e82c7062a30cc5ec81f1151600e441f883d11b2235c4198899105230dc38d8c3f13061bac3d7854f0c8a191c3f085dd0f9211bc17c82e101260052237c4b3096a))) (q (q (ReplayFast.packedGroup 6 0x1c441318718918b053c19784249183097c0d948bf859e0f0c18b8a08916f253c2ea894c916b065451748ab858e2b7244ac6b9153d222e1f48a74858b0a241624029912a00a2003c895000d20be44a882e807322fc01c4823917e208a41bc8cf106d209646788249043233c410481f91aa207a433c8d510cd214e46a8852909b2354426482d91aa20b233cc8d90cf10b5e46c82d691072364462487391b222da438c8d91155219646c887290972364432484591b2212a421c8d7111520ee46b88708cf3230433c4583916a160a16bc88305ad00e64228038906f210c01c4029907600a241ac8350051209641b8028800f209400348239046001a410c821000d207e40f800691231da44484ba18cce2ed258bc325162d1aa633786a896ef1ae45e64b5f867e2eca5a9c6bd16a52bbe4048aee9457097c6104249849228aa5acc51b17412b763dc82d103361a12162c25d058928b60a78325083d283608885fd077f00bc1df49fb94ba260241fc01b017d1b6e3b187e48c7b13e42e344938ace134a220c6230b8d01c603883eb07da010422084930c7a0afc37286db0f6518f6249807107d224d41f583ed00820f0431e8343123a0b1c1878a13040e20c231ec989092601c41f4893507d60fb4020883f130218f43e0891d058e0c541e088a585ee06ec418c4a10d6918f603883ef131a262c24983e9126a0fac1f68041078218f448e82c7062a284c37089830e5a1f343f38377141918f6249807107de26341f483eb07da01041e0839d0f861f9c25089fb0d59124e2498985088201c41f4893507de26341f583ed008214bc1e08831130215b456e8a2d06920d0c473891d0fca0b1c15f89850c7a22943d987b112de1bac38d89830cce1a0c3f382f705f2119c0938abd80ee2772516c07107d60fb4020856d057e0fbc4c683c1145a2af43f24add80e20fa449a8bd306422474473839d02ca294a55ec7730f620c4c4c34a2d8742058c227483180e20fbc4c683c110621f92511c15f089d20c64c2807107de26341f583ed00821dcc41848338d9e25ba220c071088220cc37283ed07d628465768040888301c441983e9126a0f0450886e10f86110448e82c714272af43574a11907e260403883eb07da01044198aed106601c41f7898d101210bc21683e907d60fb402083c10fce283625089fb8bfe1ad410085890b22167c047805305de1f1241fc98900e20fbc4c683c1107e1f92461c4f90e2120fe03883ef131a0fac1f680410ec620c64c383c10fce180c418483380e226141f7898d07d60fb402083c10926202c4c087e50fce1dcc3018987106325fc27c8a6906d61c623c4c01b09b1131e27c854c8927261403883ef131a2ddc4c44451980a262221ec59d0b110bd62ce84d882af0f7c3f240db80360302038c0710d6e055c06d896f05ea261436986cf1312260c15f87ad0f661d441d0844b02c62bb45d742f58d8a01c206dc0710d6e036c15f82f481b7036c1cf83a10062055c03886b70a4a0bd652b845081b701c435b80db057e0bd422840db82ae036c03886b705ea112c35b8985138e1aec3d689830e7e261c337849282af01c40ab82bf13121e240ab8071098e1adc21e82f4898f055c15f8451938e01c221fc70f0b99055e06d80710d6e055c4b786d30d8a26244c28801101626344c087e30bfe180c4bf8aed0d5e1ab422881db03ae127c21f8041001e037c6054441862a1102228c7e30c0625fc57686af03b6010421cc0df06dd055e56e893500e21adc0ab839d07460e8421d843f073e24745ea803117be10e44c583770d6e26243648983180a11dc1bb87490d2e1abc0ff8c1c88731adc4c289c70d7615c44c187510f5d055e0ab80710d6e0bd635781db08a1055e17a898d15ba24d406d8071138e201c405898b1302055c1878343123a0b1c61e87e50fc62f641ef86070c0600e44bf883f11b220cc61b8c450e361f3c1ca80290e52261c1b6871114460dba0abc071130a1aec4c18445138e036c35b8157130e19bc24987af0ae210e2249c71b0ea203fc1b882250e0d10e622287af087206b441880308873088c263869682af1cfc1b687110f5e08f411b85410ae201040ab803085eb01c435b8add126a20043fe898913160bd43648377073a0e8421f839f130624740188bd50f9a0b1c23b871b1421036e03886b70872036c15f82b91312271c36986c90fe225bc4c1898d0ec6261c24983a1006211dc3a48697113307ec35744938566124a447c0ff08911e26369896e81b701c421c86b701b60e841cf80310a4a26243c48b5881b710e403886b70896036c4b786c50da61b3c4c28989130614943d687b30ea2058c420c5770db7150c35640db80e21adc21c84470692036c4478be11311036e0388439088e0d243f8898d0d6e036c447463d8d6e26144e387730d761eb44c3873f130510e603886b715ba24d421c8989057e18f41bb839d074210ec21f839f123a2f5401882c717be25bc36789830ea21ebc2908a108c7b10e44c48801131a201c4c58add126a202c4c082bf00e21adc31e84a50d9e260c36d830f068624741638bd918661ac441e89868d6330f43bc8039107e236441986b1186d20f639f87110f5e20662a085190aed1b6e0388439131218f43678983101626042ca86c510022634403898b15ba24d415f84450f86050448e82c7062a) (ReplayFast.packedGroup 6 0x107a4cacc6919f233ec4ca89d899f733e46348cfd065633e46348cfb19fb241c482cd0d120933ee67c8c6919fa22de45b898f070a0b244ec8a7186be16ac3f348b7870a2e6c0c682c905c231e4659898f07b60f741aa88b713b2145c2ed89fd15b2275c43c88c70c1633ec67a8c8914e21cea67ecc6919ef33dc6868cfc99ef343467b4d0f930a1da44c44d0d8baa2762685c11f009a033267cccf913193426092811b0139341e33386bd0d0d33ce0908cf299f7011c02583610f7a09fc67d4cf98b4e31a467c89071a0b0cac67f4d0385920e144ec87cd0a2e31e461888b98bc2209445c4cff870a0b244ec87cd143222ee28b85e1117631e40144cf998d233e467f890299a30e144ec87cd0bba0b245cd835d0fca09646684d01808e018262ecc5d00c133fe2d3832b19fb0b241c289d9187a0d7c3f385dd0c1233ca67ccc6919f233f2640c5dd190133f62d38099061e0cb41ec83c111f631ec46d409987b223ec1e483db07ba0f04164838519fa16644ec8c3d0f9a2e6c17085dd04b2017404c89fd104a2c0c56c87e313ae217441d88c70d621dbc066873b06c206441164cfd91fe31f446d4c5593fa31544eb4cf998d20cac67c4c558c0e332c54485dd18aa191267dc701045902661ed83d907ba0b243038637106e275c42e885513fa093c1b080cd19ca026267cc5a719ef27642ee8c3d07b60f741648385173631e4679818d13fa2b641b089d710f2181c11686b10fc533d65cd8c7913eb06344fa4cf3859231e41708825008e21740664cf198f227f2677c85716051c0e381822c99db08b41b04ccb8c0e332a634cc69123933ae621863e99d324a43b4892499cf19b4335881a98d331a44c04ce5809a01f2671c297089933860c3824099bf0be43f38a5b80ea296a66ec3791459336e4b683c3128933660438ace99af188c0204acf8b422b3a66ac4a10081334e06185c899a30a044ff4ccf8fba17241bb8ccd81860d7a62bc2f91866315c03d4ccb951218fa664c55f12e5331e3b4896490ef033443b822c993f08d43894c69993e31a44c54cc5861a161c35a4cc3802607da660c7070a161c3265dc013096932d624f86b498d32634164890306561efc4c181970da232cc1bb837907060e044af82e300b631a42ff86090c0e32d43f289e707820f6c1ab893513ae2e144fe887b1972261c65f89890e821f742f78cbb140532fe3978cbd8aba1e4a65dc787057a0aac225844703e60cfc0dd816915c20c3265cc6690e4a1c1a65ac9030f7e260c0cb8c6b130e324c4c28cb50fba17242e3874f0e9a034c06b84f90e1e13ec0dc800f031232de0f080409927065c3338b530efe324a635c6690ef631aa634c32b0f7e260c0cb82c90da20b8c02d8cb306f2257c1c0838306ee31a43f387e3130e0f741ed8cb50fba1c6c3a086890d0a2624335866d0ede275c5c289fd1036217c2ae851300ba05443214cb58fb2280c38887130b8613e427d825d046208d4007804115c20162076c2c907920de40764cb3832e2e6a658c1970d1132be4dd8769136103b6170835f083a28b420f804701da0a64030884d16e132b65b9898699572acc4af4ca98a922d6264fc91d193e2602653c499178532964cc87691339327e4c68c9f1947180c4bf4ca1865631e61648c78993f240c195897f13161f9c3f183dd07b61efc4c181970da22e6c634837707060e041ac8987191a1c6c3a0868513121edc3b785b713ae32762e989fc991b1c4464687dc99371da44f34c998906225264bc55f0b2e18fa64ac581103d323626e8c8c99271a1c4eb851513f9324639e8029119131a60cb866906561a146348b9a991f1b644b94c8d8ba216e2645c0870b15322633a8c878afe1ef24edc1c1037e276a642c14d0c81320e2e98c818ab218fa63fc2a5083931f619f8c7b810e0c1a63cc38118ef064c16f4c7583f207dc0b981d098e716042bf80c713b525de4da855f12ed31c61ec8a0898df0f6417c4c6d8daa0a94593429b85361e62635c68513ae1c944fe4c698fce1f8c3bc87250e4e0e0c633c3dd07b627fa632c37705bd318e33487bc98c30184410884e98bf03244fa4c5d909a20d262dc04d0b79316616487bc98a7314c0654c5790a62dc262ac151104a218a629c85913ad31466288331064e23e2628c8ff06562462627cc4f063e0cac48a4c4f91f20c5447d48d586f22352626c62d189718bc0204c498a8a152c26c4c4787860dfc20e4c45847e2802621c55d0aae27fa61bcc3711f60cd446f4c3786420c7c46d4c2188be173260ec93f0e4624ea60ac335002607e24cac9a10baa2652609c13102d130460f086b498170c4c3884c05807e152438c88cf04812f0e37186ac964b19bc5924ba397862e8a5f8c3c907b224c25e1c7e716d62f0a5e6cbcd17d726e439189aa97bf2dac4a08b37127d2f6e4dc89bd13662f563b0870497a704dc0714bcd93722d244d54bb5974a2ece39186829747251c55c892e969319a43414add95ba26d439189a692e326ac48989b3128a199c58d48e591ca16542cd88ea91cb25c42cc88e4943f287c4cd4add8e3e1cb44d24991932e1664476491f932e17544c848b7916e247c3e54a9f81160c1a48fc7cd070a24842ea891e929b097438948d9805a038a46bc711119e1d7a460c185118122de45b87ca91ab0b241918b48862f0f0c18b841c919f)) (q (ReplayFast.packedGroup 6 0x12e422e847a9a33065c59a4c758fc62cdc3b489ac95cb346438942818502240a407c61d0c320102140cd2718ea203c19582811a81203e63a880f1312262c6938d4700421efc37c86d50f7e25bc6b087e513ce2b94305832b13ce1f9436a898315ca25fc6598a890bd20ddc6a887929ac31b546af853f0ed23584306832b0daa32844c18cb313ae0e0c4fe872f08d632c26b0c32b0bfe0d544c1898512fe065c6a486af0b3e06ec5bf88e69abf0f6c6aec7710fc9356e4738d5982ca0cfc2244d518e361f726a3cd270fce2dac3f1876f00421efc36a8ae5930624d45728d4511cd31d663a832b1a8e35064dd8d5112d531d663a8d4113112cb63378b2c9a8335044c54d5789fa235a6a0cd411a4d352657785e91aaa17240ae80e300ae2a126a0c5ff181e16742c484830932338e44a898499a307e40fa8277055531d6252880f1a4e26246a0832b0daa1f9c5b587e307820f741ed89430ed21dbc5b889d7136220b45208cd111ea005c0b2833f19c631d26a0cd271a8235226aac5e90c22197a6a9c5611a9700a44594d498fce2dac1e0832b11ce1efc49a816513060cfc65983770891350636a87e70fc61dbc6078ae586522c241648c791a263504633428186562b941408d4b1a9217fc1e48bf111c6353e2cf8c8a9a970a041958c791612352c6a4cd4912bd352e36a83c912ba004c2cd8d4d1a950a0619582c912d20f241bc8c79160e0b841af835d14f61f940c68123008e03bc1408039106e275c40d887910ba08b464480cc95cb0cac31983551a9e354457288e30fce1f8c5d183c10ed225946a9859f010e0c340f2858b0c3a33526a9c6ad0f7e1be26a8c3c91a912b96559895d0fce2dac3f183dd07b61dbc41b885510c62b926a7cab312d13536544853b0965352e3f08c670ab61e4c28a8cba9a8b059419f859f16892b96195859b16120554572480f9a4e35146a3880e9a930de463f4d478f7e257c46a89829a8b20244c54d438b3a278a668c6d506560b246688d410c1e26a26a0c1970e5e0b8c342805d19cd34fe69e8c811606325e2ee87330f9532062ef83890f9d05162af8597192e320432285df028934f61c38d3b8e6a1f3269cc27b050a07da69bc3870f9934d6045800e9a671cac3e64a578d6e295a693cd27123934361f98d0c956b120c55a4d318bfe34be2d08c8a9a5b117c28d847a9a57249464d8914979f30a44fe8195179d34a641688349a4f02644c64d258c7e04743234d238aba14543c94d218cce26ca67fc27903ed33ce56c8879070a0b245188cf319fd347e15087350f2934763b8822d15b221e267fc361031a08b267bc1bb16ed33c638887d70b8d33461948b0919e105160a289fe9947151c27f48b79946171a076c84d00c102660768099120e0cac45b832b0b4e33fa04cc099120b0cac481409981da33dc48285a701321f9c53d8609187a334267bccf701d9346e41d822c9a2f175c68b4d19844a0d72572c01315ca027402e807c9a2f03142db4d118b6e14242de4ca3826e173264ec151106e218a50cc6450a1e19024cac6d90026344245ec1e50d691d1e0ef83048cf3070c5404635800612320bfc2c902fd03b607689808c1f1b7c52b42dd906e22f430740ed932a03b465189030fce0f241ed83dd0fc60b74194898b12fe257c2cc8807194226243b78b091a2627f462185d30c7d0b763f383c90fc6262c4bf895f100e26243b78d1319420b742eb8c9c85bb2dac49a87e30ed226144738b5719b225ba076c99505ba03b448187e707920f6c1ee87e30c6a0ca44c5895f1942201c4c486d50ede2c244eb89fd0a2e144c3df8cb1130518d63f383c907822dac473893518fa257a0bfc383143103b648186350c0e18242ff85d1059219e4194898b194203b42e4895f01862c2440389890daa345c3f283630ec61dc4112898713ae21944fe8713045a144c3a3818d02fe1a1c4c14d178fc2344c3c98c238a2e27f233cc6070c1217fc2e882c91316239c1958ca101da17244af80c31846201c4c48679126a0f644f38a8118660d8c3b181bd13ae21941164679810e162c2d08021010e0cfc05b843518f50b764ca82dd0cf233ae5b589348cf3240c30386090b4e0b2433c8329131624d465083d913ce03b44af8b0905f22a04619880700ee06f44eb898910b221943b180cd045a0d8a33cc6070c120b244c5893506560f644f380ed12be315c17c8a811866201c0008003008a013c0e189d713120b8c3de8763032e19e216ec9951a2e0b7448187e707920f6c1ee83291316257c2cc8ca1100e26245848cea85bb240c30386090b4e0b24194898b0b323284076895f100e262436a8b091a321f943b1877113ae310c42c88650c8e0b741718197181d0b7619482c900ba025c066835f06c60b74116817b03e93466303860907b61f845c28d1896130b241c18b089a331b545818cbf181d345e48189951a2e1f9c3f183c91316239c4af880713122d5c3b4896f19b2261268bc9950bfe1824303898b11ce0cac043858b01da164c2d0895f004225bc19f88071312157c3238141016e308c3e985c89a2b0e1c3e6824f06b90a6e3b8829a9a270f741ed89d69a232a2429e84b2916b1ce445a4c6f859e31ba686c3f1008126564ca891c998b07946624cfd8fce0f6c1ee87cf0f9618fc66583870a2227fa67dc3c118f933e61bf8c69829e) (q (ReplayFast.packedGroup 6 0x395e1ef87710fd1395619a801301352e0e1958b829ca711843884e51807221bc0e64e4f8e921c42726c3e91c9a04044f44e4d8f8600ac1f4833705de0c141b6836f030e03fc0da81fb0889392e15f87ac9c931c743824e47925e256c5c989549c8b0c246f283069c8708fc38b4e41874a0e9c01848d3904e234a71fc4010fed357613c8d5c9c7b1f2c3e7873307122c0a71dc52b022200c264ac57f1929314e2de85b5024203cc6294e398dca38de0ed86ae9c6b1cdc5904843870a0e541f18843160538ce3fe8e3187ee1fc2717c807057e1ed2716c7e514f637b413d89d69c5715d440586648e7700a4464873a9c5319f46ba4e2787b22b0417b4e25858e0c4417b4e23854627fa634c33318d1388608180e29c3f1cb45174e1d84be090270dc1070895386608581689c2f0c545aa4d038a66340a70ac17b039d384e0c882cb05c5376e0098cbb1bb612c2708c73907221f32707c6e5152d38361c5819905cd382e14f819503e538260438c8b0b2216842514e07872638162ed87ce9c0718343f34e01913e11b26e3cdc703d137fe1fa87f29bfb112422287a9101937ee233866b0d0d37e630885c69bef15b43d54df587fe1fc26f9c3d313fd37c61c78a2c9bdf18a43fb4ded823604743f34deb867e021c54c4de9810e167c5424de787fe1fda6f2c29303d1378e0dd830c9bc320041fa87f09bbb0a0c6ee4ddf82fa05cc16f4ddd84ee10726edc5310ac91e463c884249bb30a946ebc55f0f3131de1c58c769bab0e2c16f8dd384a210726e8c38d029a107a6e7c6031571373611e83749a5334a400a4dcb90ce06726e4c53b0d41371e14787129b8b08f420083749b870e3c20e49f5832627d26e0c7e714f60b726dfc3cf149136f63b18a269b771de45c24db987c20be409387e69b6f144c3e54db5808e032a6d9c36d051e090a6d8c3951a7536be1f0807905f12f863778be0895f12b4257859b002936b61cd882511112b364038acc8a7314e46d5c45509c936a641288890731369e34282df0e360ddc3ee4d198d9a34626d2c3a306d9368e1ce836c97a30f745e84da18ffa1fba553c76f154d367e21180f5083936762d0858a9b371dbc30387e29b330e143e64d9783b20fc41854d9583320e2c16f4d9387be30cc3f24d91847a1c4a6c7c3cf05ed36360a586469b171b440cb86849b13050420f4d878bfe2daa6c2c66b0cda205a6c1c7690f290c5e15283169b031d043884b7383322dca3a5c74b0e9200c26bfc02d00561d726bec36f04c20dd213ec27d02f608aa6bdc2a50daa1e625e7c561179e22c26bcc2f915a60f345c24d778f9a1f2c1c983910a1e354a6bac7b905bd35ce1ff836c9ae3141c2364d6f8b92173c088851d006135b61ca8d6b8e721f326adc66d05961ef2253c6670d721da435087690fc614ec25387e51ab604a435c86670e5a209c45386830a7635a6229848a9acf27f468844a78ed21ae4333872d0f26129c3414d5b85062dda3f9c8030fe53566099808e9a2314ec681c12913ad2b4e17c828305f527e602e82cd05c126564dc89b3070319bc4fc4329831a34746938381132a2b4c1948d0295a70d543e383b710162b4c681c59f11cd32ce2d188e695a70e143e6871b0c6632cc2ba86e90f5526560c68385181e260c5698d1d1a4e0d540c687c707020edc40583d90782265401083b7126a239c19f8165089a0304133810d077926561aa87c7132a0eda656c60b15512b4e6938355031a1f1c1c083b70c6632cc048801d1a3a32b469349959a4e3474405857513b217443328165003a32b21c0c18d1a3a349c1c08d0286530e141948ad287030f244af83d90782202c4ca8633194216741c04d038792257c0c687c71a3a349c3e2880b07b20f043198935132a356400e8cad196732841c04cad901615d437484db0d2611dc3da82bd0062058c6a88664981f0cac6594ad39966260a4cacd5b126922ee2b68ad287030ca44b7859b11761f8c4ec8d03132a35820c6cd1d1a4e0634607898b06ee0cac1c04c8d8c161f8a607c98b100a0f241e087bf12be260c0cb86d1191a1f7432a8c0e991b1c6c3a08cac981f112c15e8bbe95df065c3688b7286b315cc332418d87923474693832b031a17fc4c5895f15de2a0c1ac83819966303a1acc98b100a0cac1e483d907820b241bb838307020d643df8983032e1b44171805d0fba17a44bf860b1a26319c67386850a2a1a1a3c0c59b197506361958d1d1a4e06346598d6489bf0af43d843599316239c49a895f100a35620c6c7e306ae0d641c0838307b60f743c382c91ace32346898c67104e234c68887b70b0215fc40d818d0302276c3c084df0e16145c2dc4c8d8fc60d641bb87791316261c40287411919359e1e483551316257c4bf88051a9318446a44d65981e262a68ec281120533ce1ae8c7982ea092c11648c78d9224220bcc179033916ae13382c285030a046938c790b56231a676c72d0f2516ae1c282c9065627643e68d3d05be357c0bf87330e3e06342d5835d1a3a1f922d5c17f05920e145818cf3107616ac67648c7870a0b24319832b196632844ec87cd02fe145c56c88c70e7622ec6b1c35d0dfe1f9245dc9d9070a1f3428b832b02fe319c30588ba98f30a044c487e706561f8c3b78c79070a27643e6817f0e66319a6b0c5d90bb6319a6a8c5d113b1351e14e841c9a83) (ReplayFast.packedGroup 6 0x79a7e6c1ab05dd3f2e2c4858b09423f2604280409a5305340a78d2887cf224c1f34fc78e5a39b27e2c6e10d5d317e0628c5e98ff0cc463f4fc38526079a7c0c08100b133162ea8afc80ff01fc1a94c4b9f0218b47e187ed198a312a7e1cf810c5a18bc3f88f97880a01027c0cf811f3e1fdc202840719a93e063fb8405080e3e5c66a800f1f023f0618186b49f7f02441a94fbd81be0102185c087067e0c2a7ddc88104f13ee6159821894ef3e7c3178a769f03010424d8f809f6f1c7c4f24a3f83ba28fa7dac71f1b313ece24f800e94ef29dc7cf4e639cc63ec665a800e9f5f0e3c20f4fad89423eae1fd83fd00813ea604683f306193e9e1f983f119a93e9619e8ac69f470fa41b74fa1851a1ec27cfc08b0b213e763d987ab04d20b027cdc86710693e6627d871097970ce45e54f9783c620c40204f9586722b1a7c9c71f0f293e460f28cd50b213e3e022807c9f1b29ac1af8f8b8ba2334a7c4c18b06ee0bba7c3cee50f9d2dfe19a8b7e9f0b1abc0f28ad49f0720543f74f81989a164232cc0bd016e03fc0b586590fdd3c9e30b8f269eff0ad43d74f7d85160b0a6ddc77b1b7538be3728e2e9ef71ea43ce8270875b0ebc1d680309ef306ec0e18ec112753dde2e485c701b2370e279803098470e3c6e1841f13ca2bf412a8e2d01ee308a7bac3a90bed39fe73f88e30636237a73fc333064224c271ec6d50f2534f66af8e7f1a7a35863b78c8c9a7b0f7469e8d61170a38f273fcd5f1a7a1f9c53d860d170a275c73f8e3c9a370f0c68d4f73847601027b8c3c914b93dbe1e4835c9edb078c0ea86f69ed70e841cf80309ed30eac1d480309ecf0fa41824f658fca29ec57c4e6584b639926e9c2571ba53d8e1b58f2e9ec33d8448486c713453d8635d86d112153d7e12d8da89ebb0db41b78f5b846e3d6606c80309eaf1aec0cc8a2f04b60b7a7aac6670d761a0a5a2c3411689396e3348e5a9ea709ac0db4f518c361fda7a7c34118f53d3619289f89e97206c4fe82cb18ed3d264de83cf12d13d1e49c81c31331346e18d8d1a9e8b197c33185230af13d0e30d87ee9e8304441dd4f3f84de09b41774f3d908a218279dc3c31a353ce63a687129e6f16242c885a1011d3cd62e78a470b8e3cce0828ee69e63014c0474203827a080a797c29104813cb62a3846109f93cae2f585c89e53003427b82429e4f13cc01885eb01a6172251fc6e7147d3b9e0998ee69e4b1b743e24f15827a3c52791c6dd0d5d3c8606c83728fb31f645018f1f846e1c4a78eca4912513c6e30c8ed29e331dcc4934f178642245278ac1350b913c4e4058e4a9e230e44151841c9e1f156c23584ac9e1b05943314d1b86fe0b3c5358e6d1a7a2a041af835d0a2e03cc38f8b031bba05ec68d4db5892a01022dac5bb0b6a048c6da4f0b8dde1ed2784c2b10f613c1e1fc83f700813c1615e844e9e0729343ee4f018112003a77fc4a712513bf612e82c08c9b19340b183130f613bee0ec8af0843f075c10f4ef983ca1aba77bc26b06d93a363b98e8c976719a45d94ef5922e0b3c48a4ef38a3a13fa778c951032e23f2777c13908113bb62e785c7020a038a775c02b0bf93ba64ab872d12a13b9e02b80e2972b199c5ca4ee593e22602771cee10b9e171c08285230bf93b862a085190af53b7e1dc85cf0b8e041429385fc9dbb07641824edb82d605b4083801b01793b6611e8a009daf10143f84ed58c5a3b4e24a85889da3135c26c852108fd393e00d82229c4f02342c54e1f859e389a0c6c2d90319210e1c7884286530b64194428183e20a0268ec7df1a39026616c8098976b1bec5da4b738d72387a2fcc72716e517d62fa802d0bf106363ef818c90870e5c421432983e20ca2140c7df050139263638b4a9a3b0b6468e40998fbe0262274c4e91c9d365e3348e4898ef0c8c63b4c158db2305245ac6bd116935c619e8d9699cb11546b8411f823e3392670c28f19c13a262a38e889c3b061470e4d5980ae356256acad500813b3e1ec8a809d9b0e3c5aac31116a938960e18e249d970ddc70b4b15828e2c52764c2df05ce0b340304ec780ba0b8a742cd5d1d093b16009832f03f13b0e1ff83049d83021c19d83089d7f002c0714ebd8c0e2aa275dc3cf1c493ae60c281b49d6f20a400b81f6951f2a3c2694aa1810e2a8275ac23f0e253ace03a8a469d6307541824b2b87862caa757c5c506dd09e620f842504f20aa2756c5a50b112286450848a9d57003423f4ea9858e0bea753c7fd08113a9603c809c9d0f19b474348d391a61e12751c71d0f253a861fa8af0966b1b2459a4e9f8efe1f941418e909d3b155c3b787929ad70e1c6b54e9b84aa096c2124e998a2e14443234e9784a60aa274ac6091d270f4c3f34e918cce1a8a747c73116053a3633386bd16953a2e3b18bc89d1311842514e8782e61a12742c7710f313a0e07b841e9d030e3c16382e09cff176c2ec89fc9cfb00240714e7b87221f3412a84249cf30c6c17e4e23853a388a73bc73505461e5273ac05b00ea02e20abc77102ad34ee1c88d3a9ce70cf45e54e7187a22a4a737c17d0f7939b61bf87cc9cd714cc29f87929cd313ec2e34e678daa2cea3c8c7910c89399612a841c840f0c3410383069cc7022c1864e6181c20dca72fc7370f9539762ec87ca9cb71c8c34246fd8b6a1bf43f14d4b9a96158a72cc0e10b99))))) (q (q (q (ReplayFast.packedGroup 6 0x104311854ca11b280c1d48411052216242e08372a10b0fec8425019899642043f484270a4e1204264845d08ca162480c84010c520102845c93b062a248a844c2370e2d2d8e4d589bd16c626fa3f4c13d0fd1421e62790550fca1f9c53d87cb0f9e3c641cb9089146e421c3048998a11326b44868fef127d421e394877b13fd42161fe8cd70b11420e3128588a103109c83fc68d15cd41f657d8968a0f71d8459d507994d6257a83bc31f141141d62f58030a09f41c482787caa0e7252c4c68d1d123941b64c3906d131941c64ec906f92522bec493506d946e2612821c03d2085132e34684caa0d704e409a906980b2003a6f8cdf1201725644cf896b1256337447a4df1a016253c4a388e11be2245a805d00b20cf0e141bf89188cf325644a189b10cf224427fcc95114d6258a265c4cb084e3fe4832c5bf0e213fe621385271a823fe4831c5270901417e81087cb1fd54176693895512a225648178e5aa08700fc20950158b1e3b9c2e7500b8f9e267c4b58c6911e91fa601e813516b2173a265c4270a4e11941dc903120722b9c240800b0992132c82e900b0b9e189409e85ff14061fa420790431feb0af481647e98bde17a450186b705260a3435a905f0de617fc14986b5051a0a441e08ff5081629343f482709feb17fc149813d0d6a0a341e083f102d616345a282ff04321f040c5901518ea3fd282fc7d30f61402e2138ae7207240c41dc83c108ca1adc82f900b20c540662ff83c12031418e2138ae70772002c82e85cea0c340843e5505f801641742e886b70b9e04f43f686291522010435a828d174a1ec481087cb142d4176082813501c5416e78f8f76884f1a34213463d8c7a0102213c42707721c42213c68d084d40fe505903f0b8d416602085491cb1415e51b895305920e146b18d98a0ab26dc4a189b1172624425dbc9b9137e25f44de89b3176e2682723c9531c8e23f2829cee70b9541464ac89bf12220a044954fb58fca256c4dc89bd1f6a24b2827c9550e3e255a826c9b90e3e26f25a1c2c91685412e693895aa093259c51b8964a08f00fc204504190221ec4378503f88be003a817cef1122d3c6678c8924a0471dcc4d84ffd92aa254458c8956898b13142908576884f0ee42e384272046335a7a9c9ab137219a47fe4ebf8b9a2b76070800e939740bc3ee4427884e0ee41e084010b8e270e2ff84418fce2632214c9c31395109e1dc9023207211942138add0882103c2e385ff2086201c81684290fb911061dc902308812b761dc90230782119435b8add2016171a56ec3b9088327ac0204427a07240c41dc844100760a4c14685cd11b213242658add1d7e0fc481686b50de640fc3e087dd1ea6109c10c503f885e10d481f858ca05b201c3d84ebf80760ee422085cd15ba171c75f840b11b213242ff828d207240c41e08465208240b2822c1031dcd410680e86b70f621b8c3778805174a163417f8ee70056040c0da82ef123a349c4a88ef10d0d3afe01d83f70fda1f743e083b502063afc23f4add8772171c8208adca0870f04816501d80aa407256ec29308ca1adc8218ba5142e2b743418982a08740c435a5041851a40e423290410f6140fe02b903f1ab1410635b83c10fda402a81fd01d0181285e4d489b7142e26ea81ecadd0f9940ee46a891091b311f4240800b11b140e6262852109011fa60c587e91fe940de29087b0877700b401783baa06312e422e847ca04b0694138502195ba40c44d44441888240848128691206e010406f813d0b963ad45ac5037852640d611c8188a06710042018040a04b408422083c108ca0ee472185c7027a01045488401204940c64db871d13751fa65d2868720021fa2817c3670b9940b63f39029935626e458c89bca04b08e42ff86b70312062c3f38ff593563fd44dc50218882409425c84c920521a448108b592056010409e902b008204e42c7502b85221c4a810d021205a04f4815502d8b96034c815c04115220a440c45029801a11fc1dc802d2041409e40587b0a04b003423c802d0a3640868109023827a04d42e550218012038c2e64f97880e3e5a80fc6230b11407608080e2a037349c4ac50198d6e402280bc2c9155d40564ab89691252267466e88f2a027261c3378984a02326ec4db8911128626c43b0900f8cde39227a3cf47120d3e0e1fa8f82a01b26fc4db8b251361402e2ff90098fce2f32803c687176a249c0cb890ca00b314480289b7146e26c2802c7e520022ed44b38c23124d2f365e689bea0071f94800c9a50ee6268a220c68d08813ff67fe892c97d72fac4df4fff92162d444d14ffd92262d444d54beb922626ac5f58d8b12593fee4de89af164a26d25d2cba5134a19bc4d14ff989921622577c9b5121e269c577892888830ee42204ff7937626dc59a89a89feb19a43434ff39a32240a7f8c933128224fc49e8bb712713fbe1638a089fdb27944af4feb937626dc58c89a89fd30eac0184fe78a4211e27f2c0311fc713cc6054fe19c823c827efc13902660dd27eec29308210c8e016802f077907d60cb832303e93c364058f0c87af1aec74843d587aa0f5c4eb41af835e0d0c1774fdb8ec219bc35f86a0824f049c04e4fd983821ddc351435990160d627ebc3f108993f563d887ab0512097437582c09fa711c426a8fd18a32118a56bc57515ad3f3e35686b50dc2) (ReplayFast.packedGroup 6 0x11d43118031008208bc7bd447b83c2117c38885cd01b222dc22e84271ea61b947ff847b1c820e941ce85211ff640163d8828b0d69307660e8bcc9393272418d831f11fd30768048c1d12d62ae44a14ffb80820b047f1447b86da3fec144847a9ff700347fd82429fff1a343e24ffb80823f8c7acc25d06d93d4e0f0845f0b9a22dc34680d9084e3d4c7ac8471006239041b6822f04ba3f8c0204f59884e1bd43118041056a11ec1b690371c813d4e0f0845f0e221a3423286b71eb21bbc7a985ff1ed93d667ac81e108be22dc34686f50c46010426282b50f613f8e2a287b09eb3078422f88b70e221a342ff84650d6e184c0208f590dde3db47a94f5983c2117c38885cd01b2109c23286b70dea0ad423d836d1cb22d6481385211ed5396615a8d2d83b20a525accbeb20121f8c59987730973259c55c893e88f708bc81b803083c3078425c842708f63964696851b16b13abe0168fe29cb311ec0f084b9084e39625accd2d0b8a400c1ba8237047a00c4086800f16b2416272cceaf0e2134b62e683690e2d2d6609d805888f7078482d84b883c334b434690b508f617fc72c8b590d1a078423286b719533d4c5d287e3225a3c64343819712161dcc4864beb935626e45da89be88f734b472c8b59097232a43468ba503c2109c23286b708f631d4377823306da0ea4135839f17d63db47ac81bb22553db65d2912d200e424c3434f59974a2fac80287e10d463ffc4924d2d9cb21a345ac84b91952109c23290bb1eb12d66654868d0972109c5ac80df1eda3fec3778d2d13d6010411c81d3056a0a527fdc68d1cb2423437a4f6d8d1a39648674f5988ca430c63a4ebfa22a1f8a63ac5c70b92146c7ac49958d6e08cc895836d03763db41cf8ebf1ff631d44ca4ebf938a3afc84087e5166629b481fc93f079e259a75fc9b3125a26e44df912714d932a625c903f19523afa898c6111eed44be2a586b4a18708cc1b683770752430a72cc68d0972078423f847d077200bc3738e59116e171c0dc800f0c4632de65b9034a25708cc0c45093a1262442893d127137a3edc4b651278ec61f84811cc2312d13d267a48940966725941e7893c8ceb2ffc57d871f01fa1e54383870904a619d45995003847e0dd2721c93b12c60f3c8014c1d983a1f341e789630e46259a0f0d07f03c21324346847c83c31a3481884b9084e449c72c8e43001e408c2c4862303c1408e06f8375030e1ad20f0c04103c208e481a82eb06d9390e34684b90f82449c72c84650d6e003c721912b0b8e17fc5e6912d2046261a896d0010fc5077e02081df206944ae3469031210544a674f89fe9d1b261448189871d1a24d281ad0350081449e34683b8a24b400486d512383ca0c12695cd1d1a5624a2829d0530b1544864d1890b12ca235449244b98d1a12e2875c7cf20cf419c8758916a23f020c0205113a096443c8868763222544764a5895f079241b288dc955121a31c449f51198ee62cb459287e3050614ec09482dc814b0c14052830ca22f03dc2125115930e1dcc4c250958fc61f9c84a8773220d444e53385c6a2072ffc4a04bdf97be440c4aa5111928e279448b510f92ae3474494510d92aa3474493510b80ae003a66dccdb12b544264aa8b2512a5441e4a983c912c944161e78946a2072cdc4ab51019bfa085422550ff870a279c48a50fd846243ee157827098e30b3c18f8c70a1af435c3f14cc7998e25a2822c6110b9241142c750ada15a189c2e450f98c2e43de85685c8a1eb13e430985c696b317242e6862916b143ce1ae8121019943c61a6821884ab1e6412a8792a1df0d841af827f045943b602080d721b143ae1c78946911f040c44750e9840a111270dc10d1c35439e06b800e9e77262449a895f1e76252a872c44708960d245f750e39f36066a870c9690786250286fd0df1269014e029800ea1bf0f0c4af50dd862a0cb446f50db92a2279c49d50d9a19a00c286bcd210ed225045b589569a43254c5b5893c96c726ac6908b62a1ab074c0c450d3a15e003a868c19f0311433e84686f0a19b08c438950cb81ba003a864c23119c1431e0ed86b4a18b22f402050c3a0421f347f550c1a1722f3285fc4a712d142f683387cca17717fc81490b9a1021f8a85bcbcd17be3ff285ac6ef08f942ce4a383cf125d42c61c28360a15f3dcc38950ad81a6037477a803080ff0c34182807f001d40be693902ea147171c85585cca05f254447e902f1a0e254a77acc9f001d2ea65d48ef495cf0f6449a44b995ce11f4264847f0772173401684b9214542ae09b901ca14342848045023976a408c3f150a9856e409a853c1e50619429654f80410e8e003a851cee70b19417619b905c97672ecc5e650a18fc6425484b8773176a26c25d9d09917661f9a84fc9490b2a253a84ecbcd213740245d9895907b2250a5d9cc1d07b22eca84cc959136226dc4a1877313cd2ece5d98950983b307449d4bb39766255260ec93f183a2d2284bc9510792258a23dcd2d08f6149c2e3509592aa0f244b35093832e24aa848c2b70f61423e4ac8911128625ac18f83c30cf1423626484b9210542167fc87cf15fe2ec2840d0810ed21d8c4d65081935e1dcc4da44278d1a109a80cc291051a09c23f4c96709971c7c4b44427a102275421385270902132481c908108ba117c26587e92032420c842908d07d6)) (q (ReplayFast.packedGroup 6 0x3fea82ad0811711123e347848ea0234014266448f979a123a7b6c39f183e44aa247c6f7210207845c4848f1ff603640188f6d20aa40d40ef8c1f20220ddc22850558ace13ac24a854c9edb42045c48f6d1ff735bc1b74f6d81c20364007803109de301e2488462891f1adc8408b890dee0784247822f06da099c6038294899b1984266865e891f42045c48d7d01c2123c1198f6c891f0104247800e979b3fec5e690498c4e230c81bcd91008140be09c810f00b13fee7fd8bcca05340147bb5007a05630aa802c5e720e93fee3748ffa9fff167c7864ffb9c4a3fae4618d910082037c2e78e890b12164404285a49def3bdc0d94e2591863894815804102721c447eace890b21389676c804101be3cac6be8fe4979b2f344c6445f87d6117a699c3951a652f365e68dfd8bfe3afa6a0cb8510f60aaa5e6c7c3179a263266bc30b0b492f365e68e250dd21bac0f086b71a82171c7448cd70b12164404385a499af1adc71286e90dd607845e68d410b92171c7448a0b0b1216442d280ad0d1e02bc66b8dfd1ed60da4277800f1edb0624603c1bb180d335e06f83eb06d607b466b4f5389ea01026a0cd4107d231f42d285890906261c59689849dd700bc7754d418ba22ec482a87cb0f9e096c84383c106ee0dbc08285fd005e14141e085d10f9e0ddc1b688c106de037c2e180e10f96096c6a08c1f206a14bc7a98925127a26641cb8bd910d93d4e7a989869a831f2c3e7825b048609cc007846309063504492893d13320e5c5ec8ccb13fd35065968986979b389437486eb0d6e2f342e38e890f8616442c485a5010e26346a08b331ea640fa5e6ce250dd61f0c2e88f6d179a26fa7b6c8111eda0f046a0cc511a813db6506836f06da04142fe85231fa93d4e4be8b249e4b173c28e8e411e130dbc1b982910485389635b86330b4e26344c389851b7f446451b4d41a0921f9478c8d41146e308c4d84d41984626da66bc18919530104609c4f5001d301e4c28b25130d2fc64d8891112d6250c712892a97d70c7c7f74bcd925a2bf44b64b8d8082037c2e744c993ce24d2158c5890b3e2e320f0c1e10a4e1a341588481099235042c44bb797e2336a50ec9810abe25ba46cc9bf137625ac4d88dbf1285132e3e787cb20de23641c784ca92fb240c0e1893491b3249c57e89668fab3dac1b84427929e29ac4b042b1976e189421381e10b821f5450188d9116e2874158845d08ca1a3485d85ff205222f45ef44c5898a42e44d08b5712f9131685c89bc85632edc262842703c217043ea8a0311b222dc50e82b10bd217bc22e85270d1a120426486e3179a17fc84a898c979b201c526844b088e304c055858c943b0ea450e44c583c21f542f48a030c5218ac3fc84c51e1201023eacbb711b207842e085ff0a4e174421384650c2217f408887d50c4a22dc82f845d131a2f345f586e10f86443c8288afb22192fae85c898c979b0dc414786b521711f560f085270c2217f4088810b176e17042ff842708ca1adc31286270d1a12045e686e306de1f548504bd3933e25ac59f88f4976f41940f048d9a0fe078245bc6230c4e010225cc36d0512111a23acf6b176e00c222fc2b7089507860f0845f08ea171a23dc33d21d22bc223ac1e108be002c23a84b90b9a22dc3888e210fba1a343e0862508ca22dc2e688d908f618445e986e722252f4e23290ba88f717fc35b87f90dc611ea5d9c31f12692ec64b78595130112e631281e108be173423a8711214622dc2ff842708ca1adc3468bb309723fac8108bcd0f9a1f9c5d88b49212d12e60058bd301fe00ac71085ff001a11945f581b5205212e45ef833705dd2fae35b8beb101a44025f5c5ff0c2601041598445067a42da5d9c465084e078423a845f116e1c442e6800b1c422f4c07f868d0faa00ac22e86b717661b945e68beb10223fec01f84c520092fae2ff8613008222f484d4bb38bfe119435b90a117d51f562ff86b7180e37f43ea86e30dde40bc19b8bb28fab37f435b87d50dca2f3482e909a980f202c309844b056e01023eac6b70dea0afc222833d213912e68878b37221911d631281e108be1a3445b845d180e11c423a86f90de2188c863804088eb0784603802f08be11d434690390e2222dc22e800d084e12e46548cd70d6a0a2c3ea87b09b6724740cb8902995336cc35a4c0783c2117c2e680d908ea22dc213803107523d4c1b644b983c2117c38885ff1d7e263223dc6ef195111d631281e108be1c442e680d9116e17fc213846508ea11ec3468c071e4a11c437c87c5179612e48144f258d1a188c0208427006208bc3e28e4106d9301e3468c0701b21a343118041084e34b401884710df20acc3088c1c9a5b08bc1b64c1d901a439225cc7e709722cdc7a44bb7845e43ea23dc47503c2117c38885ff08ca1adc86081e108be1c4423a85ff08e637e475f8bb688eb078422f8711116e17342ff842708ca1adc23d87a908ea1b74696837706d23c941ce88110c26010414a81e5183934b623a80d908ba0034213836d206e00bc1218b59851e1ad2348c963157224ea23ac0d90d220da423a8b59073a3ffa5acc6b708ca1ea42138b59200e3daa5accbeb0bfe20447b68b590c2634b4020447588ea3dac7ff4691884e0db43489037200f11c480386f4a06f3d4c018500780e23ffe30888109ea708bc66b46918d22) (q (ReplayFast.packedGroup 6 0x21c443282d69b7f049c4c14ad79016059456b470d8e1a261a6a8c3a30fb91c3638689849a5704ac682c0ff02cd334e2ba859d0cb51c360938ba50d6e169c386841519a623e43b98b2d1fb22e4c3f1853b146e04a401c889307c6349c31982dc99a734142d389030ee61f8c1eb8b2d19a628da682c7731212248c3f18b2d1fb22e4c682470d824e1bd435b8b25146e1dcc3f18b2d174a169c6958d5112390b5e16b800309ca1c14386872704f935464818cd38bf20a0c29d83291b16065c6694d2b946e0f045968483164a06ec3b987e30bfe390c2c483050b420d4a614cc2908d9341651b853b02520ca455b4cff901615d42ce861109be401432d4c938efa324a669cd110d0e1c94432887108a609f42728a20995f12440074b8991ce166c4b74a3d9a1a0c1a4bbc6330b49210e198833311b51fa64a58b7912bd19d626e86750e0a19bc4ba89af1652266233ac9b5133625dc3c945558b8e137438241278f7e049a103ccd3202d049e093898c835b254c47e8955201e24ba093c7c3035a049c35b8555040e129437690510cea1fa469386110d163e6437b47e98d6e12943768675221e254c3b487e30bfe1a2c42186f7995e13062c884c10b1519d68878ba9189e34ac4a988fd125e1da472481c302ae36e43f186710d4e14ec51e42078aaa049c0d686f70cea2e243458f990dee1fa41e08207195f022c046800f1943230c85747e98fca1fa41648ce89713254c4ab87690d163e643f287e3078217fc103808b011a003c77684f9215d210e7348b671f3119d60938555035a19d45d48ae70fd31f946748caf070a3664384c71b15c919d60d6894a8aab06b409386b710861bb45c48555210242e43f28b790782081c1ee83db0bfe420435b85a71e9e022c0468eed1d1216242d286330cea26c44db897b05ba121c59646758782081c046808b20e219d42e885c91dce388407f847b0fd119d66cc87cd1252249c1ab87088aab42042d389591292255c4aa871f0fc61e4c7da855f0ab61554094867504fe0b725c4c5a71712420484c90ff13ce440c49f4bcd923a0c5449a4b89a10225644a4895712aa24bc38f87930fc63ed42af855507c228261ef82dc90871adc37b910f20a244345e682f11086347469389250b3a18442c484831fb5210e886910f0e3e42044a988fd122e19bc3c987e31f6a04a45ff8afb1fb2143c4214127931a1f0c093467981ae1722258c827116612c2093c1ad17121cfc46186e90dd61adc093418d870a0b241ae41278b4e28244d88959122225ec495901b031a0cac31986791bd223d42cd80130fca1f9c53d877f05ba37b40934a099412252c69386110e2213ec7448c1d9f3e164404690d298270cac19a88dc97fb070467f4a0997fa28244a94bfd989e349c30887111d1216242c8859f00ea356463785c91aa22452504cba9189e23f449781c3141236e417d83df00ea2ff43be8711106e13ec74488550b1a29542c890af0c22003c2d28043012201ea258c4b1096614342b24bdb829227fa5c4c7c30d6e06b437586e90b4e2e244ad904b137e244c49686331a092e262d38b89136226dc5ed901a9713169c5c48917124e24946938bdb8c6636fa5c4cbcd0b4e2f6c69389d91b3218cc28b8b89182636fc4864c1399420cac0bf88b897b725244a988fd12aa44243b99057165a1f8c241853b090a17fc094858913b6164c1668591147201d4043804b1caa23825e6ce47179a249c4928915172623e25e6cbcd1713242c5c489ac979b446c3b9905713ce0ca447d4b898652415a0d6c68b03592d867b58fa293bf1f9c3f18f490ed22cca46cc39f04c60db2436d0810fc91a3e37581ad10da1a3c531840107fe100c0f68b610082236431489df03112d8682c8a0a91b323640204adf856e0a5246ccc1313d521b637581ad0ba21f0c436900515be200450688d907820ffc48e8bf108522bf44b288ff1fde24c256fd0051756265456f8a0d07de1fdc315804095bf265481988d8932b18a43f748d986de17043fb486d9dd6132e30a84c58ffe1fba0d6c7bf03590e061ba82951f7906b60d68eb51f32003c82480e120b6282c2e78f1f205613cc27c8031205e01020d6cbcd035a26fc1aa83810f8624b21c0c9b9136626f43b0866f209a1adc57d8bff1b622f6c38380fd0a122b6443c827d070106b63e181ac891f03847928a0a835b2f34840905517121a3c0d6848f0dda2f3484081e10d6e3fec06c80df00622364262836d03120ddc0dd81d3008213ac2e385d10a46153424187cf0d4e26c2262c0d90062141406f90810d6e08e40c380410a5e13ac2e385d1200a148c262891d0a9a120c3f28129099626c459689b6899742043f284cb0f9e2bc41cb839510da3fc246cc0d90062416c46c836d06ee26544d889b71376003c277846309062d6a4cac00f09de2d8246cc0d90062090c1b4800f051213bc2e384630ba240142418c1d099626c44db8b5b137506b624786ed179a07840d689951afa038406f906f06ee0da41cf826720ea003c81f88d903b22b7a81fd081207e076402084f516c32d842e35075852a2b7a81fc7e51e922ffc81f506f9afa037c070836d045e2b7e020800f09ea2b7a384c71f15f61c2482ec5d109ba171a82dc0e1141635f41b785cf200a044428e85fc891f2f3424790558bfe42e2247cbcd20aa123c06f8ffb9afa) (ReplayFast.packedGroup 6 0x3ac2ff812b1316252c3e687cb070e260430386090bba44a44c2412ba00a198407f85c881bb049c4c1898b1fd603747cc85ff0d6e04ac62082150ba2252c0df800f194204544c08607190217744c2891d1d3e2e146b68b02842b1f3c3e5825b14a504ae06e85ff031e310410a812b037f17242e380d71b8504ae35b8f990bfe26040078985194206fc2e485c712be04d409584f3075a211a10ac18f0dde03746208f990bfe085438884f31d12170c018810f00b2020475642159fd617443e7818f0dde037462083770bfe003c0d088c3094629540168105021e0bbc2e78343042a409252ac8c3006213cc38b8f730b9e3b9c52a4c4183c217fc6209005006219e42ff90051cd237e487a8f2721a52b8627d8c0a94a71f3c3e5873715c2181c3048a5313b20e24894892495c3253c4ec892094a7245c803895281bb00ac7f585ff031e1bbc06e8eeb0b92171c7738fd481bb294c2ff80dd0bfe39a477a419f833e08d413840dd8b9243d406e90cd0081294e7f5818f0ba2294c570898aa0ab005425a4ae19f32174487582bb0cae0aec2e890eb10161f3c1bb85ff0dde112c2278211067a43f4209904315c2128c81386510b1d195e32b9026a0a313ec467504b801e02042c54a53831e3fac4c581ab05762c04138823111860104529904aa09b254c535896494a7202c0ae8a52a09741e44a5504981ba230c0204feb8bfe3fac3a2898b1d071c6c7415007987a44a27f5c5ff031e1bbc8038feaa08313ec4618d91171940fe0168fe4a05f043c1775025824e13e42bb90409fc33f84018501196661f92803c5ff031e401c81485ff046e27dc038901114163bd280dc1bb07ad40462e8898b12be403e57e891ca00f3ef48144c418ae631027dec3a505763ef27f4c6530b113ef611b81ab04e13c0e4588f029ebb038482d8a6906ea189c7adc23d00813c0e4eb8563028e190a649c2352049231627d8c068e1b37ac48b44cd918a01820dfcdb71c223a7c792418f930a06fc093818f0dea1334386874103c2324a6dfc5310d41324e64987411b7e257c4038a4d0f821f746938a03129608dc84485c306e536fe559894b0fce0f044414c938e8213cc2b885ed0a5922ce4038f0291073d747ba8fe88e1b1d042f488050aea1f747bb8a4d0f621c4c144826705811336093898312061c3426681bf024e063c37a898b12be12943c386b71d5e26043f1877d1b6e22d43f38d0712960f043bf8883123a30f464988b307c2166449a8c7d11cd341e6408c6699673dac615470d899a06fc09386f5094a1e1c35b8e6f131626047088db715521f9c1e989d7170a22bc38644cd8c221332441c3ad110627a2266c127031e1bd42ba8f77037e1334659895e91073d6c1b644cd8d6e2acc73785751eee262c4a58db7116a2aa43f383c107a6275c4fe80eb062600c464f8d7d046e03844fb800e837f049c0c786f50bfe36fc0df84cd1106341c7248952910717fc26688831a0e392447e4d078e8237a411b83a91186401c7de837291071adc73786670bfe13343e386fb0f0e2604303860913ae220c3e08d27123a36cc4a58d8b1a0e37a428a82470e793fee1e083c912963dd46f44ff18f8224727f7c14f0b323a64323850d1ea906fe0df89849eef1d0c0f08c40837f240c0df8dbf024e1bd47bb831f066a3f6e2ff89351a5e239a7bbc7871eee262c45a8db70d6e39bc2ff84a51302181c30489d7170a27f4414887b115e177c15585630f9e03d432385930b32005c47381f7191625f27dac337092a124468690a49eef262c45a8db70d6e39bc4c08f258c0e18244eb89fd0bbe0e4c3e74e838f9617447bb41bf824e1bd46df818f037e262a737c1c10efe3a4272fce411eb9395628b8682837f1adc0df4cb38aea202c659874509bd32ce0188163202131063a184f30bce14b20dfce9f0aea18cc33385ff0b4e31040df8331066a257c4738cb31e1932e61c98e830f9d06fe53d86330bfe169c2ce8cb905ba06fc4af81151bda24d420f858906ee0dfc54284950922252c045800f00820fec5fc4c418cce1f846204db78e6e36dc7aa4e498f82349a6f4ca031eed13363a085e9100a15d43ee84cd0cb604242d185c90b8e04ac2798a4d02cd33fe279852c9973202c2ba859d19fe196c3a29004988304a4350853b05b92d3e2ee8e5e916700a44fe88b313ae158c6f6864491131adc2328b4f03c11c364fe85630bbe0534321453784be3ae20c7c18f130d06fe0e186a518360bf20c7c70d024e1bd435b81bf1216268c0c7853705b2396c5da8aff163a065428980fd104a222458187e30fce1de46dd8c6707a60e620c7c9a3174a1adc2d3818f0a6f1f044d8418f8e4617fc72d8bb515fe2c7412b818f0ba2144c07e8ad900522c0c43c88ad05ae2894385877b1b7608ac304837f133225942ce85751016196a16bc5371b5506fe38681270dea1adc3b98dbf037e1f8c3e082d6961b1dcc1eb8b2d146e2c3429d83d1025200e45b8886f147607344ed8e6e85af244416ace5b176a2bfc58e8b2d1d3e28dc12b851301fa359a0dfcb6d05b22e9425285a7164a2cb451b81290a7606fc0e181c10ee634445b882d510ca28ec5bc89db05ae1ef216ac1290a76070c0e0803916e2224c51d83e313b60b543de42d785ae009c1158cb893b714ec620435b866e0c1216ac2d506b6276c22c8a2085af)))) (q (q (ReplayFast.packedGroup 6 0x17b44c286b703e21294586801b0b4219342bd82518a8a3b4a11dc6b701ba049c37981f10de2129402d8ba5161a42042d3863304761c6c12889ad0aab2c643c987e30a1a14cc2b08705115e22a46d542518e36049c06e86f10d6e1bcc0f884a500b62e945728b0c8477341c2f480dd00b642040938ba50de2129437981f10d6e1f74586823b135a1c743f185ff0aa908ee35b80dd024e1bcc0f886f1094a016c5d28b0d0b46006c44a864d0906192c2c4405b9a0e016c3ed80dd0476084409386f10de61c44770898500361684326423b80b6341c3ed812701ba1bc42d1821100b61f6468381e119fe3da44c2889509064112108c0dd1311016e3ec8ef51a0e037410888130fba1c6c3a680eb047626241288965124a441c4a9805b064e0de46c44251824e037437884a50d6e199c3b486851eaa1e543c9889504a21434298843f88a622845814271824e037454786f08477036421f8f2084231f6477a8d07024e037437886f313120844138816104761c6c6638ae500b72594492910712a60c9c1bc82c905c2016c666811295cb049c06e86f10b462a3e379801b11131da435b87930a9e193635b86670ed22224547423b84e2058401685a300363e6487a90f90c9a08ec1a08f2b12ca249457289529e571da45e2423b817e0304020805304761c4a326c64d008109c63a68f9921ea1c44279803121f20b141388cf784620102108c12701ba1bcc6838ef50de2168c00d8a2b04223ce40b080c1020218447954cc7805644c23eccef51a0e049c06e86f10de6280c2f78f270fb20ea41338cf70682331c5e24cf7803608644c48cc719ee25945bc8952998f331c4c447d99e4e03746838a030e9e17bc09386f10de6006c77a87d91eba331c162819f04e23dbc10c834117893dbe06e8d0714061d3c7cc81270de20a3c0f790650ded0b161628f38998f331c3b48ce91e72254c112837905923dba7aec96912522b944ab4f1f8e9e3c7a572c3c906f20b245724f279a0e17bc77a812714563ce25e2cbc512953bd63e08d0699ff15bc67f4b0da10226bc4b489b5161a1f8a757c57b09a53a0e5868b6c9a0f341c4c641d383a63ee272fc7e50f7a0a0c0be8e509c4b08fc0c44dfd8bba1f2a683c1271306037468389849be7341c4c14dc3897a1622688c8e111c629ac47a4d079312129c4c54cd787460fac872836e999f0b84655c04b00c132a640387dd089e057c5414c418b3a198a5a9c9ab13662d4c489497789062a6a467c233034a3dea06ec0dd131922ce11b837291070a243d8464d9e4203642c1c29106dd0c2e15b864c84973dac1f5844a831f0024036417b868606ac10c40dd8b0637f42c180dd031e1bbc09386b7110605ec12589a52002268c2d38b25165a2db451b90db03760a0c241853b078204a484b8589061625dc16e424b8d6e0d544d289732002268c5d285a7164a2cb45b68a37050614ec2428d1110ca21c42e38b0f09ba09f4127870482f726142c1824b024e063c2c18ba50dde07c435b85a702f5059e2b986610cb6167c0b34883974a07c42d38a030bd2091c4598883134640044d291250fca29b435083c1212e06ec2418cd70b11220e0f885a7110522ce5d283551106268c8008973134a265c3f28a6d0d422db43038283090a3444432887104fa2c3a441c98502f6092a423c7c1124d05ee4b789870ee605ea2c1c58301ba211c44188cf1d5e1d044a58ab31166257a441c7e70782220c7ba903e94ab3da43ee48cf940616fc46748478b0603740c786ef108e1f9c1e08c410b8e13cc4a58ffb16d632a2423cc41108e17a450185ed0e8229522c1c12701ba063c2c1898295c30cf454fceb1153e003a52acff5118615da529c379064e10722c1c6ef0d6e26142ff8c4114a629542c185c709e632ac2ff87410f8231043f085c90186252c48e82c91686333c403895e8b0725bc2ff8c410bda17bc570858319571f941e0894b1ff6279c654c95f195224d22c1ca030e821bec29f877f193e26043048a03048e199c3e387870b4e20dc41388c91296003c02187c1123a0b243de858308ce121434184ad0ab21cf24edc827114e276a654ca4d067a2b32620c741208237a41d482bb046e067c730800e94ab1d042f4880521ea1f7473485c90946040c2c88e251dcd294e2c98bb10bd243d473484a30b11085607b827881bb085406e8ebe85ab1ce434282570f99092e3f18773130d085606e8127031e08544c2824b130626144c586fb1552252c48e82c9070a36dc4ec8d6b0fce344c633886501f603cc172819121dd092e12589a90fce0f046228f5d001e13ec46787110e3208f445b8e828497262c37786b704962ec46db8e9f15521f9c0388981123a257c5e08d6d1be5092e0f887870d6e169c3198db71d3e2aa43f38071123a257c6b6838f064e2bf41e988b9007203dc7dd42159316049c4c18985042a0374554824b1b6e1f9c4c0894b1ad6341a125c21501ba063c12587e707820b54423ccab12950b5615f834310160eb4223424b8ae63dda10ac0dd031e06fc3f383c1207e397a0dfc7451f7905ee5928b2d146e0a0c29d8d11090a04a45b8886510e22904587817b039a0f6413e872704961a1206ec1271306037435b898b130a0b544c3412b94160e940d58271046608bc2e485c701be32a206ec1271306037418987450f3e1e7438d8feb0d6e) (ReplayFast.packedGroup 6 0x37440a864d204200fc01e86f10de6016c26084950b12168426787f708663e0c2178f371ab200242e481ef0ba208643e5818b1fed193606e84f91186235c29585c6840f0fdc3fa40dd81ba016c3df862501ba081c02d87ef0f3a1a3a31dc40320b6003a103c05b0c4a03743df805b0fee016c0938207131515563e1892a840f03741e087c3123a15542e882071295155602d880121d514e61d288ce84270dfc3848e6c81bb016c109805b024e016c31280dc82572bfc5da8b1d0e46396c289837701fa095c1b68b03044a22a438385390e15037602d87f90ffe155406e812b0c9a379c5078a630802010424a8f370012282c775848e8257016c2aa879d0f521bd431d864d02561bda179c6a505e61ef237bca0f14c617242e3840106d601042758fe08c9b016c3fc87c48c77016c3fc80dd0ba2261c4c18aff131516fe46a89028aab016c2aa812688f7189409c813508f6173a2aac0dd00b61fe44c584cb9296260c4c38723099339b44af447b89823f5222bc3c10fed10fe0b1866086a31004622800e84e342f48884261870a303a11dd0e701c5037602d80dd0ff2049a06ec0dd0f89084e400812681bb016c06e879d024d052e1fb8ade824f18943f7410b931626044af894b19f2239a06ec10b00b63e6401680dd024e328431590f6824f439c53c410b81ba016c7f28c9f11861c4486684fb001e4124020862b0b91037606e805b0f82042c7758801024e1c4c38885bf0fea3cbc1fc8ca0824f0fbc3fa85c113d1042e06e805b024e1bd408585a51f32230c251908282170d1c7cc814b021e044408582ef0342084c05b82118102003a093c0dd1dd6016c37781270296043c08888c30e261c4475c85bf05de0d440cfcf970fed049e37780dd1dd6016c09387130e223f9475c85bf021e044417787f7067640ac77784c082973bac7f2412780b61c4c388823f09f61894007808109810376265805a81131db474882770f29017e3b6878b1a4a275a02dc98d024e260c4c286b7024e037437986f1094a341c77a805b0112067c38d81f1042242041388989087e098411d802511e23d5444a832d0296017c2cc8453013e11b400c882f113d098613080251eaa1e4c44a85310ac2114c45088ae84231adc09380dd0de212946838ef501121c6c3a680eb123a084421fc76904c228bc7aa87931a4622540cc8557087d09863b48a2f1eaa1e4c44a81990a1a14c46a9419f8e36280c2f482470e9e2e944c2908103e224744c482611302239c4c38071065a252c58c8e9d1492344c6918b0913f9022606e8089033e2624840823b130d0b16308843c84e324a411d8926833f03740448127174a3bd468386f1094a1bcc35b85e9130a42040f882711312067c4c0898712961c741648b19147229243c98e9d08ae344c2868c28833f22540cf8b7684e307c4038826192be3a0c4c341e18b322602044c0891309067e0cf87e28113022402d8d07024e037437886f304c20784279871083c3078413888c5215a29344c48c01118617242608bef1ab20104815847a84e3202467f859d0fba3da46a44261824e037437881e1118a341c044805b04c2204c3ee89890e221da427990ad1ed2299c2e484c100ae3882130c1e1118a33fc308859d21f217246828dc30cb902266838a03024e037437886f30d6e098415c8089099e26243b480710fc62ddc0dd876904e2062c10c833d0992252a138c8950a76199c2528a2f0d0e1cbc229848b1852228a0cfc53b1242245c3048d5f13ce276c72f4089a0ca341c2f68261149a049c06e86f314060ae40cf86f103c223142f485ef001e262416282710986084c2c7901521fa022427c80408703245c19688e0858b08dc730426180b63bd409380dd0de23c9c4c4876904c2133c5bb81bb14ce037468381270de2078446285ef0de61bdc16290f084c303744c4876914ce037409386f104c2130c2c44261824e037437986f103c2231468385e913121da480d85ef140617b41c0826121a209c21c0c1e1118a17a42f78a030bda0b140cf827086d30a3c0c381ee80b7016c4c2423b9b2e2cdc26e8b1e80b708ec108812701ba1bcc378805b01221da4038898712962db44f38fda8477049c06e86f10b42084409380dd0de61bc400d823b0e36222211dc211024e037437986f11a0e016c11d801b03c21c447708c9909a509c644a864d09063b842bd85450b9e2b7480a423b901205942d18d5480b7037402d9081024e2e9477a86f1094a1bcc0f886b7161a08ec1bb855504e225944cc8925135a0c9c38e87930fc617fc31d85a119162ccc20f427181ba1adc09386f303e21bc4252805b174a2c3400d82710e362a3a138c0dd0aaa204c11d86b7024e1bcc0f886f1094a016c5d28b0d1a0e0da44b3871d04e10da60f8801b21021adc2528b0d07ae06ec5bc87d91d06006c4aa85a11ed2420435b864d0a9e3b842b387991396173414b836907011f662f68a8f1ed21c744aa45558d6e037409386f303e21bc4252805b174a2c3484085a70c661f644d6871d0aa91f6609380dd0de2168c11d86b70de607c4252805b174a2c34840801b1a0e2b9438e89670c9a2de42b78f6912a908ee06e805b2102049c378823b0fc617fc2d08c8b202108ee06e81270de61bc4683805b174a08ec40987d90e361adc0f884a5161a09c62d08270951f168444447d98fba)) (q (ReplayFast.packedGroup 6 0x4241de412b930e404c4c2898b13061aec095504192e625d436789a2a07f261c4c18b1d131540964af894b130616fc48e4eef852e3bba61cc6e7187134664cd899712423464483501b943a26227dccfb912ea1b4c4d7501197520be44a1891513b224ba3d1c7a305121c4a805c8010fdd3dbe68890851edd3fae7f585cea00f189471f50058dc603727fdc34100360ad27fcc6d1121d3fde488872d121d3fd601e84f91dd93c5e86e8f1711b93fae2a384611c9920fe1a4883e9a5b1004696450d8a26143431f4fe5936e19a44d44fe1803a13527edc3f70fed34fe5c28d3e9fb30cec1834fb98d7e1b144bc4a15938240843e589b1133e25ec4db89bb0abe2852111c2bb0356088a2a7c54f0f5d3e7e7dc892a92e71aec36289729edf267c4ac8f6f12d53d4e312803f094201b47cf8f529fab26a44958d8b12213ef636989729f771fdc3f783f710293ee64ac8b4312d5127624e8040971705645c54f8b8aee1eba7c1c6cf0da224027bbcf7712d53dee11d84ff1c9a00b47734f539dda3d4c598800e9eef25644a183c320153dbe66e892a9ebb44844a94f3589f63bb2506ca0314192bce57980409e6709741214f2b92d60f3c4a14d7d9afa0dd2794c28b0d5d3c9e14786ae9e0f3c1c4c44f21846e1d1438943bf805a0efa598c54716613c6611983729e1f2a443574d978ec6365a24ec49d13c13c2601f803d1ea6171a783c763130d3bfe2a386ac9deb150c3314edd9dba23d2779c66f0e0d33364df89a9137625ac4888ccd136d3bbe1128294836f09b40db4ee392a2254c4ad8957094e2562770c2370e961c5a76ec8ef11e6129c4764d139a26259275ccded083d3a76492892d12563bfc4914ddd856e0fc46ee4e8b805a00ac3af46f18de22612741c3eb1db10ad615a81d90441160e2c183729cdf02340204e698f9a397e4c38723130509ae2c4858b1d1209aa72ac2f918de4412727c95f16222472726c5cf1de6172271dc3fb1db92c461888b1084d735642e741b984d606e2564c087159137ce29484809bbb1134223810902d11b0e361907a9baf0b4c40f435186a218ac0204d259a4a26126e2ce410062036478446c18d82375a6becd7d0485370e1e5829d084536ae2af8e230f3120a64148b03002e064c0fc4cbd8e6632f25c6c1470c8918ee14e87948c57100c315435186a203846e2462b81be400c01d862b0c7613ec5c64351847a0d4427d87188c5318a46f784f913d6173c7758a3906d61c526c4c48309a135561e7831118453526227828d089134966f9898c9a2742fc4b14d078f662ebe5d787ac9a0b0c445aa82e10322318267fc761130d33e639f902a99e3168c0ad865e8f13168c2ba878899df0f1c5a14aa58ae22a9266bc731033228ba358c77b0d61333638e8e8a96ff1b645bf4cc78c660262650c3a71c9931ae3bc8c6a8cb3407432c4c9f8566335a194c7df0651022635c80888563127c15844b987d612e264cc6d3164d193e35d8e9e85030b6414041c78ce6071a185c64f061530a635e8e6e981f19bc7ec4c018d963c3a5eac6251e692ede1ff8f5082f70ae40bd4bb58eae3fd25cfc2c921612c7e0f28cd4961b0d545db42079002081a16bc50705ad10a616c842895cf00fc7944ae584de38ea56fc3491c9d071e3b681c70d452b6e3b68ddd0d4529b63b589d68eef1ddc0e58a6c955f1cfc4614a8f808e43ba080cba50f7901b644487f680ab0154080806c8f6b14ac29187b4950b349c4a94a79a21e26f2533c9a70ed226aa51cc52b0ebd281e86d89aa91af235c2c549db8016023a4e5cae71295235e2c48e890475233e78c892c8de3261c3b9898c8ceb37e433a823b8b8e3ccc2e7416182c21efc06e86f10476058402d87ef0fee1ff43e98f150b92171c467888909823b9c02b802d1e6e124427f48cf80b605843f787d30b8e17243fb8f150f821ff406e823b0de221dc7a9891d0982022c1818ee7001e00ac12281890316261c4678b0712d22cd44b148cf92a22cd44ab48c592ce0c6c49f4889807a411a43bc4050fed133e6778d0a84eb107420f8275022e21da11dc16100b61fbc3fb87d30fa233c42e48e6913da3c5427990ed215e08ea0d6c5131ca905864c5805b01ba06b426781610f861fbc3fb88030782247444488a18592413c7c58aae9113255c4aa8fb7128d1a3e4018ada8d17167c04746758ca62a12267c05b02c21a2c46187f72056016c26787f688f714742e441ad9316016c06e843302c219d4376847b035a1f0c48e838508a1131e24a9082835b06b44a989570ec2255223dc0dd0cea11ec24a8ee3098d19d606e868f0d6e058433a87c3209d19d62e88989130a261c2e3871f0ec219d2347c16101ba1a3c23dc05b0fde11ec40a468f89f21a2c388464d8cde2f5223dc64d14c510ce7c187f682c305843f7805a82c3058402d868f100625ac4ac80dd08661bc42ce858b00ea1fdc1e0847b008210144a182cf173d20be4d3895112c6346c49d416180b61a3c401843302c21fda25ec12f027202fa0b0c0dd0de2016c2ce847b0982420c02084bd080a05842e8881390263fe20b0c5c90cba3b9c0b08d5890271f2c3e78ee90e5a0dfc4b447f58686068417747d989e6281a347c0dd0866016c34787f68e1304d43fb46f785721112347cf07102919361fb84cf88f60102219c0dd0de210cc24a843c8867) (q (ReplayFast.packedGroup 6 0xdfc5a183bd2079058638f8e6d02c2254a070c06d100618541358eb281bb04ac03688030ffe07fc07180e101be010417f80dd0a8e37e42e8907d00da038c09580df0082038417f80dd0a8e37e42e881ff0ffe1f1c137906115fa0ef63e1892885ff01b430a8de684df01b406e854717ca37e2122c8ff066a238a11dc71f1c462e143b38f930f2e1b4c6bb420b9aee2e5a0ffc06d0c2a1fbc0b5c06d0ff6262a071c06d0c2a038c3f741618e3e01b430a8afb20ba1932095c06d0c2a17247f58fe881c701b430a887700da1fec4019007080903760368615148e1a2c2c440d784520d72036c26f0c4a101c03680dd14c604ac21983f51c9a09ac0b080e301ae291c5ea8a77010e0c0c2a084f5001e18ac0b58189048a09743a987ae82d71a540d18fe081af189453183f504d6058401e826f092a151c24d85431dda171c2e7823b1dd62bac06b87510f5e1a5c160820b03f60c22071c0dd0c4a101c531812b07ea01b42198e4d04d605841e0803d04de3b7c0b58a4717aa29dc04382ff09d6150431584d5003a038c2e485d11dd63d042fe875d021e1ebc10682ef1edd038e00e80c3203a38840718d7f0f5e083417784cb1f3d05ae53183f504d600f424a85470c563bb42e385cf047600247758f41203a035c3e2816b1d820cec17780b703fe3792135c03d1ea504ae312840701ba01b40958a6913da3fd406b87d8825718941de8a4700ea0374036812b080e1fbc135880114c60f043e1894b123a22845c88942877b03740368625080e1fbc13588010a8e0ef2095c625080e03743f7826b100201b409584f913da3bac51c87108257189420380dd0fde09ac400806d204204ac5ea84dd085a26144c3864d131110b620380dd0c4a1fbc135880102562f5427a8589148e01d4531842d085e0f04036803d091e168479b8d591e6200242e485d11dd6131c1778b050369131e80890dd209e24aa24ec98b13122d744c1448f8b12291c2d280810d6a003c35681d70df104ae03684070c4a12542a384a10b8e174450a40dd8c4a379c03684070c4a04ac06e8aaf17390ef62e385d106cf262c4c38afb1311037609580dd148e01d453183c10f8624745c8893481bb01b4203826f0c4a12542a384a10936150c5318b9d0b8e173c1f780dd1dd62bac06c83bd0ea21a5c3d781a3058104ae0368407025613e45348def0c5228a406c80e106d6003c18989f6825701b42d38367091e0fbc095448f8c4a123c2c48a4706ce01b476f8407007a1f144f083bd0012023c79b80af014e2e944c58987130a260c4b98723207e3e24342448f86ce01b4203826f0c4a120c2a3849b0a86298c5ce85c70b9e0fbc06e8eeb01b20dac1de85fd0a561ebc16087c5034206240dd89851742260a1b3c06d0c4a3b7c203803d04de2f8c2508995093a0fbc5238589173a0ef400486b50306023c35687c5015e029c29c82ef06ce35ba1dec26f0c4a003c5058eeb0486123c5068e6080db1efc036426b9112298a123c96512ea3764485406d880e189450d806d09f227b43eb8da117aa174450187c1090612542508247176227044c08a1d12be260c80d896f204a191c2598c0103e234a2036c4070c4a01b45b4826b0fde298c1e088470a8e291c04387c113d6252a135c6251bce01b62038625007a09bc03687ef1d4e298a036c06d080e00f431283bd04d6125479b8a0b0fa6049a135c5a504d50ef620383bd0b42131a1dec625143601b44e08987130a26243b083bc80db101c5f184a1148e3f0431284070942291c4ca87fd007a09bc03684cf011e1f4c50546ff9c9e24d2267c4a10b12291c50d803d0102168437f86f90d59101e13786250082133c20387f691af078447344cf84de010426783f914c518ae2d288d6899f3c54312826f00823c243fb862b099d3c56312826f0082298c78a87d30fdd36760428d9c9e1318941378eb38082298c09c81351fd6291a726c4f91fea173c06b8c0a9bd303340ba836099bb0b3c1094b5b830e079a4f5c98112be247466e88e68fb31f642fe47d78fde13e44f58de90fae422250eca1b1311271e12f82428e430a8c390879491e307747e2408381063f62463c6d30daa2402462c22b0e151bfe3f786ff001e075c35a8547108f1f4c2e346ff9e12418c24e46798cf23fe44d346798daa231a32cc6ff134e1b3c4bc43bd930e2874751898284df1894803826f10ee0ef41038a63099f0f044c5894b12be24d416784ce880b298c1e08404899f0dfc7c644058b4e262c4a5898712be24d41bf82cf063632e43e687290e560d7c26782f8877b09bc3128fba84df18948038a1b04de1fbc32c83bd0809196601d803f0fa242ba1dec7f70fde0a441de902a880b00ec79a800e84df189443b8989200e189420287ef0ffa00ec01f8659133625544b388c5127e0b3c1e182f900ea291c2c5826f094616844788cdd108d196680384050cb109be005826e8cb318943f787fd130a252c4af90df138e24d4167831b16b60be42418eb2880b401c01d803f0c4a1fdc71983c1080a0a4c33c8f7b1c9a291c2c584830932164c2d2865913111bfe3648fbc8cb3030c4a5898712be24d44b78a1d059e1b4c5a18363096624740088659068e240c6bd86ff172d411e4cc86bf133941161bd89fc8cf3002c13786b4877b3ce43eb867884df11847764109888e11347b583ad04de) (ReplayFast.packedGroup 6 0xe9c495443f867a2a62219c3fb1b990fe615286cd03e5098e01e803f081d085e1b9836d026a1042107c55f0e4508361b788d9020a00c2104c6091a7d081611f837283f71dfc1ed87e483cf24e45b5894e835f202c21f413b8ce2321a047c49f01171634219858880af235c0d785930b1a162409d86110c32186c02b8041117a023a02bcb8904121b9c2c981af0b1a022c2c4813b178607ec02b80090bfe08140f38b590b061c4c10641e78082079c897420d97be2632102c5890b1a08141bb813b0f8208341ce8e41041e40f4666420f8e2236442768040841b04ec2ff820d180a1c4c35a90c9008108365ef903d137d08260d786ac840b1b7c35641fb8b2606bc2c48b8903f6007435686df040a14a45fd4205801611fc3e084d30eb215146ab420184da06d20fdc593035e162435686b50dce076c40788e4835f12645c4416b8a3e3cb435640598f8206bc3a5834300b2019c0b581fb001e075c0d0818904c61c3c11f86af1472428c2508f730402167c0f7849c840302140ac858b017e04f410b8a2883f7127c0b5c05900ce036c3e081af0e9637cc0b586b503ae2f9c007416b8f820d0c35686b503b608141048a1d008212f40ac83f9089e167c40640b787da0db202cc34305de080405b815902ca0d0c3e081af0426147c3a58f3f14721c6c02c803f0a9618f40f787cb131501663fa834300821d7c15981db0e3208f4223880d00da039c7d9816b00b102de1a187c1035e084c28f82ef0e963cfc06d8df31406083c0fd820d0d6602dc2c280c094070d0c3fa844514061c647b18f8084031ab410086b48ebf1d7c38c4a038fea280c007475f9e5e0a441d7c3ed008106be016802b075e01ac0d7875e945311140588218943b076c1028b8b0081285e47b8321128928562c8858b09321692506c13d174d282e37282bf0435280e7d9846293ef1d0c3d785190e2127b63a1835093c3127c23149d39ed60fb422549bb901e16424cac1c31741125e24b8bc292e7143c5cb494d8dca079a49bc8031c6123fe4c186c91311228612e82c2911314a43884877867631ea423ca5b18dd13862d1801b09c120fe0c181e68ffb06440008e1305be03e462e41318036322c0438b4502623b6a3ecc7e3050e1f9a3ebc34914dd1f4e3c684248f2f33fc4c44775807e10423a9cc4913a51c8e0a785970c8d1bb6612898284772c7457f80fd0e3a2f243b2823a8d2b1ca43e5468b89821be233ac2e305be03e412d8dac8c57004c258453b95521df429d86a68c53296469346259996327432046158b4220fa290c7cf0ba20d62270c5750dde136226ac2bf17c1133e2ba84d2898f167424c858e892714842938660880f341c2038f9c810302140408af3001d123e14c8f29175d10ce2c386ac885f13843ba8704885b25140368936880f15dc01782c0844f089c1ae440586fa41121deccdb161a42ca1a8c5730f550bfe5868a8085333ca43d9426f83b23a82135c95712a222544a942518e5e3a3a110c9451366070c75441ef9dca262a0e9cc8b06120c1c30e8619152106ae77f84fe82f7107420f829917b5036e2d080db0692006c05e883f00ce05640d581d302f632bc2c741d38356036c56141ab8f82006c0d58c490dda1bbc373862d1a4906ae06d883f02b2006c1a480bd00ce05ec65780db0b1905ee0d081d30081036e3e0826b035602140408bed0442016c2d080db01ca021c1a4801b03de09441598293043205ec0d08031001e11c42788c0684a301042098495073a0dcc11b823f0062003c238849283df0fdc76a8040835709ac2d0822117da1bb4042808100b61bbc35b834900361d640d5800f04a20684232903920620ee40e98041174a153430c905f1dca285a0d5c5a101b6021c5f6822100b61bb400d800d092209bc2698471075a00c40d5817b203207ba06dc34900d6057c06d426fa072118c28c85410a0109ae04280810b420d2400d826b04a212442698fd10b420d2413780db02be084a137c34900d602841374251801e06840e98041092a0944269426b810a021c0408bed04421bbc37686b70b420d2400d826b0142057c17f8041042611c400781a103a50bfe232803f05fe003423881ef02f600c217fc00f0fea0e7476a8ed316c617fc86b426b84421bb45f680850dde16841a4801b01b601ac137847100a606840e980411daa349202dc06d00b5088604285a1044209ac6da85a104d60acc56f81a1010232ba110cbed0b420d2400d806b01420bfc02982210922135a17fc00d03421f0c5658041092a3b42110c05308e20eb401882b9044109be1d686f7006108861378221088a0c0c0f7426f807e00ec159822115221112135c3490036036c26c84d702be1484109c3ad1f9a00c20ffc7e707b2252a0cfc32d059a3b1a0b5c0811f6105867e4858a825719a45a041278236046417c40e38b2a25e206ec745129a1eb2036c12701ba038c27c812b00da185433a412b89f201b430a8a292052173c8288adc81c7038c0368615033d038e06e806d0ffe200c3fd83510c2a1fdc1e080e312ae26ec4a08cdd12d1038e06e806d10061fec1a886150fee0f040b580e3126224bc1098e6d17521cb43e1893a81c701b440187fb06a2257c0b58d1b1295037606e812681c31ca4395883481bb261c036880303fe038c06e895f0256030c03687ff01c2298c1e0816112ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e215ac2bf1a1a1134191815d1876010400f82b4808f0b241c282e5173628c46cc87cf0a2e03ec339867b18c2011c412873b109e0cb43de87011a020d820c6cd9905921ef4194870103190c561e08f4e849f0cac481831519e9011e164838505ca36641278361008e345409083c10f9e03ec5cf8b9b0f8e0cac5838315065a240c030884910ae03342d38a4517ca33d649c89310fae43725f2c8e712be07bc15f880b17c93186164838505ca1f3c07d8d991736012c630824f1a2a0d8409085af019a216c4268cf498c3012c07d8517104a213c67a467385920e1417287cf01f62e6c339804b18c233d6196806098c30e143e78d990a2e05e41648849109e215c4128d6d049e34544d5836107ba16bc0664673870a2e6c19682c90f7a366472f86fb070a0b943e780fb0a2e2e7c5cd8a3105b233d439d832b2116093c4818e0f06c2268c02386730ce2318267ac3850f9e03ec6cc8517059235b467a4b9f931228c651881790f0e36643968db1070a2ffc3e78eb9131a0a0476380f3173e3b740ba8dcb10e93b1e6cc872d070a1f3c28b8db117fe0b244128ad91d4e217443488790f7a067476e805102ea43ca75cc3850f9e366428b8db117fe0b245cd82e5065a03ec67ac82515b2213c43c8a8e94630e140bc87870f9e366428b8db117fe0b242ed898d104a2b6441a884f10f20a041e38b9b05ca0cb454743c7870a1f3c2ed8d990a2e0b2475c8ed482f30e1416483551d963b1c6cc87cf0a2e3b6c51882e102fe09644128ad910ba21a443c895f13122ffc76e8047078e03342d787bd02f233d479d8671189626121e3c033078e31e663c818c9dbb0e14164835f173e09fc63c4edb864e257a76acea70f793b1e49b8ec69d67262439689828cef0e146cc87cf0bb6038428b8385059219dc75c87bc8cef19dc3958eb29d9713147634323888e0c8c0844ec780da0e147c34eb399121c047594eb98b5e32540ba8b9e9d67317c1b04ea784b23e6c0bc467d8dca392a0bcc67d02f12b9615b880b02ca28742268ae51f413a8e017802b0bf537967608de518f53a4e1778e8f8f8606d2730c945063e244a02dc6dd00b5393e372805a9c9b155c300863e87070e0c8774e278b42134c26d849900b51d962ab876515593886891911f060d386607a80f9013d171e19e8d71060e22dc68685c70b2111de2b7847709b501be780806e85170a2c2224df9829e0cbc04e4df782ba274a6f7c36d042e0a4c3574ddd9f560db26ecc3d302863eba36bc6d705421cd45934dcd810e31ec722823f1f562d042a487189b9301a48344c8d980e2e146dd8c8c951f01840008a8e8aa318042e985510c7d10063f787f1080231326dfc5db106936b630d85891dea3d12536c76d14d936ae14b87b09b0718747134d758d4a0a143504d6f87a63ae2262c61b09892d1e2d0801b1ff62d1c0ac8c8b1892010261dc80b057e15d47854bab8bb630ea5b4c71b204d1ffe3ff8bab16d110e61f684388b8f152c2a385c69aaf01d458b4d3f90021ec268bc80b1bee345a68dcae91a69345e02082b70f592dbe1688b6e9a2706845054ac786822b1a683c5230aed020624f84a101012b1e0438ac699ff168c7154cdd9a1a21da66dc80b075a1124223816319af0af40184a9999420cdc1f48a9913d204ce66b81330011335e885813301c933362508588995f18fc320851116292aa6554877d1b9130162cf8c0482ab37b40aa4c87862a0b1c6dc4c5d8efa290a612c6af01ba3382603c60d1d251f5e0b2880b0fad301619f81d2926f200c49b8b6897f70f340a18422971b18245c646cb8d96157c7118dab0f361dc45c2825097cb059419f844c97c3062c7654bdb8a7e09ec5c24bd59d82353c0ec880e9787187404284c6975f36dc32789fe974f1cc41c581991aea27ca5cec77117170f443f24b698c3e1fba5b1cbf512ad2d660a78a8a8e1318246f6864082630d042d08130897b21bc0e743d599ce1a1434181910979089e167881f10362dc41ea822680df01bc834417b865e05ea359c6670d650bfe17882fe826f04dc3844aad8d923a8a35cc6c7172510be337842e81ab165455640cf8d72335a007c0d5001d01be067800e80cb0194007406780ce003a021c043001d002e005806e81cb002c07240e9801603a2004c00901c92d164888b7f12f52d0624a85a10b1d2c3630d881493a3006c4e84aff9e5626fa48cc91912292bae0228ea895bf08f414a4ad5933e25ac0a788f4959713244a54ac59c6e2b52104cb4d0c0e357c10445318a621a9a561c59d1589074e04381d2913f0fbc224483b9f4e1ab2124c897113e20ec5c288170052092430285811a2d2abe0a68644923324641e7892c825f113c223812f1c3107b614981ec94ef344c4b54a6f9dba23da534c7351b05298e32a83b08be317c45264a5b856e40b24e5c9cb1319291e693894a947304141b74a2985161eb250ec1651016113a501c03b1bb9236615b83f708991dfe1fa8c7c841b14ac572820c858711147ac82c305120db21d8cbbf07623c123bac2b71fad1d7e0b285a30cc91d2e40487dc8e470b043d746df8f0e406c3c9406980d2003a310c4b71fcd187e30f86208d9b1124227828d05851886310804080c7027404f804500c51ace35c876b1b7e1e4a31ec6670cda073a2c2c03d0ee912f640d846913f90e9e16782c712b2) (ReplayFast.packedGroup 6 0x994223447b91d210d624c847a83d705640ff89350ce6036c1a280910dc61ba415e81eb088e10d4318804111d20fac2418702886b168424a88e9088209b47f141eb857a1b8c33986b703fe05642d0893501b60d14048879d086a07ac47485ff0c621524220825f0e2a130c1b68e4689872dac4c64441948a0bba0f5c6e90dc6120c24a8703008214e411781eb052903063e085a1068a11042488495098622dc05f80c1010a01ac0208031055e0694222844f20320fdc3ce880c88831f042d080db0b120d142ff8441189a0fdc22284bf055e3df435a847b8f861bca220c47b097e0f0422044bf88921ea4222447b931a203438041ff868a12fc23d83ad0b4210e44b8898f008216242ff81ff056e11141e0806d0881263e2d0901e92e30214313858e8ebf3d8472384d7131910e603689350ce6036c048848309321f0c3818439131d11ee25f87c100da168449a867301b60d14048802f0ebe20340ff86cd073a11ec241849913f122de0338211017511ee016858f202a3b9c23d475f805e16841a290050ae225c41ce84390ebe263c45b84d10a4e31d24b8cca70ae2401403685a1126a19cc06d8345012225c405d899509a2120c4fcc7c30e0526560168ee70a36149c2e649718ae2401403685a101221f0c381848309a2146c29390a28e073d844b88703059e236e4f38b6b07b2135c6dc853f0003000462b470392a625444ca88fc89af0b3c4f38b6b07b231bc6c98db90a7e315c01c804f009a21e43de8bc706c6093438144bf8f8201b42d0893501b6236c80289f909ae120c24c84bf01421f0c7b089710b16361c4a544bf82b2125402082b7092240140af85a1068a29cc1d6803105de3cfc0d28211017a12fc3d74a738932120c80289f902be168449a80db0ae229cc2ff858b0152389c28d852720a529ce03687c312963d845b5897089af40144fc85a109ae15c426c8a718152163226bc15f0b420d141d685fd006229c417781a50b1a02a477382111842135a538c5a1148b02842c649f982b2263c4fc88b711d127e61ce80db068a0fac2c1836d045e08f411c8dc51d262b740588fd2931f0e74248849500820fac2c1836d04722b7246dc1ff11b623a62d0858891b71f04036849911871f0c69241ff916e17fc03687c1101a24d41a288c300da07fc4c648c3873a12e244fc80100da0d141ce8a5f07de227c447844702b20af4072800900ce3a4a450c2891141227e1ce889e90bb1f3c4ac46258fb22f04312477386ba0d8c0788d0a8ebf0fac1b6828908891c162b785e70cb919ce5d986728e0329cc22446d38e362fa2134c44f04d21b322e3c5a302ca171c71546779d461b32339c0db12050cae0b283450cbe0cac3af86190ade01041d68d488b8f15d47868ae5101d131e0b28cfe840f081c02044578da62ca217ac49905e910a65af8f84878f1fc43f7902b18990d861a08ac886571874678432985a2375a172c23f046e302406884f10061085e01d803d1bba085a153c6ef1c9509862ff8456849f1cb44cb418d8c3638fc7e5417f900636b20bcc075098d0486007803081e714ac3d840e18ae6202c46c861f0cc214ac69f40cd9cbe1f2a04cc73f0e25016e6ae82a680a301442ed85d915b101463e787cb07261cdc56c404782f22634023838500b61f3c16c8cc718a202640c682e4808f0e1402d87cf059207c402380f302fe0d7c187832d08520c9c1e08c7b11c5011e6cc83850f9e145c023825905922094753885d00a1016e02d8415070a0b243e78b9f019a177c079817f06be0c3c1e08c7b049d03366cc83850f9e145c02382590592209442e80e1013207c475380518f7a0f1c028800102ea0d741b083dd019901460238d9904b20e143e7851715b221e441a8867104a2174164819d163a43bc02880cd0066048463c40e18c660634130405b808e28c41c282c900b623cc1408d990f9e0f1c1968c3113f2096428b8825106a0ca445c405b80b602640f880e1078e0e143e7809903e2366428b804704b20b24474898f065a30c44fc8825106a0ca6194885d10ce2c7433940e180b6169c195867b013207c46cc83850f9e145c02382590592260447385c7187a0cb44fc80e1104a219c42e8673833a2f446f445c7870a239c19689f906510cae02d8d991cbe1bec2d3809903e20e143e78517008e0964164832b21ba0b840bf882515b23a9c42788790f7a2a3c02583288657016c6cc871b070a1f3c2e88e5f1f32026472782bf008e062c19e821b03aa34d42e343299b320e143e78517008e096451882c9065a30c44128ad911721cec42e8879032243bc5e880cc856b1dcc382405b8ce6016c31983850f8e0d543e7818d056a0b960bf8260856b202c16c830f21ba0ad44814261808e0e143e78d990a2e096431983c7117106360238d9904b20e143e7851714620984194832b202e05fc39d82e5031919ce319804714620e141648d990f9e145c12c867304c20ca4195817f1ac61cea339c67311b60f1c72788e8878f011c6cc8259070a1f3c28b83c71b7d19ce0238d9904b20e143e7851705920cb461888b9078e20d202dc6330ce614bc0238a31070a36643e7851704b2016c38088e90cee176c39d8835032e0f1a380c0471b3209641c287cf0a2e0b241968c311172319c538405b8e36016c4618e5e8ce715b44058d9906471c6c3d542e58b5e)) (q (ReplayFast.packedGroup 6 0x1ea08cc1c31cf1045e19889f10f8e07bc36a82a5023a0bf408c841d1e22108c08b83770f920e3c1bf89fd126a2cec5cb8861116214d42b086f31bda050c4c688e7123a252c19d8de71ae60ffc182828f0c3d046619882a505fa1b5408e89f10232347c6bd8b3b13fa1f2443084250236054c14388b11a0614cc14186e70ac10a1e19882a505fa04643e387e3131a0f0414342fd8726445a08cc3c10daa047408c83d3131a1f1c143cf5103dd0476399897282330a1c1e08119170a34ec58141198f8e07bc3b78f511319045e19882a50daa27c420e8f111b3e108c3e48b3b172e143c29a897f04162c0c4fe88351196218437980331bda046408e8117024e0bf43dd8329038616f427187848de70a9436a81530de60a1437346f38f1614d43e68b8507222c0a373c33519850b0e0b2833b073a0fa4224880b05851b3624c86e3165e023c69a858c81db0c6c16382e11baa2e445168835008a03b234ac2c715a519de01c88808ce70d245114631866e15cc2b68d0d19b516ae5da8bbe837b3b3c0de84d68af71aec7328dd3145d15be16680ca8acf177434a454b926a25f475d4549980e32b45c24545879e24d229cc2a314d10be602282f88a531c4c77e87b08a1301042b686191ffd134e42886010c0a275c03d8ad282df0e246334107820e05ba268cc070fb2275a261cdbb160512fe2368686897b152c184813d152111fe1478b5a88f7004c6fc445b8b561122221c86513ad110608181328873208c25e443592d20c6c4a043f786ee064416f40ff89362f9a003c7b905960b3434380071c0102e605c80ff20d10da61b48712865f011c4a542498ec219347798cbf0f2a0924672432b8b3e0cec0e9430197b6108a0adc0870b461bbc3c48ffb13a2056c6da42ed80423512162d0270ada15cc6fb8040855f1dbc4eb429591823bda148ca4d0e950a2e3aa87dc813f053c1978df91f1e027a136cd351c8909961fd874684bf00fc3914207860241a2101caed1df201020ffc1471c4507b635f81ed0ed239ac3f141ed966e1afc0f68a490252275c3b4864d1de61f343e580fd049a14244fe41ed8ed21e5413b8b2483d700fc19e8d0d156106c6027807a8353064c1ca8e16834b39042c1418981fa22e20c1c7250ce905c63b6863a8297437416f41018e561ca458140c18b7a16e464a85d7106902ee22d898481633e0c647890881531ec47d082c0814734844d940a18dce2b12008c0a1126a19cc008839d0932263470f894a802300440508bc30146186402080a1068a036c008816509321ad46088fc30515028e24c88e8814300440b285a10142184438283ad08720b12050c0110f820d142e380a1073a02c440188c2814300443e085a1126a19cc06d809101420eb405180a90f8602c4401898d1dc61c0c60d8c6e81631f040b285a101b60d1433b832a81531684324864b0655028e49a801102ca28cc4c4894b131a326c4c240a1802205942d0856f1466028432e85ff21ae2632050c673126a00440b2856f1466168406d80910a4e1f0c3798d890e0500463e081ff00220ddc0f787cf131500460ff87c10b4224d433980db068a0244050801105de02a424184990922125403387c3018202c4051858b01760404101862f0e05040602086311002236205dcf61005e1b34406862f017503067b084830176056404280be817700b400480410b06252c4c282cf036204047b987190a3e42ba054c34500220bbc050802f0f82168406d84410b1216342ff8085014602a445b87c31da21adc05d84d308ca14a428d80c10dc612fc1e081ed03121c441488c4d2011030636686f3101a304462640bb8ace15c40208c110de502a62388fd109a50046050802f01b63a3c0c581a9030a060c0b882ed014200b40ff87c10b4224d433980db068a02440d280c1189a0fdc0a580bb0b0e1ad42d08f610de602a43a9844500220a5c4c281f9121e24445b9890881770fdc2d080bb1c62110c14a41b18f6e2c6c48141a582b2021405d4171830a06a4050802d03fe168449a867301b602442c48d9d1da6278c241800900820dcc7ed870281cf0fac1b840c182e200241b986310a9244bc38c875e814307fc2d080c101ce02840d281b102b218c45388c48836302842d0858d034a02840ff80c101ce168406d8345010a18c462485450146134417781eb068a0bbc0ff802b04ca097c099844506e6410a0d2c8e9014307fc06080e70f82168449a867301b60d142418499092212540d8820702be00c42c580a1042206941774207868a02443e187030b16021402083eb0892111415b880c83630d14318858702b204f405d8449088a01ac66b880c81cf16841a281b10c5a313431783f7040e057c01882af088e20042bd80a90922161c69680e704da02c426d87c308fd09b617781a520d102a62d0858d01521d4a103cc4d07ee18b42d080db068a11242228801055e15ec018806b01760bbc2c384d103d71f0c0daceab036906c62d085891b3a12547ed8040818307fc2d089350ce6036c060815f02b200c40f581b10b1211ec24a82068363057c01880db068a18b462682af07ee111c400857b086a0abc1a2815f0b4211042c6825f04da06c40d28075015204cc14a821109a627a40dd846513aa0bec1678ffc83d705640ff87c10b42036c1a281eb131a203423d85ff0c621f9c24a83c10882) (ReplayFast.packedGroup 6 0x46620a8d1112961054535837b06fa267c4d489b112222b547f7847b1a96191a085cc4d0fee0f043f7816b06d60ba42628231082a002c3d386f502323ad420184c1010e210c0854409882a210c5358ad5083d100e62687f7026f283420441198dea31343fb83c1082a01b42608589141a01d42d0816d008207bc2fa854d09ee34d48858053081204dc4d889110232250a09bc4ed0f9e0ddc09b416b86d601b41e38eb51b22283c6268cd502d6379c4a686b4878f0ba42628231131601b40f78a6b12950dae38d82e9098a01b41b582e913150ede18d86bb1eaa199c34282c71b1606440cc87bd0276072c2c08c951036216c43f88350552174c7f785071616134c06585b886d707bc3e5416b82d628421b3cc4d0fda30aa174c7410ff20f1a118c80112bd002e262800a826f044c2f9400b8e7e1c4404c8801078e1fe400580e900da07bc4a5895f14d6262a074ca0f1d6a08f40208c4d026d002e39f83c70ff22004388809900da002c3fb8cf901d20ffc201836b06ca01040b6854709da16442fa85f31e62044a074c00b0fee0f0439f83c70ff2200403687c303de37c2005c73f078e1fe44008711013201b44bf86fb0bfe18bc626862d0fda05b411e87a304620a3c17486e90f5e17d428c87c309fa00c41db800b01d2044a174c4dd0f0e239440c87af0dd610ec17488f511c2238c1b38a6a88770b641a9894b060a07bc4ec8f7685d3155433d83670f9e1f2c2dc842705d2096c078863f12ba156439d43678baa1f0c49042e9967e109a09bc4f70a8e04ce1088590822f0ba409983ff00da1104810843b06ce165c08b81371fca3f54578875e826f045c03683ff05d210ec1b385970266110481084731d4204dc577447387fe10ec220875e826f01b44bf8ea1026e187c347411780da0ffc174843b06ce165c76181330882408454c83391316045c3e5443b80da0ba41ff803f12e60a3c6f38239044a37d40998441204225fc731861b174a20547508a991faa2bbc21d87cb0baa287a220c2e9026601b43ff847303de379c2ff8087088111ce09987c485d32d6c09983ff060e0c34147836d05d21f12220ca99019a2f4a21dcba50e0e24344d28d8b124d0d9e6be8b730e9504de5f48d1882670d9c1ff8133061a35cc1478c0306ce04dc54a436786ce04cc1ff83070fe2379c21d8b0c86cf262c3ff837700da3e1a099c3ff00da04cc220836c826727441ff806d16e600fc14782891bce37d4761813306de2eec1b387ff1a6a1f0c2c38087077e0d4c28086eb08c611cc3498f8a86cf01b41ff89d116e637d4147813306de2eec5868de6826701b41ff89d116e6379c144803f1316442c099802d0a022edc2c384631dca11cc349868d0aee1ebc1b341179312240c08b895e96e735f4121802b026527461ff806d13a208e45ad49d19fbe27425adcc4d1bcd27461b689d106e90a5634b87c305290b961728712967701948344b2f99aa3f3a3afc7f10ebe1fda594c33311ed2c7611e83fb1cb1116e22d844c825f04bc3ee4a6994d236824e3c06d12fd07fe0a681fe818303042e985b8830b06144e34443888608aa13ec87904f92c6e1638d0482d708f46c8816b0e310dc623f8fc306e114ae295851d0e29165e0c38441183d04b6096816888f7165c23d4ae797d21f34490838f12c118de65684d08b7b16f431b85ba8ecf0c9c6ca463b8ece18ea571ca190c822c0c07d838d05c12b260cb8d8b17060b7c547c0f904a11cae1c7832715fa1f342ef85dd0e56308c4fe8e9507a22a3a229c6bb0cce0c9c7ab857b03320b343f086871036114c54e4207871a2c5c7a6807c816b021c6458591093e3eb463d830d081a02d41038c09163d0be674c8dfc8093012417c400194f60b3c00084d68a1b1b540fc446d8a1a11b2562c7f908012af662687f695630b3440f4a938dba080a547ca710c0e275a539c3ef0fed29c635887e294d338cc6264a459c2a1dca519cb8f172128b60ee88311a1a39ca452c3c1114a0eba511c6a30d4e19c42454a1d85062ada50dc5dd193a191a366c7d90d99017e3b5805e93f30f7c54949f18e5634da400c801201638c462649e99ae6379c11e8c4c93c735ac5d749d1820600224cace5f1cd905e60bc8b109327166c571498f8786263a325c7ad0c961eba4c7c2cf06fe2eb4623835d03763bba4b9cddd088311041ba45f38be61c4a41cc80b10720a424b8cc6f1b5e2af2337c6c7181e19bc5548b93146e2db40948ab685cb048438841af901616ac3ee81af1505048611e823705ca01042768ae7024125a6615804091d336e46e043eb90121f7461f8660875f0fac1d748d9857e0d0c22348cb84ae094c60a48c38e6e27f245bc257035a22e2070c0e107591bce5e586f31f29208e07a86469007199c5548bae8fe7174429647a9901e353a3c5c2bf14391e261e689d68ebf187c40a47559d0e0b4417b47538a1e06223a5c44106d91ca63fc8ed7189a286a382c3ef0fe51c0e4d9806d13251c064c58afd12bd1bce18186ae843f068c370821e8d9b1c246658ab68c4b1c2431243e780720f9a326c5d516ad10be3338a9b1aea3942124c64d085e138c1244561978218fc3e587cf19fa14447af4245908609120e5c1cb07960bda194c3cd024e107a08dc78d14da107408d842482e739dc351883502e6372a143c59d0d9904765b882d310a6))) (q (q (ReplayFast.packedGroup 6 0x13cc3ee454f8a9e18fa3f6c6830d1219b412b90e287670afc54188070765186630c8ccc8c2b021430a47b189a6305a1d9c3b30ce51c5671c80408cef2a9c2af8595085a30f46d887e50c121dc450d8c548c9b00c406c8596885b16543268341085915062698501182d095632e85790a821c52047c59f011d016e30486070fc21e6412a8d5d0cee016a312c6030baa18923d3c473182d1e8e26987108f072cd47aa819103320224124478181b216e23afc9b5146225523a5c3af06dd1c8e2798c168dcf448c73783068d7b15dc2cb4267807e15b43d887ab04ce1b9416046a9805e00ac2d346a38fb23232324c4eb09f200c22d5c80b0fba19242d5431d80260c740fb469381be141c2cb468f8ada1404330468d981204fa329c3df170918be2ba8b748c5b1bac40582bf02ba2a8c4e94629875a15cc7ff446188c2328a081c4fb182e165c0818ee7150e16442308e89094213fa0d5c2730b2e14740d5462780822bcc793862682330afc08c8a0a888717bc2cb427f84fe110a311c5050c46330230fc5550c3d189e2bb83748c4708947b4836c8c43180c2b044b987d20db47b384b9088e307c799461f8a3200c230bc0e50012019a291ce9514f6275a23ac5931915061601d8185016d02ae40387c1074617d46d2836f0aaa146451580df0a4600c423a8f6d057a01042bb84470896126c0b480ab0b21184e4eb88710cd22884587800508b22cb435486bd1ca1184605a8087214e17ba0f2ce3907f607941a983048bf736ec3f245f5900e35422f7c50b098201022f6c08d142917ae60b90ab0b7117a6463890f0db225e22f3c6ed1311173e5a288f488af01d456082fa853b326422b829d11a512b66cf84ac8967157c2ca80d50b9e2abc0a384b2838f122c45188a71036071c41344b3970a12b61288b26890f1fec7a141ff8abe16546bd87930f320a7425684870b9e18145b8882d096607fc0a78d2320a912ce3238e990bae388a256c55f0f320a7412a8d7b0b2a12cc2568d231a52035432386050c02175c4ff45cf8abe191464181fe82ff05942cf817e87030b641968381008e23d22e6ca911e45172e0f186ae8b931e542888798855b0dac02042939d820a4c43b405b80b60ab22e2c2cb0ff9170e2ef8c8485cb3ad417241ed8e3e07b22e0c02b1dc1169e2d385fa8013169c00440e58b4e039227ec5a709f9140e2d385028b7317344bf45978b9225fa2c3d0cb12fd15de56e897e8ab3439c4bf44f589ea25fa2aac5ef12fd151e2e1897e8a7b17144bf40d381a625fa291c5c112fd036606c897e81bf037c4bf44ef89de25fa28cc5ed12fd142e313897e8a0f185c4bf45018c2625fa27dc61112fd13e62f5897e89e717a44bf44eb8bce25fa269c4f912fd1306311897e897713ac4bf448f89f625fa239c4f312fd03ce29180f288bb00fc247416f870e05ba214c6e308510c961928dd888830c9c5d34111822228e221dc6d90dcd102619a899288071b643c042178676379205bc0b7042d0fc63778b4686330c645fd43c78ca6298a1d8c80907610ede1f88efa86230c44740437d866e28f21bdc51b1111084e1a1821283a7167c0e9436b8b3a3c6a090c23f02410d9e005898c86cb1174310434196ae03542ef85dd1b621f646f68c5485d33b6c48e42a98b9625fa139c5cf12fd07be6a7880f03b207ba118c5910a8612ec25141ef810e0d04184416d8d7e1a8a0b5c211167504de1828337067a349a08cc21d0692007a085c1a121a903a66b883f10c5101b60468abe80170dac1e3840105d21314036800b13aa03fa036c06d03de40cc3fb81191315002e2628231082a0dac1e3800b021606fc03682e90bea18b43fb8a0f1d6a1c4c38882e506ca13b4074803102da01a4089400b878e04dc1aa810b03e205ac17484c50462002c036897f0df61e1c1398415138a01b44bf836705522664662892486cf2454662893885531054036897f15ce1f7c37d83670f9e17542ed85d9123e248439c8e29058e014441a88d105510d9e1c7891c85531aec3de81cb192a072460c8ba10a7a1e0a139c415138a267c4d489b1128624ac35d8667058e1ef409d8f570b02072c139838d076e32442e98fef0a1614543438191192a206c42d887f09a60aa40608b0b019509ce2c082c71c2e064464a887f04f205340a78d0484bf26644d885d52099097646b8131176104de0858de7163a313208ccb0106cd042e08581191db208c417484c504ba04dc4cf8a6b129d04de08c878700da25fc00584c505d208c40b5810b0fee17fc09b825d04be21dc59f88f514d6238212fc25f125629ac48b425f882a43ac4ac903b1351097626282e900da07ba09bc273082a423c09b85d51392253c4c78938826f29ac3e58137129e25444a988fd125e1ce40e18ba107ae14f4657413794d61f2c84f894f12a2254c47e892f0f9e1ce439b84a503860e4c4fe8ba107ae14f4781411982160dac815410b82d6002c62687f7021604640208139026e130437a413782160dac118841500da04dc796802f0a321c8a09bc36b0e2104660b5836b0462105400584950a8e150c37a87150f5e097412f410b989a1fdc085811920660dac11884150e223c841bd4119989a1fdc1188415026e1fdc0b582e9098a08c4005806d0f0e3e5c297859103de04621bdc54104bd04661e08075010e281408c840910b9) (ReplayFast.packedGroup 6 0x165c6698e8902fa059e2c8859f1ab1024e04d87c10f7e059c319893512be0f3c3c387e514f61f9c60385ff194e2f344c3896f1306247437f877b0d9e19a41638a3300ea2dc43de84830b16214c64a804f0b2601ec70980930961059e04d880509e613ec31a8597056203642bb8167046521d63a0880509e6087452a484f8e8220146c88f21177e1f747b4857313da208637285288fdb261c348c669130518d627986928b6b1f741bb8f69083a15cc6d5409b8f7e026a202cf491282243c5f589ae84d73d3c1fd87a88137026c3e082e88137026c4af41d186aa07446b087e50fc604a450e409b813626320bec4fb0b1105e627d858a813705e404d817d0b3a10145bc87e30bfe141c5bd826a880b141c687417d97462f142ff8d431a1d05e64c685b503a2026c3a7898902f210144c182f1173a358460384a51a1e1f045b88a3b148202ec4c2891d02da22543f68d6916a205f2202cd0f080905e604d81790a0f126445e863482f31f0404d85070d22248c49d85ff079e05e2283c09b0a0e1f0424c89890d6a1fc60dd876c8e9f167435b89c10932022a0e8c8210e9e07422e4c4231d2e107a0a4c5c902910736239852c82fb05f40e647ed970a2b247288e8711c6377a3b6c9031b660fe2376c501008116d62da85e58bca263231ac80f1a85179678387e88b6b263404d87c10b6a0d544c489c1096516d61aa85070bce19e42598aee8a0f12646a18c39101d09fe6ad85f904fd12ce2598986895f3c1c202cabb12690746279876b09f6165c3d8848f01be42bc2bb409b931a257c3df809b07922624376840512960f3c1e883c907a60f0449a8a0103a208f42c98b89101e322a0e8c93513063dd43e0891d088225bc32c88211ac21f8c41b8b7113ae2e142ff88551476353c0e888e70cce081c4688b02880b1bb44c4809b07820f4c1e483cf0ed21dbc15783d1170a20dc42a8b711476074632c896f1306252c49a8a01047a1f04407891d1a9e11045c488e7040e094458183d50c6a300204dc7bf01361f920a4cd530f31047e02080df0b2d026e4c4809b0dd903d63e08bcc813719644b7898301ea24d404d894b0292047c19880f1866603c20a4cab302462d0c7f8411f8ee21dbc3b482af16e220b451d811f0ab61cbc468846b172e19ac24684ae823f101463f814901e3240c0f788e681371da44c289350a0e0d544b787710ede1bec31987c70eda1f9c157883716e22e142ff887110aa290451d80b51712239c19987f10f6e19b433581d1091a30040a484e7013603f407885ba81370ccc43988590bca09444fe8e230b6a16ec2208e0b0f36047c3f684ab01351fc619988d102921fc41c68ff08fe309444fe8dd313e51c8e3a687f08a0f3c7c39185070a0201043b1c23d07f6280207ac769130a260c4b7876f063603d44a582cf1c3e36e424182af0002166c600876281eb1da44c2898312de1dc43b786591e3e1db45b88b851482208443a884f0f6e160464a88d118ae1d540a4878d04a203d42114875858e3fc2427c2f70f7a284c31e81f10df1208627d872389e61c8c239848f1ed200c435e80d904091db608a8c0709f613cc3b585970f6211cc06c80410e9a4362376c6ed130d1d8e20281488ddb1bb44c4898d0ec61fa23b5c4fb0e451bb64c387bf131a19643e0898906aa12ce3768983123a19a44f98199032209fe59b86db0ec639ac094827e844f0f0c06240d787860de4259832901da16042bf855101ae089a3b2c2cb1561031e0638cee8e3b0f146a3463b87aa275a062c379059204ec3de8b0705c22d0c1ae85810b6603142d78175167e20844278caa87070b2464a8c5f10ea0e0c41a41ff8cce16540ff876d0abe23443b588f48aa7157c0a78dc30aa61e42259c379065203b45b78c890aa20b845888045044d11b6364857f0b022cd43b28b190e3a064431d8c95102e2dc444b8605096611b247acb150c8e19142eb88f48f231e4432288f593fa0f2a3c8c5d71b19071e3028601038d0b6e36486870d060b6c3c8428d8d92110416381cb0f7a04ec14685d30bae16b42d788350182226c0c8846d0d0d0a36320863f1c9a157458a41c78d920b1c09d87bd0b02071c14648e3871a0942468c72f1641000e001845918a51a8e3ec87e30d4617e43bc8b03162a175c320478983223252278c4f10e21087623982e50b7107660ec821c8e4f246c2cd88dc846700c47b482330f120db427d858509fe305a13fc27f144d065639381948aa7154c30086448293107420f81430291231e59887188f1308cc78c80b7001113de3dd85ba8613302c79c84f719ed0a364ee8ba0832b065434241d5834207547588309043204e4146840e8ed7199c3b58a428293052471143cb8c0a275a193c3cb0f1103b61938dd101d922264c180bb0d091d162758649075a0af43a28657089d139638587070ef2139210dc21904361bbc00f471788e61c5a114c22906c51e763d0879d088d2176247871090b71b94789442b900e10ac82184130fba341c7d0461582b218523eac4730e21151e11b9089075e151c3ea48438b3e36440b048278b3e05823fec1570fc6340c3f241a38346075c10d408f8b3e203c047904a8ff7364475a871109a6123c23983af00823dac60642af8ee20aba3fcc15717b20abc3f147f18fe21c423fbc7111e421fc6239803082c3203c0b047ef9012)) (q (ReplayFast.packedGroup 6 0x383c72441b78e820b940db8519043906de2198f6906de0dcc1fe8237008200c426985550f01013e4c6807f0f0e012c0fd81b712be024c03f874105ca07ec02587c105d2081c74a8983126a261405d891d079e2ae4738857b1d7a0b1c5888dd10f7a1f942ff8523009e165c4fe8c570ba23fba103c939133224841e78e71190e37020fdc04b0f820ba403f80930e821bec3c386990e2608940fd83bd178a2e8c10385ff12c224c44a3860901dd081e5d482e9178a081c74a8f65186609ec4978a531229081e4a78a51124107ee049807f0e821c44239885d05ca364475a87f71ed20dbc53e85550d7906de4c0895f126a26141e7831b12961fa45b588bf03f62f4429f8001170a06da0f2c9810de22df20ecc98112be373c49a41b7829e21ec2e440938f7e024c4c6419583620a4c2f741038cd20652049c95f130606dc049898700962db455c807f0f0e26044c289350f82247408181d9029e239c5638cd912de02c464186a283b31f6464688af0fc61de43228a190ac61b3c35141b781263afc4af8093157224d403f804b15661f9c4a583c10f8206dc30881e50bdd024e02580930c062602081c8d719b22ec2049c95f0206024c30486070f82261c4c189850de2447448e83d70d760d5455d87e507a217e401c827d0c2506c67608087037625dc2c8410392be260c04986090c0e17fc08187c1036106de05a8a1503ca02340208ca709423ab20d8c04b00fe261c48e86690fca1fa41e083d1079e20dc5c2893510aa02d447388d70c46383c1038b0312061b442fc41038126182430385ff00fe012c3f087c1130e19a43bd883710aa040c0d8894b148e2b1c4f541b1820602d44738a15194e383c03a896f08f6240a081c91d0dfe24d403a82c7142a1ef404881b081df31bc00080750122285206ac5190f4d01fe3df895f00fe2704025898d0f82260406a898905d2260c4c2891d157632fc2208895126a120c3f185ff0c0e18242c88a0500ea021c473814f162e388c4ff83d1084503564c68d0f00ff1efc03f895e81373c7c3918555075603642cb85830bdd01fe4c4809300fe012c4c688ff01361fa455d893516fa035438d8d910f4617bc02080b50bd9035673380ef0dbd026e47f89831312024c025898d0136035449a40ef947e240a06ac7710ede1f1c0778bb112de406c06a8b8d0e621cbc3c686cb162a2abc32387e101fa1082077ca3f146a240c0dd833101dd03563b8876f0abe16546368b27171a240c15182af03ba2b1c43986b511ce120c0a7820f180203543c885e30fc203f4634409b8096263404987710ede1a641e7831b02062ec44b7901b171a2e14256878d0eaa026a081c499146a2c140dd80ef8f821db204dc31b0ee21dbc2af859518da2c9c5c682a3055e00e4425886f1156073c6c740938096260203fc5e50f7e0d544c687c1131223fc259404b931a026c03f804b012502a6164837919e62c1a001cb7113ae356c35d876708a610bc001876480971efc3e0891d05d2257c37d89830206261405d80a912960f241648379160e2acc62c857b16860d741708191009616cc07782748153260c3e0891d05d2257c08189850d7602ec3a0880510ea36446038cad1ce20ac45c28b71078221ec7ba8bbf0fba0ddc7b480a90f7a1e2416f40a98ae6260c4af87870eca203c669866112de02a40a08dfb03e22c4c13c41038f8224744af884f1c1e16fc4a5407f931a1efc081807f2239040e4af87c10126040c03f8ba5130e260c4c2891d0de21aec3f185ff1a9e239c2fc8b2d20da39c424183c1191a10f42c8862316062e246ab410380fe2e94049809b100a1f0427984fb0ed6165c6698d4f09ba3a2400f8d2b0b221a3c330808d008215cc27f800d050e040c3ee871b036e1e7c3d281d91eba099c15a8966850f13cc402812314a9099e27987c1212a17fc2cb894b01860f245bc8b43119d02a637a835080ff024c04d807f01521f044af89871306252c48e866907921fa43bc877b18b22c1c5a1819118e506e60098d3881f7138c27b40a980fe20143e084f3051613ec3b58d4f0b2e118469585910d1e0234862407f80fe1f044c3898312be247433482e901520f4c1e8828712de1b3c2fc8c8d1c1e240c6d98d8b1bf61c94581838d05be2cf43dd876501f62dc430586fc8153260c34c87870c660a1c4b786cf180e1f9453d87e70ef62dc42ff8e0f1476353c4818db31bf612345c4862b11cd01fe3e0880509e618d470781230fba0ea47b48267037215cc1a881df218a02a4355903100fe13bc29641238c6a13cc54187db01b2160c3768596812726344af809b024608cc04987c1179a1bec3c38363077a2ea449a8229178a29ec6038e711caa0bdc5b881c90d3e1a7434d8c9505e50d8e49a87c1179a0f3c158c741100a3c845df85b48247026c04987c10e821bec402884f0e260ef411287bf1296309437281231356244c4b688d51259048e4af894b17521a645e6878706ba0d8c5e28ba314f60de40918af91b262452114cc0702cf364c7b2409382ce024c1de906c82cf024c1de809b131a1efc0b389350f0e257c18d8699178a2e8c53d8c0704521ee46c986911ec908a64c3894b0ef60b3c5b887bd192a16cc1144167900a1f0427984fb0ed6165c145846102ce1622145c3b50515024e4c6809312be24d41e7906c8467201427984fb0ed6) (q (ReplayFast.packedGroup 6 0xf040dd81d115e241ca060c0c10006262405d8935130a343c5a58c9b1206024e038894a80ff260c021800300fe28b428386f90a0e000c5168c050f82239c4818db312de293c5bf407f931201fc3e08bcd1ac224d448e8157058e321c5b88b8501261edc64a81911c260b7c54789f28127262403f80030f822f346b08935123a321c0ab89d7058e356c3de8ce7018a252c1d18071114a0db45fc847f01250316637807709ad03063a7865880ff000c279876b09f601fc2398d430af229341f54043931a260c001863313121f0436489871e0e010c0508aad1b2e1b6c59b894b0a6616c409483db05b902864c3891d00e23fca03fc4f30a8101ee59b8d970bfe21f2021c9870bce010c48e404b8e361a04024cc650fb901166af8db907b23702021c66918b209fa01ac00307460fb43ee836f01a21d32012c51b09f9005640d8014803318140938640802b21444eb807b0d29000e3df81b700061f0448e82e9002a006446b895f04ba1ca404389831b66240c4c48b0707f2252c0dd8b98803306dc3e082e9004a00541788003123a271c3ef898112be260c05d89850d7600d43dd85810afe1d9c394898908da07fc4c38043003205342eb8dd1071a19047268adb05be16cc06483e7032221948774043938e18140a380c715c6252c4f483f7102d006600189c712be1f0448e8729131211b44c387bb0ece15fc35d801912962c1c06283c5032232541c1855116e10066001872913121f0402189fd003100d600a80030e52260c01289850d7602ec0db895f13021f04174801505e2000c48e89c70fbe262401a814d0bae37441c686411c9a2b6c3028c5907cd00d600187c1123a06dc1748015004a260401a895e808714147b489e880330ffc4af882b14da3a440dd8ec3061a01d404388e706a6053c04e81f1003100d64c48983138e261435d844103fe010c05d8d5b03ea1ef462c82cd008a00cc01a8605028e0b6c50c89e916060ddc40b841f08aa314a022cd5b008a1cbc2a881710c75011658189fd10ae205c53680cb1d222a7424484591c462e142de82830845010e4c489830d76261c2f38782804b00546258002802b1f040db80030f8e01fc00a8935123a0b1c0f08bb112be164c00582e9138e26044c188ff1312110402480bb130a072c05085810afe03040228043004a05342e28c9510362dc4064804a808707845d888d70b26010c0958b1a818316a42d785ad035a171406040a185d224741638593176201240f9404b8aae190a022c9c70c0a051c1e68b0b0c862c443c7807514961a82021c2c7039626242208981094a0114282872f197e27cc3598f5514da062c6d98b7108ca11a41ea801b1476122c35281bb1c4a010c24880ff1d5d011662189fd019229b432180450f31012624c84570b19005600582e9123a271c00a89c11302257c49a8983017626144c4819903fe071c14640458832106c076401585d2002c48e89c70fbe1a6400a898112be24d44c188ff131201140a685d71ba2098432040458afe16043dd87b70df6012c72680490aba32fc31f8605008901260cc8b0313fa00a440b8d79064e23242e2819100f201243aa404b833215fc3db85a90b5e16b40d680c1106a17140c8889b0aa612fa024c6fb0e361cf43898e4d044a2e140e28180808b30cc469401585d2002c4af8935130623fc48e82c70016262434c89c70f7a356c33580150096252a00ac9c7123a260400589890fbe283c024901b002a05342eb8646802b25bc80d89811312011400a86051905012605087f1146901164c089890d321bec80d896f002a1cbc2a8829c802b0b1c3b38b03106a154c6c2882d002a012402283c11d5231140dd8093996a010a00ac2c71706298400a867f096901fe3e081b705d2000c48e89c700fe2e9406b898712be2ec449a84a5130226140498ac5044e252a03fc0d700fe24d2095c379129501fe0db88d717622fb4001898712be1f0448e898300fe240c334894b1b162b142f340d78f8206dc1748003123a271c4c3898112be24d44c1812b058e035c4a58ac508da2622095c987126a04ac4c1419983320e2c5aa41f5817631644a5404b86f20f0c0258bac83e702ec3de41b7890e000a064c6010795024e4e08981130626142f389891eaa02243cb8c190e42092203fc31b165601d4567404f930e318c4c1404b859e1c7418b835f019210e2001c7c1036e013c03f804b00062ec44c68ca70f7e235c0438bb1094a09744af81e11ec2301c4c0860314ba2df43ec83c1123a260c48189850efa2dc4186882d0376005c0fa4003931a024c025807f0e82013c0db87c10f7e0ba44c0895f0c061f8c3ec8a5d0df61e1c6038f71123a260c0018ccb167e19042688af9029a105c42c88450cce07cc3dd8cce83e716dc2b787bc8007260c48e86030bae174c00187bb0b5e16b43b380c113fa17145ac84d08007174c2eb8f711296260c48e8c070c061f8c3ec8a5d05e207cc4c280bb195a18dc3de884513fa0b34706838b00060a7c26641f387821bec3c386991c1e364457c89031b6614bc54586d1008210640468de303e506de027804b036d07ee49a831b12bd06de0ec898c809f1efc02740a9813238e470e404f92be263403f8093009e06dc05483c9129502a603f8093009e06dc0258981129607ec4c286fb0fce181c3048e71007221e40548ff083f7) (ReplayFast.packedGroup 6 0x36cc0c18d8a80131f043df80030086201c01a872901fe03541d183e9111602846f5807f17de28ac22f844b057a090c60f8fa9206a002408885f50e361e84576812303ca24b2091c1e516a5046656c80131102334207fc0430006035444580a10242360206ac0430e5200d452340cb8b26235c23a89cf010e0cfc25e8c7c80ff000c40383a307d2222c08c80d901be0cfc54181690bea112c15e861e80eb000c1d181230fdd00d63e087bf008603044c680030086201c06583b3054e00d403f80750182445482080711306261c4c2894b1d2228dc0dd83c1026e272a01ac04301822634021807500fe032c01a800306920ecc06082bf100e260403886030fce0f044e58a9f088e13c4526403581fe000c1a483b301820afc4038035024e17bc06a8a4d195219cc2278acd0c3e05642158309010e08c481640cb808603044c68043018201d403f80cb01fe067c541875700060afc3778807154a2934097861f03a2071c19e83b7089e17bc5f7859683a3000c06c8c9f0885067e0018807054d04be02180cb01fe01fc03a812e81ff000c4038741054d032e02180c1131a01fc2d280750086030400180cb033e03fc03881c7930e26144e58a3681ff000c403833d01fe280c2f7858b0b123a2460b82730aaa3b9a0cfc0cb00fe01d4021812f81820792065c07f0b4a01d402180cb024e17bc2c48e891b01049e3a080030e22206452d40cb8086000c3a0807f01820afc4038127067a04bc52689810c061f9c1e084f1153d01fe021807f000605941d983490b3e0ec41ac829080ff010c060807f13190306400800280ff03040658003067a01d402184d500fe41045d2801f057e201c48e80711306261c4c280cf12960b245968b25090606ec2c48219078e062c343804b145d046600183a30971030603a8043000601fc1198bcd0fbe01c44c389cb126a2614473894b1752322417b8a8d12e101fe021800309aa01d415f84c5018208cc03f898c8183000c3a082bf100e0cf41db80c1008215b481640c182ba0fcc226407f800641043a080bb00fe40b438885730ada13f4744829113b619442c6407f80062f343a08807007a057430e807f10722ea44a585f10f7a112c2bf83c112de24d44c288e7150231744b8407597da01d402186e5000629a415f81b7179a26044c68071126a03044a540758086071c00182bf0dca13540db8bcd033e29a4403898d123a01c44c1898711ce272c4b78935058e252c33486cf0bf22c246d78c6f1d9e01d40dd811903161a1c63586850fd61c6c02585ff1c5e19442c541c780060ecc42d41c5875e112a0dbc33d158e007c57a419f8006201c3a0867c81af167406b4043808629a40014043808626320ccc9211a3a253a0c8cdeb129d060668686e682e3151c26985c080871efc4c487c100850316062814d9a1a3882062c5370e26231c10040a180060fa46d240459a621f8a021c003008a02840218415029a265c49180c512a2349c1408ac71382268c3b48b4d0bfe021c3f2858b00b6168466440c581420314022414d81420114021814d02e2349a07ac08701ea18546b88db482e32b1c0c085ff02e1060604385910906338a0b8c3150fcd053602280a1018a252a07ac5a1139d03166f580028143260c00180f5018a028483940ff80060cf41d183e911162fbc6d281eb0dee3ac412140f5808a0314839804300060e8c1f4888b17de3694450844b0006222c3e882e4818b0314067c8e7065a2472062c0450006031451681f105e2252c473891d130a2c2406740ef86ae1b6a067cd5f0d92033c3338a4916ee2aa463383dd1ca21cbc7434045808a2622060cb6b0c1203ba022c7c1126a03d4839804301ea2f3402280911752053407f81f11b36055c6dc89d716e2216452080c11295053649c88db129d047e1ec800113cd03d607a898881f3157c02d40f5930603d43e0893500860114062811f06aa02446cd890301f2247208fc6c906aa024400184150f8e24e448387c112420b1c0cb80f90ede2a243c9872f0ce903e60ab86c9000610543e382c7190e065c5c18b851c2e03e4442839b04a6094401381f90f3632c42558828808b05340228043023e39244ab411f829a011402187c1186e2ea4693894f12a2245c49788fd11c23bc46d7819f1b36055c5c2811f13ad05363e08989029a0284001414d829a010c4c08603013505363e08989126a010c0228981186e395c4c1891d1206239c6d982c7033e36e46cd87f9170a047e6738ac88183326c7678c6f059e0f6452240458f82010c5e680c5175203040a68045023e18244c489351296326c0778984823f031408f80c0829b2604301811f97da435a063c5ef0f62047a060c7c10086031c4c08bcd018a2f7c3048935018203bc4a540c78f82031a022c99d127201144a7412b891e394c23140c78006010c093803517522f342d280c681df2dac4f383d90bfe03ba01ac0030ff604ac00187d10e9a327c01a878109a601020a3c5891d12305a095c5550a321d342f94127930201c407fc9cb14b903b647985991339035e6c182ac8197000c1db880e8193304c48140a18142260a063c9cb19be24d203fc00310120ebc7ba8da5177e01fa062c0710005010e3df8042818326244c289cb1491010e4c68043130501fe01a8f5a8087000c021807f01820bc43e08415131226146878a4907ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c01a833f0cf6053e48e8253130a257c1588fed187a3af41c7872b1ce23a542ee8b850e76212473d8259029e3b2218bc73f07d20c5a19fc07106110c5e05690030e261c443fb885d047a134c1d08af6862b0cf41f482df16c213a454f430b815a09cc269874a8613247417ac94b008e094a170cc3d1a66159c1708b02858b180c2ea86cd14b909de51b8276807f00fc16242f387d20db20c9cd910e22064c40c882085c70fa46f58fa306da2fbc450844a85c32f6435887e30fca181c32942df887e0edc73742db9f460dc435a8831196a33541d78c0c8007000c35442cd8006173a164c0030b4d0b060018380856b000c771425f8006097a08bc003022d0ac600187008557000c74542a7800629ba151c00315fd0a7e0018a76853b000c1d3410980060422148c00309390a360018ff68517000c1df428980064032143c0031d390a060018d2484ff000c5f8427d80060eea13cc0031afd09de00189b684eb000c406426780062042130c00312d50976001881484a7000c4c54251800626fa124c00312f5090e00185fc8467000c3ae423180061d62116c7391185089e507896881f720d46ae8283147603ea103c80b040d01863018060843302b41b78583075e17bc10ac4d304e5065e3e58be90ba2065a107c595002d00e635d8e9f1b6e199c16a80391bda0f4c65c881d0b9100e635d866715523a7c40180390726220410a87ce840f409c1628573196508060ff83891c0907fe6b586bb0cce2aa46db8baf18ce380a0a3c4fb028d07e62a48e07160507d635a90c70376313444e41f3946a1be20f5cd91189a29ca0f2c12507c907863fe879883a31ccc72e41cf87b2211c3f341c78f4640da0c9c1930f5507164b08939079e308a0d7c5d11b22031a06ec71b1cbe1c4c38880dd0dc62064441852881bb1c4c06e87ad05120b020cfc48f0e31065e74180c68327206438841918e36397c3d789f7108101865f485d50e36153a011c02303260a7c63b82e7084a0b340a98f3d00c1060e6038dbb171632320b4cb5d0e5a1f3407e81570d9235842ec816913fa059c603811882d32d742ec81570e5a1b2412b82531cb627cc3ca87b70f7219ac6dc811916e221c46738a4109ce18f417b82fb0fc2316a004c1630011059e4fe8da910d60b3c1ec8ecf1b261d540e7402781fa1cb409187b90cd219b46dc811910b2219444388730bc2009c116839907b21dcc637414987b236e40b341218b36004c090412f96ba1cb43e680fd1ac234f45fa85d9025e36a45818b9d180e2e12097c6c904ae0a84344879b0a1a12ac5e741278b5a1c2a091c0fd116e1a12090c9fd106a2184426815500c504664eb82af151233b207dc6c11445035601b8d5d0291030e0c888ea8183202c0b287750f5102be0438d710f5102b606c831305c902ae27d859d0aea334c32e8597101634aa04dc59d0aea334c332830b101d023e68487e680eb1b9471b8b81011d012624789e0808713ec6a1403580061f12004c3a10389001e41a8dfb103d000e3df87c1008600d4481809b1306001c0018009015a1d042628809006a3fc402485f1177e0af432b844f089640ac0558003177e0af42f888090e82195c22580750b5619440d74049800602b44a582c9032e1d044048048815b000c3a085f51e3e2efa055d043104e0d3a03ac003101216ac331856d1a19001e01a8903000e026c03a8982813700d44828ff080eb261c00486d100ea252c2798003101200d4334891d1b660b246d34007800e03044c64007806a240c003898280970ebc020815d0891001e003800300122024025816501360e8c22f8003104e203c2b681ae8137001c4c382f117520024001804b02ca2f3401a891d12961ae44c281970b3e329c1718c6f004239d2025c987006a00743c3800911ce1ae404d89850aea1b8c17a4007801200d4001800702ca012c05688fa80970024001800702ca00d402580ad1275012e0048003000e202402583a3126a0cfc25c404b8012000c0038165006a012c056893e80970024001800702ca00d4025830f01562f32025c0090cd21b440018165101202bc0cb86870d0a24d44a5833f05920ec402540af8006059401a8915015b0cfc055c3b1098e0bb2003c0351206261c4738009000e260c01a80c90f0e026c252891d0da2040c33481970d0e1a144a5872505922c246448c34813700d4064891d0da2040c3348003082a065c04d868712de2c242358118800f261c4738935000e260a050c45f101d001e01a80c90f0e02ac2ba84a50cd2028411280031116030c3ef8809000e02b4383871b2122035a056cca7119d001e33486d100060e8c1aa84150f8e065c342871b0e4a1f7433a85d101f6001a055c355006a032448e809b8da2040c3348003082a1f1c0cb868712de1a145bf8c1508d6119c13b82ab0cea1d9443f40098f82002203fc8d700222ec2004c7bf00fe271c01a80090136291a004c07f138e263401a800900fe271c0218003100e349c4a583a301aa02ac1d784c109422bb424b85890b22169405680af089e0af43d0861f0be902ae00183a301560dbc06c8a8281ff181c3bc87e281ab00d47b08903130e24d45c9898480ff010c060898d1302010c0608003001200d46938a5d078201fc3a08d810e26252c0908a7480ff261c5e68035000610543e3891d1306240c49a87ed058e) (ReplayFast.packedGroup 6 0x24744e3895f198a2602011c8010011003e2488568801300d403080090046003c04b802b004a0d4c30e86dd15d2056c6a1803b131a1abc0dd847f007e1c6c3a88def06ee1f341308935053a363a01fc6dd08fe20fc34b8479051637ba015c03500c200240a78023001e025c36e861d1a86007c01288f1069a087c01d802b0e7e1d4461380d115d23c04834810d016d00ae36e8aed15d22e046048f0120d201cc086802d09fa11e434b87110309009601a80610012008c00780970dba18746a1894b15d23c8c012871b04e2094a012c02506a606ec17f8935011a078c183906b00e600b4015847903661a5a012c6af152e06ec1de8ba905ee24d2007c0350dba2bb40208a930d5a3c3c579860f15d21abc71c8f291e4e06ec010834b004a00fc0258751001e0dd2025c6dd0f5e0d9414a403f923a00fc38d894b1b32094a01fcba9123a00d436e87af06ca1a5c0c582cd20ce052a012c6dd15d2167c04080bd0b1601943a8864a804701840a78009123a00d4011861d02ba00ec40586dd15da0bd41d7862d007e2ba4012850301420d3c025837707423dac2b9849301721d443f940b98f9e094a050c08d081a1a3204bc03b0dba2bb4413402390161b74576804115261ab47878af30c1e2ba43578299056e38e4514857300421d440848e1b069e167c04080b88013263448e89850142025c0048309029e0184129863302a202540118fbf02b5054601d803d006a1bac04a895f011a0ff44f28307061a1c6c0fe89bb15561a5a050c98504a624740308035012e0024184814f12be054405083530496056e04683fd060d028630e80a082a31674374857502a102860428a86812f263448e8985012e0284004814f00c2094c08886330f0e056c5d58cad1712240c011895f12de0ac41c78e71180e18ac2ec8f4d13ae12147a54097930a02840048309029e01841298633006a19ec3c381a7171232b4473895f12de0ac4192838f13ca39c436285d9170a07e444b88af1cf609642b282e7012e11ba0d3c26b0129028648e80610b3a00d4374857500120c240a780a1130a069c1a9801d09b212542488041040e092e2a5895e840f099413641a784a615d4374859d12be05465d58afd13ca39c42a485d10bb21c6c5818e9b1efe0504407865c8143261401a80610012028418481a7120605443638087158601041fd830d03763b6414441a7806a01840a780090142056e04886330047257c481838f0f9e17647388c07004607e2050c6e90aea056c2708495008202844c28095054609da050c73f1efd02564af8d55126900264c6891d01420c240a7806100120fb430e803f04a600d4316815d101610541aa867b0f0e2eac4c2827f0df61cfc0d380951671069e5c4896f1206239c36287cf0f960e5439d85150a2232ea04ac3ed02ba202c2b98f6b05ca11245b0834e807f18740ae880b0b3e02147ff865f027e15cc08282c88013094c050830900c2069c4c2803500e2202c185809500121cfc38886b705ca00fc2768b61052e25bc481893512fa0c744734009901601041d782b700121d4410341a79016167c0b28509056e117c12583770a41028603080350612053c0ef86e91016069c26a8317003a171c0508f6b086e1ed218bc1a70b3a1ba42ba880b09b211dc24a82c900820adc00440a190162b5c0b280a0861710541aa807104fd077e405815d0aea187462041ab865e24720d3c59d0aea202c715865b02c6203c3a882b70c5d053e01a814f00c20c2436e84fb15da2ba40d380df0d2606ac27c873f0fed069e36e85cd0c4d022e2cf808b010205e20a7c98d123a261412980610616053c18480350c66257c3789013071e069c4b786c50fc631747388d6f05b9069e27d859d0fca0f3c49a8d2f1b0605f40bc80ab06d612443248d35034e077a185c061006a0c2439f80ad09f6165c27c87f6829f053c4c2427f920619bc4c3414f861200d420a835500e2240c33789870e7e0c5c0a7422f89f6150460b8e89091e3072088c6c70d8a240204ccf6b006208bc6ee40958e7e345a030c981012a00d43c3806104a61a642ea8357201e0262030c0950222018401a82670dba2bb4307845d080d044604a8061006a1b741848aed1c7217bc02080df0b2e1744158891c80c301844c0410182023974581406184a6105404a8699006a1e1c0308357013302a44c64061806a025403086dd15da2ba41d786270076142c08840258dba026439f87fb0e22230477f869713aa0092030c061148d02a62ea86030fc61f643848ccb15f229c42b04061812a263401a8357057e1b7403080a900e209fa088caed075e010406f82730b2e044428e824284ff09fc48b8c8111e20d4213fc8f1061502a615f86dd0e7e1ebc13f87fb01521a5c25b8b0486af183c5d843518616245c48a892717a2279c4f8856709850c2e023892f05c2255213fc6dd1079053e0a783a10fed053e1ab830b056e17ba04ac98d012a00d433d8787029d0546151827e829f053c4c04095931a0d446938415006a1e1c48e8253130226144a589030d8e30f43378ebd130e0d7c1b1893512fa27e464381a91d522e145818d4110be17740fb87cb1d3202540a84363882a0bc4162831686bf260475e89030d8e094c20a88d70b3216546f5893512fa27e464381a9170a350475b4357861613042f78369075e2b7a1a8c98d1302)) (q (ReplayFast.packedGroup 6 0x19603b8d2700ca2f34482870d0191019648e806500ee00244c680790bd202bc05b89810132055c64380968133366c6d888df11f6026449940b780ca01dc057834f00f22394004800f006a19ec13a898d0d32267453c8941121e30f41638d93190e0b840d48f65136a0f040cb871b0e76364417c814108b502be4c0806500f2239403982f1001201dc2f480351a4e09d44c68415058a02bc17183771ed611443e78749035d02be6cd8db111c223f44a480998abe0a6c04b8609028901e6007860f0069019603b8d27131a024400780350012105404c860f0bd2019403c893911f624cc2af842d0cee0a6c094809680cb00244ce894100ca243c61e82c703522f646c98c550bba0be46658c9c81330244004800f082a37ac061910f11fa1b5466c8949213e157c1a0829b0c12025a03bc91d131a00d4039807700f3321c03c40979b6230f4050407982ae36c45eb80a1130101de023800f11e201c4497406581c6267200acd6103a227fa007c253123a003c00a8bcd1bd6033a007c015179a003c48280af0581017e27d8d4e802b005448e401980321924275820d02e100de11b8648802b003c0398065006e005449e81ab0e0a26cc16381d11ac22e1c6d88157190e27fa01bc00f03561c14032801506aa01cc31984150d7e07446d88bab00e2017c4898221128a070c4fe82c705ee2234451812507ca224401b8c2f17fa1a9c05c8a2280bf2eac6d881d10ed235843f1860d00be27e44ff405f91f627f4446805e80cb261400789c7002a01cc032898d0d7e18cc3b48a490fc604a44be89350a762822032c071035500564c2800f00e606ac0388dff002a263200cc4fb0b2e036406387a70a82026200ac6bf1bd60fa420a876914921f8c48180151bd60bc41aa841504fe006409488e712de004c5fe8d4d156d00561aa8b89002a09fa02fc6bf0ed229243f1860d07c63a140e080d517fa12a4353404d8d261504020401987d2005676c80d6801f094c00a8009082a003c78b833f003224844cc899d208e24e44838f4711d60b1c02381a920ee2e1c17d807900ee22445a58c190ce2207c41a87330f96143c71e4019923a261420a8015001e0cfc03289c70baa01cc78b86bf03a21f2c3e787350e3e0e5c1c280971c9a00a441a89fd115a017c49a82c7183204ec00c8c95009a207a04bc6bf082a166404b406580e63c5c4c68d27016e02f435f8769169a292416386090c0e0f7c5c389d71b6232f44fe40618392306417d807914d9016e35f87691492019465e83df00c1003e007891d1302271c2ea87cf06ee016c4f4811681830fd455e405b938e17543e783851295003e00a8009131a09d4007828719d22484492892916fa07b45a68209124e17fc48b805b05c60ddc7b587cf0ba21e9a007c00f00e6349c00a800904ea26341788415018232940cc8999208e241c47587e303da29242ff8129133636c417183771ed61f3c2e887a71ac22eac55b8d5d050610ec06a40c1801e01cc693898d05e210544c280bd8d7e1da452487e30c12181c6d88c3d197a03ec55b40659b361afc3b48b4d197a182407c89fd156e228c1418a22801f00244c68065006a0cf413a8015001e26640f68a4913360f040238ae1129e016c18a815b111e0392007c065006a0bc400a8415001e23bc2cc8047058a016c4a9400f806a07c400484150d7e07b43b48a4916fa1f8c1e0804700b603e4570875f1292123c0074065806a0bc400a8009082a26740768047058a255c02dc3e905be2b8426084f50936003c756401584a60cfc0488009082a0194627805b0fbe271c48e8015133226748238939120e3d1c0e881a9058e41dc0238b8702762b6401482fb1126229c092889107ca1a9c01b8c2f17fa122c05cc4a90f31005620a8091067e019402d891d138e17540398015008e1f2c4a9871b0e3e07ac4d64015867e019462784150122016c48e89c70baa01cc35f87cf070a0e5c3e587350e3e074404b8e4d005220d44fe88ad00be24d41638c190276006464a8015009b139c4eb85bb009a2b4a04bc7df0b2a24d41638ad9106a224c41680171206070c83b8bfd03ca0bea039c0091311016e62780091a4e263402d8921194a26644ce90471272241c7a387e314920b1c0d4812907be2e1c353853b1ace074416e405b801201cc67489cd124a245449488f90fc629240e186090c0e0f7c5b889d71476347c65e805b144627f42af85df10461f3a039cc4f00e6025c05bc93d12160b1c0ab8b8703522f64050cd9b192e27fa04bc6bf0ed229243f186090c0e30f46d88cbd00b603ec62a405b8c0e18243b485950c723a1402d8b71156e070c51d8a2280e7313c00489af1282243c36382c7038641dc0d48b8707c20f7c29d8b71193a275c6a0882d13fa07dc10782f880cb1dfc6f58009131a0cfc8878a8519f62922030c9fd17ee0782025c98514922622011c95116c6253a004c00905d2008c0048de11799008e004830f00460ba45e680c1019d008e48e800900460cb4473403f892212546868ae0804724740048bcd05d237ac0438023006a0c3c48283f1007e26041298bb100120ba420a8bcd05e2011c162895a807f0d8415f86eb010e17bc2c88c7b1a1a126c2a187af0ea215640b5402b99022f44401402385d22f346b880e9120a245a004c023098a0022012c5d51301008e12980230012) (q (ReplayFast.packedGroup 6 0x2419b80c5029a0bbc26985ea804f055c01340e381ae038c4c6809301df40f44a589831312261c0778dbc81c7038c073c001131a252c24c8e1f1269038e004800101ce105402b80f70f86035c0008507131a01dc01a80e281ef002419b87a30301039e00480e7002103b64a5898d1a7a2622074c4c11a5d039e66c800081cb077456840d7994e0006129809301ae0004070c95f1296260c7e389888003038449b800081b301dc06c80e281c3038412940239026008c2ea899d12c23f1c4cb40e180121f0c06b8001138e01dc07080e3849e2672070c0d70002271c06cc5d50521035e12980930002002c06b84c50002271c72f87cb0baa25844ca894e81af200400040d580120afc1a1816501c21e2a068ce5f00ee271a067c00f12a2032616a8da881872b0c548400180121f0c00040bd801205941a2859f017d00f601e85011cfa0aa2016c00910160cdc016816309f2336c3478d0c817305bc2fd40b7822225d436c890a816b0064048811f126900d6007803481271f0c004405b878234343f385ff0f610006129809300b618cc05a89a31356254449d8001013b0f64167809d16d502d64c680b5130902766c98a7b013902d602d86330126193c4a58201126a272c16788e880b7260c4c689850126199c35d864f05aa2aa44a5805b005624e40f382cf013b36e416e409384a6260c4c68985013a024c4a5820100be199c35d8aa905aa36dc253895f11ce0dfc1e480391ade05ea04ec983013a2612057c1df0559027604e898c814700243188b68813b024c3198db71296080404e809905010286004859d1b063ed40be40998012397c19b880b01321d1404d409d8d76199c16a87cb03121f3204cc00910160cdc38d8e5f0e8a08ba049c09304a5025e004833710ba09b4388871309a6061c68681368127024c04ac9830d762612049c98d1306252c4c28d6b00562602047c4d30a9901f632788b503f1000600c8201195a24ec50382cf07b23b3c000813b12e101ce6b5802b120e31c449c405b8402266430180a2808f003c4d58997132200d62ea8620802b25944b1894712da258435d8d6b0055003e16c8009923a094c007807300120054049803513ca3edc38d898d0612261c6c88eb5141e2cba007c015001e025200ac0150012312c4c6401580e6011c049838f001e0ba43e785db1b6235bc5ce8014808f0024049800f006a011c4f2871b00e63edc4a5805b008a0d4c0ad81c7130d016e4788008808b02d430883fb0bdd0026129898500122474049838f001e01144e280350cf6271c03986bf03a21f3c2ed89351b6227947668311058e026402d813b13ea070c575405b9d4e05ca025c7610e3e3bcc3bb8c19045501161298009123a024c1c789c70f9e17541848bb713010026004800f012e271401a867b008a094449689b3137a25b44a286bf071e0b1c19487cf1c2e2e1c6d889e503961ccc04c883513fa306443389d7033a070c2988d7a808b024c03e80970096023c022863300b6355449e405b871e003c4e286bf0a7229243e783cf00b501f604b800f138a012c03e808e812f025c4c640998fa6046c07b89fc812f094c00782e9123a01cc02289851b620bc4319809315fa016e4f2851700b5024e007895e80b70e3c6b78b9d0ed21afc0fc805b11720a9417e405b83f222e45c387b9059605b45548e50808b263400782e9008a023c02581c5131a003c1748045011e012c49a809303e2011c03e8d5500b62592025c00f00120a8c02540938012263400782e9008a023c2028db113be071461e86090142055c5ce8930811f003c004892512323c7203ec00f00123d248114045808a263403e825303e20c241aa89850d8e2474007835305d20bc40398fed1b621da45248b4d0e660f0418281bb02da1a9c3dc8b871ace2e7405e896080fb2634129830906aa261448e80731302016e5248b4d025236c461e805b173a025a022c07d131a021c0228073130200240078fb9011e091c3f287e3078217fc1868ab50b210116022808f8012343a03ec009131a3d3c1e0804a80f30e7c2fb406589f619243d3864c80bb0b6c11e80e6801f003c49b8064801f003c129401987ba380a007c065001e00645e6805d019201e401a405d801e23c401a4019801e00d400c807300ba023c03e892d122a237405788f902ae183c393891b0026026404980150bb60272057cd3d00e2245a03ec07d011f023c48e409d9c321f3a04cc73505421f3412b8c14812737b4752408f801e019402e8043003201cc4c68db10012023c2f48935190e055c5eb8b8911ce240c4b78013012627f4399855b0f96144c2014093855e275c6a687e2811f011c049405d923a017403ec073003226346d88bab126a055c643801480bb247400c800900ca003c01a859f02fa127c0bc82110942058403e893500ba41ca03ec3490dc20acc0d1405d8b3e05f40bc849f094202141088161075e08e465b8be106d9006648e800f00ca00d403c807311e20bc431984150032239c4c689030c1e07445c4896f002636c45d58835104a214c43181550812027402e807d0c1a023a00cc0731b620024007803511e201940398633131a41cc48183e90032261c783871f15f62ffc3a98e3c80f323c466c82ec80cb094c4c0800900ca247402389c70baa1f3c1bb894b07de2f8c4c48c2d044e261a03bcbe91301) (ReplayFast.packedGroup 6 0x14e49a832111cd011e004859f02ca1f5c3c58047027a104c1d6857315ca0d62023c0090c521e2a017c98d0012006415f87c3014600bc01fc7cb0bb6252c4c181ff130900be00483b700fe0afc051880b0f961f342e883770a8223641e0906c80331054000805b005e015461b80911cc200fc3128018807f241c18f89388033024c0048055005e000461b8011016e252c00c8999132e01cc4d04019801201540178001186e004405b830f1296263467585ff0c0e0064004804700a60034251803f0b1216442398085014e0eb485782ef0e36062c4444055801200bc4a580010f86023402a898d139627ea046ca17011a24e419088ea811b32045e8808f064224f4046893a811f2f4464088ef11da023675e89e280ab260400487c3005e252c4c68ceb0c0e00644c68009005e00444a58ceb0bfe014c004800d008e00fc25184730b1216441d680a70fe9014e01f848f1d1204ca01fc273007e305a023c4c109a609cc3d8803f820a302a017c00900b6252c20a8001005e00fc3e18009008e21dc1e089fb1319011e023808d00aa00d419a8912807f0024017894b00020c3c01f808d0f8600247b080530a5e130400c84d3012e1ec4139810506250236483833511d5014e686807f06b60a3c3a381bb04da067c00c898d0a76261201fc009005e252c1498ec1010e337410b80e90bde06ec0c3852f016e16442418e890e321f0c046402f8012252c3e1803f208200bc03b8985130626344c08739005500be00487c30002252c01f9041076e01fc15f830f0bde00bc2d285890b16126c54f8d350606068410d402f80120edc2f7807f0a5e3b04043836103761644241849b00ce41a42ac8213005e3384029808d974a00644f740538a561e9a01fc3b700fe0afc377803f13021b4c029407f801239bc1be40538ad61eba01fc00901ea00fc37787c3076e17bc2c8808d008215ac004808f057e1ebc2a682790a3e13d4109818f00a5006672f8c81019a1f344c689870bba0e1c5e8801880b7032c03f800880ab23bc47b88eb190207fa019c033050a10ec0a9401f80120ce40ee8f95158e32d400f81d51a690006000825280332c0c63385fa800300243e180010032132a000c001138e006407340439cbe01da000c001003203bc4c640018032132c00c8415008600040588055019a02a402d85d5013a239a02dc0430032000420a80b100aa016c06640a9819a02c40108e5f00b601dc6a280b51319016e72f87cd070e0e244c68983130e19a409181ad01fe2f4405c8b0280030afc00086e5008606dc02d806d9066260a02dc00103e2105400c8e5f00861a6402a87cd07120e1c0078e5f0f9a261c49a898d130625bc5a4846b02cd015672f80cd0f9a03f44aa89510cd206b4067401980aa000400c805b1026312c41780d71595015600c80ed00a90066005898d00aa016c4a584c90f0e1bec000869920f200644af87c90fd20f24559841d0a7e09ec57c405b808601b4000805501521be4059805b126e0314357405b800201b402180a90df202cc02d894a816700242e5883b1a362962054c00100da0154516894b00b601be49b80d880b7015437d805b1a7a263202dc0010d3226f402d895680db20043c386fb00da02ca034c00906261b9471c8aed17022ba4020806900dd01b6004806d0e860eb4189800110021e1c20a8055066e02a4405816319b62c8c1f987a1040501b63c3880100da1bec059c109000101b6004800110021e1c20a8055066e02a4405863109be42a43888713048201b459890ae813b003c02185db0bb225bc4c6894b1306027448140a98086000434c8bb1131a02a44c0409d9ad6048202ac0b300aa038202dc0fb1281015600480b301c61c6c15587cb0ba2252c02a84fb0a82165c04e8ee706f9015600480b3008600044e380e30e361f2c2e88df30092252c02a86f9131a044419b805b060e172c69a40558012271c38d87cb0ba21f341bb82ab145a016407c84fb0b2e1e9c02a821281c700044e380b301ee038c4a58111013b18cc4e38935013a2632088c0430cb2263407c8091126a260c0de83d909ae0a343aa40e3800202cc02180e3129604442e88290822311f407b87a3138e034c07c84fb0b2e1e9c088871281f303e44c640d38f46034c27d859f02ca165c3d3811104a9034e00489c704ea15f40e683ad021a19cc0af806b0566044c0698040821b00241d6803104260ae4649806681c704ac1bd84808167038c4a580b30e361322059c00101c602cc086894b09f61e8c388871308e604442cb85d120f1044642e81110062433411a85870081044642e80d3215e1562086c9c704ce03745654107801221dc76081e31522019c83540b381c600044e38e0f08161b943568ae91c722e0466a85ef1e02161c2c5813f20d2165c0598655020d038e00080e300021e1c4e386fb02131a644a58935131a03ee167814881f324d42d281ce81c700244e3833701ee1c6c3a187cb075a17444c6805b0f3a2bb437340438126010a06bc71b1dd21f24396871321c2250411282cf06b9010e06b80e1012600040218c4b138e12645f680e301cf397c49b807681c7271c49b86b5018b01dc23f875a8087035c07680e301ae010c04982308087024c07380d701c60aac000871b147e1f2c2e887cd06ee03140048a3f066e010c4c6827500b609a40968a58818b)))) (q (q (ReplayFast.packedGroup 6 0x6c4c681ef03e21e1c00881fb12be01d44c180391309006e4c6802700da009c00d803f0022099c0f8800100ee011c38d804d832600f201fc0270022383c01e898c8037094c01f801b00a6013202ac9830fda048a029c6e501150136000804d0b3e03342e88146809b00240df80ad0c9201262dc804d08e6069200dc009007e0d1c00d86ef0b4615d411184db0c920ee427d8c16807f07c40088027007e2634018806d008f003c72f800106aa1f3401180cd07260e444c18935130e0c6c1e787550cd2396c0d690e28063000400a802f801202b40184015800202b400a802e807f00240138011008e00fc4d58e0f032a1c0a023c6b7152e410201fc009007a1b94379401d800202b42198015003900f68208bb112be260c4b78981017626147088b4f18ba3a5474f8baf006b3c942e14027804e2632010c009000202b40188001015a0084017c3730b060dbc53e841104e604e4247870f008e1fda013c0270f0e00ba018c23f040a39043a18716805f00440f8895f130624d418d803917e5009e0088130804300240008e410ae21d0c3d5401d800202b41b783c107fa1f9c02085ff04290056004800106ee39043e78e690e86174410e401180121f0c0008015003200740088252803b00241a2839d138e297c1f78da30a6e2284177844500d6056430b40118012005400c800100220b0c00e8989003f003c481898d130600fc097401d801200640008011058618cc00a84150cf226344c1803f131224d45ae872d0f9a003c01340118012005400c8001082a09d400e8011001e00041aa8903130625bc4c0829113121b5c3968b4f0bbe36a43e6401d80120d141ce83e9088e2284179401584a600240008019113e0d141ce801d004202c400f801502ca202c22f844907da142200ac41500020d540118015005700c44c64023801e0334734898312de03f44c3866905aa38d46d4401f801200041ce8bb102ca202c05e845f010a142200ec0090002006444f8345073a105400883e9194210a47b0801d00f22fe41898e931b8e029200ec00f00020d5472f80cd174a1f344c181ad01fa032200cc07100010056000800380120e7410c400180121f0c00e8001003e005400c800313121cb4011401d802a007c000801d04c1008e00f8aca802b00243e18001003e005400f8001004600ac01a80010046007c01580038006002c0174035886a20bc3968aca804700245ea8022805f007c2654023803e000c4e3802f0046094a017c02f04a5007e000801f001a002400f800300022a8401f402f800600b64e3800b0085007e000802d003e014a016c0090f86094c00480db005a000c0bf800301b2271a016c0090006002c06a87c304a60344001401f800609bc060400380020c3c01a8003048a2724017803d00110056016895e800700243e18001006a012473f8003002a007c0008035009239fc0018a3f002b005414f8333054d012600487c3000200d4024802b00060382024cac700121f0c00189c1056a00d44c6829f07921f9c2ff8054806b024c01a8001001a00d4000803f0006012401a86f9131a19e4000830f18f60f043f385ff107601560048003131a00041878c7b07821f944c281b114cd0126004898d00020c3c0088c7b010e33741e08a7f168100d600487c3006a000402982530012000c02a802f131a03b407780490faa1c6c5ee8058809300241d6848100b20124069810d021e04143fa816a80ab2fb40174035801200bc5e58fa51f4e3f02017c0090f860a04001c035005e000c02a8001139201d473f4055805e00d400182670012015400089c91cfe1f0c000830f00121b945748b8100ce016c13e852511320bba02dc6e510821ecc3d582bb00d208ca02ac00117da2722023cdc9001100d6000802f006a00fe5d98902806b00040178053000600bc000830f008e1b9401a80810d5900d6000830f007e00d4129403f8012075c68940358012024c15f80db0dca064401a871515d20024033906900ee161a01ac6e515d900be004802f000600041878035048a00f663d829304c62ee40438a65020d00d6072801e806300d44c0402f931a000c000830f1c1e00340048c7b16be3b0404383c10fce17fc7c8400d92060cd44734003800600340fd80008057098418d8934801b000c000830f001a00ac0e98244805b0cc4481402b8006003400081f101e2257a00cc8ed0666258a00acb2912d900360018015001200041228217052621dc00682631772382200ac009002a000400182610666239c4c2813105263b0443b82490376103c3628a0d09062a6c6b240158012006400187c3000200ac8208131002900ae012825f159626344c184270e7200ac4a540198006000400c8093002b005400ec33311cd0066004800302620a4c43b80870bde103c2c881351d1209ca001c253001200644058001061e00bc0018c370022167c0b28021017e021428482b7089e0eb40798358800700240178019101600041878631180a00c4016809300061bd4191803e80070024602801d0b3a077c7da84cf007a000c29383ad059206d4817403d801216740ef8fb5180a0074267880b19a622ec4078d0d0e8e336c238826c8063244c19a88f6805b0024049809901421bd427d802d0c62202c3e585d10cc21ecc15b82bd086201fc018835b097600f40f4402f80320004187802f008e) (ReplayFast.packedGroup 6 0x5e39b8013045a20d4458884d1bb6018c3408ec5083238b200ac001000600bc4c6801d0029001e00480110df6000c3c3869903e2383c1b38e7f002e260c4af89350036384465c8229194e1ee416882d312de38d40358006802f004470780308007000c008841500020d546538022800700640088009082a00040018ca7005625bc319800d131a239c48180170e360c4c3e687cb01d617644658072802f00f41728eb500b9004600f8017138e00440048025048a3acc3e587cd17d217642ed895f1312239c4c1898512060e443598b95172e02244fe8835041612ac4eb884d0b36050c031402580de271a00fc0170017271c000800b006d005e008800106aa009472f8ba5003e005c81e87cb01fa0b5434181ad13fa01a458188a9005a420485c886d006a0b5c1e983d1144a04644da402d922626cc4de86c31371007e0128e5f002200b400f841500761f2a00fc01f005900d601c81831359007e0128ba51cbe00041aa87cd019a17642ed801e805b009472f802d007e011401a898c808b009472f87cb0f9a010e3198054806b004401a403f8022009420a800106aa263413f8984805b002446b8b8916ca02aa012c28100220094016803b0f961f3c12d895f0726260c4c28039131900ee01f898c805b0004056802d00ca0114459402d804a2634008801d00a500960008011082a000c01580251d061f2c3e7871b04b602bc0088415005600245c486f511ce345c006898d13062614481896f022a32b40098e19175d00ae00488d7005500960008003082a00242e880250baa17642ed88e7001a26344c189851206202c04d802d12dd00e66038802805b22d4039401180020d5400889c7003200b472f8117007240f43e580fd12be17644c48985130e24d41c88ad910f2012a01cc011000200b44e380378ffe010a016c0110032002c4e381f1001200044af88e713123acc4c180bb130a0ccc0e88b5d13e6176c3e682d506ee27f4035817700c227a449a401185021e1c00c81f10012239c4af898d130600444c240218012239c012895f13022ef44c6401f80d20b5412689a3135626948008ef2802f269c4d189ab03da2692008c333007100260048252801f003c4814009812600ec2cf8017000200b40048021002226240c6801e802300b400b8021002226240f88699001200ec2cf800112be24d44c1831b00ea06344c64021801200b401d86330022005c4e08021008e27243e5895f006e26244c180bb130a0a945cb868312fa1acc0fb84ab1aed011e0108009005a07c43e58037802e270400885d90bb6257c4c48935130602ec4c2831b13e60b5435989fd00d60c9c3aa4021802e3aca004c03b0b3e005c000802100b231ec043800902b60ffc548880f0b1e1284140402d8076167c00b80110002271c02f84fb00f2350c2c481790c32127c0428041042232dc11c802d006e1be46f7403b802e0044000825d08022634008807f03b2024c02687cb1306005c4c485d1009a00444e3898d000201fc03e80470f9a01ec1bb8987018e00ec11e8ed91bde3f740f940479306005c4c486c90ba201344e3898d000201fc03e81f117da011c06387cd047a0ddc038819f0aee0dca026c017000201f438d85e70102364406f80c70a160214567906304e604ac239804d048608140b5407f80fe01f2040c71b038e179a03fc0210002016463d808702b62c7c1e083ff1386164203ec0930022005c12e80010802005c1404079802e271c140400f801e04ba03ac00f02d101ce007812080130a4c004407182160022031c00f00c5015e02b800880d7003c8714069801e36a2033cf950011016e5e5800880b33b04004404d9c820022024c00f033501161d28008807b0e74004403783420022016c2eb0011009e19c800880430cec004401780121f0c00080170ffe094c0168016803715144af40178126094c4c680110036005c01b89c9004218cc0008027007a1f3c3e580cd06ee1c6c172836f0b0a210a01ec0110122176c4af85d9130624d47088c07104a2c0c1e78ab910c61f940a98300804f000401380b10c6600042e8803d1cbe01543e6403780420cac0044017803600dc022898d094a1e1c6538009002227240488f61007e1f2c72f86fb002e258c48489a312763de460389f9195a0f3c6c7811d1cf1005e00889c90f9e096c048895f180e0e4c116880310562ccc4858f65002e34e43f2404580420004004833b1d8231ec043815b018500fe4af85d91206260c03e8984806f008400d8037131a00446538001007e009e3e780cd06ee02b4013803c807f00042e8803d1d1a390a01ec009015a012201bc05f0041009e01b83728043004400082670042009c03b871b1cbe01344c6402780360084058801104ce26340138053139200c406e8e69130e260c0148934804f0084008898d0002011401e4021931a006c010802700220762013c0090002009c371803e804f0094004833b0002373406640218022099c00d80271392014c06e86e30f9a00844c18935130e00a436889028053003c33487cb01fa00041aa8b49035a0b540148ad91b5222b443c83cf15722aec16b87550ef62312029c95f126a2ae448189831302261445a8b4f18523c9201fcf8507fa020a013c00100120cec013403592be240c4c18981130a3a5461488b5169e00d4401402798f603a47d5401b84a6)) (q (ReplayFast.packedGroup 4 0x17544fe88cd000e240c5cb8bc90a6a1e140dc820a800f00243e6839311ce0ccc4e381d1072220d4433837700ee00040f8861b141e27a471f893519aa22ac0fa40058016000e0048003000a003400380cd000617444c68987131201ec4c14007800a000c0048007001b00344c68983001e2622003c011000200140048003000e004c75987cd0f960ddc2e880c7047a160c38c8def1ab214f4345401380023acc3e585d10ec6031a002c003000a0064009895f095e2632009c0050012006473f81f10006004434c8013131a260c4c480751269004e00880011d661f343e583770ba2031c0ed823d00e2160c65a8576800f3a0c3fd8b67018d00160088001004e019c02d8e3b02b601042508fc08007000c0038e5f0f9a033407e80050bb2257c1c8898d130e060c5814005800e397c06687cd0086000c0048015048a001c72f80110f9a033407e800106aa261c4c68983000a19a44738029020606b403489fd10a2002402b8ca712de26040098e95013d00560038e5f0f9a03340f8800581fa397c4c3898d1306396c3348257035a2c0c03588a9000a05d4272400780061e1c008869900121bec02b8007048a005401088e70c6626344c1890312be38446038ca712de004c70380170f961f342ec89fd106a21844268063082e106c3f280331ec9) (q (ReplayFast.packedGroup 2 0x1f343e580fd0bb2257c47389831312261c49a83910202002c15283190475002e0038e5f000a000c00089c700ee24dc3e681170f96257c1c8898300a221a44c38989166a24d43f688ab0092013c0ba8126800f001400480110006271c3ef86990df60094759895f11ce260c4c482910f9a0e4c1c8833303a2) (ReplayFast.packedGroup 1 0x49800100da000c52b80008007024c04a80018126094c00480010006271c00280071cbe045c03b8633126e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2435812 : (runProg 6 (evenMask 217) (s2435812,get4 s2435812 0) p2435812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h58 h59 h60 h61 h64 h106 h107 h119 h122 h125 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2435812 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3299,(R u1 Z15 1),(R u1 Z15 1)⟩,Z981,Z1575,Z2384⟩,⟨⟨(R u107 Z504 107),Z3550,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u7 Z1126 7),(R (R Z1745 u66 66) u106 106),Z2560⟩,⟨⟨(R u70 Z664 70),Z4036,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1356,(R Z1902 u69 69),Z2707⟩,⟨⟨(R Z814 u145 145),(R (R Z4115 u42 42) u106 106),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1486,(R u57 Z2083 57),Z2829⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3323,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1002,(R (R Z1611 u64 64) u160 160),Z2418⟩,⟨⟨Z554,Z3642,Z554,Z554⟩,Z1176,(R u107 Z1789 107),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z4055,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 Z1385 60),(R u70 Z1944 70),Z2757⟩,⟨⟨Z873,Z4146,Z873,Z873⟩,Z1510,(R u107 Z2258 107),Z2898⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3385,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1051 u69 69),Z1631,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z579,Z3767,Z579,Z579⟩,(R Z1210 u72 72),Z1833,Z2653⟩,⟨⟨Z739,Z4073,Z739,Z739⟩,Z1409,(R u71 Z1988 71),Z2781⟩,⟨Z905,Z1534,Z2306,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3470,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u70 Z1091 70),(R u65 Z1679 65),Z2485⟩,⟨⟨Z625,Z4018,Z625,Z625⟩,(R (R Z1292 u58 58) u154 154),Z1866,Z2677⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,(R (R Z1453 u61 61) u157 157),(R Z2033 u8 8),Z2807⟩,⟨Z937,Z1553,(R Z2351 u42 42),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,Z987,Z1581,Z2392⟩,⟨⟨(R u107 Z513 107),Z3602,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u71 Z1139 71),Z1758,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z4041,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1914 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4119 u42 42) u106 106),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2860⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3351,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1022,Z1615,Z2422⟩,⟨⟨Z558,Z3661,Z558,Z558⟩,(R Z1186 u8 8),Z1806,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z4059,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1389,(R u70 Z1950 70),Z2761⟩,⟨⟨Z880,Z4151,Z880,Z880⟩,Z1516,Z2277,Z2903⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1060 6),Z1636,Z2463⟩,⟨⟨Z599,Z3817,Z599,Z599⟩,(R u57 Z1223 57),Z1839,(R u60 Z2658 60)⟩,⟨⟨Z751,Z4078,Z751,Z751⟩,Z1418,(R u71 Z1999 71),Z2785⟩,⟨Z913,Z1538,(R (R Z2325 u105 105) u125 125),Z3178⟩⟩,⟨⟨⟨Z453,Z3495,Z453,Z453⟩,(R u70 Z1099 70),Z1699,(R u57 Z2493 57)⟩,⟨⟨(R Z632 u69 69),Z4023,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u122 Z1308 122),Z1879,Z2685⟩,⟨⟨(R Z787 u72 72),Z4098,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1462,Z2039,Z2811⟩,⟨(R Z947 u67 67),Z1561,Z2358,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3313 u124 124),Z141,Z141⟩,Z992,Z1585,(R u107 Z2409 107)⟩,⟨⟨Z527,Z3610,Z527,Z527⟩,(R u71 Z1150 71),(R u107 Z1774 107),Z2583⟩,⟨⟨(R u70 Z679 70),Z4046,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1376,(R u6 Z1921 6),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨Z854,Z4133,Z854,Z854⟩,Z1496,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2875⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3372,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1034,Z1621,Z2432⟩,⟨⟨Z564,Z3690,Z564,Z564⟩,Z1193,(R Z1823 u164 164),(R (R Z2643 u113 113) u119 119)⟩,⟨⟨(R u71 Z721 71),Z4064,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1393 60),(R u7 Z1965 7),Z2766⟩,⟨⟨Z889,Z4156,Z889,Z889⟩,Z1522,Z2287,(R Z2909 u119 119)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3424,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1069 6),Z1640,Z2472⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,(R u57 Z1231 57),Z1846,(R u60 Z2662 60)⟩,⟨⟨(R Z760 u8 8),Z4083,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1426 u124 124),Z2013,Z2791⟩,⟨(R Z924 u3 3),Z1543,Z2329,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3517,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1105,Z1720,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z641 6),Z4027,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1322,Z1884,(R Z2694 u124 124)⟩,⟨⟨Z792,Z4105,Z792,Z792⟩,(R Z1478 u125 125),Z2049,Z2815⟩,⟨Z951,Z1565,Z2369,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3318,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z998,Z1595,(R u107 Z2413 107)⟩,⟨⟨(R Z550 u140 140),Z3633,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1168,(R u107 Z1780 107),Z2594⟩,⟨⟨(R u7 Z691 7),Z4050,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1381,(R u70 Z1935 70),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z863,Z4141,Z863,Z863⟩,Z1502,(R u60 Z2242 60),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3378,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1041,Z1625,Z2440⟩,⟨⟨Z575,Z3746,Z575,Z575⟩,Z1200,Z1828,Z2648⟩,⟨⟨(R u71 Z729 71),Z4069,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1403,(R u7 Z1974 7),Z2771⟩,⟨⟨(R Z897 u66 66),Z4161,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1530,(R (R Z2300 u61 61) u173 173),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1076 6),(R u1 Z1653 1),Z2480⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,Z1269,Z1850,(R u60 Z2667 60)⟩,⟨⟨Z771,Z4088,Z771,Z771⟩,Z1431,Z2022,Z2800⟩,⟨Z929,Z1547,Z2337,(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z480,Z3524,Z480,Z480⟩,(R u7 Z1118 7),(R (R Z1741 u66 66) u106 106),Z2511⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1345 u59 59) u155 155),Z1892,(R Z2699 u124 124)⟩,⟨⟨(R u1 Z802 1),Z4109,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1482,(R Z2060 u72 72),Z2820⟩,⟨(R Z977 u148 148),Z1570,(R Z2378 u106 106),Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3300,(R u1 Z16 1),(R u1 Z16 1)⟩,Z982,Z1576,Z2385⟩,⟨⟨Z506,Z3555,Z506,Z506⟩,(R u7 Z1127 7),Z1746,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),(R (R Z4037 u42 42) u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1365,(R Z1904 u69 69),Z2713⟩,⟨⟨(R u65 Z821 65),(R (R Z4116 u42 42) u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R (R Z2086 u42 42) u43 43),Z2830⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3325,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1003,(R (R Z1612 u64 64) u160 160),(R u107 Z2419 107)⟩,⟨⟨Z555,Z3644,Z555,Z555⟩,Z1178,(R Z1795 u67 67),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z4056,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1386,(R u70 Z1946 70),Z2758⟩,⟨⟨Z875,Z4147,Z875,Z875⟩,Z1511,Z2267,Z2900⟩⟩,⟨⟨⟨Z368,Z3386,Z368,Z368⟩,(R Z1053 u69 69),Z1633,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z580,Z3793,Z580,Z580⟩,(R Z1212 u72 72),Z1835,Z2654⟩,⟨⟨Z745,Z4075,Z745,Z745⟩,Z1412,(R u71 Z1991 71),Z2782⟩,⟨Z907,Z1535,Z2311,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),Z3472,(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,(R u70 Z1093 70),(R (R Z1687 u105 105) u113 113),Z2486⟩,⟨⟨(R Z627 u69 69),Z4019,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1293 u58 58) u154 154),Z1869,Z2679⟩,⟨⟨Z781,Z4095,Z781,Z781⟩,(R (R Z1454 u61 61) u157 157),(R Z2034 u8 8),Z2808⟩,⟨Z939,Z1555,(R Z2354 u42 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3310,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,Z1582,Z2396⟩,⟨⟨(R u107 Z516 107),Z3606,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u71 Z1142 71),(R (R Z1768 u3 3) u43 43),(R u122 Z2578 122)⟩,⟨⟨(R u70 Z674 70),Z4042,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1373 u123 123),(R u6 Z1915 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z845,(R (R Z4121 u42 42) u106 106),Z845,Z845⟩,Z1492,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2862⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1025 u5 5),Z1616,Z2424⟩,⟨⟨Z559,Z3663,Z559,Z559⟩,(R Z1187 u8 8),Z1812,Z2630⟩,⟨⟨(R u71 Z714 71),Z4061,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1390 60),(R u70 Z1951 70),Z2762⟩,⟨⟨Z882,Z4152,Z882,Z882⟩,Z1517,Z2280,(R Z2906 u119 119)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3413,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1637,Z2469⟩,⟨⟨(R Z601 u5 5),Z3818,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1225 57),Z1841,Z2659⟩,⟨⟨Z752,(R (R Z4079 u42 42) u106 106),Z752,Z752⟩,(R Z1423 u124 124),(R u71 Z2002 71),Z2786⟩,⟨Z916,Z1539,(R Z2326 u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z459,Z3500,Z459,Z459⟩,(R u70 Z1100 70),Z1705,(R u57 Z2496 57)⟩,⟨⟨Z633,Z4024,Z633,Z633⟩,(R u122 Z1313 122),Z1880,Z2686⟩,⟨⟨(R Z789 u72 72),Z4100,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1468,Z2043,Z2812⟩,⟨(R Z948 u67 67),Z1562,Z2359,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3315 u124 124),Z161,Z161⟩,Z993,Z1586,Z2410⟩,⟨⟨Z529,Z3611,Z529,Z529⟩,(R u71 Z1153 71),Z1775,(R u122 Z2584 122)⟩,⟨⟨Z682,Z4047,Z682,Z682⟩,Z1378,(R u6 Z1923 6),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨Z856,Z4134,Z856,Z856⟩,Z1497,Z2223,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3373,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1035,Z1622,Z2435⟩,⟨⟨Z566,Z3696,Z566,Z566⟩,Z1194,(R Z1824 u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4065,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 Z1394 60),(R u7 Z1967 7),Z2767⟩,⟨⟨(R Z892 u66 66),Z4157,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1523,Z2289,(R Z2910 u119 119)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1071 6),(R u1 Z1644 1),Z2473⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,(R u57 Z1232 57),Z1847,(R u60 Z2664 60)⟩,⟨⟨(R Z761 u8 8),Z4084,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1427 u124 124),Z2016,Z2792⟩,⟨Z925,Z1544,Z2331,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3519,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1110,Z1722,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z642 6),Z4028,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1336,Z1886,(R Z2695 u124 124)⟩,⟨⟨(R u1 Z795 1),Z4106,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1479 u89 89) u125 125),Z2051,Z2817⟩,⟨(R Z973 u148 148),Z1566,Z2371,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3319,Z187,Z187⟩,Z999,Z1601,(R u107 Z2414 107)⟩,⟨⟨(R Z551 u140 140),Z3635,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1170,(R u107 Z1783 107),Z2601⟩,⟨⟨(R u7 Z694 7),Z4051,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1382 60),(R u70 Z1938 70),Z2753⟩,⟨⟨(R Z866 u2 2),Z4142,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1505,(R u60 Z2243 60),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1043,Z1626,Z2444⟩,⟨⟨Z576,Z3749,Z576,Z576⟩,Z1202,Z1830,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z730 71),Z4070,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1404,(R u7 Z1976 7),Z2776⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,Z1531,(R (R Z2301 u61 61) u173 173),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z421,Z3445,Z421,Z421⟩,(R u6 Z1077 6),(R u1 Z1655 1),Z2482⟩,⟨⟨Z618,Z4015,Z618,Z618⟩,Z1274,Z1851,Z2670⟩,⟨⟨Z772,Z4089,Z772,Z772⟩,Z1439,Z2023,Z2801⟩,⟨Z931,Z1549,Z2339,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3545,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u7 Z1120 7),(R Z1742 u66 66),Z2541⟩,⟨⟨(R u6 Z651 6),Z4033,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1346 u59 59) u155 155),Z1895,Z2700⟩,⟨⟨(R u1 Z804 1),Z4111,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1483,(R Z2061 u72 72),Z2821⟩,⟨Z978,Z1571,(R Z2380 u106 106),Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3304,(R u1 Z17 1),(R u1 Z17 1)⟩,Z984,Z1578,Z2386⟩,⟨⟨(R u107 Z507 107),Z3598,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u7 Z1129 7),Z1749,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z4039,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1370 u89 89) u123 123),Z1905,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),(R (R Z4117 u42 42) u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R u107 Z2205 107),Z2832⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3327,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1004,(R (R Z1613 u64 64) u160 160),(R u107 Z2420 107)⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,Z1181,Z1799,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z4057,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1387,(R u70 Z1947 70),Z2759⟩,⟨⟨Z876,Z4148,Z876,Z876⟩,Z1512,(R (R Z2275 u106 106) u124 124),Z2901⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1054 u69 69),Z1634,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z590,Z3811,Z590,Z590⟩,(R Z1213 u72 72),Z1837,(R u60 Z2655 60)⟩,⟨⟨Z746,Z4076,Z746,Z746⟩,Z1413,(R u71 Z1993 71),Z2783⟩,⟨Z909,Z1536,Z2317,(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩⟩,⟨⟨⟨Z448,Z3489,Z448,Z448⟩,(R u70 Z1095 70),Z1693,Z2487⟩,⟨⟨(R Z628 u69 69),Z4020,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R Z1874 u5 5),Z2680⟩,⟨⟨Z784,Z4096,Z784,Z784⟩,Z1456,(R Z2035 u8 8),Z2809⟩,⟨Z942,Z1558,(R Z2355 u42 42),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3311 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,Z989,Z1583,Z2398⟩,⟨⟨(R u107 Z519 107),Z3608,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u71 Z1144 71),(R (R Z1772 u3 3) u43 43),(R u122 Z2581 122)⟩,⟨⟨(R u70 Z676 70),Z4043,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1918 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z847,(R (R Z4122 u42 42) u106 106),Z847,Z847⟩,Z1493,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2863⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1027 u5 5),Z1617,(R u107 Z2425 107)⟩,⟨⟨Z560,Z3670,Z560,Z560⟩,(R Z1189 u8 8),(R Z1820 u164 164),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4062,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1391 60),Z1952,Z2764⟩,⟨⟨Z884,Z4153,Z884,Z884⟩,Z1518,Z2281,(R Z2907 u119 119)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),Z1638,Z2470⟩,⟨⟨(R Z602 u5 5),Z3820,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1226 57),Z1842,Z2660⟩,⟨⟨Z755,Z4081,Z755,Z755⟩,(R Z1424 u124 124),(R Z2005 u119 119),Z2787⟩,⟨(R Z919 u3 3),Z1540,(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3501,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u70 Z1102 70),(R (R Z1715 u2 2) u42 42),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z4025,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u122 Z1315 122),Z1881,Z2689⟩,⟨⟨(R Z790 u72 72),Z4101,(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R Z1476 u89 89) u125 125),Z2045,Z2813⟩,⟨(R Z949 u67 67),Z1563,Z2363,Z3247⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z3316 u124 124),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z995,Z1587,Z2411⟩,⟨⟨Z532,Z3613,Z532,Z532⟩,(R Z1158 u119 119),(R u107 Z1777 107),(R u122 Z2587 122)⟩,⟨⟨Z686,Z4048,Z686,Z686⟩,(R u60 Z1379 60),(R u6 Z1924 6),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z858,Z4139,Z858,Z858⟩,Z1499,(R u60 Z2240 60),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3375,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1037,Z1623,Z2437⟩,⟨⟨Z569,Z3703,Z569,Z569⟩,Z1196,(R Z1825 u164 164),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨(R u71 Z726 71),(R (R Z4066 u42 42) u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1395 60),(R u7 Z1968 7),Z2768⟩,⟨⟨(R Z894 u66 66),Z4158,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1528,(R (R Z2297 u61 61) u173 173),Z2911⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1073 6),(R u1 Z1647 1),Z2474⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,(R u57 Z1235 57),Z1848,(R u60 Z2665 60)⟩,⟨⟨(R Z763 u8 8),Z4085,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1428,Z2017,Z2793⟩,⟨Z926,Z1545,Z2332,(R u122 Z3197 122)⟩⟩,⟨⟨⟨Z474,Z3521,Z474,Z474⟩,(R u7 Z1113 7),Z1725,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z4030,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1339,Z1889,(R Z2697 u124 124)⟩,⟨⟨(R u1 Z798 1),Z4107,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1480 u89 89) u125 125),Z2054,Z2818⟩,⟨(R Z975 u148 148),Z1567,(R Z2376 u106 106),(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3320,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1000,(R (R Z1609 u64 64) u160 160),(R u107 Z2415 107)⟩,⟨⟨(R Z552 u140 140),Z3639,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1172,Z1784,Z2607⟩,⟨⟨(R u7 Z695 7),(R (R Z4052 u42 42) u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1383,(R u70 Z1940 70),Z2754⟩,⟨⟨(R Z868 u2 2),Z4143,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1508,(R u107 Z2254 107),Z2896⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1045,Z1628,Z2450⟩,⟨⟨Z577,Z3754,Z577,Z577⟩,Z1204,Z1831,Z2651⟩,⟨⟨(R u71 Z732 71),Z4071,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1406,(R u7 Z1977 7),Z2777⟩,⟨⟨Z900,Z4164,Z900,Z900⟩,Z1532,(R (R Z2302 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z424,Z3446,Z424,Z424⟩,(R u70 Z1086 70),(R u65 Z1670 65),Z2483⟩,⟨⟨Z619,Z4016,Z619,Z619⟩,Z1286,Z1852,Z2674⟩,⟨⟨Z775,Z4090,Z775,Z775⟩,(R (R Z1450 u61 61) u157 157),Z2025,Z2804⟩,⟨Z933,Z1550,Z2343,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u43 43),Z3546,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u7 Z1122 7),(R (R Z1743 u66 66) u106 106),Z2548⟩,⟨⟨(R u6 Z653 6),Z4034,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1347 u59 59) u155 155),(R Z1900 u69 69),Z2703⟩,⟨⟨(R u1 Z806 1),Z4112,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1484,(R Z2062 u72 72),Z2823⟩,⟨Z979,Z1572,(R Z2381 u106 106),Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3305,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z986,Z1579,Z2390⟩,⟨⟨(R u107 Z510 107),Z3599,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u7 Z1130 7),Z1752,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z4040,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1912 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u65 Z830 65),(R (R Z4118 u42 42) u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u107 Z2214 107),Z2859⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1019,Z1614,(R u107 Z2421 107)⟩,⟨⟨Z557,Z3651,Z557,Z557⟩,(R Z1184 u8 8),Z1800,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z4058,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1388 60),(R u70 Z1949 70),Z2760⟩,⟨⟨Z878,Z4149,Z878,Z878⟩,Z1513,Z2276,Z2902⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,Z1635,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z596,Z3816,Z596,Z596⟩,(R u57 Z1220 57),Z1838,(R u60 Z2656 60)⟩,⟨⟨Z749,Z4077,Z749,Z749⟩,Z1415,(R u71 Z1997 71),Z2784⟩,⟨Z911,Z1537,(R (R Z2323 u105 105) u125 125),Z3158⟩⟩,⟨⟨⟨Z450,Z3491,Z450,Z450⟩,(R u70 Z1097 70),Z1696,(R u57 Z2490 57)⟩,⟨⟨(R Z630 u69 69),(R (R Z4021 u42 42) u106 106),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1295 u58 58) u154 154),(R Z1875 u5 5),Z2683⟩,⟨⟨(R Z786 u72 72),Z4097,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1457,Z2038,Z2810⟩,⟨(R Z945 u67 67),Z1560,Z2357,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3312 u124 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z990,Z1584,(R Z2404 u43 43)⟩,⟨⟨(R Z521 u67 67),Z3609,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u71 Z1148 71),Z1773,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z677 70),Z4044,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u6 Z1920 6),Z2736⟩,⟨⟨Z849,Z4132,Z849,Z849⟩,Z1494,(R (R u107 Z2221 107) u123 123),Z2869⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3359,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,Z1620,(R u107 Z2427 107)⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,Z1191,(R Z1822 u164 164),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4063,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1392,Z1958,Z2765⟩,⟨⟨Z886,Z4154,Z886,Z886⟩,Z1519,Z2283,(R Z2908 u119 119)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3417,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1067 6),Z1639,Z2471⟩,⟨⟨Z607,Z3823,Z607,Z607⟩,(R u57 Z1229 57),Z1845,(R u60 Z2661 60)⟩,⟨⟨Z758,Z4082,Z758,Z758⟩,(R Z1425 u124 124),Z2011,Z2788⟩,⟨(R Z921 u3 3),Z1541,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3505,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,(R u70 Z1103 70),(R (R Z1718 u2 2) u42 42),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z638 6),Z4026,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1316 u89 89),Z1883,Z2692⟩,⟨⟨(R Z791 u72 72),(R (R Z4102 u42 42) u106 106),(R Z791 u72 72),(R Z791 u72 72)⟩,(R (R Z1477 u89 89) u125 125),Z2048,Z2814⟩,⟨(R Z950 u67 67),Z1564,Z2365,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3317,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z996,Z1590,Z2412⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,Z1163,Z1778,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z688 7),Z4049,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1380,(R u6 Z1925 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z860,Z4140,Z860,Z860⟩,Z1500,Z2241,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3376,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1039,Z1624,Z2439⟩,⟨⟨Z574,Z3743,Z574,Z574⟩,Z1198,Z1826,Z2647⟩,⟨⟨(R u71 Z727 71),Z4068,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1402,(R u7 Z1973 7),Z2770⟩,⟨⟨(R Z896 u66 66),Z4160,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1529,(R (R Z2299 u61 61) u173 173),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1074 6),(R u1 Z1649 1),Z2476⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,Z1237,Z1849,Z2666⟩,⟨⟨Z768,Z4086,Z768,Z768⟩,Z1430,Z2019,Z2794⟩,⟨Z928,Z1546,Z2333,Z3198⟩⟩,⟨⟨⟨Z477,Z3522,Z477,Z477⟩,(R u7 Z1116 7),Z1731,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1344 u59 59) u155 155),Z1890,(R Z2698 u124 124)⟩,⟨⟨(R u1 Z800 1),Z4108,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,(R Z2059 u72 72),Z2819⟩,⟨(R Z976 u148 148),Z1569,(R Z2377 u106 106),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3321,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1001,(R (R Z1610 u64 64) u160 160),Z2416⟩,⟨⟨(R Z553 u140 140),Z3641,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1174,(R u107 Z1786 107),Z2613⟩,⟨⟨(R u7 Z697 7),Z4054,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u60 Z1384 60),(R u70 Z1941 70),Z2755⟩,⟨⟨Z872,Z4145,Z872,Z872⟩,Z1509,(R u107 Z2256 107),Z2897⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1048,Z1629,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,Z1207,Z1832,(R u60 Z2652 60)⟩,⟨⟨Z735,Z4072,Z735,Z735⟩,Z1407,(R u7 Z1978 7),Z2780⟩,⟨⟨Z902,Z4167,Z902,Z902⟩,Z1533,Z2304,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z433,Z3469,Z433,Z433⟩,(R u70 Z1089 70),(R u65 Z1673 65),Z2484⟩,⟨⟨Z622,Z4017,Z622,Z622⟩,(R (R Z1291 u58 58) u154 154),Z1860,Z2676⟩,⟨⟨Z777,(R (R Z4091 u42 42) u106 106),Z777,Z777⟩,(R (R Z1451 u61 61) u157 157),Z2028,Z2805⟩,⟨Z935,Z1552,Z2345,Z3211⟩⟩,⟨⟨⟨Z503,Z3547,Z503,Z503⟩,(R u7 Z1124 7),(R (R Z1744 u66 66) u106 106),Z2551⟩,⟨⟨(R u70 Z661 70),Z4035,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,(R Z1901 u69 69),Z2704⟩,⟨⟨(R u1 Z811 1),(R (R Z4114 u42 42) u106 106),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R u57 Z2081 57),Z2824⟩,⟨Z980,Z1573,Z2382,Z3298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2435812 ok2435812)
