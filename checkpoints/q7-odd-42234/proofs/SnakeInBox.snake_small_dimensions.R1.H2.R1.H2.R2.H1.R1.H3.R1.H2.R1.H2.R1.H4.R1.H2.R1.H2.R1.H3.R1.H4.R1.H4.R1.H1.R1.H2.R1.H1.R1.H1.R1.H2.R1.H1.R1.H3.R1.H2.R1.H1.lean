import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2457643 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040943823) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 3441003) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064487979) (lf 5302214727)) (node (node (lf 253969) (lf 17114710238) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 15436128358) (lf 57727649128487) (lf 57727649128487)) (lf 35738356244527) (lf 1117015867454570648)) (node (node (lf 84023517438318590189256710) (lf 3522845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 106115557105825) (lf 9371954918370892693662)) (node (node (lf 981886983818403986) (lf 3473729) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12148056213) (lf 128655343566906) (lf 12148056213) (lf 12148056213)) (lf 57729796874249) (lf 1908841))) (node (node (node (lf 873787397950718084) (lf 16040960209) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 93469629776035) (lf 3187075) (lf 93469629776035) (lf 93469629776035)) (lf 104466222637226) (lf 8781650092566125297862)) (node (node (lf 927837191354318982) (lf 3227907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 12080021511) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96114251527134608588390430) (lf 120960977551514)) (node (node (lf 18143619768341) (lf 3309863) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 13624713411) (lf 123709890961617)) (node (node (lf 12684861589) (lf 3162443) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 126457259802696) (lf 105015642742935) (lf 105015642742935)) (lf 7969930299079227113608) (lf 1117020816129196200))) (node (node (node (lf 1237127) (lf 24831082546) (lf 1237127) (lf 1237127)) (node (lf 810742502000967812) (lf 3178881) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738221977629) (lf 2785300)) (node (node (lf 3422773267) (lf 3178765) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 15435874311) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833775) (lf 53332690034719)) (node (node (lf 101715094446217) (lf 3162419) (lf 101715094446217) (lf 101715094446217)) (node (lf 11879702697) (lf 16644374568) (lf 11879702697) (lf 11879702697)) (lf 112163609419908) (lf 6913024035)) (node (node (lf 10805829783) (lf 3408215) (lf 10805829783) (lf 10805829783)) (node (lf 35737953443865) (lf 138553095848026) (lf 35737953443865) (lf 35737953443865)) (lf 120410282221763) (lf 130857723322570))) (node (node (node (lf 368645) (lf 1711438235534458940) (lf 368645) (lf 368645)) (node (lf 100616656707747) (lf 12080685108) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021021) (lf 122060287959190)) (node (node (lf 99516339626131) (lf 3211543) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703013) (lf 12214255633) (lf 3288703013) (lf 3288703013)) (lf 35738221944865) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3211577) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 92484965266054652776169490) (lf 105565330604086) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 127007083520195) (lf 61029808365607)) (node (node (lf 53330676293661) (lf 3514795) (lf 53330676293661) (lf 53330676293661)) (node (lf 101716973658265) (lf 139654889193596) (lf 101716973658265) (lf 101716973658265)) (lf 14027432139) (lf 139104127639757)))) (node (node (node (node (lf 548883) (lf 16040911023) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 3162479) (lf 2617548835) (lf 2617548835)) (lf 34638576115739) (lf 7449731143)) (node (node (lf 647199) (lf 140203706269886) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 2031749) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356211743) (lf 190221820584010)) (node (node (lf 118207768879251) (lf 3277089) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719399) (lf 16912449553) (lf 3288719399) (lf 3288719399)) (lf 869299194305118368) (lf 1585337444088922192)) (node (node (lf 4093878299) (lf 3391811) (lf 4093878299) (lf 4093878299)) (node (lf 31339772698647) (lf 109964048269376) (lf 31339772698647) (lf 31339772698647)) (lf 12101532530700077023240) (lf 7047028777))) (node (node (node (lf 303109) (lf 16040730801) (lf 303109) (lf 303109)) (node (lf 3020202019) (lf 3416479) (lf 3020202019) (lf 3020202019)) (lf 104466155389082) (lf 12396576851988690042896)) (node (node (lf 401425) (lf 3293443) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 12482723847) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405471) (lf 123709890977949)) (node (node (lf 31338296188949) (lf 3457321) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 4899512387) (lf 1013431976714764496)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 139651399532616) (lf 855785096552431766) (lf 855785096552431766)) (lf 8560262142083443753096) (lf 59930565173323))) (node (node (node (lf 40134926082057) (lf 16913465524) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 1105925) (lf 56627600613411) (lf 56627600613411)) (lf 68723570810925) (lf 1761367)) (node (node (lf 84672462880915) (lf 3293453) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361715875) (lf 2031623) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548574) (lf 69825498701903)) (node (node (lf 119309428072601) (lf 3391797) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953460909) (lf 102266661453876) (lf 12953460909) (lf 12953460909)) (lf 47834058006599) (lf 7315677221)) (node (node (lf 12819095707) (lf 3539287) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974313) (lf 16644833376) (lf 101717107974313) (lf 101717107974313)) (lf 129206509461699) (lf 130857655943338))) (node (node (node (lf 630829) (lf 139104060407996) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 12483338298) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472877) (lf 123709622509769)) (node (node (lf 810733705035423876) (lf 3408153) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7315234853) (lf 12885426193) (lf 7315234853) (lf 7315234853)) (lf 96718788228421268288241696) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 3522875) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (lf 118211393151171) (lf 13208337187768711561254)) (node (node (lf 87046201075363972919820304) (lf 3457381) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136902151184553) (lf 14027432133) (lf 1135037413930401964)))) (node (node (node (node (lf 1335429) (lf 131407411994831) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051482) (lf 14966989007)) (node (node (lf 1433745) (lf 70927023611969) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 17046741118) (lf 101716705222823) (lf 101716705222823)) (lf 34638576148527) (lf 1558297154224209946)) (node (node (lf 100615985488019) (lf 3522851) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243499) (lf 92369177608216) (lf 4228243499) (lf 4228243499)) (lf 1597507) (lf 12987084341976450596896)) (node (node (lf 10478020867438799962132) (lf 3227975) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11437260579666835947558) (lf 126456722931776) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 114912455614601) (lf 15638257833))) (node (node (node (lf 1351813) (lf 15638077617) (lf 1351813) (lf 1351813)) (node (lf 3557105701) (lf 3539325) (lf 3557105701) (lf 3557105701)) (lf 35738222026781) (lf 123709085573321)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 58827026571307) (lf 13422362631) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117047) (lf 139103322218653)) (node (node (lf 10330428900450345598984) (lf 3195179) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 5167980613) (lf 1013431976446263456)) (node (node (lf 2080595991) (lf 3342673) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 128657222615126) (lf 31339772813353) (lf 31339772813353)) (lf 58829979639883) (lf 13355938164705535475786))) (node (node (node (lf 110512261243017) (lf 136904835801273) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724199971) (lf 1187845) (lf 30239724199971) (lf 30239724199971)) (lf 106115557187765) (lf 188022327394326)) (node (node (lf 3556941843) (lf 3244303) (lf 3556941843) (lf 3556941843)) (node (lf 1053937981860438178) (lf 17046683655) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1581121) (lf 52232909938719)) (node (node (lf 7969822186296669536392) (lf 3522869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 56630151012419) (lf 1603340847951921220)) (node (node (lf 14966841503) (lf 3490139) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719513) (lf 16644882534) (lf 106115288719513) (lf 106115288719513)) (lf 1053955576194228418) (lf 7315742765))) (node (node (node (lf 1679505) (lf 70927023595583) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 13422862408) (lf 127005875364007) (lf 127005875364007)) (lf 7084401006900703232156) (lf 119311441666201)) (node (node (lf 30238650343447) (lf 3522841) (lf 30238650343447) (lf 30238650343447)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 106115691421881) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 3309885) (lf 120409073885339) (lf 120409073885339)) (node (lf 93089501971846011145191444) (lf 138550679928886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 123705863954585) (lf 3408231) (lf 123705863954585) (lf 123705863954585)) (lf 9150449853405433594024) (lf 15906480325) (lf 61030076833839)))) (node (node (node (node (lf 1597575) (lf 140203773452495) (lf 1597575) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 3506547) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559979) (lf 16040714443)) (node (node (lf 1695879) (lf 3162371) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 10200743943) (lf 101716705222821) (lf 101716705222821)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 6715326495144419672198) (lf 3309861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449600047) (lf 105563317338136) (lf 7449600047) (lf 7449600047)) (lf 5033746499) (lf 123710025212065)) (node (node (lf 14832345243) (lf 3424585) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579116744491030) (lf 139650862661696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 128107668906181) (lf 16712016073))) (node (node (node (lf 188423) (lf 130857723101360) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 15101206733)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 14630469639) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309471) (lf 1826911)) (node (node (lf 101715631349911) (lf 3457325) (lf 101715631349911) (lf 101715631349911)) (node (lf 11215908654132681342992) (lf 119858042454056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 112713432342723) (lf 811075)) (node (node (lf 6375596055) (lf 3473749) (lf 6375596055) (lf 6375596055)) (node (lf 31339772715033) (lf 123159932829786) (lf 31339772715033) (lf 31339772715033)) (lf 12175328519692063703115) (lf 131407546245323))) (node (node (node (lf 237585) (lf 208915800236140) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 10201636888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665325) (lf 122610110881943)) (node (node (lf 3557007381) (lf 3178773) (lf 3557007381) (lf 3557007381)) (node (lf 3288703019) (lf 11274616849) (lf 3288703019) (lf 3288703019)) (lf 35738356228129) (lf 69825364418591)) (node (node (lf 32437539397651) (lf 3473719) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691405347) (lf 16644472884) (lf 3691405347) (lf 3691405347)) (lf 98531217785703672605851654) (lf 1603340847951675428)) (node (node (lf 53328528793625) (lf 3375457) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297241) (lf 138554169589866) (lf 136901614297241) (lf 136901614297241)) (lf 7315497035) (lf 13429788191944845393964))) (node (node (node (lf 1417373) (lf 1720445434923302974) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 14630821978) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298010295745849426076) (lf 136904298930329)) (node (node (lf 47830836371475) (lf 3277083) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685025453) (lf 15033171985) (lf 12685025453) (lf 12685025453)) (lf 106115691389089) (lf 140202699579599)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 117660227125306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 123708011454621) (lf 3539303) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 5436465227) (lf 69826438291503))))) (node (node (node (node (node (lf 286725) (lf 16040943791) (lf 286725) (lf 286725)) (node (lf 8265006124671624741008) (lf 3457387) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064487963) (lf 6375989323)) (node (node (lf 385041) (lf 17114710206) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 15704342533) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244511) (lf 1117012018962432152)) (node (node (lf 84023517546408279781031942) (lf 3522847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115288670369) (lf 9371950412022486253726)) (node (node (lf 1286173) (lf 3522881) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 16644522042) (lf 846777897163456660) (lf 846777897163456660)) (lf 12101532530700077023300) (lf 7047274569))) (node (node (node (lf 1089541) (lf 16040960177) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (lf 104466222637210) (lf 1712209)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 12080701492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96114251522628260181950494) (lf 122060489179290)) (node (node (lf 13745439023113) (lf 3375401) (lf 13745439023113) (lf 13745439023113)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 13624729795) (lf 123709890961569)) (node (node (lf 14832345237) (lf 3195211) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168998) (lf 128656283091016) (lf 104465954168998) (lf 104465954168998)) (lf 8560226109437932765320) (lf 1925227))) (node (node (node (lf 1368199) (lf 2072825) (lf 1368199) (lf 1368199)) (node (lf 810742502202318980) (lf 3211649) (lf 810742502202318980) (lf 810742502202318980)) (lf 68723839311925) (lf 22817570836)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 15436144742) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833759) (lf 53332690001999)) (node (node (lf 119309428007061) (lf 3195187) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953460911) (lf 138549740404776) (lf 12953460911) (lf 12953460911)) (lf 1630279) (lf 7181459523)) (node (node (lf 12819112095) (lf 3424599) (lf 12819112095) (lf 12819112095)) (node (lf 11511056563710617616408) (lf 139652607492186) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 129206375243971) (lf 130857723322538))) (node (node (node (lf 630789) (lf 16980484317) (lf 630789) (lf 630789)) (node (lf 127004935774371) (lf 12214255621) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138605) (lf 118761685827734)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 12215001142) (lf 4094042157) (lf 4094042157)) (lf 70922862567457) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3359035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (lf 118211393167559) (lf 61029808136231)) (node (node (lf 53330676293657) (lf 3375461) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280873) (lf 13758980293) (lf 139104127639725)))) (node (node (node (node (lf 548899) (lf 17114718415) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 3285391) (lf 2885984291) (lf 2885984291)) (lf 34638576050203) (lf 7449862223)) (node (node (lf 647215) (lf 140203706269886) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582280) (lf 16912449541) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956087) (lf 190221820583962)) (node (node (lf 100615985504407) (lf 3293473) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228259887) (lf 16912621692) (lf 4228259887) (lf 4228259887)) (lf 869299194305052832) (lf 1585320401457250336)) (node (node (lf 2214830101) (lf 3424579) (lf 2214830101) (lf 2214830101)) (node (lf 34638307680295) (lf 117660629778496) (lf 34638307680295) (lf 34638307680295)) (lf 12101532530700077006856) (lf 1621353597059530792))) (node (node (node (lf 565253) (lf 15906709713) (lf 565253) (lf 565253)) (node (lf 3557072931) (lf 3441021) (lf 3557072931) (lf 3557072931)) (lf 1548349) (lf 12396644407632502292496)) (node (node (lf 663569) (lf 3326211) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 12483354682) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117051) (lf 139103053766861)) (node (node (lf 84626873552489231146975240) (lf 3506473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16040452263) (lf 139648178307096) (lf 16040452263) (lf 16040452263)) (lf 4899512387) (lf 8302034753247350751392)) (node (node (lf 2214846487) (lf 3178833) (lf 2214846487) (lf 2214846487)) (node (lf 104465886920854) (lf 119861129461846) (lf 104465886920854) (lf 104465886920854)) (lf 1663051) (lf 59930564976683))) (node (node (node (lf 79790579942186610048679940) (lf 16712016089) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 1089543) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810909) (lf 188022797295686)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 2031751) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751483038) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953460905) (lf 105565196386356) (lf 12953460905) (lf 12953460905)) (lf 56630151028807) (lf 7315726405)) (node (node (lf 14966579355) (lf 3359067) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974297) (lf 138553498501216) (lf 101717107974297) (lf 101717107974297)) (lf 129207314800843) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 2089087) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 12885426181) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472861) (lf 136904298930391)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 12886089792) (lf 7315365933) (lf 7315365933)) (lf 96718788228421268288176160) (lf 140202833862863)) (node (node (lf 120407194837147) (lf 3178813) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 126456051843126) (lf 33538661834773) (lf 33538661834773)) (lf 127007486173379) (lf 13208364209916567142438)) (node (node (lf 88521357631641) (lf 3506533) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184537) (lf 14832771277) (lf 1957999)))) (node (node (node (node (lf 1597573) (lf 131407411994799) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 3391859) (lf 3422871587) (lf 3422871587)) (lf 11584834534455803985946) (lf 16040730831)) (node (node (lf 1695889) (lf 70926889394241) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 1187847) (lf 97318121824393) (lf 97318121824393)) (lf 34638576148511) (lf 122610379350219)) (node (node (lf 118208171532435) (lf 3178789) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468971) (lf 98966247473176) (lf 7449468971) (lf 7449468971)) (lf 4765294659) (lf 1585337444088807456)) (node (node (lf 10805813403) (lf 3342663) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 128655746220096) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 128107668906183) (lf 136904835915977))) (node (node (node (lf 1613957) (lf 130857723298000) (lf 1613957) (lf 1613957)) (node (lf 3557138469) (lf 3359103) (lf 3557138469) (lf 3557138469)) (lf 68723839311931) (lf 14027448521)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 58827831877675) (lf 13422878792) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117039) (lf 1008927827197264028)) (node (node (lf 10330428900450345582600) (lf 3244331) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (lf 5167980613) (lf 1013430876934635680)) (node (node (lf 4228112411) (lf 3375445) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813337) (lf 16644751446) (lf 31339772813337) (lf 31339772813337)) (lf 58829979607107) (lf 13355938164705535475754))) (node (node (node (lf 6198790635083801870468) (lf 136904768684216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187757) (lf 1540282755446259734)) (node (node (lf 29139004497941) (lf 3260687) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 17046757502) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738356260913) (lf 69825364451407)) (node (node (lf 7969822190145161576584) (lf 3359031) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (lf 56630687883331) (lf 1603340847951921188)) (node (node (lf 8191210140627843104918) (lf 3539291) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184567) (lf 138553901154406) (lf 136902151184567) (lf 136902151184567)) (lf 1679437) (lf 68726792478797))) (node (node (node (lf 1286277) (lf 69826438225983) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 14362001413) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401697964) (lf 136903762043033)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 14362484822) (lf 12684992683) (lf 12684992683)) (lf 106115691421873) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 3162431) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 139650191573046) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 123708011454623) (lf 3424615) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433594008) (lf 15906611405) (lf 69826438324303)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 3539315) (lf 11208532131) (lf 11208532131)) (lf 105016045559963) (lf 14966972615)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 10201653272) (lf 128105521160357) (lf 128105521160357)) (lf 69823216672815) (lf 122060556427466)) (node (node (lf 7895918115861830975622) (lf 3211559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702699) (lf 109961363914776) (lf 11879702699) (lf 11879702699)) (lf 6644392003) (lf 123710025179345)) (node (node (lf 10805813397) (lf 3457353) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 117661166649416) (lf 105015777091751) (lf 105015777091751)) (lf 128106595131529) (lf 16712016041))) (node (node (node (lf 319495) (lf 130857454665904) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 3473791) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 15101206729)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 14630838362) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866551) (lf 53332690034775)) (node (node (lf 119307817394327) (lf 3178801) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783085) (lf 123156577386536) (lf 106114751783085) (lf 106114751783085)) (lf 918844288368394372) (lf 811043)) (node (node (lf 6375858207) (lf 3490133) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542185) (lf 126458467762266) (lf 35737953542185) (lf 35737953542185)) (lf 113813212455107) (lf 131407546245291))) (node (node (node (lf 368657) (lf 1711438235534458940) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 11274616837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665309) (lf 119311441649815)) (node (node (lf 83417800140907063963435012) (lf 3227925) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020251173) (lf 11275477032) (lf 3020251173) (lf 3020251173)) (lf 70922862583865) (lf 105784551419033653416149022)) (node (node (lf 50031738724379) (lf 3506487) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 138550545711156) (lf 3691405331) (lf 3691405331)) (lf 98531217821735768159698950) (lf 1892455)) (node (node (lf 53330676293663) (lf 3408225) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703145) (lf 139653681234026) (lf 106115288703145) (lf 106115288703145)) (lf 5436448837) (lf 16980484331))) (node (node (node (lf 1679517) (lf 14093889002892771967038) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 15033171973) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808193998979228) (lf 136903761928345)) (node (node (lf 47832446984211) (lf 3326235) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906250925) (lf 15033573472) (lf 15906250925) (lf 15906250925)) (lf 106115691323553) (lf 140202699579551)) (node (node (lf 837756402579759250) (lf 3375425) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 119859250413626) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 123708011454617) (lf 3342697) (lf 123708011454617) (lf 123708011454617)) (lf 34638710399027) (lf 5436465223) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 548869) (lf 17114718439) (lf 548869) (lf 548869)) (node (lf 8265006124671490523280) (lf 3506539) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064422427) (lf 7449731147)) (node (node (lf 647185) (lf 17114579134) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 15704563818) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956091) (lf 1117015867454455960)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 2031633) (lf 1433647) (lf 1433647)) (lf 7121298999747529801888) (lf 1843297)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (lf 12101424440460528091144) (lf 7047274537))) (node (node (node (lf 73733) (lf 16040927441) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3375485) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844155546) (lf 53331750412361)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 12214255623) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405495) (lf 123709890977997)) (node (node (lf 31337759301653) (lf 3408169) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 111063963566275) (lf 123709890896033)) (node (node (lf 14832607389) (lf 3244363) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168982) (lf 16644636744) (lf 104465954168982) (lf 104465954168982)) (lf 8560262138234951729288) (lf 61030211084363))) (node (node (node (lf 1630343) (lf 2039989) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3277185) (lf 1368103) (lf 1368103)) (lf 68723839311917) (lf 22817570836)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 15704342535) (lf 129205167038635) (lf 129205167038635)) (lf 7084410014100092207262) (lf 69825498701911)) (node (node (lf 101715631349897) (lf 3227955) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766697) (lf 139649252048936) (lf 106114751766697) (lf 106114751766697)) (lf 47833655337027) (lf 7181459491)) (node (node (lf 14966595743) (lf 3473751) (lf 14966595743) (lf 14966595743)) (node (lf 11511056563710617518104) (lf 126458870415456) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 129207314784459) (lf 1071986469458493610))) (node (node (node (lf 368669) (lf 16980484285) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 12214902838) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138589) (lf 999917878962077846)) (node (node (lf 702645114753925252) (lf 3277079) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7315267629) (lf 12482723857) (lf 7315267629) (lf 7315267629)) (lf 96716463925156082222497824) (lf 123710025162959)) (node (node (lf 10404369013426501148690) (lf 3391803) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339638579237) (lf 117659958689846) (lf 31339638579237) (lf 31339638579237)) (lf 127007486189767) (lf 13208364209916567371846)) (node (node (lf 87045020344130017658339344) (lf 3391845) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614280857) (lf 14832738507) (lf 16980484301)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422855203) (lf 3309935) (lf 3422855203) (lf 3422855203)) (lf 32439015923739) (lf 14027448523)) (node (node (lf 9961593105864873607174) (lf 70927023841377) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 16912523388) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956079) (lf 1558297154224209946)) (node (node (lf 118208171548823) (lf 3359011) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449485359) (lf 17046683665) (lf 7449485359) (lf 7449485359)) (lf 869299194036617376) (lf 1585337444088922144)) (node (node (lf 4093911069) (lf 3457347) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680279) (lf 119859653066816) (lf 34638307680279) (lf 34638307680279)) (lf 128106595147973) (lf 16712016103))) (node (node (node (lf 1122437) (lf 15906709681) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026805) (lf 114912858317001)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 12885426183) (lf 1400875) (lf 1400875)) (lf 106115691372719) (lf 139103053766813)) (node (node (lf 10330428900450345598996) (lf 3522857) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 5167947843) (lf 1013431976714764448)) (node (node (lf 4228128799) (lf 3211601) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 58829979623499) (lf 61030076801099))) (node (node (node (lf 79791760533807327459983364) (lf 16712016057) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 1106053) (lf 56628003282983) (lf 56628003282983)) (lf 95507501207548606221221916) (lf 1540282755446259734)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 16912449543) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588483047582) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3473717) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7084346957107568115856) (lf 109963242962996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687899719) (lf 7315726373)) (node (node (lf 12819095703) (lf 3391835) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297269) (lf 139653010145376) (lf 136901614297269) (lf 136901614297269)) (lf 129207314768067) (lf 8389501035))) (node (node (node (lf 1286289) (lf 70927023726687) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 12885991488) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971885) (lf 123709622509721)) (node (node (lf 30238247673875) (lf 3473689) (lf 30238247673875) (lf 30238247673875)) (node (lf 90673421238059478307651620) (lf 13422362641) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 96718788228421268019740704) (lf 140202833862815)) (node (node (lf 102814874558611) (lf 3195197) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 128655075131446) (lf 29140480991253) (lf 29140480991253)) (lf 127008023044291) (lf 13208364209366475784230)) (node (node (lf 123705863954589) (lf 3539301) (lf 123705863954589) (lf 123705863954589)) (lf 136901614182553) (lf 15906513101) (lf 69826438324327)))) (node (node (node (node (lf 1204359) (lf 140203773485263) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 3424627) (lf 3422904355) (lf 3422904355)) (lf 11584825526706189451290) (lf 13893198023)) (node (node (lf 1302663) (lf 1729453183866994752) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 1105937) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705591) (lf 122610379350171)) (node (node (lf 118209782145171) (lf 3195173) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243495) (lf 100065759117336) (lf 4228243495) (lf 4228243495)) (lf 5033730115) (lf 123710025212121)) (node (node (lf 10537361557) (lf 3375433) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 16644571200) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 119311039013061) (lf 136904835915945))) (node (node (node (lf 1105927) (lf 130857723297968) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 3383707) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504365) (lf 15101206735)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 14362001415) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117023) (lf 1135028616763637916)) (node (node (lf 88520954929301) (lf 3260715) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 109962437656616) (lf 35737416605737) (lf 35737416605737)) (lf 598085) (lf 843875)) (node (node (lf 6375596059) (lf 3391829) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558569) (lf 138552827412566) (lf 35737953558569) (lf 35737953558569)) (lf 12175256455500821782594) (lf 13355929156955920744490))) (node (node (node (lf 7379382255801213173892) (lf 2072701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 1187973) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187741) (lf 1540282755446259734)) (node (node (lf 1946361877) (lf 3293455) (lf 1946361877) (lf 1946361877)) (node (lf 1053944578930204834) (lf 10200743953) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356260897) (lf 69825364451359)) (node (node (lf 7969822190145161560200) (lf 3408183) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (lf 56630687948871) (lf 1603338648525766692)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (node (lf 101717107875993) (lf 139653412798566) (lf 101717107875993) (lf 101717107875993)) (lf 5436448843) (lf 8389501005))) (node (node (node (lf 1417349) (lf 1720445434923434078) (lf 1417349) (lf 1417349)) (node (lf 8486285992611741450374) (lf 14362386518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697948) (lf 136904298930377)) (node (node (lf 47832447000599) (lf 3195163) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 106115691421857) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 3277119) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 105565599039546) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8486466157489772093574) (lf 130857454854342)) (node (node (lf 106113677893785) (lf 3457383) (lf 106113677893785) (lf 106113677893785)) (lf 9150418326558640242840) (lf 8707854109071898132676) (lf 69826438324271)))) (node (node (node (node (lf 1597587) (lf 9372022478413690945710) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 3252619) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 16040714439)) (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 11274616839) (lf 101716705222793) (lf 101716705222793)) (lf 69823216672799) (lf 999920078253801626)) (node (node (lf 7896026205551422750854) (lf 3227943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 11880144576919061954627) (lf 123710025179297)) (node (node (lf 12684894365) (lf 3490121) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 119860189937736) (lf 105015777091735) (lf 105015777091735)) (lf 128107668971721) (lf 15638012073))) (node (node (node (lf 581639) (lf 129757943038128) (lf 581639) (lf 581639)) (node (lf 774711505958748292) (lf 3506559) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723570860061) (lf 8265082710607389065360)) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 15033171975) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 101715094462601) (lf 3211569) (lf 101715094462601) (lf 101715094462601)) (node (lf 11879702701) (lf 126455112319016) (lf 11879702701) (lf 11879702701)) (lf 109964384813188) (lf 7181492323)) (node (node (lf 86441664369572614550798358) (lf 3539285) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542169) (lf 128657491050586) (lf 35737953542169) (lf 35737953542169)) (lf 120410416455883) (lf 130307900137643))) (node (node (node (lf 630801) (lf 208915800236092) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 11275378728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021045) (lf 122609976533143)) (node (node (lf 86321931657363) (lf 3277077) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 12080021521) (lf 4094009387) (lf 4094009387)) (lf 35738356162593) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3522871) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 139650057355316) (lf 3959840803) (lf 3959840803)) (lf 113812943986883) (lf 61029942616135)) (node (node (lf 35736342732825) (lf 3440993) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 16913465468) (lf 106115288703129) (lf 106115288703129)) (lf 7315529805) (lf 15906726093))) (node (node (node (lf 1679533) (lf 1720444884026638398) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 15033475168) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 1117015867454570696)) (node (node (lf 47832447049751) (lf 3391773) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 106115557171377) (lf 8265145767599913156766)) (node (node (lf 981871590655615122) (lf 3408193) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685090997) (lf 123157785346106) (lf 12685090997) (lf 12685090997)) (lf 57729796874311) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 3359083) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638710399019) (lf 6376005711) (lf 16040943847))))) (node (node (node (node (node (lf 286739) (lf 16040911055) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 3342701) (lf 1335331) (lf 1335331)) (lf 34638576115755) (lf 6375989319)) (node (node (lf 385055) (lf 140203706269886) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 2031621) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356211759) (lf 1794139)) (node (node (lf 100615582834835) (lf 3211553) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719403) (lf 2031761) (lf 3288719403) (lf 3288719403)) (lf 869299194305118384) (lf 70925010329681)) (node (node (lf 1946378261) (lf 3359043) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930775) (lf 139650460008506) (lf 34638441930775) (lf 34638441930775)) (lf 12101532526851584983048) (lf 57731273269289))) (node (node (node (lf 172037) (lf 16040927409) (lf 172037) (lf 172037)) (node (lf 2751766563) (lf 3391869) (lf 2751766563) (lf 2751766563)) (lf 103366643761306) (lf 53331750395977)) (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 12214919222) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405487) (lf 139103322218715)) (node (node (lf 31338296188951) (lf 3424553) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040452267) (lf 16644243480) (lf 16040452267) (lf 16040452267)) (lf 1613893) (lf 123709622460577)) (node (node (lf 1302559) (lf 3260747) (lf 1302559) (lf 1302559)) (node (lf 101167352037526) (lf 138551887888456) (lf 101167352037526) (lf 101167352037526)) (lf 8560262142083443769480) (lf 61030211084331))) (node (node (node (lf 1122313) (lf 2072757) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 57349) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311901) (lf 22817570836)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 15704580202) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548590) (lf 53332690001951)) (node (node (lf 119307817394313) (lf 3375413) (lf 119307817394313) (lf 119307817394313)) (node (lf 11879686313) (lf 100067638165556) (lf 11879686313) (lf 11879686313)) (lf 56629748359235) (lf 7315677253)) (node (node (lf 10671579287) (lf 3490135) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719541) (lf 128657893703776) (lf 106115288719541) (lf 106115288719541)) (lf 120410416439491) (lf 129758144315562))) (node (node (node (lf 630813) (lf 16980353213) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 12482723845) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 122060220711062)) (node (node (lf 810733704834072708) (lf 3375385) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009381) (lf 12483436602) (lf 4094009381) (lf 4094009381)) (lf 96718788228421268288241712) (lf 140202833862871)) (node (node (lf 87421711769747) (lf 3440955) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638579221) (lf 119858981978166) (lf 31339638579221) (lf 31339638579221)) (lf 127008023060679) (lf 13208364209916567371814)) (node (node (lf 87046200935750735069642768) (lf 3424613) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288604825) (lf 15906480331) (lf 16980484269)))) (node (node (node (node (lf 1204357) (lf 140203773485287) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 3482023) (lf 6644080675) (lf 6644080675)) (lf 11584834534455804051498) (lf 14027448519)) (node (node (lf 1302673) (lf 70927023841345) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 17046683653) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956063) (lf 190221619118106)) (node (node (lf 118209782161559) (lf 3424547) (lf 118209782161559) (lf 118209782161559)) (node (lf 3154468903) (lf 17046839422) (lf 3154468903) (lf 3154468903)) (lf 869298094524989600) (lf 12987084341976450596896)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (node (lf 30239992635415) (lf 123158187999296) (lf 30239992635415) (lf 30239992635415)) (lf 119311039013063) (lf 15638257865))) (node (node (node (lf 1220741) (lf 15906513073) (lf 1220741) (lf 1220741)) (node (lf 3020234789) (lf 3506557) (lf 3020234789) (lf 3020234789)) (lf 35738222026797) (lf 14027448525)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 32438747504683) (lf 12886007872) (lf 32438747504683) (lf 32438747504683)) (lf 106115691372703) (lf 139103322218701)) (node (node (lf 10330428896601853558792) (lf 3162411) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781505959783715651750) (lf 100066832859176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 565315) (lf 1013431976714698912)) (node (node (lf 6375612447) (lf 3244369) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 126458199326806) (lf 35737953558581) (lf 35737953558581)) (lf 58829174300739) (lf 61030076801067))) (node (node (node (lf 79791760605864921497911300) (lf 16711884985) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 139269) (lf 56628540153895) (lf 56628540153895)) (lf 95509714830349899919622172) (lf 188022797295638)) (node (node (lf 1677893651) (lf 3211535) (lf 1677893651) (lf 1677893651)) (node (lf 837765199746654370) (lf 16912539772) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371806279240076607646) (lf 69825364451415)) (node (node (lf 7969822190145161576596) (lf 3506485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 47834057990211) (lf 7315431461)) (node (node (lf 14966579351) (lf 3440987) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719529) (lf 128658296356966) (lf 106115288719529) (lf 106115288719529)) (lf 981897982156300482) (lf 7315742797))) (node (node (node (lf 1417361) (lf 70927023726655) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 13422362629) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971869) (lf 136903762043081)) (node (node (lf 47830433718291) (lf 3490073) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686315) (lf 13422960712) (lf 11879686315) (lf 11879686315)) (lf 96718788228420168508112928) (lf 122610245099727)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286613) (lf 16644489270) (lf 33538930286613) (lf 33538930286613)) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 106113677910169) (lf 3359079) (lf 106113677910169) (lf 106113677910169)) (lf 7084382990303170461848) (lf 14832738501) (lf 61030076833871)))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 3473779) (lf 6644129827) (lf 6644129827)) (lf 11584834533905444192282) (lf 14966972619)) (node (node (lf 1433735) (lf 1729453183732547648) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 1187975) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705583) (lf 121510733373595)) (node (node (lf 118209782210711) (lf 3227941) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468967) (lf 102264782405656) (lf 7449468967) (lf 7449468967)) (lf 6644342851) (lf 123710025212113)) (node (node (lf 12684861595) (lf 3408201) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 138551351017536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 128107132035269) (lf 128108608430249))) (node (node (node (lf 73735) (lf 1071986469257216176) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 3408255) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 14027432137)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 14362402902) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309487) (lf 1135030266232406172)) (node (node (lf 119307280507029) (lf 3309867) (lf 119307280507029) (lf 119307280507029)) (node (lf 11215841098488869093392) (lf 117659019165736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 630853) (lf 876643)) (node (node (lf 4228112407) (lf 3424597) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558553) (lf 139652339056726) (lf 35737953558553) (lf 35737953558553)) (lf 12175328513094859710530) (lf 13355938164155175485482))) (node (node (node (lf 7379454313395251101828) (lf 70926889492541) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540203047) (lf 10200743941) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472891) (lf 122610110881991)) (node (node (lf 3556974613) (lf 3326223) (lf 3556974613) (lf 3556974613)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 70922862583869) (lf 69825364418639)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (lf 98530627489893313900199942) (lf 1603340847549022244)) (node (node (lf 35736342749209) (lf 3342687) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297257) (lf 16644915306) (lf 136901614297257) (lf 136901614297257)) (lf 5167996997) (lf 8389500973))) (node (node (node (lf 1679493) (lf 1720445434923434046) (lf 1679493) (lf 1679493)) (node (lf 8486322021408760414342) (lf 14630469637) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808194401632412) (lf 123709622395033)) (node (node (lf 30238650327059) (lf 3244315) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 106115691389105) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 3309887) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 109963645616186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8486466157489704943750) (lf 130857454854310)) (node (node (lf 123705863938201) (lf 3506535) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405299277976) (lf 1695823) (lf 69826438291535)))) (node (node (node (node (lf 1597603) (lf 16040960233) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 16040845519)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 11275395112) (lf 128105521225897) (lf 128105521225897)) (lf 96111964126363120197550110) (lf 122060556427418)) (node (node (lf 1253401) (lf 3260711) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 13356277955) (lf 123710025113761)) (node (node (lf 14832378013) (lf 3539273) (lf 14832378013) (lf 14832378013)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (lf 8560262142083443769540) (lf 136904835670185))) (node (node (node (lf 1122439) (lf 811059) (lf 1122439) (lf 1122439)) (node (lf 810740302977712260) (lf 3539327) (lf 810740302977712260) (lf 810740302977712260)) (lf 35738221977645) (lf 2785348)) (node (node (lf 3422740499) (lf 3227913) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 15033491552) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783081) (lf 128654135607336) (lf 106114751783081) (lf 106114751783081)) (lf 112163408068740) (lf 6913024067)) (node (node (lf 10805829787) (lf 3359063) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 16644784218) (lf 31339638497305) (lf 31339638497305)) (lf 129206509478091) (lf 131407411765419))) (node (node (node (lf 237573) (lf 208915598770236) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 12080021509) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021037) (lf 122060287959238)) (node (node (lf 99516071190675) (lf 3162391) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 12080783412) (lf 7315234859) (lf 7315234859)) (lf 70922862583841) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3178809) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 102266795671606) (lf 3959840787) (lf 3959840787)) (lf 118210990497987) (lf 61029942616103)) (node (node (lf 53328528777241) (lf 3490145) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184565) (lf 17047683198) (lf 136902151184565) (lf 136902151184565)) (lf 7315497029) (lf 15906726061))) (node (node (node (lf 918828892453732484) (lf 140203773386943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 15435874309) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244535) (lf 1008925627905540248)) (node (node (lf 84022336846697872777953286) (lf 3440925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906218149) (lf 15436226662) (lf 15906218149) (lf 15906218149)) (lf 106115557171361) (lf 9371954918371161129118)) (node (node (lf 981886983952629915) (lf 3440961) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (lf 44535120437257) (lf 130857387475110)) (node (node (lf 8264866511433774596240) (lf 3391851) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399003) (lf 7449747535) (lf 17114718443))))))
set_option maxRecDepth 524288 in
private def p2457643 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32861e483a6993f190c64ec8b51375326e3218c9993d2283c4dc4c9786ee26ec64ac9e1129d324e51489b4991f30cc4a64c83946a28ca63ac34b05452676378866693230d2c154491d8a961d92270c7350ea901861228127036203ac03084e101ea298c54389910bee091463d8a5f03aa017c5278029004e0004523891d14ce058447a83a70756227c1e9847d0976233c5358a8f011a078c18b8a7b133a28cc45c894706f6110c639499d90fa21dc35c86cf111e29dc54586a70c6a1cba48ecc7b14be26741a889471172258c6378a6b085a2472637c3d3074d264663d8a5f191e31bc5358a67085a26741a889471172258c48ec40f08fa0eaa271ca1d123913862708061048a049c0d880eb00be293c0008a4714e62a1c2718a63020631ec47088e311ca297c44f88a3114e23d4468891f02c20d4464589471172258c4c8808d062a103c21c8c7390862a2a4c8c003148e022c3c2825c89c70914543824f18e629fa270c061048a049c0d880eb00be293c0148027004a0004523899101ea298c5438c7b14be13841468923124a22e44578a3312922674533816118de23d41d383ab0bee227c1e9847d0976233c5358a8f011a0c5c1bd84e310ed267663d8c8b14bd13861228a6318ea0c2463d8a5f00be293c0008a4709c20234467889f11ea05841a8899d190632462078c8d9172258a270c5f718de13845334c6f991a0eaa270c5f7191e29ac27084dd18f6297c1a88c83146a31ba647ca5114920f4c1d484af095a0282646ca51149212e425b80a099031e3c402877c932301841228127036203ac02f8029004a0004523899114c6040c470889f11ea05845438c7b14be322c4a488af124a32041464c8b86a23226014802706ed32061228c7b14be0d444ce8c83117231bc63ac47d09ba0ea41e98a6a933b0cc40ea899c98df0cc40ea8963081e267621584e114d60f4c287499194e6091409381b1149e00ac0128005148e0e3c127824b14fe2a1c63a8a6f133a22bc4cb8990933b00a40138949080b0ddc63b43718b0e0a0645a899c80c3091418780610502093c3c28a63036231bc202840d024e03ac1b8491b8aaa192c3058764850301840d8830f18de1014206840b048a049c075805f149e000c0008a4714fe0a04531825d1236247448f889f1146229c47a88d111ca058c04681030d9a0dc43c087770ef61fac4028543151e192c63fc87d18fb270c50f8a3886e300a40138025051a2494457894906e10a0653f8245024e03d45398281150e31ce63a878914dd24ae2b3877a850329cc53f8a4f005600a40128005148e0a3449588b5133a0a04537899198e6161c046855b11a224d650e8990850331d4543406183620c3c6378405081a091409380eb00c2017c52780030002291c140893502c631f45318c7f14e6320464188b9137e2844642808d119e227c49882bb190f1cf44204c858d9a15543254c838052009c4a3837186e2297c63d8a869903298c1878245149e00a40138003148e29fc12e891d1146234404686cd150e31ec52f8371128e252445c88af137e265c64087930c96150c3bd4c7f94c60c3c12280eb00c2293c01480270006000452386490206238447188e5113e228c453893111a2247c15d808d04ba1cf43f78a8718f6297c1b88947129222e445789ef132e31fc640cc7314dd31fe33786630a861d9263ec1b1061e0a04122812701ea093c5438a7314fe31bc202840d149e00ac0148027004a00145238c7514de31fc04688d1114626442ad8c7d0b0d31fe014802718e631f64cb88af12920dc463bc84514bd31ce015802518ed24d6140830f00c2293c0018a4711ea23e444f88a7119e238448d8935011a0aec6398c7998f2297a63dc3cd074d31e64228a8698e70914093802b0052009c0128371128e252445c88af13de265c63980f5049e29cc53f8a8718ea29bc63bc5870bf6162a63ac5670f261dea639c0030002291c081825d18e3155439e87ef0ec931be030805f000600040b082b918db23e4635ca0b126931a61a8843906e5319e1a783b1049e0ddc3b48c65928e318e51a89ee98c314d43aa4c5f8e6a1d4a62ec3070571314630e8c5098b70b343e44c598ffa1f2262bc7370f9a1ec262ac7370f9a313c3d88c53944a27f651a89fc98a30cb40504c4f8886223c42d4c4d8e6e1eda625c2bd084931264058880988f03f407d8c3e988b2c8406b8b5298870e443b38c4192b227d650789f4987f095412b8bed97da003261ec169084530ee25f86fb111530e60bc869e986f12a42114c358a5e1d42619c8b313d130c61188b3a985f03d41c94c2d8a6a18fa615c24f072130a6590867b173d309e3278641184b305c4df4c238be61f02610c87f0845307e457894906e930763ff8882983722740064c19915e26d43204c17917226ca602c00d0466301260ac6ab00fd304e25e842898231f0c3e483010bce01fa607c3290441303646788c380d6227c461489991320032605c5cd0f8d302606c8c07801a3016035889914422302601ca3512a52ffe5ff88cc98031f9c03f4bff944226aa5fec8b90a9a27bc3b247e38fc61f8403f4bfb8dea1a6a5fcc45108452fde24a887697eb110c42d4bf38ace197a5f8c535173d2fbe2ae85c70a492fb6046889d1446233a5f5c8cf01192fa64588a2a97cf14843e04be58a861da25f1c10f0cc5) (ReplayFast.packedGroup 6 0x211452f8cc3180229ac0758029004e210c65d8a8b137622d44a7837718d20d3c5338c7314c530066618cd70052009c4218c0099af214c66b867914f5330e1ec8a63069e00a40138cc29a671ffc4404cd790862a2c449884319ae2a2a698ccb710e934be3628d2a99af110c66b4c019516110c6008c8f06f534b651a89e299af00a40138cd69a57122c43c4d278d8a017c68fcc7d0c95346e50f89c29a1f309432549e9946a26fa459ccbb137222cc4f48c0099e319e453d8cbb182e017a665cc6313c530063c0878d09c229fa000c001150d25d6046849f11a6282c4ba496d944625b24ebc54d0ec9237e46f8a21120925ae2fe896a92c70f6c664406187b6018246bc3db199522be4eb88ad811a22b446b400181d6000445780f514c630041d68d0f14d631cc5338cf11172258c4228a5f10860d441d28a8b08fa331e21c8410998327bc51a8994980322bc07a80eb1801328e35d868a9803298c4228a5f198229ac1e98c7314ce0d446514a51871e0dea457ca7301d622bc528866f14de211465d8a5f13720ecc1df88b314c6296c4f48cc714fe1e0c2704a51875a29446008a62936b26d451489da915f29cc68d866b14f600a401380251a3e29ac4228843109e32ec52f8a8b136a26ec45788b511d2253c09984051a4e0dea694c34f14bd349e63481d508560d3c5338509094a298a68dca7301d600a40138cc114d6211468d8a5f14c60d3c6614d258856108a660c029004e3302691c7f710e934862a186669a3f00ac013802503c604cc47488af136a191a68ec179085124b645b892c9a370f4c5284927943e249a68ccc8313c5335e1bd8c7799c22172600c3b318ed00060008a8689c300ac01484e091471f9441e40058fca3002001c4b119590006001800501ea298c075800108fa337c52f88a319ae29aa670cbe91295228e23e8157077a228c21583ff19c134366868cba9a2f2fa44db400181d606c4001800501ea298c00083ad1a1e29ac6398a6719e222e4508884514be0efc1a88a5b074e09a453f87351081291e39a876492931cd43b4400182ae009c012813311d222bc4a4884514be228c2158001148e2a3a000c025004e04cc4228a5f114623a445789490052000453583d318e6299c201837698e712941d24a4f84d21dda523c8b114ce100c20248b18976108a000c025004e04cc47388b9146623ac458897f0002223c6394001800213b202fc6c510f1000602f8a4f0002291c43c88770dae1b3c18688ce9a2b1be463cc819110123d62b38774800b017c0d88001148e31e41c2810311c2227c47a8161000603ac543800508fa0ffc66f8a5f11460eb41d24d1390ea322e64189d8914700a4013802502660dec031cd0511d10016543805f036200045238c79070a040c470889f11ea058c0b088e3114623444d18a73000603ac015802719160eb46878a6b14a219ac53d8647136626d445c88af139628cc4ed800519722a3a002c063149e001452386bf0d121c2c2fc808d0b6e1fd443e4a5194a229243308663074e0e940e8861b1a230ca40504d0f877a31da686c9bb10ba22d45174c17982e28ca645c027004a04cc47488af1292322c63b4d0b895e0e92684cd0512f931e663c8a629a0f1c444b5c5ff10e9113e4b5844e9a0b28a44a44d038cd21982680c6dd0cc110160148027080933be641887698f3000c67783b318f133fe4cb89e59452279267ecc03124523be4f088ee86e30dc451e4cfb8fda1db267cc953146a25ea479ca2111e533be013802519de04ca67bc1d1099933d6335866099e721e4305887699df23a445789b51975339e3738884919f02340b188cf198b288c47a4003836203ac093800301ea339c5358a63198a29ec677847d09622a3c3628a8710862a2c4468879146622e4678c9b3197533be5358a6319ae2a1a662c05f149e000438281e9120a226c4798161198a2a1a676c64b0c1221d2675c8b9146621e222ec45d084533a61eb83a499cf049c0148027150e33064218a8b108a297c660844306f5339631a883899c71bac6244ce18846299a66fc3cd07493376219885c99b725341448929916624a266cc841128e28d45084cd58dde172c3514ca988ae108a001c00308fa03ac5438ca914d633545318cd787a60e9266ac127071a328a669c3e9199132a653980eb03c629ec6698ca9151d334e0d8805f0002291c242848b02c2040c47a8a2311c133464028882999f15b43334ccd879e0e92665c34b0a0933261a5850c944f28a45134cb79906251a001ca870006049c0d8805f0002291c65b810311c2227c47a8cc502c1331e1eb8cbc998b00a4013884514be0d44661c3771983253c45a89bb197532fe1e98cb8997b09a41d34cbb8056009c3214cb989620e9265bcc770052009c1a78377072232d66018946996712ac5fc4cb1915e27c2654c66b195132be35c8660995b0f1c1d24cab8c761cc2654c6e70cc1329e379866680c30d2c287400381d6018400180f514c6296c1228a8712a30f5c1d348a78b9a1a8a1c7c8b712a1000e0308a5b048a049c0d880eb00be000c0008a47114e049c1c78ca3150d32961f48990994700ac0148027108a297c650c377193e253a637c8051101247e234807e914f298c08188e111ca227c45388f5123e058412c8315061e328452f8351150e322c4a388b912c6103c2168c6f14d5)) (q (ReplayFast.packedGroup 6 0x1c146ba4e8780da01c435b4e218e6a1e147104e859456266650f89989d0706343864e818e7a1fb47084e7f9456255c1c9495d930a257273ec9f50ec939ee23e88769cf300740638de49cef00742b681190ccd39d63f587c29ce70f9c2824e718a9a39be32587651cdb27d44e24e6b816602c43f587ed10721f6c5814e699c1221d2733c8591ccb28ac50f89c30c95398e05980b10f961f3441b87fd1605398613187769cbf11f41d14c95888621724ddc9bb192a0dd272ec48510ed396e3fe8d729cb303d41db8dfb09162b9c1c94e578e6e1d4a72ac393188e0e42468c8d10119394e07a854d0ca1394635d8dfa9c9f1fac41c4e4d99161c324efc9e113bd392e00e81791bc9392662987b29c7f38fc3864e4787a61432722c42b10b9390e21c885c9c8312ec4414e3f93d2276271ecb030ffe20e271dc21f05a1372639a8dc89c73318c5124e3790ba08c471aca31071e0dca719ccd710b938c642c8e2f99ae21d2716c70d10ba38ae51389da9c5302bc056810f07b2054a713c73d0ec938961a783729be7150c6f94e2389aa1c32696c23118bd254e69689529c4308c43aa4e1f816602c470ec78d1075386e3f588749c3318fc63189b29c2f02cc05685670f2619bc2d34e1583c61c32709c0d706ed384612787668e2b36c438a4e0f869e383612788410ece32c66588a129c1728e44abca1f12ad382651c8e07943e27ca702c23106e6323c6304e03947a380664e863e9bef1ff43e04c27821e0f440a948b5821e054a38ac71500e201b435b86dd0d691c56049808f116a1c5438048b580e201b445a86b70dc21ad245ac8b51bee35ca573c9c713c2256a54bc9c11452284a519c54d0a6a26fe3258c250c7d22e605980ad01262a5c0388a550aee14fc2d147158e2a22d65838af3015a2b9c05788b502a62b5c35c80b100e201bc036884510862b7c58586b70d6a035c3708641161e26cc45c89bf146637ec57183a508fa21e44478aeb0a1e31cc23c48b595ce2bcc35c80af015a0eb44228adf116a2b5c0a683ed07d6032c56d8aeb184e36766ce894e9a1f343c32048b5908a2b7c1d680d70c8226cc4dd88b9116a26fc4a78dfb15c60f4c1eb8aeb15b6309e4218b0b088608c41bd4ae7960e1ae46ff8adf01d62bcc5738ad701ae309a573cadf015e02b40368a5515ce041c1ec80e702a92b9e0758af3015e02b40478a9715c604741a7801b0186031c0aa83ad07da0fac56d8aeb15ce256c45a89c70c9d2b9e048806f072a0e4c127847d091611fc57f8b0f15ce220c214880f05a137fe4228b069bfb30943274dfb81ea193a6fcc9b301ea22e44df864e9bdf37bc1ba4df7816602c43ff87db107137d63f588369be71fac3b24df1816202b41eb8d889bdf27a44a34d2f912234ba6f6c1d90e2137ae137877e9bd309bc3bd4de78fd620ea6f2c5d10d45260e51f84e9116f22dc4c14de38ba21a826f0c7ed0ec9377e36288749bbb190468b885e9bb7217c5f4cbe913cd376605880ad07ae0aaa6ebc54d0ed137563f687669ba70f1c28745338a661d426e8c7cd10bd373e07a8dcd88fe0e4a6e5c7cd10b5372612787689b8f1cdc3e785370ea137164a98a3511cd370e1ab884098371fac3ba489d9446227244fc89f0a5e306a6e0c1e1181b30340464dbf81ea19426deccc10b0536ee1a783929b731edc3d985d90b6936de06983749b6b035c3214db3885a13a26b9cd731b63210c5834daf88422b9a460c8c100d536b63c0883c9b57035c3204da98a6a1d426b9c0b1160e212c6b9489b99361d4244cc89b1131369e2a6864a9b4b0f1c1c14da3816235ca6d0c0d71b3f28bc6cecc9d0c81366e06b83749b3314d46cbc7511b2b326431f4d93811a1fec46a89d51419364615982b70d161a240ad815f0b6616b460349a19442268223ac5210bc614fa239c47500f211ca6c7c7350e6e2f443fe8bd69b1b10ac2874d8b879e362613482a8923f11ac48f4d87901209b43bb4d85879e0e8a69cc56f1a71360e2f9807f0d621fa26c0c56d1afe1dd43338809100e045c0504d7f803e15b43ba877b101209ca6becd7b173e19ac5cd4d7b8cde19d45d64d798bde14fa6bbc809107535d605780b315e62bec33587309ae701bc03880b30fd220f26b8c789175135be1df8049026535b66b58ba10f122cf26b5c7830f0a2cd26b4c6610b1e199a6b3c1c1039a142a60ac6ad1829359630c860d1075358e42f8d61944a284645c8a1110812226259880d1111357e40586331075357625888849ab70f9c6acc1fb02a5355e33b87309aab15943ba4d538c761cca6a8c6e50e51353e2b386629a9b1e3c3bb4d4b8f2220f26a4c34b0a0d351e31d85a69a8b20f419088329a8708e46a0c25f054d34fe2b186629a7b09841d3499b941e266a69dc6e50ac6199269cc8070ee934d63c887769a1b09bc1d34cf1848a0e4265cc49500bd30063e68a8294e70c3427648b3950e300445983ad10a621144218a5f1516000452b867914f634d45358cbb137622d44a783ad01d629cc4468a8f19e232e45314cf1875a00a4013834f07620de452d842b08720d2c69c8a6694e7000452b867314e619e453d8d3514d60eb40758d0d085610e45338c7314c60e1c1d88cf114b62a3c1a58d398956141a69ac8931a6934de66b88589a6b110c6864cd799062892661cccb0ed13006543800114ae) (ReplayFast.packedGroup 6 0x25c0104095812a0082022c0450041010e0218020807f00fc0104035806a00824bcca490041026604c802080830104010406b92f201aa006c979001923ee4bc88fa811b275404648a993aa22a2485c9d51215231e50588c69157282c45548a5941622924c6ca0b134d23fe50e88fe914328744504917943a245a471ca1d11c5236e50e88da917f287445f436194460d824c5ca23134524c65118930922b288c48a4901944224024b9ca2112e524be510892e9273287c49c490d943e243210cca1f043126265148eb6921f28a44874191945206424c3ca29139925965148964920728d448148d5946a23524c2ca35139523f64c288fc837b26140de48d3930a234a4b4c98512d123c64c288f0928b27844e8494393c2271a28eca0f0a390bb650782ec9083286c42049419432210249cca151081244650b88408a3b263428e490f93121472486c98b0a39240e4c3851c86c3250c1b0490192820d8247fc94506c10bb649c82ec8433243c10c48fd9222086246ac90d043106f648181bc832323f40c848d392020642465c8ff0321023646a808c918f234c046406b919601aa462c8c500d522ae463806a801b22ac00648a991520032452c8a500192286450800c9ebf1cdc7534e058f12381274cc7351d3136663c18d989b0300646c04d7f803235fa623c039188d30fe01d8c3e9d9f01147674e77803239da67dc73d19f53c261f68f089d9b01147664efb87da3bea761c3d11d8534b63c28d2c820300e4080433981520ce219bc0a9066d079605381e483d3029c0f441e7814e079a11ac0290469040e01c810281ff00e407f425b8076096a12cc03b04b1097601d825c8aaf00f42ab455b807a156a2acc03d0ab10136012804c80970094025462b815618aa314c0ab0c51013e012804e81b7009c06d4f0585e23c1275fc0b31d7d38a63398e289be31e546f84d79806635e22bbc0450aed15c602285708aeb01142ba4573808a15ca29ec0330a79015e01f80568c7b02cc31e40e5805e0392073c02f01cd0d36058834c83fb02bc0fe4203815e080a029c03f00a50816057820480ab00fc02a4c5d85b231720ffc0af03fd31460228c508233010408c411b8082046a13cc04304f109ce0218272823b010408e40e9805e03a2121c03104850806057820084ef010c13b427b808609ea13ac04304e914fe019853e8a7700cc29d454180661502120c031048108f6018823c847f00c411f4eeb815e3baa783c02f1e0d3a6e2f18e9a88eb00cc23a4f5d8cd6197a7adc1e3077a13a27acc1a50d6e3d5e03e847a9eab01440a94f538b961a6a7a8c56f0efd321e397872903f61a0a509ca291426321a7a7c5cb0f813d360fa850e9e97187c308883a9e9320d4309883c9e8f172c40887c09e8b01442d34f438b9618827a0c3b3185d280e5078a029e7f159c3334f3d893621da79dc05102a93ce60bb84229e6f0dcc4a5ca1f129527fe51489fe9e6b0a3c3bb4f3383261422798c1cb08453cbe31c872e9e5b1f743ef807e9e570b1421048cd919a0232794c5bf0f813c9e17a82d09e4b1b844424f238d722212713c54d1c4d3c86225885c9e3f0c6418b83909e3b127478dc6cb10f13c66069844b06e9232603589d511913c5e367864a9e2b1c9c41e45ed906a17b441d4f13838a1432788ca2713813c3e2a1865e9e1b07e4285489d913a0032785c2cb0841270e50f89c30c9d3c263cf867b10a53c1e062819501cd3c1610e82409e0701440a54f01843e108277fc7eb1dfb150c3ba4efb80a219ec0a94ef980a216a277bc77b048a0e5277ac2550e821d9a779c79f0cde214a778c7ed10e92ffe3148bff01193bbe16684209ddb157c3314eeb837e064c0ff4ee983e605dc0e94ee78326108a772c63b10753b8e31985a29dc328e443a4edf848a03ac1d44edd885210840cb8c109db709a41d149f3943e27cc3b34ed986ae12542084ed797ee21dc76ac48516c1132613783aa898f132404d84c69d0728ac4ee8e8310b93b4e24e8ed18db221e2767c5710c1e187441b4ecd89723142765c32705a13b2635786b100fd3b1e36187110bf6192a238c07b00fa11c2762c1d109953b0e257810b07493b065c0843317253afe2f6863c9d7b224c64a4d998e6a366275dc3b51d730d5c23f83909d6f284c4204eb58a6a2e72621c73d188533fe67f85869a23010c6884eb3901a12f44414eb18682203441d4eaf84623ab629a8de69d57130c4424ea986a20d3c5af4ea78a6a3a9642087511866285a751c4c30df6221274ec2311d3a34b2750cacb01413a7e0e686669b871cd439b8bce952f370c54b8dfa996315343c1884119621d92466ca2111993a7664783729d3714842e84e998eca332c3a84e9790822a5c3254a099442282274ac08d01fe234c50588e49d270d441b94de78c7e32643aa4d7589760eaa6b9cc41072127be3e6885880db35d46b98aff0e2a01b403888430d6e1cd44228adf016602c40578731109619e433a8ad715de035c2a687830c8226cc51a89ef1bce1d92748c7fd0ee935ce6b9878d016602c43fe883a936f287c4db4e8f901e2202743cc990ea135ce6b988430e2a02cc057806d00e23a1a746cbe90ea5279e50f89e69aeb2c1c4218d749d17160c67f875091d7287c4754e7d9cfa28ea744c5230d453a1e39886b69cff0d3c64a83af1cfd35d658387151d0e))) (q (q (ReplayFast.packedGroup 6 0x3f8c8118351191228fc45b8a3712ca1214216902509ce10442078e9306ea0ccc10580d102c62b2447b88f9114231ac3a182ba9c532b8c56b8e2915e540de29a875898db058c63682baa06b0fac1e98b14a067035c818c5350c8d40be1228dd4a05b06c41c9502b9f823e9438650298cde16a23a1c7431271342606b8f5b1a120dd2813c2c30f85409621681db09d1408e1a88437204303641ba501f838a142a80ec019002a010a80dcf1f1b254066024858a9ff308c439a8d2d0ff23fe280bc863182a1f043e186970b96173417782bf05862a8c00a8d67019140561188758919f0c4c467500b8c2e3a6a46fc8df200b2d6c4218b58a00718fc29a8b4c9f1b26ac31448df91be2f2446f8f8c9fff25a451f48df91be2f847cbc84317bd3dc61188f9691bf237c7b88ffe9fc70d447f14f719ee22f045ee86bf200621e4569847d090a402c5b88b9716520f4c7f250038d7e2a2c5668351147228dc51e89b71272261c4ef90029ee340147b886bf2021404e65a8a789ee33dc4808c843177d3dc643c848508fa0fe44218f71172a402c807cb27201b043c1e883a4a0170d441df80d71b5626cc4de8985071e1a2c1ff8374a01326dc31f5007877e325e06b8c971b5540161a88a39146e28f44db898713be210c5438ac9177e1afc49c90039b561a2c344815b02be057428d8cb70e6e1cec44e800d120e26a40f2870f0baa17e42db50018f1231827ffcb4310862d027fec10f029d3fee06b8b109ff31d545f585df11853fde3ec8ff580d6281a7f9cafd158230327f8c61b1d861bfa7f7c57b0e113fb608786609fd709341248bec9fd3188c3844fe78c4e1c227f2c10f07493f8e21a8fe1845a0dca7efc9b50c7d3f764b389cf1b22103a7edc6230b053f6663e88749faf0d5c1da83909fab12541c94fd38e7a1fb44c48fd1946e21d27e7c61d0ae13f36307863c9f97126424b8c0c9f930d5c7d142ed845e10bc19a82b305d93f1e07583a49f8b057c6034fc3941a1fea7e0c0ab014e1c427dfc78d0ee93ef65c28fa990862e0a7ccc7350e6e2dfc4078b8091bf237c7cc8bbf17921aec5d94f999f363e3435d8f9895ef2bdc00c8015002e269a46fcfa917662f245ac8bbf11be2d027ddc94714f13ea67cd8fa91f313ee64ae83909f631cd439b8bbb101e2ef27d4cf8d1f62237c7d44fb786a226227dac98513fa36443d94fb3914223da176c7d105d93ec64218b5a9f5f1cd439d8f9e9f5b125c74a4fab91c623427d4c84316853e9e5698fa3931228da7c6c8431795237e1a88fa31382276c325864f0e121c342fd88b303563e341d883bb077e237c34589cf136e3e7449c48df8356056c0af81e511be03fa7c6c0ab0bf600f41188fa70e721cec7ce89b3137a26141c7868b0d123a4c0ad815f0baa3e327cec73b0e721cd401e863f0c8214d40688f9c9f4f02ac11883511272250442089cf193a0e3c34586890c8229e4749815b0baa035c21a8fa583ca22ac4844fa386a2324c6828987131232ec31f864114f21a2c34487350e721cec39b85350a6e036406b80d102ba3e7c32589e913b21c2438685f91f4307942db898d12113e7e01e86011f3b156400689929f37210c5da4f9990862f027cbc351192634144c483771d261ce439d80d901a210d444c88c11f2b14dc31f4f938b6e22844d24f918e6a26227c7cb510d762d3a7c3c7391f0d3e3621a8c069f1724140f24f89936e273a65bc48514f232dc43c4f878e762fb253cc42d14f13e167c28f8717721b3c5d64f878d7e1b145d54f85979a2edc35d8bc29f070d5c1c84f818c22186c2d34f7f88fe10cc2734f7d859a3b722cac5950b3220da7bdc7cd16d93de60e5817c9eef07140ff4f75864e0cac1104f7384da1dfa7b8cb6f17062b4c5ef4f6f859a3cb43e14f6d9e5a1f027b5c09f0c2e1f2452682ce9ed31e3c3ba4f67808a01043314f658c3615da6eac73d1ba933e676a8cf89ec7121424a8b609dab21e45698ed49d6f3adc7b0c7cd17b53c160e5817a9d6f32a45ed4e9d9b8637263e6875099f32dd46958b5e99531cdc3a84ad3892a21e2567cb4517aa37245b94acb81361c02563c099012a1c02561c1cf02352afe0e7811c80af02b402b4abb95762cbc1db8b1095770f041da8b14956f006c19182cf00de0052559ca95168d2abe08a83a495570bbc3e14aa780f605ea551c04500861dfa54fcb1315370f645a34a95846231a253cc351077608c41b94a5588fe0ed42734a4d8f820bd43e44a4999f2139a51ac22f18bd28a63c28e9c944722346ef402194ea008250eca6d1439286e5328a1a94332a3450c4a1794fa285a50aca891429283e5488a0e94172a1450549e194e227824eaca6113a9274652c89d0939b2a044e649cb94ba272a4e3ca69138d269e53c89a69443129465440a194aa02824d1ca53134500fe016803e806b292c01a4979804625e250fc0311e09015e016805680a700b40294055805a0152026c0a50099012e052804a809f0294027404d806e0132025c0370095013e01b804e8143293405040198032028200bc0170141005600a80a080432adc0104a1d955e008250dcaa7004128665678020942f2afc0104a1595960082507cad30041282e563802093c32acc01049d5954600824e8ca9b00412736561802093972a7c01049c7955600824d3cabb0041268e54a8020812f) (ReplayFast.packedGroup 6 0x33b281cc6090c95347e36b8d1f1a45341e2428497092a126421c8e431456289451789b71296320c4ef8d0720722a7456c9005119a257c6d583c4a0732a7452d8ad9092e12641a88e9320460dd40688c83045608cc81c4d079c8628bc4ef8a25190628ac4a58485092e12641a884391a0e08c41bc80d114d62ab4574900520d541a63cc8852a0ab1f5c3ea8c069a0f419c1df83ad1c8628bc4ef8a25190628ac4a589b7092e12641a88439197640146838ad515322fac118837901a241a2683ca25190628bc4ef90051456346c4a58497092a12641a8823106f2034482a86c50c9e3f0401c8d06a0ab38a45159055156a2bc4835cbeb20d3401c49c50559456279c51286732096214c5528ae10f0241545f550679c8628ac832c94b1529418e55a8af12071379656a8a99207132265a08bc9090a125c24a849908fa21541fc8e43144a28bc64189df19120eb41df8ac9160a2e545b78b271bca17fe38688750e1207542ff85090a1a233417c890508f2060c0f24de588fa3792644ce43145e277c5128c831456252c4db849709320d4421c8e9320463f8c6448375044a03445648b0520733eb4802c6c92071022e0459004a0c30d7c44c505f8e6e2d5a82ec0d50265416e1278b46a0b314d42c350578f1e23d2296c0d5019e2304296889ca0ab401c508875506ba227a803c73b0e7222721b7c6c50c9d022e045836f1795237e3f68bc686df210c5e4408b91be022c5a18be106de2ca41188351200d414e05e8102a07f32746164fad919a2344450852d11813dc63bb8a8d843e0b3a1b7cb4316162a2c56683510d0e3dc41d683b107762dc45ee8b9706de412c7618bb504621b14546805f147228dc4a58d1b127225941bc864f0e761ce420880d901a222840d888f702c52a365858a8b151a2c24566835108fa126424b83a3074a03ac32789c11a0a26241bc873b0e6a1ce4068889d17a640fc5f54d0789323eb21b7cb431ee22f741d88b7107762e5c1d68b0b15162c24566842b086e10d41b7904b176a341c828c05f147241364db8640a07f09c47cbc26f0bee4072683c6c508fa126424b8509074a0754075864f1382250c4f48c93147a276468390249ee32d0c1a88bdd1ee22e5c2428a79128e3414641805f10f22ed435c86730cc232bc0878b709ee32d0c5ee83eb16162a2c5848acd06a23e5c81f8bb50ce6412c5b88f71195f255451b839310f203ac657503fa07e017a825c3eb0ce6412c4294f9795162c24566847d092a3e5c5b88bb5074a1b140758f711382193a825cec3021e198433183a5074e1bbc3b884ad002e09d27cbc47d092a3f945b8408b91be022c7cb5047885a3422821cb9908fe2dca820c9bb0c81403e50889e30ea5022e421808b1681189e0878d4e8117189c1d6884307620eec1df8b9520862dbc593904710f228e45838a8901162ecc0878fe5209a12b425787eb074e412c824826f0cce1bbc80e408b90f228e468d89b7150e0d4432789390c96022c80780891f39022e0458f9ca01f28e449c87390e6a26dc5828ac9160e2dbc820900f095a12bc2fb8ea0a09b381c4db810f209a413e6168ba4a09b19c46a7866317a2150c3c28a469a9f19c46a75047960e2a2435c86c51bca2ecc25684af021e199c3308c510ce22e948238a3910ee0e9c824904b97a209d43f68017043e2f5c2e587c8a09309bc2b7901ca08f26dc6165043964e2c1c5448b6f06a20fe423e8de5208221d43f58ec3074a0e8c075810f020e2ecc32789c113121cdc39a8bd717a209bc1388041203a17347b587c110c61a6a820ca391a362dbc5938de51fca2ecc80bcfc70c9d403e45688d11326238c07f80d1206215626f2c6c51fca2eca313c8431bca189c5a04dfd814a02a414646278c4e11f424c8495092e2dbc5838a890462410482188750fd637f469187f317a22f5c3ed87c10b8a247c43486ad182a405c1a480e907a2141a6fec2312082410c43a8b051592233446888e31bfa251c5828ac9011a28341a88a110e6e1cd43fd4dfd96de2c14543835120463f8c1bb900f1182034406b8bb30a6e03fc6fe863ea0872dbc1a886c5176640348038b26a01f0d441bb80d7201d189e118904110f221dc02f86b90d921b2c313894f193a30b45d2894718060d443208bb3160a2b2406880d7164e3eac3388fed16dd189e5d98b0515922a1c1a890231fc60ddc06880d7164e410c4928955132e3eac5b7810f0cc2199c3388543174a14d43c485830c4e230c5f59045861a0c5c1425043960a2b245438f70a0832c145648a87207f3dc451b503d90d21a7c81dc42b02ae1042812c8cd118214dc3234de5908637945ca452d8a5a18fa6f2c843168240ec36286c90d961ae4343902506a2121421688771a1240fc3e58a7914522c9c5d9903d16de251c5e8810f191a199c208856d0ade055c3ed87e51bc940fe1a88485085a342434388431682409443b87eb20761b1436486cb0d7240fc74989471a0a32344be8411081e13a42738157030a0c4c0538331066a2a1c5648b27176640f441c88cd16de2304351810f0ba618346b4863ca07f210c1188b40a07b0d445648b05207a251c6018c8d07263eac05e8410a07b0d44811837501a22b245828fab207a25527d5c3931e3e3eac080503d92ca1044467840ea0771a1c8128879090a2e5281cc96b0e1140965ca8a391296)) (q (ReplayFast.packedGroup 6 0x42668318673168e0d5c657502596a62d643d7885d10b210ac21d843d204a426443c8a39147a26dc4ab89df0e1a414c5a38357072604860908640a0a7297c56e87090bba230c4d6870d03aa33745a583d30a1212b4257909b0bee414a84dcadf002a006400b89d4a1332d4c5968b59204a217421e843b10b21ebc56e8aa114be1b2c364908f168e0d5c1078877147226dc4ab83931f0603b4123824b1f59083e5a986c5169e1b2436587cb15ba2a8452f820f212f2fac3ea88c2a11f2d4c3628b4f0d921b2c66e8b4b10b21f2c42e843d08762b745508a5f07a61f544618beb041e21dc51c89b720cf30b45a690658cde41a2107c7eb0ff21fd45aa8b570f1a083a812cb1310ba10f421d8cdd10b21ebc56e8a5f204a2d3c362805f147228f44db8d1b13be18fc327870d0bbe22ac48481ab03c9409666e8b4b07d62b7c8258673168e214c1ab8caf19261e6480147af95ba2a84596885507f211f424c8495092e12145a38745145628945178a3113ce26dc4758c8313be17fc80288cd1356409438487af00d2414e61686288f5f1c340ef8aa115ba40143d750259542125c24c8add11a2238c2428b4b092a2d1c35c86c5169e3e1c52d8fa1887a03540ef88d320a604b27c3c3d31ee308bc3eb8c2d169a19bc32f88530ace1e0462f8b5494b72a8456e87af97d6297c46187d50a5b2fac46188cd204a14dc067852d200e089c3ab45ff96960f4c56e8aa115be2c4c8258b4f0d8a17fa3a2c485169612545a383d3092e126423e8add1542297c1fc885d10b210ac21d843d0f96142428381d50faa230c5f586c90e1a276464188751a461fac3f98b5516ae1e343e1834906863dc2107c7c1106634e447a87ae80cb022c032820f168a390c51789df144a261451589b717862b445478bcd06a2419c1d883bb077e24e45b98bdf1656423c344868b02b6057c0ae851b0e1a1c240f285f9120a3e843a28898841f01941fc808b10aa083c52d8b3b15b22a7459c90951c8611f424c8497090a28ac5128a2f166626dc64189df0d7e0eb46d585fe94b7083c032808b07620efc52d906516d22f247c38b20a0cb42545b38bbf163e3e1e847906494b7083c1df83b100ca0d440458499092e296c55e8a7b15f22ee45b48bc91642423c7218a2b144a24e44c28c830d121a2c43a860502be3e1a52dc20f077e0eec1d883ad00ca022c24b849908fa0fe442a8a5b1c8628ac5128a2f130a320c4ef90970d7e21d435f89b709320d4449c86890d1618143d6851b02b63e8631f870d0e12176c7d0509795722bd45b38b8d163e17fc847c6b920c63e1252dc49709320d445df8ac9160a1afc7218a2b144a28bc49c89851906277c344868b10ea18143d6851b02b622b446389a9121216dc0f285d50e1d083e0328351011610e484b8b3b15b2296c54e8b390d7e42547218499092e28ac512894b130a320c749837510ea034449c8689041e423a84bd06701153e2e466818b1f15425635f9064a127335c43c50918baa1c22847c6050a362fb2846c1b1017a058a845c7350f0a1d52844c94b12cd421e00b89caa10b005c50a5083945e277c386508197d2216a83fc0b70c9d41de461900517d53b1e1a4883c99131fb45e8490b804e0094000812e8f5f171431e4517821e0542112c0bd0c9d01963438351011610e40328bcd151e2b445868b0f168a390c5158a25145e26dc68d8c8d13be419c1d883bb077e2dcc5ef8b991656412c5db863f0c82341c49c851701b20894208840f042e228447b81630d8e06a43864225844a06ec250c1ad0e19089632080d90c7e145c6838351044a0c4420a816311ee1cec4504225894225dc485808d03ca3b1a032c08b1912089457d8b3b179201943d783b107760efc5b48b8f1642412c5d686d920cb41dc43c47af8f5e21e48328a388f5f0d4421c81b50f5e1042032cbc91676019483f83b107760efc5b48b8f164242041828afb14fa0d4421c87eb0ff20c4c5e2840f0f1a1dd43bb896904de28c442d8ec30f9640743078832a0ff41fc840d07710ed41fe1a884390626103c3d7d06512cd019659d868720ee2af457c843910ee33cc463808d11f224dc7218351145628944a58939191a104420782170f5e0aec032822d02c641ee0688378a0ef28dc6f2ca271c8532466488946844b0d4421c8e43144a32346418411081e21dc43c831320f6390c5128c8310f21b24365887708720d44646840f0626104451789df145626dc51386871976341c1128ad9153a41da112c9b71a0e21e436486cb0d7221dc189805f12961a1c1a8822507620eec1df8de515aa2a6483b4de59c52341c3438de5154a2b8446388f902c608c483ec0d906f1379668386871bca418c5789077918e23e483b50638ce63fb26f2caad20962ad2112c9b71a0e21e436586b910ee0c4c02f894b0d0e0d4474990231fc60dd483e822501ae23dc47c8de520c631ac33982bb195e19843a1810f154a228283dc6c90d961a1c83d507d86a2408c1ba80d102c541ee7218a2b136e2b245828beb198a341c83bc16320db03643204d0781a21902644c08b092a12146448d07167641b41df9076a0f327d4488507796422e3c5b483d306a2390c51589b7127230b439a8b9f178a41d633d879310a541ce39a8e04a0e30dd44a3894f071e3274518885b142241be3a38642a0db419c59d4ced8dae) (ReplayFast.packedGroup 6 0x44861c98c1f983e255288fc42305e610a288ec30f04220ae288dc423084e0c94793511988860eec1189114a22f0e4c87d8489119944564f3894b22271d4c888c83f06e5443e0e281fca21b2bec00b8015142d442e34f86a3034a179403f51098e760d4c49c4c058456301272fc2451cbd441e22487d710b5441639d83531311440e01e88c321f9440621c9040a1ff071c08c50fd8c0e06ec5f550fb87260c541ca50f984d20f5c15340cd819a0d541ba50f788860ef44a589e706f60dcc06980cd107e0d4c3a987550faa1f5c2958c06a1eb005c00c8040a1e707ec0aa50ef834a11e26b7c6d31a4535463fe877680c7018c42a884885b718d46a84063890a12541a8806505b6210c5b88b9700c610ac6b786790cea2ca45d390d181ae428c7cbc94f193a40c26b7c3d310a61e343cc8bd3174e08c429a873521b2422a031c843092a2dc42428b9707a611f41a890ef0a12075406b80630cea2e9c6b788e9192640c2031c0d7077e0f4c4298799174e08c46b7806306ed34c6647908a85b7019416d8d3117ba10ac2428497092a126423e8351150e2a245838ac9160a2dbc5ca891f0d5e18e43f2823121a22c9c33b866d03f60f447618ba51766321c28683a5074614d435c834301d6193c4e089e51a0a2624845907b1f2e2f42868d0a301ae251c4a78c9d1422190c39a8d8f0a6a2f44419878f174934c65ee8485092a11f41a88a89160e2dbc5ca90d1164e0efc06b823106ee251c69888690fb62f5c39b8a109a631c8c28583491d910b6e242849508fa0d440328a89160e2f745ca82db0856247c35786390fca1ca439986b90a0207ec41c8b270fd634c485142db96de2c1c54490d1164e0efc06b82db10c63b24118834906ee142c4a387251422363c41c50f18c721cca16dc71510d200140fc82daa1df2dc45cb90d1165143b61a4883885b7142c41787328417082c16d82ba99df33bc512507ba0f62faa875cd1b0ca143a64b38a39081e1e9c43b4e859d0a4062873ca25130a1a22872c96914613ff61e88ffca1c7190c870cc9d128122be1de8d9a8db722bc36d50df8e6e381286ec5230c2a15c286dc6e90dca407286ccc331221435e01b803b21ab08c41444dfd846237f2868c1fb07a2142238ad0d1015e02cc38a8732a1a707ec3368c26a1a302bc0598730a19f00f401c8650a19b01ac4d8507d86a210dc83e50cb87762e52864c66917e5431e24290c310f143161e083c2a18728dc5138cdca18310f442e50bf93ba3a0c7f388c08243346c4db81210c9d38ae7158858a17b0c3418b828aa17710ec42d50b98ce23fb285bc24f1f0542d63a082490ecd42ce35f8b50a163277c38750af917e2312856c64b213342642c150ab83c21c32854c73517a9242648481e6a14f252c1ba507b846241ec80350a5944e2552851c3bf1b35338667083749cfb1fdc2a58e7d1a4542865138caea13f390c7158708a13327a44ca4745877a1d12847c79311e941ae3378bf29fc726144ec47af877e1ebc7f188c2a0cf121443c50538c2a17427c3cf870d35411e39b8bd69fab056c3454fa58092161a7c3c1cb0d413dc60f28909918e24226dbc2710efd342e2d587c094b709ac1d1496192ca25f2467c35106ea104420780d1036a233a3d7c351086e36da3a2c351208d04a615687c28117126424b8bea80cb0194045812916b914b63eb8a3487ff0d5c7ea43c3890a4272107c879092e126442e88590e12401421d85dd181904a656e8a5f16a604a45a886bf041e28e451b8a3d144e261c4ef885910ba1a2c34482eb0bb210f4201806b127226a428d87a90b6e17e4384420f96a22d4c35f8add1542297c43c88750932125c107885910ba0bac3ea843d07fe230c3458beb130a2764802420f945628944c2868b0d12057c204860520d504a65a98b2d0f5e2d6410783b9168e04a451c8a37147a26dc51389df10ba21643a2908f085610ec21e905282532d6459687af041e0ee45a383c116962d4c1d68add15420f0c5158a2f13ce26dc4ef90050252017c43b8879169e1ae43658d0b1ee2233429689ab00ce03540ef86470e2614d43144129a00a26dc4b0870d025219024b0c499092e26dc4f383b9168e0f045a586b90d8a2d3c7c38a5b0bff035432043c3965a1ebc10783b9168e2d4c5ac8745211e21e2107cb590f5e0eb45a98add14be2cb41e18b47076a083c51c8a37147a26dc68d8a2713be217442c843b087a419c5a786c50c7e193c38685df01fa3e92107c7af165a2d4c1e18b47092a0d5c5898b59075a017c43b8879169e1ae4339866110a603ac1078a2b136e255c1cc824f16aa1e4c801420f90ba216421d843d041d0f0e5898b5915ba297c1c285ff213228dc513885d10b2337421d843d07861f544618960a133017c43c8b4f0d72418a2ffc85507f211f424c8497090a1d145128a2f1906277c2ff502590661f047d0c5e10c791ebe5a98add1542297c5968b590f5e40945158a251462289c4f389b711d6255c64188b700be21dc43c8cf3169e1ae43659099162642745a58fa1168e0d5c1c98f83195e3c7c07682470cde23444508b4d0a5218fa7d0cb53169e1b2c35c8add15422cb41c283d31a1623444718f711f4214b65a986cb165a083c296509d8866078c274452d95ba2a8452f852d1a170f4c3f583050ff22d543c688530eea34e432d8d0b2135)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd48c082450eee2a0283dd1ed0026004400791d314b247a4324867923be0fb44e58a65069e415453683af06c601d4039848b232e286423d888f23ea33cc769907b23c60e4283dca531496110c01189551a0a41ec4c451e38026004400791d314b219248ef83ed13962994127824714a6292c82a8a6d111e122c8fa8cf31da602345068beb10ee110c1a783af005e00b4011839323c603ec0a6889d03aa13a44bf87430ff547d6221848b069e0ebc51c8a3f04ff252c4ab88b706e60e4413f91f0a3e7223c3679093192947b60098011001e474c52c91e90c9219e48ef83ed139629941a7905514da0ebc243833304960e444ab897f23da2a448d591f18886223c27351ed94ca41545368487075e0d3c0098011001e474c52c91e90c9219e48ef83ed1396092c1c8895712fe0ccc017802d23da05348f7c11d157e073444251ed8026004400781d509ca47ae22191aaa3d3004c008800f1429479e1a783af091203f41c95021888240822a4c6d70a92192a6d9c3af08fe36ca8f2c93b066d478e5328649069e415453683af0026004400780eb023a071c1c981cd08fe478621189c6a3bf00bc016800f02a205540e0811ca3a7004c008800f23a628528eec52f1141476e43c8cf30db543f644e90fca3b311ec21151d78886035c1ba894b23ab28ac75e51d394ca0d3c82a8a6d075e004c008800f108628648e8c443239f035c1ba91cb929e32746d55055802600440078a8920aa46aa6fccdab0d9e37e28e2c0d71941464e0978dc507294156008800f00262a2442289d514ca0d3c82a89eb13da32741c791cf13960ec4118837701ae29648b4d18d185a29c282ac011001e004c544884513aa29948b48a5907d646345389055239a2972879c67921e5415629a834f14a6292c01183b104621e246308ca1202a1cec39c80d901a241528c6c3eb0cf641a28b4ca650022003c0099193151221144ea834f231a2a441d980d723962a048e989cb194227843c9916923a21f2c3e68a0b0ffa47143e15169806600b44468a7d0cea45a28e8c34f0766035c11891d106ed474e1f4879522b547464a58a2b10b13386670885aa397472c52e91cf87d247363cd915aa3971cd406b83b3069e08c466c8376a39320248e3c3230eed471616587fd238709cc3bb51c18fe623328dfc8bb01ae01328dec49d072606e443c51bb8faa21628dcc0b902c146de24e80f1072546d635f88790d1611f48d9c1570845464e0098011001e464c50a51b18a8a2fb28d7c6cf12b6250c6fd5193801e004400991932357210c50c51a78e6a3a5a879c3eb21e546860098011001e19e433a89d114e214d4894519394d2463453291a1234e464c53051a7802600440078a15234e10e4548849506ae004c008800f235619ac33c8a7513a246b607a80d7224146ae8d38a91092a0d5c8d580130022003c1f489cb07d627448d38357109a2a544a38c0307260e4407580f5048a093c0108a810cc234e43bb86e9101202828d5c4392353452c42950f3805e00b487951a7805e00b41d683b314b22a248d2c67921e546868c68a9114d229940098011001e464c4ea800f0026004424a8a7d111a42544d3843910aa390c24a835700e601dc5128c83191a2b4c20886b902ae1adc34f51938026004400788451429463653280130022003c8c69193232e468423e84ab096612d405086f5134e003c0088013143229a41ab86b914a6292c0118f6b150a2a2442289d508721cdc8d1c9391fb946868c68882a33f14542da519d9c8a108a8cdc95d072946661a1850aa32f004c008800f232b210c50a5193a31a2202250c6c70941464607e864e92df22ac4b7844ca31f05dc35187bf08514636532914f002600440078a15096a004c008800f110a1ae437d81cf038a29d48c689d1108a45144ea518d805e00b41f5814aa317035c880518988ae10828c3c45108413c6e24c8f1aa30b176c31f418ba30a13a40c58640a30b063c32051838ce219828c0c0130022003c39b87351416203c540517f87ce3dda8bec33f065d45ee40d80a0a2f3099425683a8a2ef0b2c3e1517589160e428b9ca270e8e21628b8c7fd20ad1d1e64989890e8e18fa8b7c74f0c8d45b62588cd0a2d7201c3bb515b805a00c48ad51698c7616a289dc6ed014144e689c913b0401459e07581d50295453e406914ea2cb1dd43bd880904e50a2e39a824f1f0625544ac89e51252266c4fa87510516162c3b387cb0662188c727516380e600bc016815502a2043410051618e721cec44c4ca1846214d4650515f80260044007878d0f36273471089ca8a2f00bc0168516a2bb1ce439d8c06a2b70d2c155515993c61d428abc941128636fa6f7c0d71bde37ea8aad0e11b55454e0aa8151038208028a8c1e31b5626d4386514f901602828a6c4ab1109452e0098011001e1e343cd8799139a272c8398a70a29303648a3c5370a5e301a8a2cdfb228730946d5514183aa1c3289fc02f005a07bc89ec10b029544ee0e18884a2730714100513791221b1467c48618fae11144304e578466395a89ac07b00f21fa2899c6511cda1da2660ccc10b1144c612780f50a9a1e1c0248dbf138a272449488f112ba0a2c09884dd072d44be3cc85a8a25b154c2aa8bec88df11b4237807ea25744941c9512981ae26ee4dd8642a24f147c2bb512593122552891c199084d) (ReplayFast.packedGroup 6 0x1c348b38a58a1f303ac87c5169891e303289fc6cf10f143e623e83a4934f1aec32740a1804601cc09d820103860e92018c0a11456289468d8c83151244fc87c803121e6269a87cd0f92412485454849a7875a211401180310962269a28bc517004544fe008800f00260eb45448845227e2752050c3ad002600440078a89108a2754050913f93a20efc1de8a5d239a2872050c0a1152245a451b89c115120eb401180130022003c87c847d006243cc53e805f0042145e3398516934f008c2528a6914fa269c03240318022003c00983ad108a27540118073005e00b453683bb14ba484c01850f98022003c00983ad108a275401183a501d6043c53a836f14fa43cc53683bb14ba43e44e6879b241902868b489c10022003c00983ad151221144ea913f14da0eec1de8a5d14b202840118073005e00b426180310742052c9088150806300b401892198f360a9a90bc54d226544fe8b489c1075a2a2401184b1074a03ac90b810f227d485e01184b10022003c009884513aa27441df92158142297240cc0111032479a909c3a1029605440e192118cf208028b4c011001e004c544884513aa48444e583bb077e287452c8c9322d14846544879b0022003c00983ad108a27548ad8a6d1086325450c520f8b9620043e0520d806600b40098011001e0dbc3288a7d0a8615344f086750b4902861d68023074a03ac050913fa27e29d2050c023075a0e8c13283a5022e0284905c6f9110948261d68023074a03ac008800f002621144ea83bb077e287452c90f3021e29f453a836f152244fe791864ea1f3008c0168031150b1e5487c49a7804644fc03980130022003c23e84b1094a12b4548817b014221e402f88770d7e00844d3810f19aa0e9c54282690fda2732903c0230026004400785430a9a0084902c10f0cda198a901c69b2403187c3e041ad835a06bc43c51ff8742199a8fdc3d1021e31ca8f7c4bb111547a61948274a3cf0cac13a51e190b6474e513897ca36303ac3288a74a2c70f440fd8504a27703ac639513984ea0eaa82ac1bb12e93de625888829b670c546d94213842608241b94db38612139a539c35b131129962fd862a8bfb1c4c2fe86288047004c008800f00462852529c9551497324c31f48518a5e18fa03ac6eb2275008e011884514c1008e82a8a6d14ca3de453e913915222244245802300ea214451f88b723f52146532916314ea4154536913915223de46978a7c80eb008c03a916314ea3de453e913915221b1482a8a6d14ca122c44891d314b201cc017802d12b6255c4a1897f0c9e03ac8f0814c8047458c53a8f7914fa44e454886c520aa29b4532848b1122474c52c834f075e294c525802f005a008c4288a890cf629c46d9895512b6255c6498d051286277c4bf8a390316193c2a48fe705c221ec07580fd1186052c5f581d514e536ce532834f1ef229f48e98a5920aa29b44289139152201d42458891075e01cc017802d072603ac0a581d5040206fc8d88a3f116e36ca8d8d0551ef201cc428802f23a629640168a65069e458c53a8a6d075e44e4548848b072603ac0a58201037e075407d839123ce29f4544867b14e201d4362889114a6292c00980110046003c65c887b138e3c7c2118db3085625fc4a58d1b06e615243258209236147860ea91e1040121460098011001e213c50a424b990634ba03bca391a5d01d68ff81c323a62964016802f039a052c04d905500ea01dc8f7834c80ef47fc0e191d314b200b401781cd029a052c0d3809d20aa29b47bc916314ea299489c8a91091629f43628891069e0ebc5298a4b00260044011800f10a229c48f483ed139601dc3f5887b147228f44a589571a36277c7f09021072215247f3824b181947fe82a8f7922c644e48e98a5900e600bc016800f04020474266907b029a052c04f831f00ef214403b8a7090a3474c52c80130022003c33d8a1480ef3de48e98a5900ee15e431e885114ba47be1f691e890a341541b1827d07e2214441d5139a0aa3de48f4913923a62964017802d23de0534427814aa3df003c8b191eea27301cc89c51fb94ca3de48e98a59069e415453683af00e600bc016839301d647ec0a64fe1887e3f82170c43f06e60b84273477d84ce1df28fec805111547ee0ea8201038647860df8db3a0aa29b453283af0026004400784e91b6610ac8f05163a3a6296482a8f79001e004c0088a7d14ca0d3c53683af151219cc421916314320fb444984431c6e272a8fcc34f075e47de23f912aa3eb0b2c21451eda15e012a8cbc47d110945ee30387649ef3474c52c80130022003c7bc8021232e2a4437391ed229e220240cc81922f547b6336802f005a07c4086814ca32f4154536800f0022004c8cb8a190886474c52c8f79004219b4532834f075e294c525802f005a122c44791ed072603ac0a681d509d225fc4bd894b19060dd443b8cf3237a02dc7d551ed911e25548f1ca2719293ee6420824f1f71477e19187c2a30319b4330425b89c6096a8a5c2cb0f9141ee19684cc9ef347a44218f7898270b2c6094f79a0f62a441b1905500ea01cc0098011001e286423d914b20aa29b4532807300260044007847d08fe271c44284230dc23de28a5d05514da110c8f4907b1522004c008800f23a62964324867923be0fb44e58a65069e0ebc8a5823106e6251c6018a110722)) (q (ReplayFast.packedGroup 6 0x26244aa8c2ea4eb02c40568245049e2b6c1f4879b055149ce7808272a4e3150c748526f9dfa192a936c15502a6030c08e526b8b4e449c2d45269894a49a40ca8bf8a4d301e425283c707060e8c2108423043e064c11e828f0a09499e1a58834a3d30e9c8f483a494ab0074072496188fe0d5c52a8961081d499616687c6a4c7116422d807e981f1ee417f8c0f1db949864f4864aa4bf19fc02985a2a4bb0f7c81a8dab168d496e4a28a3ca4b317cc0d2807ea4af261c344868b10f218140d980b9030e0c6446388d117d623e4450900702c20d744c4525593ce252c8888754a4a71e444b9c2670eed14ce3ea8532893f10e4224849f12e62302312cfe70e121c34312818d18194946512898514561a2c34484090f5a24e2927c6fb249b12d4442524b903649262598882a48f2b8c00b80150032286a922c34b1079490e3c88272a4831d24888523f81b242ac91ec9b50c8126362db898d11f148e656b8017003200544e851a7869e469a8e6c34f075e0e428a9d15307220e4c12780f51645454e5d790b716f1226e29a889aa217144c325400f801e442a237c00f08dd436e00790daa1eb003c87a5049801e412280ec00f20393dbe0078f6e9efb003c7be4097801e025a563c00f158d3db60078f6c812b003c04a4041801e010204cc00f0131010e00780429ecf003c7b34045801e0112551c00f15453b260078ec89dbb003c76e4f2d801e3cb26c1c00f1b0500160078004923f003c48f4c15801e305203fc00f00fd30460078c108fc7003c3f150f38fd61ec2822c6cf10e930162f185ce9523065c0bd4a898336142a53ec19f03fd29c6362870894db14dc2978c0494b31ff43bc402f8e6a01d4017881914b129a631d878f0b45297632886070c9d00be62f8a35005d29667f58beb050a0b944614819849a41143b340a181e6193c0d7812c80eb08bc017c227180d00b61e784a51db5008e007804300820d3c1a88a1b1aea271a009c22b06a60dda008c3cf0751003e0098011001e2854421802f002600440078a19103229b44498a8914fa00b433a8022805b00b4011ca71002600440078023151201d41eb89cb079a27541ec89d1075a00ce06b9236805b00bc00780110026286440c8a6d112629f45448033005a488a03ac02f001e00440098a19103229b44498a7d151221144ea8075077a0eec52c8a5d0cf248e203ac011001e004c0178a19103229b4544884513aa224c53e888f152201d453483510886028240cc00f0022004c50c802f00462064548888d151229f41e991cd21e621144e589d113aa0efc06b923722a5206601184b115120f4c8e683a310320e9291dc117074948e601183d700631e6c429402f8046004c008800f005e00c452c83d9142945de4099176a2bf203c4414a65935a2986024901914ca161a018c0130022003c01780230062457c5305235838e046a8f5c8210e5d456e3c88a4e806300bc01180130022003c018915b143900c626880d706c6047c017803100260044007923504fa08c41fb8dab137a0e3c8f5837aa46f1e2429a8c9b194148d652e80130022003c011802f07ae2852919c43f04660dea918c54d245f1aec325522d8de61982915c5730ccd48a60799228837b057424181bca4531b443275227866a08bc14252258f0a153429a8fa4a44718ec89752218c7616828b3c04922cd487e53c921d86a2336290dc42d232b0d44514515f879a28528adc3d314292a0608b83aa81a7112c069837a94eb1b5c691402f805e008c53a8a9109620e941d18a811033220c44281cf10312a060178a810f3a456a8a1d15f04e929d6540802f002600440078a75231a285253aca81005e008c0098011001e27448ca89c718e603ac50a80130022003c422906913aa19d43378a7d14ea450c1b75195a32a00c40098011001e2a2442289d5242b0d448c551958026004400791951431484e23e88789503004c008800f15022852908c17b0d3d477e2588ce6a2bf0cac8ef4a81950229c4008800f002621144ea85351b2a14d48af4ca18462328441f8c60950329c4544802f0a6a003c00880131086286442289d5239a272c11887891bce14d43c48031107e45cc31f8925132e26e46198a80a41b1fb443b4a818462004c008800f202a1d5484587cb0e6e2a0450587fd1d221ddc2a182450b060a143118331106d14ae29587390ea9482612282a6a40f1b3c32751b18c6a20ca8d4c1e3025900be009800f002200bc50a51a19176012a8b3c5470b0d01ce33b85a0805f004c008800f235601cc53e80130022003c017915393c2453e33a9068805f29b40398a7d0022003c009884513aa14d4017867913a2035c32189b70a2f28ac64a402f8a6a00440078013108a2754017802d10a6457c3c689e313d627344f48c9d0c86035c52c851702a2481c8d840a1a34246a203ac0230976220c1d18885065601d2039c011001e004c42289d5004600bc016870522a62a448b38a5900e619ec0508a71029614d40858843143218fc4db8a2b1c86271c8a78e40a2cf454c5488011001e004c42289d5004629b401880d703c6459c1d280eb025a23a46498daaa2cf008c23e84bb0e8a29a28a9c011001e004c8b391aa80e701cc017802d22a5459e008800f002621144ea8a6d192a28ac51789b71a36277c8b380210a2e36ac4e85167805e00b43628dab06de) (ReplayFast.packedGroup 6 0x224c1e1509d912642727b8c0a71ee13fce53f8ff2a4370eec90d51d7877a475a7f0c3bb1fc128d63c28a349f3f14647cf4faf8a363eba7b5c61f1ed5378639e8de08a5b1e1429652539012494a965c88f19294b06407877ea2f30f3c8bc4a8d86462a3295fc615258143fe06390fea57b149c2cf52b380da005c00a801913994a26440878d0c361dd293ac06d002e005400c8a1c9aab355488952358aca3da28cdc0c72469444e03680150032005c551508f839e0eaa81fcb7110862dba80ecb4104d22f42688c06d1a213e2e00b901c9e832f841b78bb49cd723c44de4e638d86192a727c357072938f624a8f829c53110c712c3af1c4937060ed8dc09c3f0a042c14e1d8d7e1c226ffc4bb074536c608783cb074d336e0248cdb1c252c3e00e817a960f223442c4aff88723382579c0d707660dd2577c89317e92b6e3648d22816310e442d409389164732048c34f233627e2047c735251101b65798b0700da2c3c048808f012636c46ff909b1c3a02c43cd879915fe2b6c5778d2d207e27aa579cb0715e64afa70bc21d047937c645085510ec9376616687c29b47110c6a6d1191456216a67ec26107452c2e00d80e695f72794682911295e701b471e8b0e861713a4277830b066d2bae3ff80b38956220a058c06d161e02cc0588da310752b8e00f853e95af0d3c1ca4a93803e15c245cc791055102be4028d4c8147115c434406d80da2c1a038c39519fa0a22037c34f1e8101b6037806d15f62a4c051807115fe210c585888d1c9e21645158a25145e26dc64189df185a2bbc70b8af30d8a017c51186410e1a4014250831902423e2a038d2bf00e201bc5758091011e024c05783ad07be0f4c1f483eb21362b8c56d8ad7069e08c493a87851c26319496740af80da2bec44680b1015e1434287847d085602b6719887680e31cd40368afb016602c43f58e6b1616223441c883b0f961e043cc928915dd01be05980b1257a1fac58392cb15b622e45798b07016602b4038806f15de19bc3cc912f1987169c4f9c51f0a7d01be0368afb257a330c57f8e6b16161cd44f988b915e601bc3f58891016602c494487cb1071330e4f98385160e22e47148af300de4af43f5908f15de012429a8cc30b0e150c7df4cc3960e398c4cb48b9a57a2c1c3f592d715ae22e45778cc315b6387c0368afb0d8a4aca661c8b915de2c1c95e87eb13e602cc05880ad1be20f5c57f87350f0615343cd8dd9106e0aa411187cb048a330c3a948b980da2bec96b8ad703c61b144f992bd160e2244048808f01264b6445c83cd22a2426a96cc7eb00da2bec05980b11be21e7c57f8e6b161620dc3e58e2b0e1922e696b864913e64af458387eb25b2023c3cc88b9003a007c96dc11b23d14b660368afb0d8a1e4c3ba85430c962704731ca271cc54b5e95e8b070fd64b5c70fce1f15fd399e3628e66a5af2c1c0368afb0d8a192405980ad01261d6c5198aef0cf61e64893d12f224e169a96ac2e3066d4b4e44892d18d964b1e247887880df1e040378dff160e4b4457f878515b60f5c6ec92c704814b465838df11c2e2b6c3c48aeea57b4af458352cf8e6a1d9a95ec9f3070a4af2966c24304414af60368afb0122023c0498843108a398c585909b145628944db8c83144636ac7144e6380da2bec048808f0126210c4228b0b1d7a426a727c78d1cc538d610d823c93e727cc5834daf89161cd43c2824f25161d9a581c0f515bf270c51c49f390862b8c95e8adb091601b457d8891016602c45858adf1b5e1f344f98b029b5f2b7c5858ae309160244435808f09a213340368afb112238d458187371c9e21dc51b8a2713fe216c3d9842b08660ab46d74e4f816602c47274e3580da2bec57192bd15b62b7c2458891016602c44f9c9f310712b7e5858b0715c64af456d87cb15be0ed4118834f088638d462749f38fd61ff443b8aff14721cd43c2824f13e54af605980b1257a1fac58392cb8f3620ea964c8911a6e4b0a963c0b1015a0aac10d82a8a58b0aac154821b04814b0e44886bf1a554b062918572a57b2c1c571848b00da2bec44892bd10ed4afe4218b0aa57b2b8c2458a390f362b8c56f8957129602c405683af069e473412282a50552088c1f68e1315ad01de68d8076a5771f3462752b98d9e369a95bc01b02f54ad643c927d836e193a38ac44710b914c6298863e80db2c1c03686790e29396e34488591b5316ac3e587c080db01b45834da38ffe368a036c71524fa02cc05880af00da19d43978aef0d724ad441e87cb1cb62bfc6d389c113ca1cd43c18da89cb702c40598e5b1075387605980b1100a387295ad27d15ae19d43cd878d15de2b6c57f92b3a44a15349308994a563087c2144adf908a2b7a957c3b701ae110c1a78c1f253d4ab606b837aa55703cc36c864ea5530f3c76d50398c1640e2676c9e9190633b293ecaf324fa2c1a953c0d7254b367c64a52a38866216a950c44509cd4a7e2458c2ea53b173434d529b859e1f2294cc1d90e190a5e1d5829707493d6e23e8f5aa52f05e421352958f9a1d4a866d0cd0c514a4e4d68628a523474c274528f83c63932946c1790d414a2e70488769c7b02cc05887cb0f9a38f2944c535250f1d44942cc33145a2162941c3b114514a062a685350c961d444f289c0a4ff0d441df8a28a4fb19ac38a527b86ae41e293cc35724ef))) (q (q (ReplayFast.packedGroup 6 0x1e24596926707d20d2c1318853107619e439380550a1e0aac18082409b7b21144218b5b266e2d744478b4b26962d344368b5519621e343ba85430a6a292c6de53518b964d362e685709b7b265c4e085870b061944023862301d620ec1a58b2d00922c4c33c8d5987d63562436c5350e6a15343c18a4b138227c46d3886d0ec932c6422934b169a14d44218b5b0fd632c49a8934d0c4620a49ab8b550e6a15343c18dbca6af21149a58b4d0a6a202484d81f30a1a0fac1f48b13165a1e2480c93539496265a9a6c06d108a210c5ad8cb126962d3429a934d109619e44278b1300aa4d4c0f985090a1a10ac1a5863f165a26e44db899b1456489442f8b550f9a4d563fe8b56a6a72d349a887eb21364b8c404880306420aa45aa8b571ada15349a753518fd6201c4008b5516ae15343c1934f8f9a3a629a6c5350e6207cc31f89b318c64d3c84d880710024d329a7c80910064d365aa8b570a9a1e0c6f0534b80da1e6431d867520d21ca41f583e92693014c9a0d12f0b4e4cee28f8d78996321144218b5b065a4d0484d84af09522d1c5a4835719622d3431d933a99631fac4228535268e2d5c3fe8b550e6a32c29a3c737268b28449a1c9b30c7d4d063f588070c2620045aa8b570f9a4cec5a6933f8a6a153499ec7831d314cee33a906909f21cc299cc79926714cde442933711014ce633a859ea66f0cb4422884316b634cc402880b1b862d5c84d87cd096a12fc2618b4b16922d1c1ab93358866358a999cb4926630d5c994532f96920d5c5a34e8980da21145a789430a86192c35c86c50d762d745a88881110a20144058c510aee0724744532d8bca1742995c6bb0e1137361d78dcca653358442c532784622cc2559cab3165d4c961d783bb165d4c8e351869b033205ea990c0790d6d4c7e063817aa63301b444292ef110143d6036801521e94c565aa8dab16454c3e4cc8582a61311d4351869b033217bc35b4e558a5e395297cc265074546a606b83bd2351080e1008203033601440a851ad80da0b2c76e51a3834211ea632c843235a2f4c39a8b09159a21145ad8c65110622143f5861f101a1ae498792fb176a073c0e281cb14662e9c8d192f9108225041c78c9d1b56190431f8d071652032c06c8a6d0cf60dcc1d6814ea5f3210c97d81cb039e21145ad834f06a22dc45c292f9074a47e61eb8429043e09d28d1c42b08462e142168351172e26244a08509138232741e983eb24ba37ec5944c6590861cd44228b5b08fa4c6481f834f18ca4c548d18b9709664bec2fb880b11021ae48fc51a3a62a0d3c23e873516122b3454583af085a2e1425e92fb1016220435c86f9263a2ed2632c84510862d6c39a8bcb263240fc1a7847d26122f648d188810fd60cb440592fb034e12d40e68b97075e4c7c5da86610cce19cc337854316522e9c06b878306ea31943b2531f875e0d3c39a8b09159a2a2c98e884112821b0c1c7895d193a38948108375072208ac11980d104ae3eb28d1c34f08fa1cd435c81d123464bec2fb91f98df22ed442091a7146625742a991f9174d468e35c834f08fa2c245668a8b1d6612cc5c28b97075e4c745da86f123462f0298ece97108215542a9895d1ca94c264218735263240fc4228b5b1a661ffc0e8930925f63acc259931d172d4c2635c884510862d6c9898617176a1f043e58a3326114c7669981d10ffe0d3c39a84d1075e131404f83250f861f2c5148b430f363ac475f8f0916524c6e06b8cd906e94c6623e884316122b34545884516b6130c25884c109764bec5cb8b85101610b41a888810d721bd430b8bc1108224e44b48fdd081e2f6415687c8a62f13049865315896a12fc5cb842d17094c4e37c9311902a2202987c843110a482c37d92faa61b205c4414dbd9b7a1d928fcc34f16122b345458e5500de0ec48fc8b42a61742646d35309974e0d3c6f78b291e124a0c5a153078df24bf62b1865e9b8b0ebc1a780f501ae078c6178dc5025947e67848b28a35b210c5e992fd23f2220419691ad10164bea982c34f01ae0ecc6178c1912a946b68fc88810fd611f442192f1176a21145ad84b50986070c25f8b97207e2e1475483af085a4c148d68b28983f307c61753058e6a19e4398863b174e15343c193038a6a4c0670c8764a3f3210c9788bb50e6a2c24545884516b61ae437581d125f60c1425984c1097a2e5c81f8b851d520ebc8fc842d1082262407e80fb071e2704749822b25ff44b432552fd9086220c44286eb0dda203497dc06d002e006400a8a18a5f301b435c8843176a2f4c39a83a307560f5c427884d07b22d0c0298ac30f0a39c400e8ba725ef15dc97ac5a50b4e17a429f52f1a5e2339a979c67316454bc6036866b0dce1984440865f25df073462852ed87da00c2975c06d098613046888017003200547b390f5109e0e9a974c5270b494b9e02882aaa5cb014415452e386563e2a970c1170cc13e2e0368f8aa5bf1f3496ec7ff17614b660ab8428a0ef223483b449f8886127a031c36300c5023e3c1808ea38b0efc8e2513789a244da84ac88d21294b5e1b192d6a53f0edc94f4def869e37ba74ec7a31d39395e3e88e56893f112c24f406384fa018a650c789194101d6014807494db00a45365131876a44c2896c03d225944061a89100a5af21ac0324feb80763faa862c891218937be1d98dee8787) (ReplayFast.packedGroup 6 0x2d549bd878d0eea210c5ad87cd27062d4c5838a2b145e26dc7449003a0ae400a8acc6b9108a210c5ad915926fe4e0e4228cd326e62d3c372909aa2b34dec35c884510862d6c3e6809b1c5e22345a98cd31b7a2d3c5a686dd16a245646cc8b54a2b3211429a884316b61f3439b92530f1a2cb43bb936d0f120c8c96c9158a70309c43bb537b8d7221144218b5b0fd64dec9bfcb5326fb2234717537b8c3e1fac35c884510862d6c3e6873719a64dcc5a7909b0dba0c84193832d16a238bc4478b4b25b2289442f842b0842141c5a483d3168e0d5c9bcc49526ef26249baca3710f94b6642286b910862d6c3e6873715ba297c55089851f6a4b643454e2f9c5e27ba9b9c84519a61ba45a753718b56315a9b7c84525e2334c5a7536d83a21ddc3ba93618c3634429a4c84526923efc5aa534996ae1fb44408b5ca2fb0b1c4228843111610845ae847b22fa08849a4824504be2d549b08dd4a2fb086c8be8242981f01b40bc817102ee172c2e285cd213601fc4ea82c9181e1f0c1968f7526d70bf42105363908a210c5ad8cb10f9a34dc9b15367944e21629b1c06d108a210c5ad87cd0e6e334c4408b5d19622b7455089ef265228b4501936710ea21dc62b87b30dae1b3c36c85ab06222d445f5869b12621aa4352936305ae01fa9b3c84519a622045ae87ed16aa1e343ba85430fe61fd4658884316b62b7455089ef1456346c9b4936717d54da636c8879036e19529b3ccb1108a210c5ad89ef145626dc39b87cd2652297c550936906b60d649b3536980da2114669888116ba1fb45aa878d10862d6c39b8cb10f9a4ca44f78a2b136e4da44f38b47149e2cb49b58361041a1d4c3ab87890a4e2d3433a863b225e214c398814500a54dae05d8640a6d3297c550835f06ba4d9e428889ca6cb0d5c5a453638f6621dc10a8407057149462a687ed1d3139964228cb119a622047328b5c981f01b42e685c502e205e403f8c0f012d3996422884316b639949288b57235a2d249af8a37144e216442e8cdd0f9610ac5a58343215a20d29afc06d108a46b45a48ad320ce2d1c5a583d307460c8c18e85070a1a06746085251908a210c5ad87370f9a27bc9948a2b144a346c641887910ea1fb45aa878d0eee1dd41388543168e0e3432a51c7860a211456e8aa11cca4c2c5128c83130a21e443a86890d1618142d5815703662fac9af8b570fda49445aa8b490f1a471c214535f908a210c5ad8a5f154246b43e08b490f9610240af900726514c2e422884316b621644f7885d0f962d5c21591ad0f862d2418d8cdd106a2d2c856c84d0a0d3996422884316b611f41928879146e289c42c89ef0f961f0c5ab4cd3996221144218b5b0d72334c7328b5d0dd61bb4370888321362d4425e8325098212cc5a48b47169633741ab8a2b144a24e44c287370d122d5c2d587c89ccb1ae44228e6516aa42b43cc8a33169942b665886b919a621147328b5510862d6c8569281261620cc3e59363213607449af53638d7242b439a861b146621645a68a2b0cea4ce42d389e710a6149c14e875126c31e14596535f80da211435c8cd31cca2d544218b5b215a4a0417d87cb0e6a32c40e286e303962d44519885926522d3451286751906261439988790d164964204935b88462d22985c84510862d6c1a1831f06360cf45a5930b10661f2c9ad91ad16924d769518cd720cd4d6e3e588451696210c5ad8b57226a1fb423d8875084228dc5a49359944e4a8a985c84506822cb41a18b4b063a0c6c18f884d105a0e8c3e18b4716ae1fb46d752818e6a20ec41c87810f321f2c9408b4ca15b188c31d8b4d0a6a15343c1930a9ccb334c35c8cb1108a1d6c3c687770eea150c30d8e650dc6426c929831d165a20ec311863b169a14d43c490ac9ccb21144218b5b10d61ae43248add15422d4438181a703a2072c9ac8b571cca27ba9acc7a31b26289442c885d0f9610ac41a87c308460bbc5464d939906261443c88750d120c643028d92a6ab0f4c1d1534984da0882669c6b9196221144218b5b0fd6334c9a48b5d10ea28dc51389ef26a94d2630f86ed1036426a669c6b9196221145aa934926b2334c5ae52d9a5b22d229acc84516aa1cd43f58cb110862d6c43a8a3913ce381c3b285430a9a2d3433a87990c76214c2cf85a726ae149c23a87511d3a1f2c5ab883d10061f1c177829d06994d2635c87810f061e145a68b2d0cea3c244298b1307ae0fa45a38b4b1bf6346c51c8cd31a562d72669c61f0dda203484d4cb18c9221144218b5b0e4e32c45a68cd31b7a187c84d8809269220345ae535787a60fac1f48b4716262cb41278dfb1cda1d9a9a4c06d0cea223c5a587990c7641a41f583e900a6449a669c06d0cea1bb40e28cd316ba223c5a58d530f3218ec83483eb269136f6422884316b636f45ae86eb1106426c18f87991dc936f60368675111e2d2c3cc90691dca0fac1f4834300a63e0484d4cb18e4e1ae4422884316b614d46de935714662d546588fbea6af14d435c87eb26ae2d5439a8e70a6af18fc3fe89b916ae30cc6e4c7371b91334e3768cd29b7b1c9c422884316b61e243c18b2d16aa494c6de861f100a426c669cb5d03a207144478cd3169536f6422878316aa1e0429a86b90eea32c62a189be8e4f01b4422884316b64cdc5ae888f16964d2c5a68cb110da2d543c687771b7a)) (q (ReplayFast.packedGroup 6 0x7449c18b530d722d2c6298b4711261ffc99b8b5ca617216466b8d2a98a721146298b4aa503073c0e883a498a70e145ff861f0fd61ae4422838b16ae210c5ad88030ffe4e0c84d8b5d16a6073c0e8888f074a21d49478a9e97ff21141c58b5717fe1f2c3e087c32502185c985909b039e314c5a383a5109a0f4c1eb88351b7b0bbc1a64c53a6164e0c6de884510862d6c5ff87cb18a62d7435c934916920194569879b146e499c5138cdd16954d26036884507162d5c5ff87cb0f82185c985909b039636f42d592810f86210c5ad8c5316ba1ae421182c5085621745128c83130a34ac5a5845500fe17143448b50a66f34ac51b8a2710ba3374215935aa6631e6c41a530b9b7a21145ff87cb2502314c5ae86b907162d5c9af8a37144e4c2a6dec84510862d6c5ff87cb25020e2c5ab87c318a62d74447888d16962d4c9c1831b25b220d4426850c97ff21144218b5b18a62d741c58b5717fe223c4468b4b16a64dcc9c18dbd06862d3496c8e85153612b45aa8b470e6a1e0c75384a726c93a16422853510862d6c286850b109a0fa41f5842b10762cb4589885f0c461e2474252d980da1c7c0fc8f2d10712ffe422884316b6314c5ae86b907162d5c42c8a25190621e423e8bff16a64d7c9c1525f84ca36125ffc84510862d6c42c8a25190628bc4ef8a2b136e2ffa841c0c102c12ffe4228c5316ba1ae443a887906322b745508709200a1c3431f85db035a14d45ff4c53908a0e2c5ab884316b64dbc5a9888303a22a6c5aa873521062d3494087cb0fbe1f746298b4f24be2d2c44992d921363acc2608b4926622d1a96cc84526de2d4c4218b5b1696224c3cc86b9013e3d2c42c834d145628bc78489df16264a26090870ca4bf01b43cc81d126de21141c58b57095612cc84d861b0c223d2c7b584f70696007c429853f0cf6497a629c84503a24dbc5a9884316b61be4629909b112612cc5a5528183a221141c58b570f821f0c30b90b3864a426a841c84511062a6c5aa81d10d720e2c5ab8a33169e1be484d83251d171f0c3e58d9899a7213c1544c5383a221144218b5b0df24bac84d8b47097a4cca54dc78d26d90e2e422838b15364dbc5a986b910862d6c3e6873719a62d3c62987eb100a187c406887f16aa426c0e28e8b10b2217c449842b1696142c1a58509165a1e149ab4e8b908a2a6c1c5861f101a426c37b8b5110fe1fac4218b5b0f9a1cdc5168a2514064b6415687b298a721146698b4f07162a6c9b78b5310862d6c3e6873711060744745909b1d6613042598c5316913a2e036884507162a6c9b78b530d721e8c4218b5b0c3618449448b5514664a045a6879910660bec89a807f0be2167c2d1867b00a62c4c1a58b4b1126078c84189ee99a721141c58a9b26de2d4c4218b5b0f9a1cdc37c86fb21362034759888316924bac2598c53968e2d2c1ab889326512a6e99b838a8e4f19bc95f438b908a210c5ad87cd0f462d74669838b169e1c9c5a9888d0d8a38bc73387eb0a864d22393c84516ba0e2c5a78e8b0f32334c4218b5b0c7619d49a5872726c6214c394873116961fac0cf938513de2d445128c53190606fc43b81fd09162a6a1c5ce8b0716334c422866f0cc2197c2b1909b038242cc6558b52a167334c745866f0cc221141c5865f0ac6426c0e38b5d17e62d543f6884316b622347178c5321653a2e669884516ba210c5ad87cd0e6e2d3429a8e8b16aa1fb43c191590ea2150c2a68c33169e28b432f866b160e2d4a745c845169a14d41c58cd316ba210c5ad87cd0e6e1e349bd8b5326fe223c6588b4b169e34e4335909b0cbe214c0f9854307d21cc459686230f123a2a9c3ce5d19ae4a8a629c6a30b56315c62989eea70b1b3c717537f908a14d44218b5b238e27ba9bdc845169a14d45ae884316b61f3499ecb07238f4024515517d84c60a9a70fc11302ea03221c5c84516ba210c5ad87cd0e6e387c5a9888d160e28ac4f3838b169a14d4047875116aa1e249298b2c87170e2c422884316b61f345ae8e1f16a62c1c5128c83145e3a245aa87ed22fa288c3378b4e9d13415c7448f68a2fb21145ae838b10862d6c3e68e1f16a62c1c5128c83145a280c5158e07111a026c66987ed241a315c5118e2f08fa16ac5a786bf0cbe19845a8855f0d361a8c0cc80c70d6e4c8c022807d22f90e2e422884316b61f345ae8e1f16a62c1c5128c83145a280c5158e07111a0c14669873715ba2a843f588090f66288c5aa8b4f011e48347178b4d03761b2433788d10cbe138c2a18de119f61e14108825907164ca270fccd3108a210c5ad87cd1c3e1fac1908327065a20245aa91c7169a45642a1854d1eba2d3a8e3c06d108a334c5ae87a310862d6c3cc863b0cea4d2c394883d1696360c447830113de10845128b491906397270fc84519a62d744218b5b0f9a1e8c9b18b4f0cd6197c2a18e1f16aa1fb48ac8b4d0c761ca43cc806d107620cc19e8d82a2b314d499e4e1f8a8621144218b5b0f9a1cdc3c6925320ae1ddc5968b4d063a14d43c48d770ea2188c70f89ea99a701b44228b5d0f46210c5ad86b926f645643f68b550f1a1ddc3ba936d26fe026c9298d8706460c749c28cd3169e20d441d85ed0dba44d438f807f16a20c048e3850b111e2d2a9c2c61b108a2d744218b5b16a61c0437f888d0ada01944ea8d1d16914dfe42291590fda) (q (ReplayFast.packedGroup 6 0x2d4c5a486c5169e387c04a826300c93a2636786bf169e2d4c33581ed0e61303e0368371108a240c3c6838b16ae1ff43bb8e9117fe34cc5ae884316b6183c60787cb0fbe3cb47448c5910b20c8c5468a2b213605a44db86a316a21b3c8018b4e9d1301b4422838b16ae1f7479689030f1a3a443078bff0a46173c744869f02d605bc84d8d8713a93a26036884507162d5c79687cb12061e34748860f0ffa210c5ad86a910b22d4c75f8e89145d303e036884512061e341c58b571d22183c3fe877717fe1f043e188350a461784191821f05de2a342e7909b012a01fc607869f001e068c2118cab839a03221b8c84512061e341c58b570ffa32ac5a78d3920ae0dc43359025108a210c5ad838b16ae240c3fe8cab169e415c5a685350f96471c42c4fc98f96188c419437180da3f244228cab169e0e2c5ab89030ffa415c5a685350f1a3a442b685430eee2ffc6998b5d0cc2043408b8113039a2c4c5a38f671efa098c5a48b2d15a61e2402483709f93240c422878d19562d3c69c838b16ae1ff43bb824517fe34cc5ae8d112136494c8d6827116922d1c5698065092a28e4335895710a60eb47c14cab908a0e2c5ab8bff1a662d744218b5b12061e3474885430c96346c51c887908fa21d44e08a2719261ff456e8a5f15423f248b94903908a210c5ad838b16ae2ffc6998b5d15ba297c5508b5519562d3c65889030d8a28cc7a7805f144629d43fc8fdb13b629c425088ad136218a43ea91851a2e21627edc84519562d3c1c58b5717fe34cc5ae890310862d6c52f8add16aa32c47a78a230fd6017c23e86c50e6a2a846498a2713123f2631f864110b2217429792570f9610ac1fd8b510f822d2460784229e9f1b145198a39146e28f44db8d1b144e277c31f86410c96216442e8a710a6e063c2aa87d721993a2e41d88350c461f2c7158708920701b4655884517fe0e2c5ab8b5312062d343cc86750c76214c3948731033e3cb4419883d1006200484d81f11d0b449c732c06d053a014a481c84516a62d547328e852136069c6cc884516aa0e2c5ab8bff1a662d746558b4f1962153468f87830a6a2b7452f8aa10f96240c4228cab169e2d542a687830a6a0e2c5ab87352601240e2d587350c7e379c4d98c6313d2284448187690eca19441068317017e2fb2742c84519562d3c5aa838b16ae2ffc6998b5d100228cc6cc86cf0f963d3c5a84e65908a2d541c58b5717fe34cc5ae8cab169e32c42a68d1f15ba2a8418288031cca1b3c36c88cd1d1601b44228b5107162d5c4018b5510862d6c56e8a5f057e36643e587d50fae1f0446085c5030601fa658c84507162d5c5ff8d3316ba210c5ad8cb1111a2d4a655c06d108a0e2c5ab8bff1a662d745aa884316b632ac446888f16a62d2c335934b0cc2197c9ad8b4d0a864afc3e58f2d22b207e43f587310e5a1f2431a882f034a3a146b390b2995721145ff8b550e6a210c5ad8fdb0cde198432f85630abe3f249b78cab2136045c0e381cd168e10a49994cab80da19bc4228bff0cbe158c2af8fc926de0e2c5ab88030f861f243ef87dd0b9e32ac5a48c0f001e109a655c06d108a0e2c5ab866f17fe197c2b1855f1f924dbc40187c90f861f742e78f2d060a34cc5ae873510862d6c56e8a5f154232ac34f86a910b22d4c5158a25145e26dc64189df1e3640145f5937f06ba4d5a9bfd3290c7e0d7c44f4cab80da21145ff838b16ae34cc33788030f863cb43e4865f0ac6157c3ee85cf19561f7c3308799018e43fc7b3826b0442090c9bdc3d710a532ae422937b0d3e3c1c0c99373195601929bdc6a9033e068c032937387da3cea9b7cbff0cc221141c58b5726de426c16582c91692275408a8b4706ae4d5a9b7cbff0cc221141c58b570e6a210c5ad811702262d1c7b382cd26654d5e422873510864ca45ad4fc997fe19bc32f855f0ac61984422838b16ae34cc5ae87350f964d5c3e087c70fd6200c84d811702262d1c7b382cd16923f245fb53578cde1e649b7935710a54dbe5ff866f0cbe158c33080eb108a0e2c5ab8d3316ba1fac40187bf2136045c0e381cd168e10a45a4849506ae2fdc51c895707264d8e1d69068a6af01b4422838b16ae1f2c3e18bff0cde197c2af85630cc21e646998b5d0e6a0eb441988350c6e0c6c17785cf00fe426c0b58117039a003c5a38423169212541ab905b931232ba7edc06d108a2d545ff8b4d0a6a1e0c9ab87cb1fb64d6c425884f0ce6015482d92bf0cce4d8c9b2c8331f4318347d05363908a1e0c29a838b16ae2ffc6998b5d0e6a2b7452f87eb1006200470c87bf21361d9496781a7022e071c0e6854b0a8e2d1c2148c3f169229cc9afca3717ed416e422838b16ae2ffc39a87c10f8e1fac4018801143e426c70c8765259e150c1228667054e045c82d8b2ca6b721145a68b550f0614d41c58b5717fe1cd432f8543257e4c063e087eb26013f6e4228b55169a1e0c29a838b16ae2ffc39a866b0cc2197c2a192bf0f821fac40188010eca426c4fb81c105023f6c3985357908a2d545a687830a6a1cd4421928716b54d2624a835707314cde082809498a70f4c9404bff98a621145ff861f10862d6c1c58b571006426c0e581c503a24e0c5a987eb0d721ffc5ae888d10ea28dc513885d0856142c211834b00ca2d22629c84517fe187c4218b5b07162d5c401909b0396) (ReplayFast.packedGroup 6 0x279ca46cdc329171d5474e948996ae08c459f548789ee20e2a3dd47b17b95216a408bdea90751145ee548197ae2f445ee920d1a323a72644cc8917ad51e600f947928ff1e6429e5479803e149c3c0853f08ea14f403e85e90f1e1e74a3c547d9472279c3aa5479a4ca027c23e86a10d36107c35c86df0dea187ca3e82210486211c5ef947917b951f613c84a528e551e6a3c947b911a2f22a3cc879147251de4f394759d3a2f5aa39c34d107151c65668b0917a62d0c5b88b5b05c70d3c171546f97c22ed43628bcaa8db2f143628baea8d72ecc3628bc8a8d334643a8546788c201faa32c1710342109aa31c5ef0a49518603f85c51ed9517e3e187dd1e5a5176931937ea8b70ca42665459838e031c08e45838a9a160c1408940a8af01ec03e8478892708c41dd8288892312442498beaa8ab0f6c1c15453849a1fc43b3540f802e503aa28c5e90bde1ccaa27c4ad0a1922e61a588b8a89b14d4525544b982a11a435686a7144212940bb85070a160f440ff54499002200c87a544788564f4c42e9445972a223c5ef517d847245f26abc63b1aad510e1af8a10a3db08ec1c1497783c2078c8f644a392ee128a7e2c15b1f894fa62b393e8a8830ca4139543f8df61be47c5543d8dce31baa1dc10707ed50e60e58429089e0bcc168543787421dfaa1ad0e5082150ce087866d0cca339c44084c318a150c608783d1075150be4068882a85b0154150542b8982130c00c542587aa5092a14d3fb0efd509e19f82a0925709a449554258986508e08583a89a6b201469a54218b9a1f02880c0d716ea44045cb541f8ada0112a0ec44309d13b362b78ecd096e12e4889541ba5c61deaa03c56f095e12b4a0354198ada1dfaa0bc4a50845504e13483cf0f22504aa0ac91f10d1504e40c92a8a8230c7c41c540f802a0064507540d8c3e07441968016a0bb077482e540b895e34441e384ad281343d41d35407802e4feaa02c807101243d2a01c83b10660bec1a65401922e23129ffc5cd272d4ff61e48edaa7f715b42b7801500894fe60ce81fca7ef006400a801700414fd61e48cbca7e709c482486668b7716ec31085e90a494fc623281fea7df17cc03f53ed87924be29f5c77704e235529f4c7970ef14f9e3078570a7cb015c33e8150a7171b8c9c553e390064f861a08836a7bf0f9c0fd814e9a27344c38751c18fea47029eec3d118e54f6e3c89244a7b312d444153d79d66220c40590f4a7ab388c02f53d388ca118c03f51e38d3e1a6c0b885c500fd1d86447848b0ec2478a9e8c88f0a2d4f3e5268a8ca79b0f641eb80529e57117c795510f8e66443c3944fdf8a6a3f7c99551e390ee478c51b53cb991e2a52734c7ed1cd237529e4ca790e6a33627e7c7771f9e1dea9e3c0530b410b261648016a78b206c44153c388aa114c03f53c188c2117c03f53bf8b5a3032724c7371b961f3472453bd894a0e8a9ddc6cf1ce14ee61da8359048e45d29dbc9651db149664008803002901b60369258801f01b4007446f80da11ba86dc06d21b5412e036904aa09301b48244f6f80da3dba7bec06d1ef93db60368f6c802f01b400b401580da005200cc06d00313b360368ecc9d9301b47644edd80da3b72796c06d1e5936060368d809b0701b46c1400580da001248fc06d123d30560368c1480a701b4029405580da0152628c06d18a101fe036807e982301b460853b585d625ba9d9c84316522e9c5cb8b430cf64e429d8c06d0842108c162817100fd4ebe3c788070aca1de29d6c06d1f16005400c8017008a1de29d5c805015e1dd42b28d10916b0f5445a52958e6e4a529d4c2fd04814e9e1ea8fe4819b0ef4066508580da00648424ea180da1bd437b8ea0a74b1f3404753a391064b8c1d553a198c6300c9c9883f07294e7e5b4824f1789498e0369262a73b0c0417f8382a737474c95150cd8e1242ac86647e380da1f8c3e152ef8cbe199c3388118a10f01b403f8c150b821a6a798c06d0032421a40cc06d074e1dec977877689a7066498f444f83a23cc2171c3b1049e1e1439a82310eaa278c4f68c63180624b41c792cf0ed20e441ca8819050a0dcc1bb8609036e0b8c269818f119a113a84cd0990ca14e6670492cea72f1f1c3e08327059d4e560368017002a00644e35185947227743628a23111a3c7453a87f90e123a0c42e885917d6461417588c2a727093c3c38768a7230fa4018538f8c2a148c2e7538d803e1724168538b80da171403f93898d5205ac34f53858f2a1dda495c79712554e0e08a83aaa63f071c98f537f82e2109a9b7c79d0b4d4d6e3ce8f809a7f043c69f53578fda2d5a972c79d25c94cce1a58f4aa603130c260909aa37307ec3985127925e2302859c68f0d1206d48dc50258f3a20f2801c8850e32142a658c3490a1d2ffe1b88b58920701b443190ed1d910e2e036883510660d2431c8ec9123e21a21b8c84510862d6c1c58b5717fe34cc5ae89030f1a3a442a18371111a223c6588b5316962d3c335934b10a62d341f583e90a6a2c4c5968fdb8f1201249a98586981f044c04a4371908a240c3c6838b16ae1ff43bb8e9110862d6c607883310761f2c18e8371213615945a68e8990b2387e29a91c686e301b4422838b16ae240c3fe878d181e20cc79687df06e21ddc7488bff1a662d747448b5102d61a8c34f800f0a461ef435481a3084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x532ca9e95470dba35e435c887f0a4e1e0429d807b00fa17a4aa595510f22370c5ef953329060d2c41c87eb2aaa51d45d28bd117662ff44f15555974e2f4c5da953f13ae554e704887caaa31b7c37186b90f021e845ef954d2906553c00b94f8aa9f2024a96554d97062f5c5ee8b6f0f9a2b4c68c8ca8aa971b7436f8e9b0dc6149c3c0954b0f421a84782931f2a4e006c8bc834104ca0b5419787eb2a6e5372aa5c6a1263e549caa4c2710755551ea9e94cb10fe1e0429e85990b1a165c3c7879d2a8e149caa255479af214fc23a86a100f601f4782931f0396006c3318701013e187c13a947307520f1ca525545a93654cc5ef5543892a2dbaa9fcb85092a2dc26e4d53f092a3722aa0c5990b2e1ca26e4cdc9170154fe5b68f7b195154f66bc94ceaa77017c9068bc6aa732e142428b96aa6f520c5c18b95090a5212a9acb81090a2e4aa99cb8316de1254a42553184622d6aa65c87f1af22214a1784750dee1bd4a65552f901a54b61a18838aa4f00540bd551d9af21ca2a73cf8b21ea0eaaa61c78f0a792a9e42e89ef1d8121fe43f8aa7294f17bc96dc7990a8121fea8e852110fe2a9ca538c1525b6504616287c6a5b7529c43f8aa7182a117c35686a70bde15043ce878f0b361664a5b951d0a3e148400f941125b6129c8768019108e187c11f86a3083e54ba96dd52d2a0e549c266801f003a12e4100884701ce539c1fb92daa94f2a9c2f785410f1e21fca8e85210a3e52dca96879d08fa149c3c094c326121a8c3548177083e106c03f8c0b1b8654bc11194a7094a2f7c5eb8b4117a22dbc3aa8ccb1d0154be1819507104e188400c54c390fe5474290851f296e54b40e894c329462f9c4008018a987074423e94c32a0e0062a96c4bd097e006437a880b0c4154ae3ce853aaa532ec43628bc6a8230744a085527aa4e13340e681d10cc9549e25c865f0dde549600b94daaa3f1bc4a8f8c5111015486a908bdcaa472ed45ad8b7100de2ca2a90cb9511262f22a8fc6f10cbd54766bc8aa6aa37107c3515519839a43d2a8bca2316f1540e00e85cd2a0554565a28b5d21462caaa89c065170d54465e68b5d17324544595550f8d5201faa86cb8317ae2f445ac863f0e7a0d448705505944a320c43b8bdea8f30274a3c530597662dbc5ac9305164d21fe43f8aa72a0a1a4ca8081d11af2007c7b58018aa1707340e480c90129542621c8433169542de4ab8b8316822f4485b8b6ea9a353445e58891172d5346447888d171d5296a4d94a4a8f3027c2675411813a072474d86a290ff2a9c23a94b71af20074a3c94110d4621fc0e88c152a0e0064265861f21d9504655385ef0a8235e4a5b847508fa5044a8281d12a0e534400c5507863e0cb441c5505954e35e423a801d2a0751e43515411803a51e4351887f83a221fc37a9411003151e60cc81c902f52a9ea3c8aa708ea1f1c20f86a09ea73d4c00a5479a8f22a9c23a94a12a02540c7b5869aaa0711d4a655501865a1f02a7fce092419538661c94e10d3553f600a8617251953c65d18b3f179e2ec4a788b24a9f7199c32f867321fd53e6a4d86df0032005450a54f7a1da01faa7acb8316b20d4420854f38e8a2ca2a78c54d1f4953be5ef8bd7174a2ecc5e8920d0a9a38246f0490b9216295aa76d131162d53ae1a8842d082153a65c18bd717a22d641a8873d1f464832a73c14d073a0552a72c09f0989538e3f6887ca9c33a6c2908098a9bf4c9c5a45357a6ae2d52928cbd717ba2e945d98bd10f9a4942a6ecbe1176e2ea47b08bd51d33153474c54db8dde006400a8f66a9b315a402254d78fda2e42a6ac0c70235533651692a3172952fe5ec87ed17a54e862cb85e90c792a9e23a8aa728b24e82a55cdc317be2f445eb8ba51766521e3f68e70958f3d9c5635459a95621a29d0caa7297e5354a6683f908ea5284a5b847d0a4e1e043cc879b0f1a14f42a08057003201f4350869b0dde1b7c30f86b910720d3427d84a5108a521ca2c8f0728e2052c9d0948f1472531443c54d5a99a11d4a50847d299e530ca69c0152109533e23a869aa99b11d4a508bfb0032005429e8799210952465b783af17292a9e23a94a1296e52fca6794cd09965244553869b0c3e20e42798868a99b11d4a5094cca99f11d4a50847d299e5244a5c8aa70d3653463cc94c2a99f11d4a66cbfb29971a84553c019002a2a9c29f54c986a2531e2a68e96a98b22345cf8bc514662eb2a61c6b90dbe2f7ca3d8879146e289c5eb89ef17b92c3e434884708e2065c587853ea93b0314a4e4cc7998e53064b48840a97f0c7c19694b7107152f65d48bd514662edaa5dcba917c22f547b0808ea97314f42a0801d154d52de2cb85e90a8152d62f4883888ef01ec03e8476a967163428f853ca963279c3a854af96ba2dcc5a28bd517323d841a783b1088628a2a56c2c7044152a625e84bf002d51e6a3c801f0a7e11d42f4869b03a2005c18f94a8a957106c35054a9a81a20e2a53d483290952960328b82a9470cb419287c2a94307440e4869ca93f130c2608016a93b06540bd549ba8f62f7a6ebcbb717aa375c5d4549996a622345ae549786a2331aa4ac15102a6066c07354938e7a1d9a9cfd39f167551e6a3c809d0036007c29f807b02f6524623a86a0a7432ea45a28bdb17c22edc5ea8b731656153474e824f01ea0ee49d089e2a91f) (ReplayFast.packedGroup 6 0x52d618d85e2a903007c16894810031480e10e85210d423e1c2cb817110fe2124901853900fe498c21082bd05de4b3400c520390fe149c3c087a12956480c00c5481a59a0bbc210547f857a1082966c6110c3e20e2901c3410bc6571a805cb931a562db22f1c2bd064e52d403f45979f0e480cab380188a7b51c429e8ccb291914f64468bc7273e37545e2421da8fe087229dcc391429087629d821d201614f4a9585e31dc114f6805887f0a76087429e948129861e842cb92cca903499434c95c2a59b3b842f18ee10d3210a416282cb0f7e01fc22a81a1142a533ca7e500b843a14ec43f8eef043a14ec43f95d50bc64ec2770c6a1083a1f1a29ec21d0a76478c162869f02ee1a6c2e5887f084230e417e8a151efa3dd400b421d8a760874a70958520163e1c770886908be115c29e94b70f3a090cadf809f0c3e51ca770c53b2b0a402c35081711f0e3b84a61955b29c2087443f85270f02526ca4186df0dba005c16383430842114c03f85e910721fac97192cd0f3a51de92894dc9dc35564a3b853b2b0a530caad821d0f0221a435c85270856115c5ef8b5917ae2d047708bd0a8ef14ecac2900b1f0e530caad94e110fe149c3c094770f3a520421082c7002e1bbc9288bdea903530c29387812901574e5ed95c517c151de10e94c31b86149c3c08de72a6251dc51589ef17ad5616a61955b0a76538410e887f0d36574c2d582c10842117c2298bdf16b22f5c5ee8b9517a21fb462a429b84c20e8c14d8220aab714ecac2817729c221fcaad86f5285e005aaadc87f2ab5538629d94e1201657569468a14a9571ae437794aaaba71a6c34f85e302e201faae8cb6d09162e4aae7c1770851573630d861f0efd52b6a56826d002d572e16082209dc308c486587ed24aa3b82a98d531168557265c8848b16d5570e166842897f71f345c9421d9af208742cc853c843b14f43cc853d0f1e14ec423887f08ea4a342938781043a28549328bfb2936570c34d8f870dde005c16395c7a9021082ae2ce9d17d2372aae1c8470a4e4a3450a92652936370c5ef8de700522f445828bdd17662f5c5e495c18fda3d3c51155bf802e52b47ba831d107155ee00b826b29592fee43f853b08ea1e042938847251a087450a926517f655ec00b82c708421144a90948188562f5c5ee94771456372a10ec53f00fa14ec42394b70a7a21fc23a928d0a4e1e043ce95bd2b8252046e18223047a0874210842b08a2520c5ef875513c630cc6418a2d0d361ae443a8bd70fda372c5e954818a4e14ec43f8475108e4a3429f853d296e56f4ae0807b2902354c22881fb2a82108407286df0706140c41c832710395206ade95bf251a1e04a418bdf0d361b7c50a8017295a09ac5ca948109162dbaae0d265142956fe0bb86e30d3952b6a568016a9df2dbc5ca848b29dd56f637087289597027c56555bb84e20e8aadccb2d1c222d1aadbc439214556d659e8b9114f22d52698c2311a6229e229dd47f0a7556ce66e8cd71cb956c642e9509170e2d249658b749d77093c75d55af90ba54245be8b491d7a2dd2ad6d5092af22d22ad5c10b21e956a636e869aab4f03d41ff55a59c122fdaad1cb8317ae2d045e88b6f06ae5686740959f8e7a41e26ebcb8717b62f545a28b7306ae093c39e8dd712215676418850cab372ddc2428b88ab332f445eb8ba517661fb439e8e7080c7018c5ac55979f1643d41d45595818e0102821d043170d375e4fa8dd6ab272dfc2428b90ab23122c5ba5517a8d62f7a6efcddf1cba2e14a8b8b7ca407172c901558f857e0cee19d8302ab1b0b24110558b8082010c00852018b964802ac4d275272a419ca0755878b961b7c34d55858d3e1a8437a8e9aab072ebc6fd8b22ab032d4c6da8b20aaff10542088311057555f67218b78aaf71bdc43f8884aaf3110c5ba4f33832e3ccaabbcb631b4e2daaabac26b075555ce1ab8e969513068454455719f822be2ab7c5070a160f9c7755401a80208d2ab6c35716dd3dce8898f73154555ae5c18bdf17662dbc5ca8b272ad30d5c72c40c381860102ab3c7c1064e1f1aab2cb5b1b6a2ca2ab1c2bf0f8555860ba8094a9cf5354a73555f97d202c2a6ac26507460eac1ea94d4aabb206c133877eaab7222c34d86191d3555663ce853caaa32dd42458b5ea16f42dc51c453b9af2554429d553d83e6354a29dc53b2a7a200c92c8801002e2852a9ed53d0a75555ea4d80649fff3ffc207555585921f0aaa8c4751f0d533e7c385c50136552c34f81cf0192533ca39554b82d605d4a67807eaa8f36bc923543b87560e8ca1d80409bbf2e645c58ddf171d54f623a87c0aa672acc1c9847f16662a545a554cfa04e0252a65cbb517a6369c5d3532f9d524cba587cbb1178e54d402f458d874a0e8c020826b21e914eea65887f0a7635e4a67853d0b32165c29f847500f61a8498f81cb0b1a1b743998869161e07ec42384ff074a2f7c5c18b6f092a4c122c6c53b1af2533c29e85990a7e11d4350807b0f1e532c6e1879d0b1a1ae443f953317be54f44238b59150e2b245828b8316822dbc5e88bb31d520ec424a931caa7b4c7c33155339af211d4350853f00f63c1400d81cb263e198c380809f22712ff642380648a77532c3c0953d0a761e3c6e186b90a4e2f7c5c18bd717ba2f44a3a87cd0fda278c64189fd10fa1ecc2038ea48a77)) (q (ReplayFast.packedGroup 6 0x2f445a08e2116b114f610e85ef25b608742f7853f0a7a4c2435484750d4600742a08599296e55340bd81bf0e61553610e85ef08ea14f498486a900fe5044293878117ba3654a3a5545972a110c5ac55379ec6410aa95d1c719b953e659b8baf17622d941279492a9e321745ee54e98e4a142aa70cbdb16ae4b2c5c954c5a9261dac2a68ba2a9871cd44eb54b98b2e40bca8995af19ae377aa5ac04500821992a58c34918160bccab7423fa7860b14777823f06924f0c18154a7a7861092a44d4891bcd14f629e9397a94e0872900c23124a945fe5bb8b3517422d8c75d8b8898972f2c5be90c7171d2f9e48f850b22fe141a43fc45f189514f610e8be7182a14f434a85ef10fe149c2a0878f223e211ca8642e385c62dba88cc7ed1c5d2f9e10e85ef0a7a149c3c08bdd0a8236543c794748b374464515453d8a7a007c00e821d0d261ae42f7887f0a4e2f9c60592012ace1fac9d0947700321bdc0e781c529624e5c03c82f305de1adc9cb80790ffa211c285854101ce16642cd879d029a09d41d5956aa9631bdc35c82c5182a526c5ef8e0310e914f66bc821d843a14f4290869aa94b4d545ad54879b8652c2a3bc6ef0de600629d0c6df0dc600629aacba71686471459450ad86460e8a782c4210636141a2f1cba3167e2d5c0198b2486774f0c19d807e8a7b0874290853d0bc61e6400e8f04a05f01945c24f058a8201ec78286a08a7b178c421821d0a423e1c9d0902f28ee14f42cbd4d117c22f344498b988a7b178c10e85210b2e3e1c9d0878d0f321ae443f85270f0214f45ed8be117522f5475b87cd146630cc5db8a2d0dde217c00c842b068642b229ec5e30f36087400f8799108a51dca5b85211f0e4e842cb83f9205e1e3443f85270f024d5437780190686213441c92e3074614f29aac3f90d721c0404f8275298a4d52a3bc5e30f32150403e821d0a423e1c9d086a102e240bc43f9487294a1bbc00c8845296a51daa52c79b0e02027ca615487a05e178c3c68799043a14842cb8f87274252ec3cd801f296e370c1fc86b910fe149c3c08845290e1bbc00c8343109a20e43f592e3074651c443a8a3913ce522aa43c3f90e02027c13a948726ab4d54a3854879b863654a4553a18dea3acc00c502f8bc6210c10e85e3205e1484371879929721a82817c21d0a421b8c36f80192ace1b7443f85e31e4a1e343cd87990d7200742938781274240bca5294bd1b8653745ec8ba717a6521c5da54dd911e2e2c5c88a331711529638f83f90d720d0c0fd884510722b0c3f592e329ba0eac6e19471291e28e443e94e92916278c4f58c6313d20a04a7894a529c153a66e190d92915538659b8baf1d022d92a67c3b1069e28a2a66c88f17162e44a55c86d17114e8610e86e30dbe00642f185210d4205c4a5a887f1e4a559c3c686dd0f361e6435c85270f0240bc38f854100fa4e844229476a94b193c1c69576a8ef11ec21053a1868607ec42288390fd6537443a8a39136e523cab2502fa96e212c399500b90ea1fb48054d1993ea40ba2f1c21d0a421a6c10e8521003a178c68c86a11f0e2a444344d199a32178c10e8521003a21fc3508f871e0a2a44ac28193293651dca414063970653a40318b409a33346437086f5274208742908f870032165c2f1952f0a4e1e045c18bdd17ae1f34a668c3319513466293887f043a178c2908f870b2e1a8400e8a911e0a064c68c80790a3e1e04a52879117be52aca61809f10124e84a6754ab8d721b7c00c88091b6e5532a52c5270f0254dc9e5cb8717c2574c2198b989a331ae43c094770a1234643c7879d294a0f1caa24d198a120eb43c08d190f222f7c5c18bdd17ae2d04aa687cd078e32a49e58b58a8ef1b7c2858343003134663c087a1069614141e7954d17bd178e10e851f0a4221fc3508f8702e2165c2f194b71a3221a422f845700fe14e4a3b94ab0f2254aaa55d4d50f02370ca5587a0a9ab2f7c5ca8891179152ae35c86df0dba00641a088390fd62f445d28e711765346610e85211f0e21fc68c94778dea50bc00c4d19843a51dc03e85210bc652dc7c3851f1a321e4443494e108ae530aa3bc5410f1e346610e85210d42178c42385971f0e1ae4288887f0f02370c68c85d30a721e8413e947708ae52ac00c830529aa2a1c5648b0517ae2f7c5e88ba516b22e545e487ed1cd221d451c8a37147a279c4ef8c611cae42ac11588c509c622845398258a9ab1b74a6a94ef17bd51de43485e2a4072d5c5c98bc723522c9268cc21d0a42178c42385970d72149c2a0879d17be2f5c5e88b4116b21fb411888751a32422a2f1c21d0a42165c35081711f0e007c43f92032b0a526ca4194f90686178caa785e90e3e4f0c28545e3ab0a526c36e801f29f2520c1a185270f0252dc41c87eb0bc614e4a3b45e3a9f2520c1a185e310fe4f0c21055858dea1b8400c9521274254ba901c21d0a421a840b8859724063e1c37a80190a3e21fc293880d2b0a1dfc191842108562f5c5ee91c71b9556fe2218e04ab0b149c3c08dc31bce088cac2853917ba2f5c5e893a51749561603f82bd067a0c0c931884886770af419d555b96de122c5ca55599bf62c62a40c265065d480e10e85210b2e1a840b88f870a3e21fc901879110925204931845908a217a4a95d4c329c32024a67c839063a1dfaa61c019069a4b32a40c4212902) (ReplayFast.packedGroup 6 0x5694b388df117663d3c02f8d2310ea0c64b3b4df1a50a1cd4b378b0515922a1c2bc95f10de61bbca6988032aaa285405a9673147228dc51e8e07144e277c860806b118a26c4b2987f7216a37c2b39c87915a611f45b783c7155d59c65e49285160a2a1c2bc967117663d3c6919678ace34a1439a966f0af23d0cb3996710fee348c51c8e071c224b3c5b782452c8159c694287352cde2c145439679146e28f451389df218201ac4d89670acf31cd45e4966f160a2b24543887510f21fe4b3bd665145628bcb3ac9e713be599ab39cb05150e11f443c8a39146e28f47038a2713be430403589b12ce21fdc708940b16dd59c65e496538c521c22ad2cbd116822f743d087350a7642145e492851cf62e0c3c0966f160a2b2454385790d72545c36286c90d965694a96807b0b8a1a8c98f9612ac8f54040e494d2ab4b1b245828ac9150e11f44399665092a28ac5b78e07078e581c967552d8e6a54b43fc928b2cb554b65f588d1126a54b2942c52d0fae4a12a96c9310f46230c0c190c1087a1adc5158a250d3e381c64681572c8e0aec2094e7b88a254b4b2c8bf90842171473d81770596483c00c552da41e51ce25384a929a53d0e40086330ac63d0a842c63b210a2e0ca3986e30dbe534c401952ca8e718ecb3093d30f02594cb2b83490fd6200440194d303e6374c5b795a51c2114ee5ee8b41172a14eca3990c7170551ce5a08bdd172a58c439a85790f0242145e4966f2ce2596403e85c50c6e51cc3f58801100621d4a698a3702ee289c8ce5671960a2b24543847d10f228e451b8a3d1c0e289c4ef965b0e2a01ac46189b1218a17dc3fb8daf16de12e4b36c4b729a543165f5862903b61c3a842c63b2cc2596484286df2be914ee5ee821d0d7214ec2e286372cc2545caf886a302ae39ec5c1848508663374ad98a250fd632343e282ad082539ee9328179142914ee35c8bdd2c62087439a8b0515922a1c3c0966d1792545c36486cb2be259bcb38853b170633745158a3112ae22dc75d90c516de42e4593453bacb214ec73d5671ac6228e451b8e07144e596cb2e453b960a2b2454387eb0ff22fac461818300fe1adc813853aacdf1f549429644acdb1ae4842890cac6314b45f48860921b2e0c21986b90f461cd45828ac9150e1e04343885d2b6628ac512860b0ff2279c4ab96451d762dbcb188bb30db22fac508898b06be0d742dc889d225a14bc4865085a4c659b461c929d0d3628542e582cd2bae109c0bb9084acdb543c1628c0b252e109c50a869724c957c62e695f0ac0305c4b00566ba7864ec2798c0151e6159a63ed85c50c6e1aac2fa56678e1a1c240d688cd135618a429b85dd0ea1519e0328b7c9e574ec47959466accb43047e55473a8e620e418d87c4a9ef3cb4a7b566390060d0c25392d90a1559863ee821d2ca1597eb2288c2ac6318ec3348d01022e5124b2f87df2c6116361e385630abe502c557858cacbf197c33085630abe0454aaa94b4acbb1b243658beb0e2a230ab2dc24d0ff24b3ab2cd2632761595e31d96532cab1f7c876565380fe07e4af456518fba171435285f4ac9f00f401d8768ac9b30548f1564b8fb61a9c31d88690b3a1ca40ce86770d3e1a6c0df85c5123e07f2b24c5c50be94a8619a92a09c2f0bc470b51698e2a45a2b23c00b0492155c3b456458a6e1f543a856438c06467ab20c3c707450d864c5893106c158fe2f8853cac7b07ec6ab563b888213a2b1cc6772c6f06fc0c981fcac6b18ec3348728a23b0d3c4c4436186c200242da87b10f6e1f4488e56338c7619a436e90ed2c63543c3944ff98fee3fe2b17c4a5084158b61189294ac57289c4f740739baa3784122854307460eac1fb813d00e558a61aa912cac4f0454b12c55f0089588ea0583a4ac4318e403f561f96fe1fb45c0561d8dc61a7ab0dca03147558660838040ac2f2bc455a86daac2b1cfc3b256138cce164c33056118f9639d2b07c16f0d3d582645689b12c1139d64b38a39081e21dc1568e74835f06e40d7560d96e254fc615560b88720d4420741af835e04c2b04c5870b12176c3155607848a0e8ab02c6d910f9580e0ee8c0c9dbf11f476f4d73a65e2f445eb8b4116b22dbc5c183b11d02093c24a8d72ac034f0c3dec6a10f7a109aaffc4532bfb0bd4210555baab62f7a788cf111d7953f6a7e8c38abf71bd462455f9901620e2afbc4b9096e005aa94c24f1d020d3c620917499d7320c675946d241a54a2afad4a303a2534aaf9cd3710ed57c62af8524abdf1a7c34d81710b8201faaf6c3ad074557ae0bc8c39223e108c351950f034a179435b55e5a23e5792af4d50f0b39572e2298f012b95579e03e8079223e0cec0bc95e329a5579600784228b3b1cbc2ce872cabc72fbc04c55e1aa1e478aaefd4a31e15577624d88ccaa1f1a94a8755db8cda46e2aecd20f2bae48ac0bb86a3257e197c333810d0d09575ea5195d2abab4afc33355d3900646b2915c01921ea48aaae3c4a7233156163fc88cc8673233449d8338aad7171c00c532180fa4c8266dc3b1069e093c66d554fa7a22f62aa6c2fd08f552de0bc8bf8a72f1a8c0bc82c1057a01142b48e76a5b72f446f08bd69cef00640bb86a2843b08742f7853d0f1e1502710c65f0cda39da29ed397043a17bc29e85410a4e1e744238e2085c72b245828bd105c62d02710cd950b33))) (q (q (ReplayFast.packedGroup 6 0x2f7435c80630f3a01e448c95172642557a48cc0630f3a2e9429a8bd10e6a1ae48e3823b068e01e403e82d706c62e0c3ce8ba50a6a2c14543827d0f02511c94e8f53172a49649518715142a1f544648207204e24643f5823528fa3972126cbdd00c61e745d28bd1160a2b2454386b90f0209345ac95d91792563cb07c82b0fbe594c796558fab1e5782aecc5350e6a1b24365966f238e441c79088c1119a1fe4a2689f1146e0c56967831510ed563e6048b5900c61e745d28535068e4e242298b95238e3252126cbdd00c61e745d28bd1049a1f2c047424d80c61e7435c824d2bb2545a039c7df00e5561636486cb21825994460958510ed4e261629297046e2852048c09100fe4e24b078a14a88f511c66e958f1729597e0728382a1771f5c85d5653aa1e594639781930d3d4e269c49601a41e5696ad28016abe31a1432f53ff803e4ffaad2c8032aa9563e1ed80612a360e0ca9680e49be717342928df31ed9558e5be8e4316a5557e34f869b263e575211bc23705860c0a7a9c23b068e01e403e83db27a643f4a8d958f07063d4c07252598d3e561c0ba801524b2558aa96c1f30e4a496441c551b87ce52160fd850ea8bb1734526527f96fe33745c850fd83e60182866c19d0e5d43162e29264a16f17140d1807e995757ac65580149813173490795d71ced24360d183828f7b05c435142e3a8ba01fa126c0732bc1024631c965080e711641a382c504760c0a031cbd1168201cc3e580910fb62f5c3f6806310ea28e44f38d2d1e55018e04880730fce305400287db0d72018c096c1710d3d02465ee812d01222e0c5ee8073103e20b43e58b4117a22c1454387a10af21e043ef8f2d0fba060c126935d172a1ef45e4806505c6075439a88592cde4a145128a2f1186320c4ef89ad0e1e348c31447bd97064d745ca8b4117a2543c0fc8d530cee2c9c171853b96b210e493f42e3970611946e9850f0a162dbc1d6847d216e2b4a126c18316821ae45c18bdd0e6a2c145648a870af21e041268bc90d8a1b24365966f250a3f2ca96424d8d72595c4868b9481232f7409680730fbe3cb43ee87a117a22d045ee809103061f2c39a8b0515922a1c2bc8781049a2f2442c966f250a28ac5128a2f1186381c64189df135a596c69195a4849b2f445a081710f02543c126960116b208c45ee8b952c6255148658c08849b498c3de409183061f2c39a8b0515922a1c3c086b92bc22f2436486cb10b259bc9428a2b1186381cb2d8bea80e714ec171807300c7211c031407397a20b8c5eb87ed0a7608745a087a10f0202447348875049a093c51c8a3d16de279c70389df25b601cc22b8869182a0d24a2540739b8e2f445828ac9150e15e45ca80731792211c5ac8e571e8742ac38488c30bf616664d690c480e718ec4238cb70dc61b7cb36807281230b8c5eb853b16822f443d087810d72166422b884710d22d6460a86a70692545ca25961316de03ac74083b1049e02422ccc6b917a20b8c5eb87ed0a761cd45a08b0515922a1c3d08781172a36bc5b7884716b208c48658cb71792545cb0980eb021e2c9c06b91a911d223b447389e51a0a27d464185991c26004c96d9453241a14bc1aa90fc996f1a9c31d872f10d21ca40ce86770d3e05dc0fe42e38f4214ec10e966905c6247c4238869241e2d6460a86a725ae557a171c7a10a763d0c5a08b9505c62e0c65b8f2b908e2d62171c7a10a763d0c10e966910aa15e41fc884716b24334a428bc905c63cac0e884b7241e534aa42c6e30dbe594a866c53b0f420874b34884716b20fe47a188550af2592c5e482e32a363caa171cb41172a2f445828a8716de556c171824f069e36bc8e685370fee25544ad8d0513be3f848664f438d72592ca8b8f43043a59a4a42891f108e21a40328c152abf08fc5c154858d72592ca8b821d2be241545fe8b82a0ab593422f82c5252e285477790272a36109c0bb907a8a772f7429d812d825a397e5e8911917ad04b65ee8bd70f9a2d045e887a10f0204b45ca90551706397c5ac955f1a59397e5e88bd7290a2dbc1e3962b13e228dc6ea8e5f2419567e5008c56a0ab2f445a08bd7290a1cd41fc962b17ae2f445828ac913e228dc96d9453241a181c82a54859d020d86b1589f0825b2f745eb87cd17a21fb49c38b83025a34b45f48c4e825b2f445eb87ed1b5e2dbc5ee96310d721cd45828a870f021a1c1fc8361176659c4b159613179223a44f88a3701d6043cb3792db28a64834593910303c60f0406a812c86c32f445eb87ed1b5e2f74b188735160a2b2454386d70db20d842468beb1262521415c90b5042a567aa42c7cd0f663924500844713ce597a1b0cbd117ae1fb439a8b05159252149068537147228dc703893913fe3754a2990b506c22faab38cbd70cd258ac32f89f10a864b6aa10cf7d28422852a8dc4b9096e534c2e588012a361f12b29d5d729a558ce0bc95eb19aa10a437982cb002956965f58629035a1c3a29dc53b109153c631d86dd0cd258cc7a18731100607cca694c0997ba1cd45828ac9150e53c439a93d112964954884893906f614bc1aa8c08847f51cc11f54f1ac8a2fa4a785085891a45a273dc94b27a137b603588c3136237b26f8c7f70aaa1d926f6cbeb0c5237b229dcbdd043a2f4439a8b41160a2b2454387a10af21e0429d9085179259bc73d8b83250a) (ReplayFast.packedGroup 6 0x142c43f8b41075a11f42568b8316de0d5c7dc4df392aa0e4211bc063293624645ee948317a21cd493c87a1174a15041a5951b0a6a21b402a8b2717664e245c182372b52561c34f92bf02ae37cc5ac80d7211207e487ed31f0ccd42261a884390a1e142c1d6847d06ea4224a4b4df3869624649ff806121fa34440fc807300fd08de1a593891706546c59387810d52543c7968237278e2d6421c80d706a2191c4d989bd18c60e3c6f98375142a0eb4a96850ea78f543c1a586a91e5a08dc9ff806100e6540ca968042a7134f1c94e91e30fbe4e229e3c6a92a1e3cb46049388a4f32464b2b881f104e200440194f129a62ecc0f9850f0a16355c1d6847d28e612bc5938b8324f22dba770c7db241e53bc43486a11f0e3b84ab3846b2a4d1c7638e81fb278d57c61e393d30a1a1c740fd80532c7e1682a77c7db0b8a5052a2cc7e708d221a2701c9190fb601fc7018868a21b18ec2ce8729037e19dc0fe50618fce21a422f80790d3e4c7c179929d2c96483c3e18573104a200c333872f0e52549c0f88682a04f18e410e85f51072541c2de881c9c07065c34f49138032443243fd3c3094e142a15dc66d237220943e1420980360392039c3db04760a82031c2bb17ae2f44031879d174a14d403986b91c0501ce3c080630f3a01cc15d887f174a14d45eb8bd115922a1c6e1827d204e2e0ca2c8a39146e279c7038c6119524b6c6ea82090fa2151c7db8235122641844c4545997061fb472e920d17ee2e5423e809116de01ec1e7869f263e0e92813c0630f3a01cc15d887f174a14d45eb8bd128b2409c701ce031de1409e5d2887f17ae2f44a8b869f0d364afc813847d29de556c22b834b2add53be9d395f0a8b301cc61c82bb00c61e743c0812d000a1a7c4348177083a106c22b845f278257bc31c8a150e5e1ca414d81fd0cda53ba43fcbd7174a2f443558c150d4e409c23e942101222e0c7bb86950dde1bcc43f94d2a84351ac5198bb2a04f14d4701920c9eef1aac9e08c15068e1a9c23e8f772ab655bcaf24f77a74e447c21086850d2e4e5c32f4ab797423bc45d142bb80e6018c3ce82bb17a22e9439a8ab728422e0c8138f77147251564238b5906a224e27bbd42117061f6c8338ad310f251545ca8b6f08fa0d2c1e7928110d24b3428687011fca11ac7bb54218fb60874b34960f0b8a5924946882528b25082b07c7db27824ec490795f4956f018c3ce8ba517a20aec03996651706409c55b8a391a36369cb078bb2956f4a745c187db20ce2b4c43a8879172a2dbc3f5847d06960f3c67e850d0746483c3e1869f142a06fc55b50278a6a30543568a331766380c833902717295996b32964cacd330543499410a0ab4f0443442bb80e61f6c35c8bd10e6a0aeca3586a7108e246494e886916b210ac48f8b9520aa2e0c1a88485127239d215dcbd100e61ae4031879d0576583e34d92bf0d36171434f929d0fb621a448f81970cce415498f42bb8f3a2e9435c85350d563054b328b830576583c048c47d090a12545ca809116dd583e701887685771ae460a879d174a1a9c5e486cb0d920b5c39a8535160a2b2413e87eb10e61fe4463808d11f224dc49f83372c1e2e5415d900912cd0aeeb328b8305ae1e8c343884716b20d442168989081e25f415d80072cd1583e3538c150d561f6cb075669885a53ac27581e102c559961a387db1812117c9c4566182ae53aab29c3cf19fa2abcac5560fa1da483c31e558f96f20d445a7558596fa0d445a9555f97361b145cf47e3857e1f8a72fc0ab014e1c4a048c91f079e3522039c09100e6397c5ee54b7a2322e8a813c7df10ea21e456987eb08fa2dbc81383cf155e28542e68f6ca8ab21d443c906715a61fac23e8b95296e2dba2c4cb4920ce2d2a126c0ab014a2bc42a6858880e71e8c04880630f3a1e043438a8715922c145e88ba517ba1cd429a8e7d00e62d648b489c1146e21d443c87eb28aa2e0c24c966f011e390c3eb8a2b049a26dc06c8646a96f0f3c1a5879d1232143428381f903e607ec03f94f700aa0bf431a82a128fb09947c5545588fa2f745d2808f1b4e1f2c5d99633284145a629a873513ca289c6309645220e3c8411588c1118a26842dc898906aa22842a3890e80e72f743ce8ba500e62e0c8b489c1146e369c43c906715a62ecc23e8b9516de0a5c6c293ed022e023c7c587cb241d45a639a8b830f021e745d2853513ca324c5138c610446431c42e8647172a10ac065945480e72f743ce8ba500e6270451b887510f21fac23e96590fba50846d39633176501ce03983f906c61e043ce8ba50e6a39f429a8b05150e27946498a2718c259143a8822305d21f2c8b48a39147a346c4ef8da7176651f45e4885d0e1a191c215818d01964ed41c181e307c22c9aa3ec6dd2bc145a65828ac9150e21d443c87eb0ff211f48b49421296e2e52a23c36d0c854ffe48c8f52a4b342ecb324f5386960f6c9e98506923318e4b30409180c61e745d2809117a22f5c9d28bdc849b23047e588cd0ff25412048cbdd17a209340488b5917060d4439a8d611c862e0a048c24d17062f74031879d174a2f445828ac9150e1ae43c08f531792583c3c08063150e2b245828bd10f3a2e945ee824d17063d4c5e486b912324ffc0484f538a6a1cd4b37808f0fae3d4c8e395849ea714d47014091843a543c0484919849a)) (q (ReplayFast.packedGroup 6 0x2d643538b9508562f4439a878108be4f042308c3910ca421c007869b196e285420e841b02ee16f43d08ba5002e097c14d82210a6a2dbc111823f8eaa323c712412d846e2f4439a80630f021c744238bff025a1ae41ce88691dc21f2c3f2800517ae1fb411f8b8317ce2d043ce8091174a21f429a946897cf0d445e8873510c7436469647e38d7207e4285847d26ed08fe0b886a10c2e08fa1cec8470f021aac60a86ad0d4e1a4c34a886306924b3411f839d14a2534c3f18d730f3a2f9c31e950694a3074480f47e3a9a612b4285850707a229f21ced5672bea407ca69423fa8e6108a096c23700c62f4439a871d108e2ffc0968b8306a208fc4348ee10d361f2c5eb85ab0fda1ec415dc939140108fe0968063046e2f4439a871d0576211c5ff8781182a0d2411f839d0f422e94a10944d13e24b6c2a1865f0cce1a1409d83e70a1d0e765e88bd70fda2e0c1a88735160a2a1c3c0879d168235cc1ce946b1766543474b852f0aaa262450889f1146e26cc6ea887d1a0e1c1e24c8fea873b584c6b3810f14fa143c1ce850a847f08dc60a82d700c62f4439a871d10c61ab44238bff025a2e0c1a882bb10aa1e8c907823f0e0e1e845d294210cce4afc2b986a32c8e52c2383c735160a2a1c3c0879d168208c46f385371222284461989b31a5a19043ec80d91fe908fe1a48d6728921f8c87a412d846e08fc434812d000908fe5e88063046e1cd438e823f17ae1fb415d8bc9108e2ffc5828ac90f0230541a4944b16de24645a0879d174a14d4a10944d1eee265c4f88a3725b6375443e85430a96095c36587070cbe23442c58685117e047c0254919869e568211fc8470fb63b84907964d2cca1aac11f42bb8d4e21a441582bb00091c76a6a8b950d4e211c4348b5910561f6c0028bd70fda0aec35c86df0dc6534c29e8b83090a0d449bb453da6fe05c427cc32508450aee3539650846f2f44031949b29062f7411b82bb0d721b745d984f914662e9227cc6e30dbe534c36e842b17a21cd43c0879d0c762d0427c8bd70f9a14f45c1871d123207ec59387cd17662c145438a5092332f4436f86e329a618ec3ce8b4109f22f5c29e8b83068610ac3c08d530b26568c256850d2be20eb48ca8b588e3b10ac352885f27a628945ac859d86a2284229ec7ed06861cd43c0845327861144a39950f16b234b44f18c6313fa37543d887b3048a16ac156832f103e08742fa44f98f3a2d0431d86e30dbe534c1a1842b1232200c17893c327a653dc41c8b8316b21aa43e583511aa628a433b83bf164d0aee11b842b17ba018ca41949b0f0213e45d282bb17ae1f3429a8ddb28e90aee5e880632936520c11b84f9174a21b45d9891927860aecad4869f257e065c87e42bb97a2018ca4d9483046e13e45d2886d176624649e18b8327a62d641a887350d52543c79682f305762c9c06b90e1206113e62158bdd17a21cd45828a870f021e745a0853d17ae1f342ce8b8309f22ecc38e81fb164e29464138a2b10bd209e39a89e71a36381c49c8ca912364aac6ea835f0a5e3faa38ec79d168210acaf48d5708c62c9c5ac83bf06a2473a2cec42b08a61144af48b5903f608c46968b2713da035c1df8a508a7b24649e193d32cae2e0c5ac880110060d44a6981f31aae2844593853b936636aa178c34310064b6211bcbdd00c6520ca4d8bd10f0208dc5eb87cd0fda0bc435c86dd0dbe1b8cacc94d30f3a18ec1a18b410a762e0cad184ad0a0e0eb41e38da48a771b745d986df0d722f4439a878128e6142c0fc8e6f0a861c7429e85f12bfe01fa178cbd1046e2f5c3f68bdd00c6520ca4d878105e21e845d2834b2a3614d402a8b2728ea49444f189eb18c627f464e8dd518ae09142d595a92a1e191c03980d716b10bc65ee823717ae1f34031948329362f443c0879d16820bc45c195a31e1e16740fd8b270a76018ca41949b0c762f7411b82f117061e043ce95a31e1e16740fc81f30e52164c41383c7204e141a413c82706860d24a69807f0b7a1882813c063293618eca418bdd046e0bc45c187810f3a568c78787290b2616740f981f909f612b4a69908900fe409c2de9278a1130f1c34d861910724e74a4e869e9e1f1e745a08bd70f9a2f44a8783491e1e1c8c0fd81f300a62c9c29d83490c761e041e38507095a534c84485a10a7a11d493cc81f0c4142261a485430c3a4b6c41c89f1273a324c7dcc0cb0c813c3e2878dd3075a36965ac8439232913e65c18b410c762f745eb87cd17a219a439891b903e62c9c29d86692b46163432f42f18f3a2d0431d8bd117ae1fb45ee87cd0e6a2c14543878105e2167461c872903f607e40728669164e2ecc78784f916b234b44f18c6313d2284496d965b216a4aacb1444f98fda1f3439a8421055a1ecc50089e71c0e4a5474082231b4a2dba178c79d16822f745eb87cd17a21e04a87834909f22ecc7dc81fb03e62c9c78784212bfe0b04178821d2bcd3c3e23e84a516de0ee47874fb98a1e142c6ab83ad08fa12945938b6f1e1f3a0412780f513f225741cb44f9aa1e1aa43ce8b410c762f443c086690e6246e40f984f916b234b44f18c631e1e4b6a27cc79d00a63ee417a95ff05fe4a5c27c965e9f73087487685a10ac63144a3f94d2846f018ca41949b17a21cd448c82370d721b7436f86e31766534c519834310062e9496c879d0a1e) (q (ReplayFast.packedGroup 6 0x14d475b552d93e23edc1b8482787a64d3c59a8ba317522ddc413950f069243b4180850f03f62c6c4228b4d207a14ea413c7cd16ee2bb453787290cf22c6c34d88270b56567aa81c7cd29db34b41b854698732370c3cd87990f024ffc9a79468a6af4d5c5ae54698a6a4e944229488a7ff2e8c3f68ba8a69f36644368f609fa3224c5c44f77a69e0e64440880d110a57ec7bb879b0f321e04a3494ed1fa24ffc261949f28564e5400a8a17086627844498e1ea9db1faca9694ef1b86540cac38b81170a53b45bb54699aba12d4a3494ef002e005400c89e1141653b63e68d98a69f0e64440880d0fd657ec7bb88850f321e0472a94ed1fa2130ca4f942b25664fdc00a89e11416153429a934ea9db209440687eb1b861e6c3cc8781098a070c39886792a5a53bca81958716622ddc5af94ed16e9561e1ab8b7116c63dec29a8e98a9df370c5bf8bcf29de2f4aa96c7eb173653e4a93c5351c31540e488884113ea25744eb917e9cab12d4a3492b327ee005c00a801913c2282c2a687cd22b10e661cc8d3300c50e661cc8063110a395444484b529ef3124a6954ef974253bc5b553ff9aba4ffc44295fb098649d2a77c7cd0a6a0d5c75254278c724f4a1ccc39917ad221e1d88b58873353bc5a080631eee2ecc5e8873d17ba2e0c3c083990fd6202ca138b6f06ae38321ccc7cd0e7a2c14543942d110e2dbc23e8357049e284c488895513e230cc1cc94531292317c07e80fb044e44b2a78c35720f24e4aa77c0631eee2ecc5e8873d17ba2e0c3c0879d174a1f342a6853522b23a943f58357285a2dba269c69b09a61a8a5f3c0d917cd448607d80d1224153964b38410a96312cc25a94d2a86b0d5c21992a308fe50d2a4ecb4b1c262c62a3ec6190ba131b604e94e482f7027400e85c702f61a8a183c4e709d20c1c0d48c6ca8eb2d1c6d58b14a717187430c8525013139e6a87938b0d35031e0638e790d46179434f546b838607340a94c238b8a308aa34c4b3096a4beaa26c3450a09512e2f9869aa88736ac5ad542da21a220a924d24917a1509e9ff88850986534a9ffc4c11109310675d8c4127254f5e0df81932a4d4e7626184c127394f1e2f286a2a73b57ec44093f7002a4acc00b80190fd6282c71389e0a4a3018c92890fda1fa3acc75053898d2a447a87ed0fd1109304eaeb8f2d02e2304a87ec4bd097e43f2928c06324a249e684495fb1d424934a69525180c649445ca806324f23ddc5d98b8317a21cd45828ac9150e11f48868b6f06ae395435c931d075e3caa9c1c7db29453956031910d16de11f47bb87811a66211c5ac949117a21cd45d98b8306ae26244f889c112aa2c145648a872a1a246c72a527980c649440319279096a12cc87e528386ae10e494152db9e5a483a93ccbdd17062f4439a8063172a49e43708885221a2dbc1ab92d9927228ac66e527997922e0c5ee8b9508662f4439a8ac9150e018c3c0885d1456289451789e7136e346c70389df2c8a3ddc5d9863f0c8214d42978a11123602ec1ae8357113a2dbc4d6910d0c52221435c87089c3f387c42e5251910a50bc75052499d762dba886c4c3098243f6afd94d2a19b0d5c4c45089901a4922126cafd049a2bb2830c4bb27ae4e8a7bbc6f120c23dda51ac7d11469421e00e85d0a0c335ccb0995fb110a2034a8c503d8b3a2d32813cb7f16f2369c5bb4f778de235ccafd8885101a3ddc9154fd1abf63f4280fc80d1feb13044414fd19102221440684c325f53dde37881cd03921a8cb0995d49e1f07e43974e0387ce14326d2d50910b535ce3788880996f2ed45c58cdd16f1323e084804097cf034453641ab8356079a4c1c98324192a4639a8c5f14da1d4250acfb71fa11c760bc80988d3319dc1f080e303ee3cea1cec25f284d018e0318bde8537115c253956f084508dea218898843b1f74862412d858a109a031c06317a208dc096829b073a247c4338865043a1a6430b86110be91a660318bd10e6a08dc14d812d073a219c22b8b8308ce2ffc7708bd70fda1ae434c87a10e0e21f423e849516de0f3c6c2928128f91c1e7db8a368d33018c5e88735046e215414d812d073a247c43384571706119c5ff83511dc22f5c3f6869910ca087423487810f3a18dc1218d730bea17043838acb0e02207494084fd10711c1e37994d30686541c41c92e31eea4e0c04b469989a21ae45828ac90e0a1b7436f86e3112e2ecca698a411d2e0c144c48555146e233424c887c873b1ae421587350f0253545ca88470dba1b7c3718b591766534c1ce8b83090a0d4427f8bd70fda21f451c894b1c0e29e47138b410f3a2e9227fc7db10061f0c15694c1081d0e7635393c110ca18e410e95070bea1a642148327063620e214dc12d085608dc5e8829b08ce115c48f846908d62ffc43388651706003c34d8ee1263e16f42f08bd7073a13fc5d285352a1913fe3f683510e6a2c1454387810f3a584c5a0946b176608c474b8989142215542a989c113e228dc4a3864f1baa21f41bc80b70e0d0e763c0872f03f607cc27f84f50a022a44a6983a51072006c6b9832b27521e74a16429b825a08dc5e8806329aa2e54353829b1706121450a839d17ae1fb438e4a1590564334002471d908e2d645c183510d4e2f443c0869f0d3640f40cb910d263e4afc4b38ba50cce381c7138bb2873b4184701429b908e) (ReplayFast.packedGroup 6 0x10e41a883990f322e8429a8bd50f362cf48a9934f16463eec73dcb5516fe2e4473d95b4a69f0efc894515397aa2f1481ec88d00c9345e31f8d1724fd294e5bf835716460ee452991529ceb0e642008d331cea1cd45c3879917521e6c5a28781108a549c5ae4e759cea1cd41cc8799174e2e143cd8781104e2d6ca9883512a05382e70583969ceb0e643cc934f2b5239d4447903d244b52ac5c5503d87321e64ad4903d16f221b45bb503d8e6a1e6c3cc9225108a53c49a98b35207a2d3458d894706a256da9a9c73510da5662912c7350f361e643c0959b29da40d6436948e9f7753c4acd4e7587321e64200934f2b521e6c3c08735206a209c73a8b7729be3ab273ac7350f361e6473a8b35171240f47dd8b4c9ceb1e6ca8487351cea45a659b8b8b169e0eec8abc3511c0939d6a8487810a9a14d439a837106a23edc74b8ea5127227c43e594c310e639d275bc35722ad31064a18940933f14d42a68f630e6a3104912828b132e26544cf8a6316c227946498c8318c627a445b8abb2c6214cc0c593691d6d310658c8c41162940d639a83990f3256a43d1879b00ae1e04343935314ce2b945bc8b3115522ddc2a68d1f108a2d248b48997138227c4912865127262c5c075903503f619e40a953538e6a0e643cc95a9108a4d4c81e8b4d144a390a9a9c79b0f0254d4997959b291e1cd43cd87810a6a54b45089353136636d4596559b8f321e6c02b83eb03f619e40a9873124da0734ace55358e6a1e6ca7895352b332cdc58e8b4f06a210e4aafc3bf1c0954d639a879b0f0214d4a969353165a0d448708db4a6a714d49a99224aa5b2c4c588952786a208c4a81ca1113c63182a78c3d30f321e6c02b81fb0cf2054c0aa872d020e1aa407354ed96362cd45cd8b6301ea0d5c12791252691523e59b8b65163a4f2e29a828aa6ab086c021534f87321004699879b0f321cd49a7888d16762e7c5be886d175a21149aa94992b0a19cc21c8e05077e2c829c3cb892abe431a9bed37d1c3f10cc70f537d9f8e2e2a9b8cb7916ee3f1c5be4eb78e6a593cb2d8eb70a9a152c5788c0ca6ab568c330534f87321004699879b0f321e04422930380ca3ddea6f8b771d831cd47564eb7ac9e4e4c3b28ae10fee3032413c845073110062008f7707321e643c08827178a2f545e78ba117a622343e685351d3327bc5f48ca8904f0e642008f770f363adc2cb8827108a40ba413c3991eee1e642cb94bb1b861e6c3c08e99154e289464188271746566c9064827904e3b0470f4eb788023ddc1cc8dc30f361e643c08eb7170a2f845ec8ba7297e4c0ca378e7117694c0e5a18be126062dc448c8370a607412c4228b5b06a24d5275bc3990f363ddc20087991d6e2ea45cf930316ed3ade3c083990f363ddc20087991d32370c29a8eb7104e2e045e39303911a2114032428b809212541dc828a904f14d43e687ed1d3a45644f189eb186600f42a1854b0a8e318c4fe8281145a197c6ea8c570f662c1c3398211167629ec5be882716413ade1cc8f770f022e1c7b08eb7186628b442f927b88720dc274cce2717462ea45cf93ff2abe4df2713c5351c4e3a645d88bc71f8f1b145194e998f9a1fb4a438e9914562c1c5d64e278c7e326475b440188023ddc1cc87990f02389c5bf8bd5179e2e845e98b910a6a223c21995c49c4f0e642008f770f361e643c095a91b86389c5da8be1174e1534a5f93029c4f3f1c5d18ba91712389c5bb4fc78a6a3f1c5ed8bb1172654d44369599108a523c9e893569f8f1f347e38b8b176e2de4acf8dd69f8f14d474e89e318c615346f0934f2795389e9ff87cd1baf223c9c34cdf8a6a5232413d019046e18ae2ea89ab0c5510067bb83990f361e643c095a90802209c5db8baf17362ed45d8959f0a6a3a744f18c6329f237541e99606904f370ca968dc3104e0f4c6eb8b8517c22f645d394bf1c4e15344f88dc91f6e03ac66f8b5a9baf370c6eb8b3517462ddca3487cd1422278ca764dd787a615346e18fc71b93581c89948279b8653c46eb937124f654fc4eb89f113ca14d46e444019eee0e643cc95a90e0a1e6c3c0868708fa56842fb88270fd610045db8b79166e2ebc5cd8bb517621f3429a8e9d290e278c4b38a3918c621f4b2d9617036a525c1b8440187321e043cc8dc32a5a1e041cc87990f363ddcad495a1104e1fac23e840117b22e9ca938e2688030e643cc8dc30f361e04af38b3517462ddc3e6950313c630cc4fe8a11145a1ecc200885eabcf4d3cacc55a19b8656845d78b9b176a2ec4acf87cd0a6a1d444f18c6329f212b425793f6ab5319ac68095a38cbe4afc26955a188fa370cad094f129dd568625684af28164e5497d8017002a006484d89e114160d4429a87cd1d4953c63248dc31bae4dc4a78927b966a2e8c5bb8b6324f63a02a78c9d713ea28ec4368876a6e34ffcb0f87ed0a9a2cfca788b6c904f3ddc1cc87990f0218d441395a117362ed45d887cd0a6a521c5008baf17621f34acf91590a864dc431055a18cd6340432f861509a5567e5db87ed1761209e1cc8dc30f321e04413952d96fe2f3c5d08bd30f9a14d4752946986a20dc2413cf770732370c3cc8781104e2e145f08bd9174e52fca968e26904f0e64a3c863508fa370c3cd87990f0251a4413959917462ea443b962b146d56666e189d713e227d44f28a3b10ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2e648c58b5ca6d330a442280e50b2e312c9b48b8517c22e5ca9c8b5b06a21d1459490630ce62dc41d78caf0d3e2594b30536998522114072839910a64bce2cb866f0ce653cc5a58b491c3e2d32614c0e52c922114072859718522e145f0946f172e2d6c39a87078e0e419a614c84501ca0e649798c2910a54bce5c38b9916ba0d44a8a8ebc9853165c614867b0e6a4df497f8b48a3a72e249d28b929f9326bc3144c298b2e4bcc9b840e59896211407283ad07d20f4c1f5915318522f2c5be8bcd16a62cec5b4939f152a32d624a8cb51f0530a699795ff1852198487f869e985319bcb0740e5989621141cc885323a603945e58bc5179a2eb4ac287351272284451589b31851160e39a8911186614d43c194c30b061d443f58fc898532d4cab18dab10da30a2072cc4b23a60e6442280e516fe2f4c5ea8b5522a62ebca368351111a0d2c8b98e8b146e1fac51151d38732214c337869f0d3654b495f8667022e4c7c03d80791e6612b487a85cb0c3218343f48832832b0ecc98e40e58732312c422869f0d360dc442980e5032a2e14a76835126d106567758371032a2e1c59583510e6a45520cac157111a06545338ae516f21b147a788791de221d423e8b810fd61434799834928c106561b891d306a210e4721834b144a1434646847d082103961b8867b294a03945c38ba906a25932072d371111a055c03283510872390c1a58a251aca32342088ed908fa3f1c76194e6818b03140ca80e4a9730d44994548f8f0a4a5297fca6715ca2de45c38b8516ea1b147a795af10ea017c51587f9091e26dc68d91091a0e4bfa89bd647226e55a29bed37d17c22e645958b5d270f0d448eb537da6fa0d44b2b537d969e2d6cb258b4aa5e74df49c3518ba3ae2caa625d18b06e221141cc92f310a60eb4625915307da4272625c39910a60eb42cb8687291e198407584d30bca1adc0c18e7f17962af457c8b7d179a2e3cab18c4b2a121214ad98a2b144a182c4a58c8d119d39fe1d685971cfe2e145ba95af088628ac4db894b1b562c5c83183ed265e4c9c1b94e7f8b2e01941f683d70e6a58fc5f08b9916e6410c73f548f8b2e597c2cb948f260740bc032951329721cd4ad195af14ce2b945bc8aa916621fdc3fc8579145628bc3628f4f0f0a59d2979c59706e24c0c5bf8bd5178a2e44ac996490e8a4bca981c59706e2211498186490cde19cca798bcb1afa558c59085352a6953ce2cb94f3170a2c5cb34cda12b5d53ce2cb966917c22e5ca9c94f2acd30d44ad78a2b136e32ecb3291d715322c6c56a8783165657648635665971240cc58c53038b2e0dc44229303291e597e5e595852ac6545639a8d60a91f165ca8a8b79170e2dd49b886c51e12523aa8ac59706a2545478487352caf557cb28c59728de2e5c8a88b28aabf3584ad75515acae165cb2894a5976a51bc5198ba6a91f454458b518b86e221141cc94a5075a0fa41e983eb109e454c8c5865f0a86557ca8a8065264e2cc458b8b5f0e6a1e14a47555f96762c84a558b68aa2b4cbca8a888d1686583439a9124aa2b2d145958b7329571cd43c294aaa3174cbcaff8bcb23162df2a52c84510a6587c1a5915326072114a8a86490cde19cca528b87170a4c0c5be54a586e221141a894a50872597c6be8b3b16421cd4aaf565f86a25294032960f111a2d141df8b2aaa2b0dc499091d314ce2b945bc8b87170a2aa45be932716621b1444693710e6a1e149428ec11e9e19ecb378ef1144629d458b8b810fd61fe46d594611926060c4ed8deca3a70dc4422835100ca474c5e58bcd175a2cec21c873510da21045cf838f0cf6428c59051d3908a01941b8835123a62f845a284390e6a21043c2838f2b6e19eca8a51d3908a22345da946f0e6a28cc4a08ba7193a19eca76509d8b2e2dfc5e98bd5178a2e44ac98b2324fe474c84e563f8b2e3d8cb1f8b29172e1d145ad563fa65e3584ad8556997c22e64b1f8b72a26f165c89b8b71176a51bc5949569172d44de7b191372cbe431c66e86c514622c7445b83b72139597e5c58a6b15d23d3c65c513794c62b845b28b611e9e44dab2bd64d175159469c3964d8e6a14d49a2564b8d8a431ab23ca6715ca591c5bc56498b2e2dfc5e98bd528da431c5c85647970e2e145af8b751e9e34bab1fccdd0e6a0d5c6b04fc796e62d8c7e38b64ac572f345a98b3b178e2da4b14c7851231587eb0b961f0d6d585e2f99616ac3f06940cf850eac2f17ac41e561388723812b07d4a52c0e2e1c981c88d1ad64c0ab03c065111a57d4a4c8b4520e62ea28c5d18b164157fe99795ff2c0e2d24a6f8c97162d581eb038064abff2f845da953f2bfd581ea4c888d2bea2dcc5a283b11ce9454e5bf915317a557fe9978a8b159a2c245b88b4328de2d6c39a83b1263957d621c9498abe33c1c0a555e9a8de532aaf3cb551b322d32200c11523d10e661cc88430801305e60b9030ab6f2d745d48eaf1689568ea89806526e156861d883bf1629292652491ccab3b43d400a9494ab3341e44eb430784560c1a9dbc157276d54d606b8a2b136e191aa96c69f0d364afca7d5527970a2f845e58b29172e2d6ca78d5390e8953b6a218b28a95708c4a47c0d718cd4da639a90e09ceb473c5954cc199821d92413c5351751100673a8bd3073210046998b7f0f361e6441393692b52454a9b4cb7f16aa) (ReplayFast.packedGroup 6 0x2cd43d78b4c9afb4edc5aa499f953e03941cc899f0cd61984ad4863b14a730a43988729033e07040fe499f81ca2a7c1cc899f079a0f5c1ec8a5316922cc458b803316ee19d49088e8494a72a7c4cf93cd07b20f5c1e680e52a12294c5aa8b3d16460d44019934f1742149c33a922294a72a7c4cf83cd07b203941d6839914a60dc49088e8524fd294e39a8a9f133e0f34a8483d701ca1c1452991691af9294e54f899f07ae039433a83cd07b20eb41cc8a5324fe297c5508add16962d74447936894a735b47928d332bf61304261949f273a178ca159301002a27c40118a12933f039454f83ad0732267c5bf8b7516be1cd4529867907ca0fb46148b49265e2cc4adf8b7694a72dd45bc8b7f07322c5c5298b770cea18ec74287311e4a2204afd81c3101a4e52529c5350a9a44c46df8b3113820f8c6498db51691267e0728a9f075a0e644cf8b9116d62ebc219847f06ae294c72a8c2f16460f941f68c291cf635b45ea8d3329dd3956219895512ae289c4c48dc31a662f54447961110b5294e1d686750cf22e84591853522522d541f18a531679267e0728a9f07321cd475b899f171610cc72a83e507da30a48b48b9a9cab2d941ab8b8b08660e6458e8e55173614d43c1909d176e52941458b4f07c62cda72ac63b1d0a1cc479288812bf6070c40693f6933f1cd41cc899f07ca0fb4997898912aa27c4614858322fd30a631d8d570e5205149a0499f8e6a0eb41cc90351d0a39546148f631a2e4cbc1ab83e316c62cbc6b5886d133d3a1631d87310e52067ca8781fd013a026c742883d10761f7c40e50359e4a2204406884506e21314a84932f03861cc431d91cf1ca93ade39a80e5153e1c141cc86750cf2395481a8b8b1afa2d94219878306ae42746148eb7294a0f8c5a7509d96ca0d5c3c185350e6a220496f8ea4a06b19d433c8e550e6a0eb4382909d18523d8c68b932f06ae0f8c5b18b2f1ad640d44cf509d875a3c94699888108fa1fac68b932f07c635acac34d178e6a26244aa89f1185e160c5b14a9f81ca0e6442986750cf2015454f8b7f162e2ddc68b8b75108a0dc478a80331661345e429867516ee14d43358b790cf22c5c02a8d1716be0dc49088db5170e26dc9e84d178f06153439a80f51b7e44c489989c1166209144f2909d054d2a7e072839910a619e433a80550cd61c1454f8d1721a221141b88f1522564ede5918ba1167a00ce1df8032a25710e41a8932322562edc9a98d7ca2571cd45088989128e27c48518583166940d639a8d6b185240d46be8b1b16c62cd41ab849501ea0ee489550d181ca0e64429866b153e19e433a8055108a0dc41a884391e2a4edc59e8b2321a22e829dbc37106a21cd499180d708720d4450889b3144a251c6da80b10e9e0de278ac34b05520aac10d93a90482143c17f8f14a44b21149974eb79afa2d949e58b368ec71d8c3284e55962a0d5c9914d178cd619d47928d33110257ec44487eb1ca92a7e072839910a619e433a93b71a2e2a7c5c88b2316d62e842198357076e14d48948370953f214c33c866b0cea1cd454f8c29111e4892614cba9176e2cac5b9854d1d6d2a7e39a88530cf219ac33a8d33108a0dc4614932f2a124c8c54f83bd239d4ede1cc88530cf219ac33a884506e254241a89211276e2e4459194a517a94ede1a8873524fe4c8c1de8b8b26362e22991c73516362c7498dd0790b0549fe1a8927ea607381c87b89492413088c90452119e4a34cc44095fb0982130c53a4d1781ca0e64429867524222e8429a8d16a423211439a9210a5e70ebc1d98b18a4ff542439a931b16562c6458d8b1d27a2381c2c1521186e230a4721509d8446318273fc357224a3aea6e6c66f245607240e695d50d45312e5538893153d30a69978d6081cb0394440880d1a66370cafd8885108a0dc46328a75096a130c9978d61154e2a7c44984431ba22f1a54fcb75172654246e84a75802a0064991947d00f6179490843c397c251bc50a40e5989603942cb8a7518522a7c1e18bcb16fa2f345c784331b9a2d4cac28065294a0fb45904dcd979a2e3c1e683e316d22cec75d8955276e1a7a54fc3ad0b2e2f4c5ea959324fe427451390630ce60f949978caf16d50f0e6148a7501ca165c62583c3170a2f845cb9539153e2d6c817874507da2ca254fc735170a0f341f18b7116861e1475d824f12b227d434f87690a8653ea1e1cc2914ea03942cb8c4b1b9a56bc51589b707862d74a898dab07da2caa1e1c5972b5e28c445b8a2b12ae0eb4979866101d639fc5a58b4907860ffc54f4dcd879a0f94a96869f0cde43fc3304c2994ea0394b248c2917962df45e68b8f175a1cd46e68b532b0a44de49c93d09b9b0f341f28b69253e2c82614c59718524c0c2cb83d707da44da614c597079a0f9489b4a7581ca30a45e58b7d179a2e3c2198a75108a2d4cac294a51642418c3398b690cc203ac9e889571b9952961de80d7214f429c9e850978f06571253acc29178a2f3439a80e5171e2f2c5be8af9157a29ec2cb8bad108a2d4cac28fb7127228dc5158ddf14ea419c42c871510c21fe436c9096a53f0d5c4c48955253d4da639a8cdd2b66431c51587f70ff21b644db893911a218fc1ae835f23b930a60728597108a30a49b48b7f17a62f545c8959324fe2d541a891d7144e2c8c831867316d64df61d78caea317)) (q (ReplayFast.packedGroup 6 0x56f61a8950d131222344e09563965637ec5b955358d721bd437b908927ee48e454b924707a612c4acb55338cf601443cf8f810e02073c0e28efaaa13005400c801713c145a61de8b14880b228c202916925ff210c5c25169a5fe45a499dc8430b2d4bfe45184050d7245a442192d9972e1c1c5f05169914610146324fd1973610b48b44a0785f220e2202c85506c610145bc8b7d16ea224c97f8b7d11261ae48a88b1708861bd437b9395101a220c18f84c11d522d7c1d78a3316ee1e64784883516621f2c514440590aa10142cb950c880b281c1b1950906a21ae43ff86f50dee220c23e8d112a1a4b645088841131226cc4a389691382582ca4b8da7055a055c6d58f451fa21e6433d8f0910a60eb41ec840518d20dd43e4822301961734110884112ba28444a38ab32a6603ac01c80c913464c727e8cfd1173d281e35c8a069e8b2c844498b189897154c74b4a0786a20d8c50392d91422262451289471e8a27046258da7171e2e7c53c8f0916754b665d6889317153d161b1950906a228944a38c4b164222bc5c74a0786a2358455348a381ca2f4439a8a07114603945c1839906a22f445d98a1113663a145d2963d1b562c9a503c0e517a21cd44518a0701ca2e0c5ca8bb317a20e647a2510d8cee07c43964f458d4e10b41a88e8514222e944a3863b115e1ca433b8b26940f03945e88735140d2a4633b863b1e89281e0728b83172a228c5d9839915220d445088947172a2f44a418351085a22bc5938a791d0a2d045d280510c7619dc50385a7267616a2548c0e515222f7272bc48329d52a460728b8306a24b62503c63b0cee56f2451c0e517a21cd40728b8317a20e64886956317920d445d996130b3a3edca9a89e31366270451b8bdf2a2e3e547428e9706de2e942aa906d01f21d743c2887d168202441a587d98c6e228a07cc85515922c145438e571f96230c035887d140e1fb43fc87d917d603e4548561386a22f74a4d8439111228449a28d5d136628944a38b6f1b56217c59387cb2c261d3c6345613875a0ec45a0834b1e92534ca5881ef0a19558e5e88bb306a254d45ef95171d0a285474b875d2ac55846449950ca21b0d8c34380e517061d045ca8d332219083e446820e9ff31e147fc54a588865292842c88f2109377ea688ddea50b22349424c1f869e307a200c01b0801536e37994da92ef029c4bb543983a250e2affc88f10c1530e3c194c2a4d3116c9344d73901e35cc8af8d1511021becaff560f901e220437086eb11060744affcd110efe444c19287c92946179c9c7402f8f0a00ba107cfc1041d495e0139256919f182c4674ded9f8237b2312cfc10c4949664469258ab7f2244b2e5185997646127a7c88d1e9d3a2e4468e8a995705e46554ddf90d6377a684c3bd1a1129261d78a4885370cfc14d55b3911a59baad4c84717fd399e4468e669a3f155468f559bab36395219cc0a9067154a61dd9528ab47223cb184e218ada3882782c4a71e09564e44795b2a18f223c8634977804a25daa1cc09b28714d76447935ca617223c985525d87a649728b3c78722cd561e3c2965aa8a71cf4a294e1d911a38729d5c78f27552bfe1a88afeab071bb49264073868a01caab4c7e721d950ce37394329a7f19c469f53398c764ce2824c271209154de1fc9536a06b134481a4eb78dba3ada9c6c5d72c85467e04f938c980b175c8cf45218a423012036c30100d9558e5e48bb306a22c145648fb71382276c4f88a371222246c619953517be545c43a87f92ccd54d6afd94b11109395e16b8e57182a3b845eb550d86a2358472152e787ce4b9aa79c0a7015213baa77c6c7293f076c3864fb3891a1fe443d4741a9aa2a1c5648bd117922ecc5ac8b9517be545c1a8842d090a419c51c8a37147a346c49c896513be0dbc39f874129ea42ac84682251f6550ae3f8825729254f2e3628ef089d70cdc275510d81ca2d648869491279544368868884a7972f445eb873d16b20d442ce8947085a0dd4749902101a254345828ac914d91c9e33087270ccd4ede5a98b13168e03d41b7539dab062daa9c3c66f0cc2589c32f53739cea2d729b4c89122a14d3eb158bc4a68320f47a4863c81cb210c0725323a43a0dd26e6c881110a57ec4068dcc9d772da475d8b3aa6372e645ae8be1170e2f349c38b2aa6034b8c15452bd8a864af296fcb231b42390a60fc0d70766307a93fc67b26e5488e4aa806ea42319e4868513185560a9c1a0827a87cb19e41f288528ec32c549e8895712721d848e650d187da214a81ad2f3076e2c4a3d7c19f03a503961cc80e50f5e2f4c39a90351eba19ac2a190d11caa21144298b2906e20f4c1f480d716e22d0ca988c678f0a319a868c66b0cc20e64ad48a538c76294c42950358f5e2f4c5c280e507322ed481a934b21a140d63d78b8501ca0e6481a8bb517a630a4868cba71d0a0d4484ec84516b53a1639a931a985319d44298c291d0940d63d78c649d6f19ac33093191eb939ee29a95c49cab19e41f588529b9f0d5c21c83b32251345e219835129492a7e1ab83b71b9d267e2a186230b3d1ebe0728399153e0eb44cf83d326960f7c1f483eb2b524cbc6be84911692160e5988b1700662dda248c73509222e6c5a79613166d124639a8d6d1422262499189e3128e26544e089f11a2e59142708ab3049a433c48d85830922) (ReplayFast.packedGroup 6 0x165c1b886c317aa503c5cc8be116e6110c1a783af208239d40659421285a49fc5d494bb27074e0c047542d8402067429e542197322dcc1d7834f08862f545a294af14524e0e3e595d6a6e3026c0bb869f0d4617947ac93210d6e109c0d18cab1ecb3d942e8801f05a13d962e682cd012910161b888430d863acc63295fb26e21ae437b80152566006400b93f7007e008c2028f65146654243cc867b25e94dc675988851a6652a425f8dc3002a006493a89130046282c44987cd265126b633c926c8d874dc45e8873526e21b0c5ef8b8301f22d644d6951717a24e0c4238bdca7072ecc68f8bc915922c1454394211e9e21d478d88790ff223344d593831382276c3258a710eba56cc31453839926289c7ca92589f4f0d5c7d349ad908e526a361c6c326e249e2361d37117a21cd49b880f917062e545d98bc916b22b24543884717ba54844518cdd0d8628ac51789b71272277c31f8f950c820d7c1ae85350a5e227445289ad11ba18a438981e303c2036a9b8c0f906e14d4e4f89392a4c3224c451510ba03e4e52666cdfb15ce2a7a451ccdd145628bc4db8d1b1272277c65d863f0c82433c885835f06ba42ac386889903c61f8e46c80da89ff1f2c41a40f9914606545e88b8301f213fc39a87e2921f200c41a47e38dc2018c1a88bb317a21ae47db8939138228ac6d38ba5121e1b845ef86e30dbe534c1a1863b1dca20f43f5800510ca1f8a487c6e30dbe534c35c8bdd08723edc4e08da7174a0d0c31d8741907a1f2c42f44ff832a228c07c86e10dc61b7ca698b8317a21ae439a8bdf172a121421683511f6e28dc833887d29061fb427f8bd681f306545e88735032a2f245c1835117662f4445186b90e82243c5ef8fb71282284474b89c1146e32744f1836f24c203ac83685551f2a03e43ae878510fa2d0423e8495199a2dba930cbdd28f65432487c6f51d4252c4a174741832a2ecc5c188a317a21a1c1b187411d422e541a88ac9160a2a1c35c880d285a2dbca48847f263912469c1942e832b228c0ca8491121e1cd45bf490f8dbe1b8c48788430e6a2f4c21c92b3175e1ae41b18a8906862c8c6f78b6b07a612b46e182f10a1937261f4879f10a5243e42186e10d721cd45ea8b91218e2f4a294cc7d1b4d124645181950dc21b7c37186b909222dfc5ea8fb7146e14a45bf8351128232741b18a8922562c8c8198ba08a532e44833888f10862f4a248c8a3032a1b8436f86e30d7212445bc93950a524e545bc8363121e2ddc2a68e97265e0f4c25683a5074603ac1328dc90f0e2cc2487c363225514a65c3868710862dd41828ae514ce2aa45c2888f24c22ddc2a68da71d2e347c4e08d1b06a60d546498a390a6221e4778848f115a2fac4d4889d0b7214a4487526196ea2e14447830515ca299c6a287cb189e28ac512893919060d4c1aa8879091e44b493044919086124296cc6751aa512461a888a3032a1b8436f86e30d720d8c96c8491176a25044a18da7174e44ae544879926e1124637186df0dc21ae4a86836325b22a24248879b0f3210e41a8836322562edc9a98b9aa25728cc5088b1b166a251c8514491a6e201541a8870506c63c548958853075a0f4c24853718cea18ec9c8933180a649aa544ce5503f60fac33c918d0f36015c936815502a6041c87a80e7068612b45444f1587d23c549c852d986a24b645db8b8b176a223c7d19066a5b34b641a8933126e22e5c7db8a111382251c6d38a79174e3c245a153718cf20d4421c8a3325be28444a39371111e2e243cc8d451e12214c3e58b33075a28a29b8cb99175229e47848b44a6630d449988b97165210b49b1ccd9115d4cc61a88439146628444a39331111e2e2458c867501ae4d8c1ba5331973222bc59552dfa81e223c93a52d986a20d8c96c8941142226244a18a25146e369c6d295890f964b7c6a2c7990c76351296fcb8920ce2ea27cec34126610656451819510861cd45d78bc516fe1ae41b18bd31f3a4dc45ea9153111a4b7c84f8e432a6628ac5d089b71a3618fc2bd864aa6e31bd437b908925653e765e98bc516fe29fc5c88ebd112628ac84f89b71a36192c2fd8f9ca6670fa41a58f4b0e020744789470790763afc41a4405a4ea244c91c91d725f5065645186b9032a2b045e28a7f16fe0d442028bd51f6e24e44a089db146e28ac64e906d1086083c5e944058dea1bdc959908916fe2f1435c8b91080a2f544488706a61b28dc833440596fe2e445e2961118c9065645181950809386e259930c832b210c35c819516f22e145be8e1b170e22349998b17231a4dc2999cdab228a26cc5af8c8313d20f4c02f90f90c9d386e37a86f721124e520cac36310861ae41a881952666463470d83512a6a531c5d3553586a2543474b854d175222345cf533387d61ae437a86f72112005487a801927ee005c01f94951d2e19ec2a69508832b0d8c42186b92a6a06549998e1b976e2eb45da888d2afa427c0328a250c460d2c3cd8c831c3620ea999c35126664554590533386a20d8c35c95bd16122b345948e971f6e2104508854d13820e3c4d98ba71e825594836879901de29b47098c53077e1c049998b42ab7b0d44a868a11111a26cca9fcdab165506560ca8bb7175a2ed45b2888d2afa335c5694195832a2c845e58b69087237ba0cac3512b7a2a2c5848acd17c22ca4a9f819516e1))) (q (q (ReplayFast.packedGroup 6 0x271464989f52926530c3c294432765406e361802110861e8c862901b2b820dc42689051157a2f345e58b6916764e7c39a834f04621e141d88989122224944aa89f1186655f2828c6c30042210c3d190c5203657041b883f9231e1cd49db873506e21b144468a33080a46343cc8fc70fd63a2c1a4946100f6115482893b0ab83210c1a5879b07d24cccb0f87bd23c61a7c03e80790fbe114c0bb95d7107a143c7c5863d25ca07fa80dcac115fa2f145aa8bd517a62dac446834f22e625544e089db146e0dbc8028a231e3a017c1c3901aaafb561c2968285072237c424e8338a76f2d145b982310f0a0ec41a795b7192e4634595518595ba2a845ae8b47276e270468d8c93144e4612828c47d20a2017c01380d715aa3d3a7e3ca23147226dc49c834f28e910167e38ab1169a2ea45768a6f0809463e5ad946f0e6a55f48c68ba72bd214d43c189c128e239c44f2834b0f361fac27f8750a18b008436184a507a60e8c1d2966b00f601f43ee90c528c2450ca24879b2666463aabecb71228a2ca2202cf4f080a288aa9dc6c506de270468d8c93144e277451c8e8319762c1c42e95710e1a288c02f93b5035a0c6424f51dd964a45145b64adf95be3bc249fc9b7127218fc1ad835923b913ae245887719e63c7469587f92b7e2fac0468a31118624fc45b81e1088e13aa010c845004154465f094bf2a75517e1ad88a0843b0b34a88945f1002005c0bb8427043a498aa9dcbd3172e2f845a18daf16e153f60bc84cd002a53f4211806d241d54ce2158e32aa23200c165945ea9cf308c03f54cb8c6e168aa36ceb32bf63f049fb4d759f1643d46ba92469e873accafd8ceb1e8649d2984d11f05a149fe64a8be0a3f3154cb0a51379d6657ec7e09238a1273accafd909b1f831bdc7d9c4bf11093d6e1a789389e871bdc4424dcb936e36aa675c4bd097e49d262ac5cd1ced2fbe227911f2346032251ac3a523f20eaa44fc7990cf6267a2cdc87910ea11f43f58f7c8afb0d3c89b440580be1b145198d1f0e6a0d3c8d3893914221d7424d89dd13c6599a010c6c310860dc42028597146a027c01086b90c22186c30f889f0afa2ebc5c58bb5259628ac51289b7190636ac69588791de22c745b2847d17620f641d18f7d241e09d43e59533011e2e6a2bec84306e210140108a350c22186c44f86170d7217dc2cb86c30d0e15f496d920f02e21f2c3508f59084611f45388bcb17a659446cc8735174e1e6433d95330b3e2d0ca9885270b3529c684988588afb165c6e1857d17962f4c5cb8a8b159a2c24a5f8bd9247e21d47e98a39146e0d4c1aa89b71a3627fc7ca864b0aa622844d288c50b6a1f443d8457d9b86165c2be8ceb08862fbc5e38a711de12fbe9658a33144a57046418fb294e3335c6e5489f8d72165c5ea8bb70e6a28cca888ba90cf61e64a99859f168a149c118859b8f0a379a010ca35108610142cb83710d864c247a187bd24fe166c5d78b8b176a2ec4965959f0f9a28ac5128c55011e279c4db8c830b562e6c6968dab241a1a8c5f78b37163a11f40bc94e70041166e4218371080a28d436193090f7a49fc7a185970b362f2c5e98b9715162b34584946f17b23bc47e9923f147228fc1a98355136e346c45b8f9529963d0432587990c6603ac2a185530b46167c45093cd0cf623141d28b29087e3d6a2cdc8431b8617dc2cb83710b3651b42becbc517222f3c717844325961f343fa8a2b145e4ca47338ddd13ce44244ef835506da1d4c538857d113d166e42185970b3633ae7e08b8e8b370dc442185971b864b2c2cd8a2b144a26dc675863f091a14d4ae08b9e8b3715e41b888430b2e1b0c6e19309259628ac51289b7190636aca9d847d091a57acae0859b2bc62c84a73c3ed19f949fe2cb927f17311ef62e587bd25b549fe5f08443179a2f547b094bb1d7a37743198a2b01ae279c5958d2d0cf62d147b2c051225d3d0e51a809f013a210c202859706e21b0c26695e502e24b6c6e1957d1ceb2f845b98f611a9b0d3c9944a35880a210c3618a350e022b2c22781cb039e07447ac8429223e1a8423d807b034203247b24a35908610142cb83710d864dc473a927f2c260c1425b95bd2bca370ca73859b176a2f2c5e98b9715162b3458494bf28de2f645a188750f0a28e451e8e711cde279c4ef8dc7146a3d0a2cdcd4d175e2e2c5d88b3725961f343c2859a9a9b370c2cb8d4d28da2f145c88bcf259638bc3e68a2b0fe64ca44db910906aa30b444f4d4d9b86165c6a68e278f06389a6a6d5c1171e2f1c59d84430f9a1e146a655c18d8a347cb13835306aa227c7e0ca6b15d257045c9489f8d8a4b2c5158a2f136e346c4ef8f950c7e32ec8678fc1113e1662b13ca111fa62894a705613a5f600549598f8b21ea006400b891327ee0eac4bc89a31e9e484e3629212a4ff4dc42cb8bd5281e2e645f084b72b7a110c39a95e517b63d8442e8ddd29ce4ca4515836d168a279ca474e758d86210c9b8840506e239d493f95bd1b8655f6abe8bb517a62e5c5b88a8b159a2c24a37848b075e0d3c98e557d8b2e55f45d78bad17162d9475e959f091633baabec5972afa0d3c5b58b6914c62b84ae08b6cab7b575c3ef8f2d23c63d6429e557d8b2e370c5088a252a6b21643e694e0a4ff4bec00a92b30032005c93a891327ee491c4bc89a31e9e34ba73ac843080a) (ReplayFast.packedGroup 6 0x471642288430042475437786f32316463ca3b8017002a213c202518b896e574a88cd1d31721406e41e883306420d32805cba127fe2cd46d78b629c13044c805920f0916406c5aa8b2d169a4d5c5ab824f0f0e21dc7048dd4a03755f45918b1b16222c943c39528a0172d845c48b1916662d2c77dc34f23893b065948b5b168600cc5d34d0984623b02275cba70a6a51c2089c02109d621140898bcd1a12210ca6c8be116e6406c8c586ef0de63bea684c113179a0084275884510865364af195dd17c1044e01084eb0cde2114089884306e253642cb901b0d721bbc3798efb1a122f4c59492f920153bee337884507da0144ace8341285a4b9477d815506460424a3280e6a037210c337884520364bf432f866107da4dc42af810921ea3d9c1a0825f25c934266e18d09172244645c94d09a41e305c98588ed8f9a2d5a089c0210f3613ac337884510860dc42cb94d92bc65494ade86b90dde1bcc08988ed24ea574caeb847d14e1044e5948b9716e2044c245834f059a58046848f2d08564dfaaded5bd25fa19849b890f4abc7210c337884507da0144af195bd25fa4dc4ace55e380a21bbc379959d2ba60d0468892e4a9b319bc1eb91dd29b2461497e94fd822e43d2776cf6702323bb2476d20f1a5628dc51e8a2713be23b2907cb472afa2c52089cb2916b62e5c5b8834f0916372c68489dd0856044c35c8e148227198487d94b5022658cca7e8325252d13ae422884309d62f845ea85971752023c3e594bb00424754aeb920f0de6503aaeed18b16e513ae42284eaabb32894641953aab8353ec3514f198f063182476cb070e121c343e5862303c64f8c91c44eb91da210c2cb80211e3213ac339837120b7370c82d8b91182e2daa82dcdc320b6475c60b91d2a3af2d8c7bd808ea0b72e5c5b88c1789160d3c1d7905a89d754942758b9116d62c8c5aa91d717a513aea92859704fa305c275946d946e289ca9a4c1796522d6c5cb8b71174e52fc06b848b182e21da78cc79b108600841b891d50d721bbc37995b328da0fb4a9293831e3156ce5c8958117a551b69c1946c94e31f2c5385383ab022e249c19274ab034b2c5128c831a5621e4923847d2ba551b65cb8b71174e4bec39a87830a6a574c16583412bae344479682a326fe088c215823ea3ab56f4ae04f19972e2dc4a368d2a89d713ac5358aad15d22d845c48b4b1e3a1e0c04796652bb21f5c4db88791a46577485f44eb8e6a3c648ea8783011e56cc3eb957d15ba2a8452f84eb168d55f66d092ca9e332c4c2be8b1491db00841eb91851e32210c2cb8371108a4774ae088ed16462f4c5e78da113dd23b601094d901d60f5c8c28843108a4774ae085971e3256042cb88ed147228dc4758a272af953668ee83d712a2199c39383a504c21a8c25c8d1102f253628eec3d7230a47748c755c18f7a4dc49155591974e2f643c18c6119963752abed57d2a6a2ca48d48b5aab032f2c5cf93a5178d47761eb918523b923b62cb88ed2afb474c5cb48ed8b2e23b468c91d52a6a28ac47593a5240547565a68dcb23a9346658d93a5164923b6a5f8b2916b62e9c5ec887723521e0c23e88ed1a320e8a78cc3d71a7a3c628c5d18b16b954ee80595c910f151b651e89df146e289ca36870ca73f197c33090fb0ac64e7a862c65f0cc24afc8625525971e2f2c5b48b2116a653fe1a794a4a9b70c8c1948420a8db078c58992cb1651475e1a791d6a8870e4c1ff9590a76f01945ba539fa1fe4cb6351932d0d3d462e1a7918aa5f3372c51c501b8cc24bf4063901aa4bb0f5c779471183c61c428eec6ef0de619647c58950a31f1bbc3799524a30b12dc97c513ba9fe37826ddc3af076a2cb2645c3af1b751c463888c8b1de144de06b9192a20705e47138115096e032421181a101d139a61278e68a1f7197c3308523218b43fc351509385fa090a828c65f257e1a6a80dc66125fa4dc408c4fc7860211ea69ec10f1a793c6633990631fca12dca6d4e27a0c6043c1ec8fe50dde57dc8f44ddd9a220e9a202c04100860e9a010c6c3080a51b40104acb8a1a141c0ce81fe80430dc42028bad176e00844218bb5111a2ebc5658bb10f9a27bc0478a2b173626dc8c68dab16392b2e2028bad176e00844218bb5111a2ebc39a8ab509a21b0c8628b65069e570459b82310f0a4a141d8824f131224944f88a37050a4b3cac38f1d0fee0ce2202c84500421b0c20284ab211257ec44290931f824acc35c8d7514664514a84918d226d1016010884309a21b0c1fc901b1b8610145e28b5517aa2f3c5e9888d0f9a2c1c9948a2b069e26dc5b5939f24ba44ea202d01b0042210c36183f91596370c2028b5314f62be45e68bc717962da43f687cd069e4cfc5098911108228445cf89551382280c1c789b3231a315cac08b210bae0ecc07a8dfb15e630bc78c90fb0ca2112488144059b86463c2028b5d16e63d841a78d9914222ea44d9918d2a7d1016362888d146610148c691851f8e1fb48ee4acb8d86008480d8acb108637745e58e27173d2b2e25283d3074a0e8c8c6919b2bca10a488f8acb1c7537763618021094a0f4c1d280eb070a406c26883f906e241449cf8f611b322ea48c68b2b2336035ca0b842b1bb94e7e446836f2a7627046498f94a0a3008436184a507a60e9407583a3048a406c42184d117c22f647a094bf1382)) (q (ReplayFast.packedGroup 6 0x19bc38885c7022646349cf400f8e22210c12f85c707f2044c0108057001e1ae437786f306e22114275934f139a09dc08c801d28ee129c1a18727065e1c1c425884d1e0a14349e18455083a07fc2e080e702a21a8432e94628e4f1fac19384210856278439341198ae6272c08c49cda69e0fe42758017094e0d0c16384210856114c1218f750e0e1e044e689e1911a2f545a28b731ec2533a4e6cdc3297621745158a2513ce320ca458535156d272e0bc801509f2129c1a1845508520c9c383884b109a198c286810903fd1c9ea5d841f9c6621d208cca0f13c2272c5058a19139a286c50b888d0f0e39a2007c84304be171c08980212a5a4c844228243001e006c56384a9094e09e4110841f0d461c9c95f81190ce6197a563c00f003e1c441fc825f0b8e210c42284eb06e20084a9695e502e253ec35b85430ae6187430785d30be617dc41987811b864d3c567888d158e2f3c5d089ef17d2337a567cb73159e0d3c83c4ac7a976475c5638e1f0896112424e849b150627bc71c8de095072a0c5628b011819003e42180210b8e54b499087110226302425484a724560b4400789d52ad615a4ae0400f82f2003c94b4c098e22097c2e38845269e0fe442184eb06e2044c010952d264257ac5f295e513aa05c4a7d86b70a8615a42f985eb00320d0cb0b88390f0221343f58f05085630246e18765158e440c4f84e1fa97644ec5ab8b3f1a122e8a604cbd5179e2e844468e7a958f370ca5d885d23ae28ac70387691bc2093c59f49d5808a010433347119086171c08980210e2219bc8c68c090dde1bcc82d89d5158e3d9a604c66125fa43ec87f8c092bca006c25481189957090c7ba4c09a96a030cb1984a719551c46421825f0b8e044c01087110dde1bcc82d89d5108a2744563c017143b129cae949d1958e19cc4e849d58de61bbcb1984a7002927464e589e11436274477d89d48e230084a969321143a1c4400f82cd043a1ef41218573044253ec13c800f09f11c4601087110b8a1f74ae08c0900891c4601087112a59097e422802102260fa470f86ef0de641941f4939106961e6c339805505520aac6888f8b0646097c9d484209c3f0084089884307d2171c70f802102260fa48325143819211540744fe18766384a70fd52d06961e6cb0f4be5813a026c0bb80951cee0b442f294a6943b58cc0bc84a9094e335491547118d6e05c435187270b9a01022e3c8450226129401083d318e6045c1d18fe50b8e1bbc38895968b8f044c25285c710860dc41e983a3048a008463981171fca57947758a1d1b86387c7608fe10a1a14241a1842b27863e2c2de862f17ca2f144468bd497cb440c4f88be4a2072794513885f1ec22234a164fe18b8e044c252884307a600847f28c73022e387c76083a3143a370caf28eeb048a1434284834308564f0c7c5885d0b7a18bc51589e71c0e2f945d08d6d19bd2f965f2865b0c421fac6b5876697cb214c32f878117c9387e337938725fa296c00b4a1dacd601f42e291e30be649948a14711863a0c8c2148eeb0a19171e010811307a631cc08b84a5155e0e8c8ee918519fa3e2cac585c70d461a6c0b888430d6e17ac2f9834b0f3620f2089c0210226039435c884306e221142cb87111fc219cc50e806522a6544c5ba8b5f0e6a305a50ec0210226039435c884510861c447f083710de61bbc1f68597143a440c5e94a1d9fc2165c50e8955146e33e4ac4904317322dcc70f8341239a09149724a1d8b2e2872881cbe1170a2dc4538c7351f4d1c464218597108a0dc4010811301ca1bcc3778a71205e377498d8711276d377608783d91bb929c64218597108a0dc4010811301ca1bcc37786b907ae463c13283a314e20e9c087931b2a4e4e0c5534a7188fa463c2cb91032636549c53894a2a31f132cacb514b8682446613282a8a207043c6eecddd1fc93aee5be8ebb171d387e2cb8b8717322ea470f8be09e332f4c39a8f189fc3165c98d95271c4f33e468cca37143b289cad8471180ca55f458b41138042044c4218371108a165c3888d190d721bbc3798e09143a5444a36953a943b1bcc37786b920b62872704d1c517c128763d183f92b663824ac08fe116c228741a787351f46166a704cb97264a382268cc7111086165c42283710042346433781132b7a197ca888543295e54d45158e071c4e2e445b08b331726093c67d4e279456279c6e18c1716d62cbc8e98b6c8e23210c2cb884506e234643cc80210cde044c71380532296475435c918f096e440c9b5855f0b4a169c29386230e222f545cc8b4517c22f6c22191188e231c449c1885d088627bc5c95383945628944db8c83262a3bc46d58b248e232f4c5e58b9717b21c44594536ba5ea3d9c32e9574a3ab2114421866f270e4bf49b895f72af6287c9b58242a297462c8c795bca2331e14ae244f989f2109a82dc5cd28ee200c8a54fe1ac66005423e82cb10f254cc94b4e0997a62a2c5ad8b9716862c245b89471069e093c29b917512aa27946828d2d20423f847fb4d1982260fe4010884306e221142cb8d1909d64464a5d905b0ce6382288cc3f909d6165c8ea86b90dde1bcc88c91c5a842503a88cc3f909d64e0cad94d199086165c42281130042389c76091c52976446442288431d820dc4221885d145626dc68c9314a85b2cec5e391d38f9a34b268cd57d1a31) (q (ReplayFast.packedGroup 6 0x1ae41fc884506e2210c2ba8d091ada13ac70494dd1cd2574caeb847d0f963cb473d842b0a7915d61b0800f00421b8c36f86b9108a210c3cd91dd00aa27341a085750ec2285ca2d907b0c720a947ce82ff0fd11d861a0879b108a210c5658951226a3e722bad5d32bae0b2c23e8a171e5a4264881862326fe10ac3b04361801e008436f83610cea1e6431d8853279a49aa1b0c00f00421b7c371826b0d7234248c584b7297a210c6b68dc31dda21141b894dd1ada0d8471c8a3910ea15d41d683d91eea178a2bac3a3048a44521b0d4b7174109ae8ea89ca80430fe442283711086003c50c826b00420d846b684eb295e35ac72c8e390a6a223c22195c52a9d0d86010800f04d6210c50c884506e21e6c8ee805506c2278423e910314361aa4a8783470aea1fac41a82ff1f8e0bd4152842702ee516a50dd1dd0f361a7c0bb9637099a516c396834119a527868ee879b108a210caf2817702e258dc4a889cd0c6a2784398950f109e0d1c15582ff1e9125461a08acb106a17b457987e886c340fc5d38bb517a60d3c7424021801e09ac50c8dc3108a0dc44a88d6d004211f41b095b71ada15d44268e3914564b2ca6b94e0909b4ffc5d045759b9a2b1c3e6844317250d8642288430ae90086007826b12a235b450c8dc3108a56dc007826b0042254404f8ab7109a0e9442188451432370c6b685752bca0d841b8484d909a213c50d43619ada466c1ec83a3048a0d822bacba72a623ab2135c7991851008642183711432003c01089511c3e12dcaf595e50aea39e460596372336213c398872d075618e434b826b0a8214940214e7992a235b442183711432003c0108e1f096e370c1ec8a5b23d20e8c07582451cf22f545db9217175139e66b68843108a0dc473c836186c244566b68dc31c7228ac66f89e318c644545c892bb179d44564a487670a9a567a73ccdc317a654c4ac84e1f80324bec93a8017281e00549598f310886282c3c2823107761f3488a93d092a3003c010879b23aa477461489cb0c6a387c0bc963723361cbc4a886a52a1e09842a08347271620ea70fc69f0d46543c1a38d64981757948cd83a4939743d44e54a1987f22114421800f0f7a474c8eb95e1058a1f7ca088c0b2bae1f0c23a85770fd64ce473c91dd09d6387c50c817704be109c23e842b158d47763cd92109cf31ef44e6817704be39e423e82c50fbe426421387c3220610ac3f58ac6a3af2114007918b0042006487a8f8b0aee14fc4e583a726720f6462a51d587ae46128e9c07d0d4a478a8e2d4491e5a1f128c9c6751b923954998429d8f323c2414e89cd107620f4193918fa26a454e7e38420942f41ec50b84cca2871e64784829d139a200c41d513b8e7a1eca881cbb717322dcc5ae8b2b21f7110c60f5099976a2dc45ad8b2900de255464994eca0f30d3c7d15073971655645b0505ba4724fdca8492b32136491c79889d781ea035c1d98049069e093c8c949199b8624646be8cdf13c6318c4eb94f8a0170ab41974f758fda35f2567cbd5176e2ea45ae854d159d24665a68ba116c62e8c48c8b349ecf566c37189ac9e2b1e6c78a921100a93bb65da8bd317c22e9ca5f8e709cf721e466b885a9cd335aca9d8e39147139665c88b3316962e4c48c8b609ba33744a704e3993ce337a1b0cba117362e249ff8ba3298a223c1b04e338f9a574270fcbd517522e645b98b5d168a110c6dd834f20e527864f086790e5137365638443195535ae5c4888f2015342635c86df0dc64fdca848a33256532ae5c88b8b267e2e2262ad2391e625424019909a958f53340564ab7869a0bbc17c8420943718d47a487292a1e01b4afe4a19a5be3cc493a954725651d865638a19156e286c3b08b911d0a2e223b0ce5916461d845894c0d85fe0902604d50f2bdd2bce7e3947e9597026c04f832725c610a421082a502e25532563cb6516e22d845b58b63168e4f442a685350f064c3a55bcb8b169e53fc58e4a1b869e2c4c5a68b5501ea153429a8783213128665da8b5b183e2ca250bc31f1075283e5db8b7316ba37bc59549e18e5e58dc34f49cda4ea4bec9fb940f248e48e4957909a935b0fac0fd89ac93970f5c4a88d110749243e4a38e248e4f0d3c57941ad835a13a22e3c34f075e41c212fc11302ee57acae180948227026c04e8c54804305dc25c911f2a1e5872007c021001e1bc4072914d108621140898dcd2a3e2212089c09d26e1003e0108113001e039435c86ef0de6210c1b888450e4e19bc3cc85c72722454c12f89cb170e2d145f08b73281e4a0c1a187cb121e3d824e5d153139622345be934f16d22cec489880325060d0c27f425fa2a6097c817951300ca0d0ca338b3116be1e1448c8b8110063a2a393c84506e2210c010800f01ca1bcc37781130b8e1c448a989cd22a635ac39349cd9d5227345c38bcd168a2f845b983b12c0d273675489cb111a2df45b48b3b173e57d41d8907293973aa45b88b430e6a0ec4892960c8e4f454c0328b771a122cc2388c3e927220d2c3cd86730e0e015498045c787a6377413b841d9f165022163c0d706f109de1a184ad1595097e032939482330cac3e4400f822600842e3825f001e19bc08c86ef0de621148c6879900a609dc7768017058e129c1a184212786114c65585ec84ef1bcc377801d02f2005497a84f90cba450a08cc021001e) (ReplayFast.packedGroup 6 0x171e22185c699d72f144498b9099bf56d45bf4cd38dea31e248cc78d123130a660480e50d45204e4098972981709a41eb8bef90323b6a5f2c0e50a460652565c8130f9105ee351869b033205ea4e6c26d1f822732507c4bf13a1273613680210f1a3accafd8919900a4eb243fc4bd2789195e40d80970ac21dd2275c2710ef109b627586570dc600843c689cd0de64ccc0e881770136314c13687fd2b86470a136c021139a195c04d84eb0dc61bcc0bb81d10f1a4ccc629887f108a302442186b913a209b422784290fd60dc4215821f0ef615c48c68a0f1232107c4468bad16d237bc59049d181362f6a43fc78d003e09cc3bb87fd17b5195e01084eb0f1a302432b87119b0e005a32bc9cd00421e342758c09032a21fc380865710a60f4c2b387110ada27844228be51852274243fcc0910fe005c565487f90120d0c6bb85ed0e3e21fa2a0c5ef0a812b3e17782d0939b13ac010878d108630244e6801f1b0e005c371817703a2113cae188451eb22b1c6f149cd804213ac3c68c091086211460587fd1d222864a308171159e1b8c5f789cd0b9a3e1c7ac844e99832e5c2458b7098ab192c5b24acf93c22b3c9d64c0b804213ac605809b02ee07445ed4c0b8f1a2114604884313c2302c4e680151853472468e4c0b8f1a30244f0801910124724190918f1069302630d861f0ee92fbe0e781d117dd2f9638093fb03292f6e9848428959f204c16587c91a3a17340224acb8dc64e8427bc01513990c86190831d0eed13ae275802109ee1e34403863501ca20ec41982fb2a1e1a6a50dc56f1eb9272e72a86750b4e372402944fb93ce1d5c1b6893889ef13ac010878d143613dc00f8d87002e05dc99644f7804213ac50d878d09ee27344e58c090d4a13ec9e18349159600642548d671dd113ee27580210f1a286c27b89cd18122b3c5658e771d36148c99c84fa95971e3404d82bd13c2108227dcacf00421e342758a1b09ee1c7442188450eea06543bd87eb101205dc211837108fa12e413991dd09f6440c565888f17262d84b32873715e70d3c8704acb815a21dc2218acb14712b3e010878d09d6286c27b89cb139a302438e8843108a10ac17c806d106a20f43f588090c76006473b81770a460dc4af2877b08fa12e413991dd2132440c6e880ad1456223c565c9b72cc9286e3fe95e114330b143ef87c28e3b507c7ae44fb97c22dc45cb848b213113de0bc8a1b187113ae010878d09d61c7400d801f1b0e286404e88071a7245ac6aa877504c609bc10f93e700ae133408e8845107613ec27b84f310a6109caf8867e958f01ec7ab4abb971e2da48e68b528e3b00843c68a19100e03943ba86a30ad61c7250cc84309d600843c689e109522862551cb5d17b61cdc73a4a898c3218546f54a538582109a50dd3c71c952866422937093c306546888c510eed25463d8961b10ed13ae010878d12a234e42754951908657ac010878d12a2027404f880722d603946aa87750ad6183c04c8263043e3c04214817113c24f0ca25883293c31e3455b8ecf108a3f1a03bd46f17962ed45cb8b7100ee192a4a8c0210f1a13ae4a889e1108657ac010878d09d627344e5932117ca065400c856106862024383495180421e344a889e19b0e005c0bb95e492a3210caf580210f1a13ac4e689cb12a2148c73b86a3101205c43bb86b7063a17cc2f58836939b010c022877a93971a6c34f8177032a148c02244ebabd613ac3fe8f2d154605c4453495190864c84010878d0ef61dd440492e305a205dc4228f5908492466a378bb516e22ca46f78b5a8ec3006400b89d48a7b2ea45ae8b4500662caa275d5eb04be45dc00c8017008a0d86a0d8f7284db1ddc136821f2b9e4eb214ecb931576178a0cac77b25c61dd2072c6190c2a1dd2010c00f00423adc3708f2501ca453425e84bf10860dc44228c651e8657ec6998443295235d400c801525660654505834f075e47743e68a291e6109ae81a9168832b12fc25e847d213633ac6ba92fb27ee43ec91c4021801e0dc401081950dba0392010c00f00421b743358f5d04d64d2c36e8661053a414495f86a52a1e4f0c9cb8421094a129c862922b03f6183c398426b801e008436e866b0cc209ac3cc8a52853b05dc0e695e484d7008400786dd1eba150c335866107f221141b8884320a24afc354950f0d464e5c0bb826b218a47748e28d6d09d652bc1b084431cb109ae00780210dba3d7495f86a302ee19ac828950f272e1aa42a18661108a210c83181fd238a1cc46e186230c6a48ac13584b71ada1084215829d06c335b46e18dd11456279c7038cdf174221343b2429d974e2f4c5f094bf16862ca40248cc0804321140078021053a0d8435c86df0dc644ac1b8853d094e4fdc95992472a1215d62a691a68a7b0fe4422837110863c5454484eb18aa574c2ba43618042003c9a58021053a0fe442283711086003c1b0805709d63d9c2ba87bd2bc21f7c29e95d70952416a2bacd6d1b862b3c48c8f75167e56842f1453da3a659aa1b0c021108a3c54007429d801e12941e98c7307460d8414e86df0dc6565a1b0c323063a10a428681fb23350a761e984a5001e21146058fbb1ca900864228843001e008436f86e306c214f433a87990c76214c9358a17053a0fbc0a292d92712543a14ec799142e450c14e453d86c2003c01086e30dbe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de02883e71a861e5c86281370ce243d42b290fb27a6362c84383829b171e5c86290f50aca362c08e801d0a7e3b8a87dcd430f2e01442ca905aa18b099c19f82a8a133041404a856129953f5e09b8d430f2e0f9c028917d02760e0c7eb90f5020a073404a85050ac2421e147877aa0b71594750c62d0b45165609b8d430f2e0f9c028917d0a7217c40208ea1069650142ca50518b4640fe2f888369a8704ec1f3805106961e7497292e70436402c9e98239207e010429c80510f3a18dc6a185a2a07f0f9c02881070f3a18dc6a182390b4617c41a5883705520cac13d500b9fae0aa428283a104f53f5e04f809b067e0aa468885049fa30f9c0288f3b0b4e16940fa85e91f834f4c8f6807e9a870f9c0288fc10212158c2af810d0082350c87a4fc187ce01441a582a925ce086c77c8ec3020e099487a855d1f753be613d809f01363be27ddc041023a3e7611c8261054d3dd62f8883c9eb30cac2f64ef98aee007408e4cf196de2f445d98cf117913aae0e684ce9d4304140f78f029c97184c30f87309c070d8c1b84977869a0c6c18f84208b1726e4649899b13b6162c4bb87129bc708c46f3923701a203648ae4dc58212507c3bf47618cc204343b04cd390a60f8c5ae83d716e60d3c1f683e917320eb44218be108864dca555c84317c109fe221848b25964f4413f8a3095370ef48e846e1848a1de214ec3591f3d080610086e11f3a0a7253acb6116320d5c7ba4a0b876e2c9a4cec7df155620d214ec2010dc234cc14e46318c623be214ed5fb053924265098df289230ab489d43f183520614484429d853a080437094d307e2267467343f187e249e45ca43f1853a534c7e08b8307e22dbc1ab8bb317ae12445e88a1312aa08043708399153e2c9c0f88d571d0a2e9240dcb170e4e2d2237bc4bb11091bc600c8015002e282a248c2010dc231ba23cc6770e510a7610086e1157d0806100829d0042457c407888108f2378a14ec29d04023a84699429d853a08047ac8491040308043788881110a0cb44ce95fb0ec10806100802119a6206c48c86f718dd206e9e2881b07e72a6c440420184020fca37ac1ef1c050fce725829c840308041f883f30042334c6b5891887e708041f895fb203e534a1f8c6f71d5508064218fbb04020fc44448a7487e308047dd86c30dee1bd492583f284033eec1008c6f0d8508064238fbb0d861bd437b94d3278a0ca423e93ab1a6a0fc41008dc49f77273487e49738956334214ec29d12e63e7663780209f0f148c2b84f7597162e4c61787372249304e4a1865092e70a74699829d189225cc609829d29a626744424def944e25945538dee9d7704348c14e9b9d762f124cec1cd03923a6c4ce4761802a1d827abc21f04e53d0e97292e7043609ea53ac881110a12d46248a7492e725cc609829d0d863f04a7b4e638aaa398a72cc10b1cb13c9601e80390ca22ad2774cb8108fe2db26e2cdc5179139d6131916a9b8b2ecc5ca8b6f16b237145934e098a6a2e926ddc81b1101361e6c38b7c9a3b007468e4d8797962da45e38b8f0f9a50d268ec55f25dd33c65ee8bd70e7a2c145648a871b9a27bc9948a2b06b60d6468d893f0d8e23448968e628d8f1b1c8c84c13853a2afe406888092e70a74637442f885e230a451c7371d2d0a7637a86f7053a228c48c802091470a7475043f3900a444a14ec29d07e611e4a17481380723a5232bc795102511e601088170dee1bd43788329064a278496087c90f264d321f9c29d18261bc4361924b0de20a7460986c30de20a7460986f70dea1ae42488b9517062f7466e8a2507e63c9470443f393d2300c5d98b6f0c9611fc2a192c12aba09147eb8b40853b422414e42d58a0e14349e193d30602067423c429d901a0a740108a9b285d0a76378829d1d661b0a14ec6f10d720a7442382d51e86361c32b83f306c62f5c5e48bb3172a2f745c1873711450fce40684bd02f23474211831b24c618dc41b806d0bce4a3216ac29d108e25cc5d28b410f122e945ee8dcd0a6a3a645eb429d8de21ae414e8f431b0e195c00e8eb305aa0fcc13884c128750fce406932f17062e545d98bd70e6e33c45b742d59b0e20341a0826705ea2afc7ab82a51cea0fcc2c884c11dd20b5441b4abf901a090417f8834853b25cc759901f17061bc435c83f104020a7439b8b95157e19f45b74abf9fa22d3a33eca97164d080602b86f10cfa1bdc37a926d0402064c0cd807b033e4f943509087157d25ce3c8897299e311fc6dd8e971082150c4ae8cf10ef13dce13393849ecf2eccab98b6e9ebb0cc4805477d8e6e167217ac7970ef90b5617a82d49eb3386ca904e9b9d361a8a7abc2671eab01441524f438f1e4942792c271015d3bb61ea8051229537f656e8dfd15b13ba61a094809d9f0fcc1514eb7a9222d6274dc6150a464cb273dc3e71ea9387e70f8b7e8bb7176c3844e798e6e2f6273bc0530b4539d63cb82a29ce729e45a04c4b87622dba0b5d29d0d361a7c2e2816b1e5a552a39fc73f189539a612289489cb30f2c1d24e4ba4f2548271cc34704760aaa6f7cdef16b5387e5aa843917a505d60ba932c9c1338242e68571258234448af4e0995960c948af4973903625ca6f7cb8529d62e5a6f1c6f50dee444a6e8c1ef1ce537365eb87cd17b935d626985d1265a01ec98f4d6b89824f12684c3bb1621) (ReplayFast.packedGroup 6 0xd3c0228535268a28cc39b92b30de231ee3c68e90938f1074a848017003200547988363007e43d4019923907d619cca4a441d86c2503c1368af7002e006400a8405248e011401f8d47231a1bfc91c8df927ee19bca5a4361880a491ca078019002a005c4e384951e620ec4022884325f608c4634894718063e0c12783612565101600c8017002a10741e98404883b005c00c8015231e10741eb90f51f1631ec84d918b2472035c93a83bd008a00fc8c893f7234600848e18d470cde1bfc32f51c39e6243d47c58c7b213648dca8451a3802e006400a80451f161e343bd5191802e006400a918f231648e493a90f51f1631ec84d804523220d863c68360a323503c959802115ee1b3c06b801700320054022803f1a1e1534a848d4726d2244a6a3c6751a8d463e87a8f8b18f6426c93a918b24720ef400c8017002a246483089c7242a31928c5c019002e00541ec84049a8f1e646a34e4d8b2e39345e54613834a1ad2084c67100a20f8408681090c260112853c707214e500a8c1c10d02121c4402051698cba073c0ca515d8cde159c3c9865f181206540e78662a287495c43a512ba7363dfa6a7cd4f20ae0434a025119947221f288ad26b013a3e04889c7290e62067c0fe47ef8b621fbc3d851038cea372287ec20116ce2e345de87ff1ef143ee57a82011619180e5138c9310ba216431f82eb031e177c46088ab11ba180c06d836b22c22622301c0bb22e5002600480b90d1e1a2c30185b6a18b1b1435d8b7304022d9a853c63d00fa0d3284ccfbb04023d62217c431085d421e5f086bf178134be3628b031a5d41ee64192c28b272ec43e68592a0a3147c8b24e4d96522e5c5b88be11782078c35f8e4d2585410e2138421039241ea81fc47d0842402a76bc57127ce027c76b500ba08654dcaa84fd796ea223c5c24fd19ef62dc27ddcf6117c13dd643b887d0d9e3a527accbc10f9a2ef27a1c535174d3be631c901a9dc72d9c2458b8c9daf201ca014ea196c2223c5b84e95976a223c5c54d77864235da67ac6e919e9374673581329b17042c0f580e30295338657f957919c1356e88f91a30845350e42c885d0bb206249da4d419dae554443b4cf1936e15e4605c8270c7d27563c68e54932348c45e148d793d248c2144c5470a962fb2091c34f13c627b4601892d071e2b5c144812306ed1c067f683a7074a1ba43728d108dfb226422088c08d87110c853462d8a864ba22f4c36b10b916563ca8c0a8b272d945bc94351715157607285d0867f139c27483332c050466546811882ff073c09b4135915a264c327864b1d2a00242ac410785520a9c1a28240818701441f390c5069622e49738f8b03de030c17e850e81870144021834b07ce22e497382630481010e1f38051018617a40218797218a45f409a807f069622e497381071f1607bc0a580df0b2a15849aa41078c6e416c403903e8087211c08386710bd219dc06183e7067e032c78181ef00861e741a592e50c5a03242ae817f18e6536c1ce455d82f21b0a021c79d07ce0cfc06580510b2608e44c880c307ce0cfc0658f0303de17a47e08051008614e437e8d110aba3a8237ec1070cf619dc06183e7067e032c78181ef0b260a3c37e949b0bd23f043388cad073a0c141958637106e1f7467846fd820e19c433b80c300060e7404f832b065204dc445462d867e032c2c9828f01860f9c78185e91f8213d46568f590739164e06183e71e060e0c28092e686ff0d2c972433f820e19c433b867b01860cfc2a185930b1e0d2c1bf80031d620e721bfcbb32a2e343a19fc33f01be17a41f380510f3a0d2c15492e70436165219fc5e906fe0cfc1f380511f821e741a5862d1eea168a2f4c0c307ce038c0fa8f0286ff030c02883e703de052c04d879d06964b9c1ce837f095e37421cec3e71e850cfe1f38051073a037c00a8fc1067e1e7415492e30c6e41421cec79d00a20f9c1ce859587ce014471c807f07ce01441a5863725ca168c29c8042820f030c1f3805102a2041c73d80df03de165437e839d0e02235c2f488d70dfa030c73d81ef00a20f9c3cb90c500324bd22f4c79d24d616942f48e3900fd235e3ce80c31cf601441f3815101be041c2ca86fd03de0e7438080450ac200648bc926b226208ec31b807e8e0319942af94b48dfb030c02883e702a2037c3ce83e700a20d2c31982a925ce169c10d855d00851656028935b018639ec0f7805107ce054406f8d5b026e0e74b128051018639ec0f78d5b0b290e7611c839d002d165633181378dfa0804380413584760d143ce92e6820f0f9c07181f51e750416039807e81871e7406140638402018a061c105026e0144061809d021a041c00f92f6820f04dc1f380c303de3cec082810b00a20734898837f11ad030e082813707ce01440618fd1026a43d42b1855d1f76006c083827b132104d609b8fd1020a0f9c028833f25ce0aa411c82651df204242af865d13a9030e082813707ce014406f80e3026a184c06185950b4a15742af90f5023a0cfc88c4613803e08e46a080171f76158c97a4595818614e49e9807f068a402a082c13707ce01443cb90c5020a43d42b28fd10b4e037c3098a4f11ea0472082c79707ce01448be8137020a07340f780951e76158407185a70b4a17a49e9944d00fd04de1f380511a861e5c8be8137013a3f5c9e985952131)) (q (ReplayFast.packedGroup 6 0x2e0c1f483eb264e2cc458b87851a5a093c0914d219046070c28783ad095211f403083df16822dbc1278d8f1706335e1ab91251f05207e0e181c9104613c4254850f16fe207c65583df17a132ae3e58e1f10bd207e1d68a2b12962f441ef83e916aa2a5459e44f1884e131a239c47d0f961fac0e481cd03a212bc25c847309e2207c6558bd489e312e425787eb0f9611f45ba8b87111e13c443b8b49146e289c6274cab897211f43e587eb039207340e884af08e6207c655884517bd32ae5cc84330e6a2d741a88d62903f12bc0e181d110421fac3e5847d1bae13c440f8597288a1cc433a866b1955207e43b8cd71b4913c625787eb0f9611f442294832be511ce5e98b850e6a2e5c5f08bdd108a2d6c90d835116860f5c1d386a3048a2f04488893913ea28e43b68d211ee9116e0e181d1103e1fac3e5847d085601b4a5091eb08b612bc25c859708e621149c1445b885611f49c3938908b64e2c9e184f1265e214c6a6885f145628944db8c83272e284431f90a910fa22343678d7b17e14e5e5dc888d17854e2e23e85971a99116e22d8465098d4e265f08bc117962f4c5b886bf10fa1cd451b898906ae0d3c5c2845b16b54e1ea4d842b08fa4e0e5ee950510b535360568b5d17aa2dcc39a8d4ca6ff1f0c30c87c69ea320447a853718f861f242f385cea6df41e4695536b9102220c759936983a200fa956c44325594d6e1e78c72a3eb12dc8fa5355813a027c265534f93ce26dc49c944718c126362138421039213322fcd4ef0e1205842fc898ca69b2e2c5a58b61228a2c62947d28f25854cc65a98bad228a2c82992cb51171a2ee48a88b1ea53b12fc25e803e9fc3223435f8e309e0f0d3c7f04c39a53a30e404a4d5b9e0e356a6cfcd9f10b14c7e1668426a623439c42c530f896a12cc01f44f589ea4fe2984cbdd17be2e54ac98b82a60315b497dc65f0dca45a633191690cbd4bde17f823ca5df30240ca51cd901e4734960529b813e204494d52e78bce4e3c97352e98952108274fc4a9007d31d633386610ace1a1204cc1d11d3d025e3c88c74812b025404c8097007d4b9e3dc8774a5bf1ff43ee88370bc21f0295dd0a525454ace3ee863910654a5e9e184a90a154a365468d509cf707ec33b8e7aa50709a43c88d50a4f30fac33988529fe319cc08786631fe219827b0c78d0f9646347b087fd1d221f04419852327cd30965db953f184a558a92bc80924ad49d6397872d0c761a0a86dd0db0ccd49b63678bc0a4af201c01f408b811658145f5451b900e3a3c57586172b9a4f3c62c421792ce273c5158411081e1a2442f82170a36176416f8fc4a4a31cdc39a8b252c1e2c8a923cb1d166e00cc5cd523997ba107c5ef522b8c763ac27aac6f90df6159c17a803e9d9f3d54767521787963f928f6c80520ad475e1ac835b114247562d98688808b19dc0288044a3a744fc63e92068213157c08451d1973208045c651cd951a1f2245ac9851449080e0288fed021e22d40e282029d77074475d51c58df61be401f4ad7807200ec56b8aa4a38721d418c887899930f9c66451ab9c36468e01f91978dd64c428c8c3df10a5463e515885ca3172b5456c8b051e122bb287ac33709c9426e457872716c13f66261803e9f272e3453c8b389f170d8c1188cd929393cc639a89389dc331b4441861f1109333604f84cc994b14d458d4af796ee2e6c58d8ccd16c5296635f90668fa71f4c42c49d781e20e5a3b5cd230fee181c3b549c7907e0d4c1aa88a11fd623443fc8766934712941d5430b9276077418549798d563b82489c4571a911bc680284059ee21c32022c63b26dd00fe00a94d2806b0d2c3ce8ee480471e4452c401986a24f2200bd2070d9e3f6200ac979080a491c9fb801700320054022803f006a54246a38137004649d43788f31076a244c4d1867b247203d4697940f0402246457b92b31ca2093c4e4895d232e0e5a4d1c01700320054022803f006a54243cc92f48de300d4a84897927ee1bc4784923892f300d4a848799002e006400a8045007e3292378c01700320054022803f006a54246a38913004649d420292471a5e503c100884515ee275c84d43619b7e0d3c6204035880a491c00c8017002a25e401a853506c21e043c6879b25660084798873515ee268c4e38d991bce18fcb2687cd0faa08344d9835b0de2318c4c28d3327261ae42a585471f261a224e3c019002e00548d549a3802e006400a83610f1a008457b92b3080a491c3cd8f31004646aca079275076a1cd429a8019002e00544d18979006a4b7c6d78d990c7e59343fb87d5136626e44db835b1906318c6198929145634ac9c987150daa151c01743618a6a1014923836125661cd4422909b09ef0d3c9a24361802e006427b4023880a491c00b8019002a011401f836112324acc011884521360d3c4e393f7194a5934a844ca58cde4bd24e3c361108a426c1008af7080a491c00b8019002a011401f89c72a12351c8c689132472275e35d9144938f19241b088452136101492389192566080457b8f8b0032005c00a803f083a3cc42bc89d7247226b448986bb21e9008e1b089192566006400b80150e6a1e64a848535268a008c422909a86c33e2c00c8017002a00fc20e836106e110763cd8ca486c3503c1b0826d15ee10744e393f70d9e43d69fb9509002e006400a8405248e) (ReplayFast.packedGroup 6 0x210c42282010b2e2a8c80587770eea09142a18593147228dc4ab8a271576349c65b45938b2e2a8c9978b0f19f21cdcaaf946e85ef165c551900b1b0e37bc51b8cf900be164ca3742d3851e031c010820104da210c3f591dd108a495c16982f7078719cc086922c85ef165c5518d41146e289c55383c285a70fb40858cbc851f031c14782a98ce64e4214cd3cd11e90a3e063884302eb00843ca8e5507da0804136834b2c3e4ccc34d869f24a635949eb803f03923322063c0210f2a210c1008845018e0fa41a5925302ea09ac88193332c3e1a7c34d8eeb1aca14340e4803e84d74e4478a867e82eb0084929859506960fa49c887950cd619bc69c961f00aa00fc383841d0de61dcca7d869e818f008413582f7018e41ac9f486f324ad031e010884504d616543ca80c7068205d40638055051e0a641a0820104da0d1c16982f70441031e02a82f7108a0084135879505520a94063801f1cea1c443798589840209b44278d750cc1031e0108241181a01f49a0866b0dba340438e8a1b018d0bde010884504d616543ca826304ce05d2147c021108a09ac2ca879506820a3c153826302eb0084100826d108605d469c941f012a00fc65391690eea51dc07584d30cd61fac2d585972a4e2a9c5158a2d11d6280c62b9202851f08041368021108a09ac2ca900b0f2a210c14793850fd6214c33585972636549c6778aa684d721140108795040209b4421858900aa09ac1eb8269150a362466682f7048109ae1358b4b16ba2d24589905f169e4a7c5a3426ba01609ac5c38b2b17c2209c6e78b7284d7541468c932f25e609ac36180d721d23dec67046c3964a2c6c9e886c30e6e1f3429a84faa1d3110c06b88af255e33844a58bb121d22de2979cb6125e629d268ccfd71d2a223c21c8b19183e2d822c4c8450042080413688432a1216242cb86750b2a41a48059505075a223c53a458990862114a8480210f2a080413685890cea18ec429859529721fac6a08d192a0b541459454b98eee0a4441d4589aa4e2a9c5158a2519062c3c39b87cd297216245c5957d169d162664189b7127256146d586c50b1152e658b94b9162554260108795040209b466986752635541673c8b85176a2e5c94f8b7082eb006c0ba803f27f63024a8241758de605d2a82c0e52b8105d600e809d02e90f0e73c8b8507862d6a53ec50f0a0e070c53e54ff8ada1dd26ddc88518f236eca7cc4bf007d09e61948278a9ef1b9c440427f869e0eec13f527f96562e646d0927ea9df2caca658b72a9c700cc59d5095892a4252a70cdab29bb329431f54db86920bcc5284c19a0ba30644744d09a9b62c646848b12a9b7536c1df83bd1665536e5a583c1165953667538b1aa9af1be462454cf9b562ca2a66cdab1631440658c91011695532e1a78c9699b72c7c5dd8b9d16a22d9c66d8b38a06b40d49798b4aa98b1afc77854bd964a36ac5ab54bb962e36ac5a454b7972e165cad753bf8b624efaa5ac3251b6e3e1c5654f6ba2be203c74781d1026e3b847b5861b1bd552be1a88940a95340cc5884f899f121a22561c3a507462b0c00d8274a94f1abc48f54a182760ea2a2cc47f19ad1ace03e80790d665162a45c50103de520640f8838a8e32d745c38b99168a00645ea546d96f22d3c5c58b3700322ebaa33cb4d16ee2cd45c48019174151965a38b2f162a00cc5b15463a89e2d9aa2dc3492681513e5ce8b3916a23bec58f544b98663182a24d247169d3e2e5a58b3316ea0d447c5542d813a026c40e4ce399c6503c7ecd01f1fb1508e59883511659508658c80331695506e598878916ed03260648094a823417c39b8b93115e2c92a07d42f2813387c442481b90362d7a53aca7516e950162a186e0a7ff220c0e88880957f00fc09b8abea7ef12d428553e78332108a9f2cb19166600cc5c44111970e0d445ae404182220102798c49529c5337e997894b1e62337a9e7c32b063a20d29e6c66f0f26159c83593c98c3e45a29e3c885096a00fa13bc09b04ed4ede80f921aa75b0d0c259850ca743338c01f539f944e261c42e868b0856055c212539b8f9a2cfa9c5cecf110532c6764846919614e261a1944ea4373574ac1921aa70f31845bb538383f64c9e33b87328dfb004c91986fd06f528164a28a04a60728845b7525b88ce21a290dc6eb007d3f3e98993171d473a8c01f4f8f969e3e3c362820116b92b9e07a83b91bf62b9c1ff4f83a4b61a2a7bac1d1026d038607080949c3f1bac70f4ecf8c3e04da70fc6ed007d369630d8d7b839e00fa609cc1312812fbe134879117dd35362ca8bde9a430f54a114ccd803e3f3a4a9c7832605207e4008803007d1eee919837700260dec1aa8441228d1ee60e181c1075513c604e8ccc88e72d445a58b5d168e2d3c367930a88b70ec440f43df8f3a3b3a091c7dd1e5a1f6c3e588030f7620043fe88230f721ffc01f81c90386116c239812307be13c45ad8b7117a6070c23e850f075a207c5a183e917b9207e1a78d2d12a630aa1efc427098e143c1ef8bdc82471ffc3fe87db1e5a1ee44018801007e1f7422d847303921eec40f84f10386208c3e5847d0952143c690932f024654541d687cb1a9a0fa46bd8b589a9b1fac3e58da50f0a35326d2c7cb165a35ee21c885e9a9b1cd46a695b9087228a26a6c9f113f234144ae8c2b1565048e1d68b5f1692))) (q (q (ReplayFast.packedGroup 6 0x2d7c2be8b7b204e21145a48f150b052dee2be8b7b170e2dd47d48b1710862e1442295b11b422d22813c3d3229d2dfe2be8b17108a0e145bf8735204e2d22971c9b30c81409e99791548afb00845bd8b8716fe4b8c2be9026a0c721145a4457d96ea2dfc39a8843170a21142be8b48a04f409c3398b5f07b22d7c380817aa04f2dec5c38b7f00424b8c5ba873516f2210c1b8849f0afa2e125bdcb7f0e6a2dec1b88c65204e2c5c83192f116f2127c1a78939231a1e649088a2b192a2dd2831c37116fa05ec1a7893914563af48c68b74a04f0dc48138b7925e22bcc0bd502786e2127c579caf31b552dee0108b7b10862e145bb853516fe366431f87cb0f9a26cc5c089e9130a34cc3ff86b911061a2481385ab2a02418a975c34f2c994b8e5bd8735170e46345bb87830a6a4b8c5bc867327222114a6f8de6a5c71b3c519521b83f60f44286520b8f3a3ac2888cce30ffe1f6c60e94a327fe1312885c2690755405e305830d1199002634586890012058404485b692c70d2c2588003202e258c0e093f0a0c71be437d9394a02f12c41e785069faf0d2c31d879d006a20f43ed87e7000a360c7decf0f03f2187c528850b065a00fa7bbc26f00813b462478ed098a705ec6298b5e893f05ec5af849f18a7407c70f88851102130c4059394913f0f4c90d84b11fea0cac1d1449f970e19244218b8506e221140bd8b5f093e2c5c6d589b714564b2c5ba83d3229e09ac2c1449f90862e145c38371108a05ec5af83d90cf2127c5ba95ad1fae325451589e7129647744298b3129be1e043cc83bb22224e1a24fce550f021e348c691dd1eee2dfa0bdcb7d1f7a2e0c1b8817b147228dc4db8a271d7a2dd46d5863f162e14d48c68b7682f73ef45c1837116fa2d7c0bd8201093e2de444f8abb9aba12c44418c531d9d227e5be8b7b0d762dd44498ebd22a228ac5178b17136e346c4ef863f185a192c3848527113e2dda24fc371108a127c25892eb16ea1be475e8a2b136e418ca5d449fa416127c1d2884f0cc21bec9d1449f822e442a0bdcfbd17060dc44228b7d16be299c5728b87111a405c5bc86ff162e035cabe8b7507a62aec1d283a302f62deca5d86bf1b3e324c4db887923861f544ed8a2b10ba4a6424f417b822e0084138826f272a0454377956b02f52aee23e88790d721afc5bd80211576501c425865e8dff0f6432e8673021e3f9401086631fda186c0e886fea02f2e1c446837114ce2b9455486c500be11f480b8b1707b20e94075836f1382346c6498a27220a341c31f91071d06451a80bc6c506e255f46d58b7513660f4c4f49016a5331b2c94c46039926180c32052af81d6269a6bdd01f1ef20f3c2588d5d101635ec1d2420387aa19c410152ad86aa03441bb4dff9bfe4c5ca045211870a2dd47d48b8710862e144498b7d108a0dc499795ad15362c5c9088b31121e1cd439b8b7f2c1e2e0294dcc6f0f2233447708aa69f5313447d48fd6a1cb4394b05522d929622ba901c66925f547360b380c8a35f19b47f64f8b9ba21902603c027180d0cfe1e0833e919f408c467428b8f060a2a684cd091f15100632e840080ef21ac03b51a390d654d260cc0d5183139d63248e74a12f1d6c84b5051803e4142890c34f2241024642180909b0f203c6c35169877a4ab23f7c73d0fdd45261008cd294b3224452c4fb1901e35524e8c17313a106063fe8f6c82f3203c3e0416d84023ec204ac16d0129059e0b3809482e705cc04a4115822a025206ec0dd0129037e06f809481cf05e404a40b5816a025200ec01d01cd05f600e817c8037006c0c050e9803605f208dc01b0235047600d811ca1ab130c68850c58ac619c43325081969e2c7406b8d9ea06b2f045e586bb1769064e0ce8193263d3ece5e08b712a462ca48d78bb4998333045f045938b262d1a7bdd1c51f6600527b9ce1b1e6e4c4c37d80149e6f386c4408885102a12d400a4e75a73a55dc3278da701ea2c6a6ffd3170986468a40bc8851106205c70f4def8d9e2d942458b8a9b9f172c94d4aaf955e33f404a416f82de02526cbc6610cce19a42b94d3b8cd234ea17dc5f30a12141c0cf82fb00fd361e52691cc8803043c1ec805708022114a4a4701821e1c023b5c73d14264d4a19cc785049e24944aa89f1146e0a148de95870ed60ce26bac24f07621e1486a4d1987d612c41d1888511063b0c30f92e2994f0ed46534d019bfe12ec44288830dda1bac9714cefa2920dea603c68b0d12061c28a8c0699c3021c04487fa89432234362863f1366324c4db8c8313b628ac43c91c31fce2174250849e880b1b1444689b3192626dc6418ced13b63a0c76991c30809243e1a782311422243a666c34f0462403a65bc4ab0a11329e221834f1c6d31de63b8372961f4f442218f368cbb0f643398fed17c62c3c557865c961f19cc5f1856f1fda07446ee4abba80e12bc3bd92ef07424fca32ed41f0cba1322553c1d113c12a8e29a87891b2d2a161118a84949f1d6c01048df91be2f323b9d0810eb1041e66681068e3b495c3bc46c3981a090403e93408b4f40d458a8b47077a2d822c9cb4b09162d7217bcb69218a2d92169c6330b4d09b6010879505a63dcc527820104da00843ca80c7051e164c01f86c3108a210c1008d391852055c17b46c38f2a48422c9c0c723ba080401080c707860b4c147879504da) (ReplayFast.packedGroup 6 0x288c0bd8a370972289c1d283d323453dde6a3909f00a513ae869878f1eee455c92b84eb007d455e2c8915700a6215487788ed279237346a3817b018e4c5a9e4c78f1bd212e44e852f38886107a877c85525e53dde869885521de3dda8abc85521df373484fc3d920e93e6642a8dcc9eef150c869885520c63ddc6e68cbd23964c5c4228f9911d93c46788864a9f33031c0bd8855139a36ac7ac89b3136e27a45158f171d7a3eec4b98bfa9eef164402987cb10aa18ec7bb8dcd1a8a19d401f912f038a514429f4f778b22014c42a8dcd0c7619d48774017997a21542c8878f0f96005c2a185650ac23ddc5fd8f9900a6466c6e6884511da427c6a286750c763694877d51d225d427e07591cb10aa4c5c0bf932d1eb21aec788864c9f33042c38896189eef005c2b0856510aa1e3c3e58dcd258e0f4c9ca8f770745005e0758cbd239621542c8878f0f9637a47cc810b038207340e7804100a61dd43bd87eb100a0e7c7dd909f21de4c5c4468016a1df1e3c6a3863b14d214e42849275107a3f5c17c93c321dd427e42a80eb2396427c6a38dcca13f21547dd8bfb111e005e00b8f5927d237327ccd2571ed132f63c785671bd232f408b93c8997b21542b386630cde37322c8c8550f9616441eb8dcc8b2309a49d7878f1db632f40e6803f24ae0c7c8a582f50b2220da774c6f30dde00fa71bc855018e373246bc8351e922072063c8d70f1a370c3cc90d310aa031c701939b0872455a46bce3717f621540638e0306c61c149f888551c064e6c81e9279239621543e582011eb2235c7cc9395100a4f6271bc855018e380c9cd8d3588720d444498e368f531f345e740c790aa1ea47dd940b2396031c69a8bfa818f21543d48fbb2816472c446879b0f960d2c93c883d0c46031c7ac86bf213d1ea63cd83510f961ea44498bfb0696499c7a49089100a00fc6e184b522aa1bd483147a98f361f2c3d48bfb24ce20146e1950c8f531e6c21c835107f234d43d491ca9a6b35ac9fb83bd20c51ea642a82011eb22174512898514561f2c35d89390d12370c3d488051a6a20d48ad824506623f447748a48a8171c14446931b0f3610e43e5841f218e1fac9338bfaa7ef35ac9f8d21520c535ae33992ec91af4c5c476843906a20fe46b588d721a646348e7906291af1f3454a8bcf11ae251a6b5cdc3262e2fec449955e92331e346b5880518de334441984c30c22246281ed317207a3eea7c5c0d71f154fa61008845139a09b49ebc06502f546c692b91b127294f361e98c72a3fb12d48fe53c9a4ae53fc08a5395a4ae00fc1a188349f5315b42b78fa8a6670f5499952ef8cc6197c08692eea70f17ac31e5385a4a600fa8c1c56d0ade460a9a9d257106d4cce0878cbca63f1f343eb8a82a6371b1498b4e039c06373298bc7cd178d4bfe4418ecf1ab94ad633b8d52a4071b6495a51cb8f9a2ec2701ce0325fe4e6c90191cb0f9623b41d88fd11b9a4c5c3c68ec324ae20cc9c087750c1e00fa98bd2ff2396480c9cd88ed1b9a46348698dc31ada3aba869c7cd1745412e869904b1a323fc297fd203239639e45a192f316b654c46e6918d174e1e247a18c6113d630cc64e864306ce2442979ce031b994b1e25684af007d4846a059216a40748445a19203172d48469cd87cd1726480e1dd917aa397480c83191cb2735480e5a18b2923970efc8bdc3711b99418e3e68b249faf4f4c284850703f20d2403f4f99900a20cc3088c6e9c7f1e3c31988329b8337040e390e89b8356540e3817c9aab07cc9fb4d23a37254bc70f4c53868e40925f9c7090e1a17746e04be79a461fdc8bd481990320e8a5c0c17b17052cc63368b30923b1fdc48e4b7d8ffe220c44087c10c2e4c3a5bcc7fd1aa226745464b778f22499a5bac6d5258d2d7e4328fd6969307ec6644b3187a21c0258bc7d7118923d647a856727922fca554c56724052a162a1922e94cf12b4add481b8c7635dc92b8d548afb35cc8af84b11ed5127e1e9885284cf185c7ba417ba0c615f40bd878d04ce2c5c24f921116ea210c5c28ae51552110c1a783af192a171c63b8a2b17ce402224fc17b16be197471f42678afa2dd41338843170a05ec3c688451692214c40d8b5f093e314c1eb8b79170e537c8ae8a672595206e0bd857d16ea21145a480d710862e143c692110b8d15f6133817b0f1a21149c88b4910a6537c1f583d3162e2d7c8e58f0684cf099c33a867b0cde2df458b8b79108a2d246d589b31806127c8a2834f076630bc35c86c508fa22145c3426796ee099c33c867316f22df408f8843170a05ec3c68aa90a6a18fc4db8a2b0afa13444228b49093e0d3c2029345170e3e642c1ccd126da31ba2becb7d10862e145ba857d108a56ba133c843170a05ec58b805504ce21145a48dab137a0e3c2c18f1516ea56b48b48a851035099e02a8b1716ee210c5c2817b16fa19fc9798b75108a2d24598888d170e160c20e8267287e31ba598d2f316ea4bfc515817b0f1a21145a480d710862e1442c87cb206226e461989ef17021ff49338b31077e328297fc8451692035c4db9030a5e72df44218b8509a215f442296691691299e5158a6715ca2aa45bb941b21ed409e0e6811a9cd703bc06786431cd604ba7d4c115022e1c4271fc49f16f12dfe339840096f71aec71f92308afb224c97f417b8afa2dfc0bd457d96fe)) (q (ReplayFast.packedGroup 6 0x3f443d4854d002e370c154939b2726254c4f842a985524c5c42a80c71fa21ea42a680171b8647748318dbf1382254e422911d11d90aa642a87a90a9a07545fd82a91e2232f2063c0c706e10aa636286bb2131031e3d4854d03aa2fec42a82a9262e031c84f8fba818f031c0bd87a90a9a07545fd84bb1e463c42154c7cd16022b1415483d70f361ea42a6857903aa2fec600885523ba418c02a83bd12a64f4490a817b1a023eea2c8ceb31c3e1bda154c0170af235b49cd8dc31d5d075642a8dcd108a21546e680170552370c47681d51f76164498b8e1d2a1a05ea70eceb31c3e45322c8c8551b9a07547dd88ed002e16443d48dc30e0a38dc0bd80b31d6612ac8a6880b002a2afc8e5817f039628d47e89145069e418c74b918d0a9a434a0eac8ed10aa373400b85910552370c3e5886b1c664c5c0ea939b1c3a1e043cc8eaf21a538763d488551b9a005c0108f590b220aa46e18c010f963bb43f587ed10662b1458086231c3a27744ed89b71b56180a776c875083e28e44db893906d619020eac86b0f360fa41a5903d24ce20f40ea87eb0c46344a719c8ed10aa37347198eed20f7440c78a4e3390aa37343e68017231a38cc8694eeda73621546e680170f96418c029803321a61e6431d8d450cea4d2c4198f811039164642a8dcd002e1ae47768fbb00423d6435f9317269621143e690d311da3c5471985909ddb21546e686b9229a05ec1548eed262e4d2c86985350c7e26dc5158e4306e13bb642a8dcd0d7245348ab4c278ce201447768c2703de3fb47c0803ea07b0d2c93388d7065a1432812c34b1fbf18ec81247a9802e1ea2154c85505523732511c6352bf121be3c2834f04620dcc4a6894713ea300c708886f18550aa600b8dc310aa00847ac8a23231a434c3e68535179e1e0c719931714962704422923129120aa48e54e33979e1e0c29a918d07d6477402b91a5019619144dc8c33108a5232511ca2320c5005684494d7249e0052511c855002e00847ac885714464c5c4468fbb108a23b471b8dab02f626cc4de80b31d6612ac8a68985071e187c791868b0e4e00fc0ab8fd1039e28d2511ccbd002e215442b8dc306c61d1c7e883d3229e434c78a803327351d1e1a78cd90e4d005e42a80171fa237343c68a23100a3eec3a38857111a223c98b8bfb108a39544768e03a0c60d3c1d991ce8e8f21546e6878d0e8e38cc5fd8e0320c639549f44e0390aa005c7e88dcd108a23b41a78fdf1472252c3a3826d1c064e6c1188e129fbf1d1c42a80171fa2288c4028fbb0fd637345fb8fa9939a05ea3a3c855002e3f4451188051f76495c0d387eb1b9a1f547ac884511da1d1c8318fa9145628e443a88770da6126c790931e9f53252c4db88551b9a211447680171fa23dde1d9834f01ae3ce68b78e128e8f215400b8fd11b9a1e347ac8e3317f62114476834f144620147dd87eb24f2472c3a38a37208938ce42a80171fa2288c4028fbb0fd6122c43b8a37144e43bc64a88ec949341ec5124a2390aa005c7e88a231f7637343c687cb106a20cc19886231e7205ec7bb9317111a3ea442288ed27d23d643bb82451fbe214c1f58bfb1c66110c5244fdf90aa3734339867b23963f7c8694fa990aa3eec6e68cbd20c64c5c42a8dcd1f5238746e589dc9eef21546e6878d0f9620d419880171fa22114476834f1eee418c1d98f9981ae19044d989bd14220e3c3a48e129eef21546e6884511da005c7e88a231f761e3472a8bfb1c661ddc44784431f313ce642a8dcd0f1a1f2c41a8331002e3f445118fbb092a3ce498b884511da10e47bb90631caa2fec3bb888f1f3309145244f7790aa373442288ed002e3f441d992149e73215479c8dcc997b21144764a2390aa37343c687cb1066288c98b8cbd22ad3ce60638370997b36ec308936a944721546e6878d0f9620d41908a2294cf3acc511ce1f110120a60f988290c724a5a376c6ed23f924662548f388bc7495c3ba856f270915ae319803e802f21546e6856b07a6299c2b58f771446005c2bc87cb108a1e341e9883310a61dd4307803f0bc63b0c33f456b90aa15ac6e646158c36185434d456b90aa3e6448c8a23002e21143c688ed0ad64e0401f90a702f632f481e50a78ad61e345118f99270200fc3e584b90f1a4e0455b88348ad71e3451187750f1a3e647bb80170af215ac76b509fa6363c427d4c9cd1eb13e66511915a92331f2c48c8f989eef468c7bb8855214e41241d5909f1f51429e7bb91a3022e0eac3b88269074a026c2b78a23002e15e47cc83d319ea429a8d1d1a31eee501c2b793c9007e288c00b857927e209a4853811710aa33d46e653f194461dda9e4ca2304e21ddc8d1c855213d455e422817b018e23b284fc78d1b993efe37286e9007d3dde51188551f7e37323bcc79104d21de2511c8551b9a495c51191cb022e21544028fbb0cba211483188ed19ea4c5c063817b09720e941e9957d17f5288e7bb8f99108a23b442a88051f761fac98b931b111a288c51c8a37147a26dc68d89df2ae219246d58cbb1e4a180a7bbcf99108a23b492b80170b2a32f62bc80570b22042c33c83d903e2054a2f1c78d10aa3c5472a87cd1c06178a2c8d39b0066418a00bd0d3002e13ae4039234802f434c00b8cbd239616443c7885509d615843ba81950fd620147dd8f99108a3ddc98b903d111a) (q (ReplayFast.packedGroup 6 0x2d1466f8ef706e208c43c68853075a14fc4138d71108a210c5f08ba9161a2a3c568853d246e0f6472a80d101b22dcc5cc834f088638a4702894d129e1ce439d8c33193a228480a8531162d3bde29f8bd5108a2ea45a287870e6a56da776c3d90e01351e7298b7299bf14fc33c8cc3908a14f24f9c10d19e9254e0f992968a7f1e6440d8bd50cea04648c88e55093e14fc5ae481b8f2619d408c863b231a272c029881b0ac216a46bc953c8a7f2cac0298b73168a351c2a194aa87cb1f0c3e386190b9d090e3678b8c828b10840a0c4b9096e00fa09ec675198616a208cc7990c76046409e807d0be2406a09ec1190a7e19d43cc8853027a4b640a289f31a8d04f608c86750f32214c29f83d907ca18ec421804b1af2414428f80211a8e184c09e81450cc61cc44a9809f1c96500a08cc53f0cea1e64429863b10864ce489781450e661cc430d8cdf023235dca01803f0ffa1b8c35a8079226a406a08cc7990c7619d4429853f225e05143998cdf26721cc430d813d02820f641f28843009600849c786130d6a01e40cc901b048644d44a9855f0dd2032401f8a172b860464ac649538d721c0c04d844f280651c43f5895299bf01f42f9901a92a7402c66f91188a7f18ec3cc867500a6351c2d4851f12a614fa729c34f142138de3258e339f3e1a2270ec6ff1eb62dca701c0f301de2fb26dfc0d7113531f67688c7d255536ee24781d7283936762a18f16837b03cc0de4c9f972209fc5b54c2f821e3f948f482cd2bee4314a0686170f912db621c872682d71e5432b87fd1a723ba40b5803e95fb2de457bc7fd0f8529d6372803e917f1aec36291d08d9b1b3436888d0913f47246de8836902f220444184bd2389164670f8a90898701947d440c7869e122c8508bf480972114025880500961644632888500960cb44058d33018e00fc6e18017098612fc99795ad1ac516464068e1e898310ac21c842102f5085e196951880972114533817b04020fcc2c884c110860dc49788c651106220421c847d0d72387c259804b102e1cd45608a7f15fa2eec5c88217113e3c2466f4817896608040bd8439127228444e78a2b128e205c7c9868910be16ac3e59501002d205e3cf922a809708040bd84390096205c39a898912aa29d445f8b6528da1d1c9768b1c94eb45fc5c491dd15ed22fe0bd87352991205e5608a7f15fa2eec5d08535268a18fc4db82168b23299c997859128d205ea260c8811fea387a1f9c3f3110509ae0f9803e818f12cc25a93a080972114025826b018e13042618e1f18f200fa063c04b2c1e36ec0bd826b0cea19e4335932f10860dc44258a75018e205c92888be902f0ecc40b40c78096583c33580c7176929d65b18b6d0a6a4d1a45fc6750cf232949a24817a65e11f407a8c2f102e25544ad905f1a0a250c6fd86510d72150c63c8195096a29d42169410809736ec0bd866b0cf2012c58e88bf16ca21145a783b3242a3e6a54dc7350a6a327ca5748bf8cd6012c33c8b1d1b7605ec13584b1171621145a7958f01ae10b46ce88ae809709ac025876b8982130c9d0424d885a307a025c66b1b7605ec135847d0cea19e43828e030e6a012c6498c2d219a2d8a025c84312aa265c4e089f11cea1ae46998a9b00962c6c5b1806f06e1012e8678e750e6a15343c18651062e093448d81b911a2582445f804b079a2dc2025c54d06ae1dac6df804a9c0705ec5d08b6b0a6a0d5c9a28a4b1b86270469986b91ce936ee13584bd097e4e82684c0d7164509ae6dd826a9a032d5490a8b229933568458983b9168d3006596921516212f3e5928b57167e0efc90a4a9b97462c947298b6c902f2104609895d0a863bda1e6c5350f9a18fc64c8ca884d7205c33a8843197a09ac5ec8bcf1746005c6cc426b997a05ec33a86790cd60f341b88b2310862f4c1b18351242a227c1df8b9104d62cf244fcbd315362c8a1e6cc010e7a19e433a8d01079a09f40bd8679108a0dc444f80191a110f36421817b0cea19e402a83cd1c061e6c8a594089c072c441b8853b8b3a14ea1e6c3ad079a0f4c1eb9101165a2d0ca118a9b1621340639e92250eb625044a18f231ce9300640b866b0cea2e6c65e8baf180234026ddceb3281134063358f9a997b4f14a0440c790fe05ec33586751736031c29a863f136e28ac42f8439108a2d3a600c0c71b3121fe6dd887f1c3d2fee8728e4296034c443d69328958b202c548d4f911090aa659a8b891b462d320eac3d910a5005e42a8dcd0552434c54890630cf6005c3cc81d517f6370c976885306e24e6c1ec8443121e3f42548c1d517f621545488fbb111e37349538cbc9523047c15490d310aa37343cc81d517f6005c3e58a9111264c5c31d867525e220f44298e6522292a460ea8bfb254e21548bd48ed80a23e7431d8677152216a428f80df2c3205423d4c6e925c10c5e3b483170ec906b624781ac855321546e680c78552031c42288551fa223b40ea8bfb0886380a200d29110b908fe75994d71ef5031e65e853503aa2fec22187a9002e1e0c06391cb0ce621541548fd11b8608fc11892ed27350aa620082a892a701ec31c85ef221d100606391cb03aa2fec339866b20c64c5c44992a706e10aa606391cb0af20aa49768400855321144768855018e472c0ea8bfb20c6035c32089b714563af4965931725e23eea063c855018e) (ReplayFast.packedGroup 6 0x8a120ca27051e090453f8bc8848313fc1478b27078a090442a836307f22d0416a8b6f07661d0216ac3cf05a91d061478b271a0a10e41a88d9a89ff08c4011424184820f16147802306a208c45a0879117d9090631a828f1a0a289c21c8351164e428c5a0834b0e81008e094828f06a210e46828e9306f2379442a949b288a0eb464989e506c60fe41e28b6f07620ecc5a08b27069607ec286947900460744b1e904e80472c9c0fd834b0a1a5214065803f1a220cb497284ff0e6e1cd41208bd717a24f7c0118791272a025c3368571003e303227fcb2725ca2e947048c610eae1e0427f42418e6e1cd45eb8bd100461e449ca809723060c0408e8240878b0d4414781290872341474983790196379456488552936511401383ad144e324c4f283c516820efc59381fb27123fec085803f0c6a3fd47c88781252a217c5eb87cb103e43b4a878fba9ff7052c0a7867700ad3fd614781291a0a0d4421c837910aa3794a4d94451d260f145a083bf164e2b2401383ad144e324c31a895f06923e44a87885f1f773fd45df4f91a706413a4afc1fb1f7652121e2c28f06a210e46828379078a035c59342d586964b1c28682d503e6409401f805522950f1614781291bca51141a5827d070a0d4421c8d051d260de456484d110aa526c01383ad12ca279408f8f9103f652141e2847d258e257ca4b8fbb01721e043ce916118c22e927ddc6351e9220ec7a5806d23d53e461a5921a9e8b04540644ebf903e1f0a669c3510e92262216ac50728ae0b525f6cf9117a12a4e5648a8717d90c8641988350eee1dd431a863b06422a4c1394c09910622042598e1e851f0a3c6048129193302843cd8cd282532594513843910be1f2c00b87ff110611f4094960a9813324c1478c09144e10e4025885f002e390c682835119323dcc3398fcf21363d1264cc439051e324c604804b144e217c3e5801712ca34cc3ff888308fa0744b058137055a185c3e24c099b5618fc595867b104d2a9e6048aa6979f0d8c64c8b2f07662c4253fc88d1c850a3e53f8021144e1e347dd8bcf10aa390c4468ffb16764e441f4828f06961ff4748961f106a20ec30a858f1d7d3fee6828c9308720d448518b21231a30b45cf4fbb979e29fc0108d0519263eec3c68e5510a619d4a6e8d051f760d4421c878d10a619d4649836301ae428c78a8fd1a0622cd27ddc3ad07d20fac7e84bcf94fe00847ce886b1a0a289c649843910aa0d441b183f9296e1e345e78853075a0dd454a80d71666477458c4bcf8cea19e4b324a7f9f3a289c21c8a7f171a217c7ce8a6b155a3fd253fc86b144e10e453f8fbb10be390c4468abd14f63fd253fca7f1a0a27545e783ad07d23f4621c835106ea2a547fd4bcf94fe27541a8836307f2453c3c68f1513121cdc5e787fd1d222de43e492b3271d29fe51384391fa229fc5608bbb10be3fd63e687d50fae2db44b28d0508720d447db91050e721d247e2957f20fa449a7e8c3511f213eee9cb8e429f3b223c6f24f9b961a012c57c4f93ab0646aa5b6cb05144e390c6498b6d15f236ac4498ad515d246346168aec96db0214041808100ba016402d835116da3e447f94b6d944e012c58692cb15d2341421c83510f1a395456a90a316da2b647bdc59515c13bde1008ab89dc70d0c0fd94850a1a01b4a8348bd80fa01e435a48bb917622f447988c30bb2177c85986449c6f08f41c1411184022d744218be1139a2e1c21c811116560ecc9b94e0587aa466a360c6c1293d37be2ab86010c0e1a226f1c73b06ba28420c6c10f075609c40c6803e9ae356ecad583a4831b19b43d44133831a063c0994cefa58e458a1f2c01f07c9329e17e81a100fd0afe40187c3057e518264bc67b0a7d2d16245913e84872e2c1219072933f21d44cf88769557561c3fc848d25152a3e36790c6933f37bc771453f8c7e149c384899f0c9514f660791cc8143329c5ea8735168a1e144228b5d046214f429f8b0d151e2b44050933b10862f848c68b2b077e325c6d5835506a6379c4dc89bd0a6e14bc619838f114214b406988c48143329c29f8b45108a2d7429e8aab17aa1e141188b0d151e2b446618b99014246341d683d329dd02865688a8f161a2f543c28bcd0042330c5cc8735046246348348b2b0cde0efc64b80d71b56379c5db8f8506aa343c4d989b9137a26dc29b852f1d06155463189e9186624a447880a1005d330e11883bb088632546d18c7714561f5c1aa8353129633bc92a4ca7968a21145ae82310a7a15e429f8a8f0eb6330c5cc83bb10862f842cb8443194e31dc64a951316e60d541a98a2b144a273493f8d1b130a2f0c32e8bb71f0a38da661c53d22ba14f48c68bb7168a21145ae82310a7e2f3459583bf192e36ac088834f136627345b989e917860f4c4c8d2af18e514f61b8899106c614f244fc89f0f852646661853f168a378c5db8ba9179a210c5f08d71104e302c4d989b913d230cc4c888451ec240545ae499197aa00844c84de38a7e33fe99d8b9910862f844228b5d0886463c6788ba8998714fc4218cc3168a35c44138cff0b2e211493c8b5d0f1a08c45ea87351bcd33fe5a28d71175233fc5ea87351d5e0dc267fcb451ae2210c4138be11752330c5868a8f15a219745b98c2d136e21145158b5d2376441c1d88de299bf05ec21c9070962f1e1c67f908a8a7f))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc57640a9878a2c14054879b15b10f1658280a915b20f149bd8ae0878b0a1c0188af1160a012c586836101ea37e48e98add091646445744287960a02a456c8ad5050e477457c428780622bc458280a515aa008457a8287161a1b3c040808300b6021402c805d1fe60d840548ad9014e02ac9958b7b13ba2bb44db8d1b0f3e19ec028863f0c5a192a143cb05014a008457a80a90102020c02d808500b201747f9803115e20d84053804b15f22dec8c54031960a0a1c0548ad9160a00c41f18add07ae2b841a783ed15aa0eb41e28ae906c2110c27f922d12fd00c61e28ae9160a02a456c8ef315da162c57c866b0061162e29a80810106016c042805900ba02947f9878306c202a4055858b18590f1658280a915b20f143359390878b02a456c8b050f364e4493c866f00aa09021b0cb05050e0204041805b010a016402e80a51fe62c140548ad90c122ba41b08af9111a2c34422801515ba2bc46bd899115c228cc8a2918a86c32c140548ad90c122ba49c880810106016c042805900ba02947f9804b220619ac5868aed10da2bc2052cb0501522b64052884506c20f14584860920f62ba21b0c0a516da2c1457c888d050d029658280a5108a2b72052c0a915b22c147bd836115d2029457883c516122db40548ad9160a1e543618af5139a2b941478439092a28dc60f8cb915aa395457c46c3814a2bc41b08ae916da02a456c8b050f2a029c05586cf1bf22b5472a8af92656344c4ee87eb1a363bf478b436196da029457883c516122c14053848b075e50744be897b1f3a320c572913f0d85029658280a915b21e541b08af9108a2b742ca8ae116e62aa456a80a515d92dce58280a923ba2b62052c0a5014e035c1d98dd1170d0d86582870516e60d84339866f13ba2b5457689b7170f2c14819837096e72c140548ad916e64e445744b7396da0f1458480a915b22c140538595108a2b8456e848b075e110c2004b6d961a2c140548ad90f2a1d025afc50b107607cc31a803e96bb07c43994a678f3a18ec7588e1f006a40941a5880b007e07cc6aa806d0e5d16465338eb310161642595cb5f20490dfe1f3837e812b025403f4a83874638141d548b984d222e24eac26925524ebc9634913879e244a4c8c6bb0d8a43ea4c0c6e525f9209e8e28ece8ddb18e49d684b51c3e00fc39785f32bf102a658280a9050d13fe22194f28153029405384ff15d20dc40548aed231a2b541df8f8a81530204041805b010a016402e80a91fe61cd43c28eae89ff0dc430480810106016c042805900ba02a47f9827d06c60eec22194f312fe249c3c28dfc81532c14054828790862c22054c28715ba1bb457c80a900b6021402e808300b2020454187cd09fe2ba441389808ddb016c042805d0106016404080a915061f344c884ff0dda2ba24c8c4ff15d2209c1df8ad51302275457c49819c56397a413c78d104e0eb41d883bf10a62b8456a867922da2be44468b0c904f1e343768af9111a2c343a0c8050b051bb63c680a5014e39547c58ad48d87273457a44ff88860eec27f86099126223c7cd44ffa3c253ca20ec6ed24ae30221b0ce5f15f102a6582884501510a1e4228b04815313fc20e8add0ffa0f14584836104fa35448e48245043e09cc143860915d2110c0544609878a2c241b08d51048a0a1c4928b6d15ca1294a0b8b05139a0f4c63985fd9e663702054c929130202a405383bb29e61394447847d11062c3227fc41d15ba0bcc1b08d51151a106427f8cd1161913fe1b083c5161210ac6a88245050e249451387fd10ba22344478af915d24acc9e1441d8ffa2b741e28b0906c2107427f83a1050d13fe21580a9014e24944948b6d13022b9476e8c1108fa115457483bb09c910761b087fd15ba0f14584841d048a0a1c4928b6d15ca109c62c87c31e5a05c49734287846202a40528283050e0eec1df878915d22c1456a918d15d910761b08d50878b210c58243a1848a354218dc7fd0fb61f0c3e088351066267418d860d0bc20d3401f891f00fe21a40cc8c3716f10d863c68b0485ab42d412489490c12155a153c5fd0e1905d60f98725290104461ee9484814302840888675193102860508175104e04444218be123ba21146a68b2b16ba3c545b9834f07662e64221912882eb04440ba8bb70cd632620bacbd50e6a2ea43c18827022202842a691dd0f362114595805516ba05d46da8de71366088c6318e69054d05d605083ed07ae2cac1b08b7282230444050884327224cec16a8175108a2d720bac11101421e6c421939117322f845e68ebd145605d46788ba91c3a0a648544175945e277c51589b7022202843cd914917864e4499d8bcd176e18fc99585270c463d94605411182ea19ec421811126760b5693f8370822305d433d8b2b0cde2f344228b5d1b5626cc64e82d516ba02842ca8b73184a04447c242d593d202841f48bb717aa008439a94af1786351c4c88b8682eb0b543398bb7014233fc1f48ba910860d2c0ba8be11f0a302c51989b717aa28ac7b0824110be051c6c642d580aa33fc050824187d20d2c3cd841d108a0aac10d86c280470a3c0948bdf144e0a3c0948023288a0b52011c129051e21541208de5293613fc14781fb1682332409483f900460ca41e283a11d550f166498e7b209d008e1478b4107ce008c111834b078a0a8a16ac0b119a6) (ReplayFast.packedGroup 6 0x2a943ca8269020d04be0388ab5050e00dc01c80d7025e239c4f490ce80e321141f18aad00e22a641b08a9d0782098c560915d15621e2401d803715420f14249436187c601c454c8263158200ec01b8039108a16545508aa50b4e0d821f1c26315824574038805507c6211405243e3953a098c560915d15621e240388a99108a2a841df90d7078b24944f280d7194101c61318ac122ba2ac401d8037007219743398845154a2a841a783c3153a0ec403843c38f2a4342038c789046201c2143c8451541098e5648263156a0a1c39a87830f0a2ac454e925d1e1219bc6e48ef307c60dc455285a715ae0d3c8924361869e44da143c735050d0c6e441888129464712143cac904c62ad401d80372c9e27c44fc89e5125a0c6c1b08a9d050e435c24983bf155a49e454c43618636593c4fc895d13ee0a045648263156a00dc01e83611de641645584361875a0f5c56b431b86e22b22172c6e5235d0afe1ea8d3c84c70afc55c8039007a2b2416f86551382324c13187830f0a2ac454e88451e122a846d58a9885bf1b3c35d80a100962af215fca4f15910a1e39a87810f321e6c5588a9d04623182131c03b007200f439a9132836f0d64a2f416b8a2a262c3e685b682d31e3c6bb4167a6aa132c19694b481f305bc06440999f1e2d4a031c2cd058a05cc0b485c300fd013604d809d028a263200dc7db1086211c5ac816717a2018c39a804d10d22df45ef809900f601f44bc85e50d5e17bc80887c10f8e559c5e487eb1002207c35f801b059a51cc211815702e61a2c292855f139e150c5d98d1b245d006e5c182cf06a2006c9bb816b2a8502663ed8843108e2d640b38063009a21a404c87c10f8e207c0db8c1504c62464a6d80f909a635a20dbc7db1086211c5ac816700c6013404c87c1103e1fac3e38bd116fa2f7c4348735202206dc1a486b329b605d4287850b204a355c25783f4836f3b2403f8bc903321afc0b58b6f069e4ddc23e849508462e0a0b5ca211d862e0c29d8b268133059c4218bd10fb6211c5ac8063009a2df45ef88690e6a16ac0b59011271e0264764807f1792066435f8689139e251449c94af069e4c0c5c140998fb6210c4238b5902ce018c026886906921acc0ba863b1072142c40f847d03a202642578d57260905ae3ed8843108e2d640b38063009a21a460a86ad25b60afc1318693069200fc6b389191ad203e20b3c7db02ce1ff43e0816b10d217940db8f47182a1a9c31e90ec836f1f6c3fe87c102d621a42f2884302ce2ddc5a087c3174a211c5ac938f0efe00cc10f8323164e09cc76194d30b921834b0c90ed27ba2a320b5c1670ffa1f6c3e08b7700ae210c5a087c3174a211c5ac8457123e11a42358a8d0b8616fc2f088390efe0d0c27e8501006615c4167803f164e2c2c086814a80c7210c5d287db036e21a40b580630d563054353945a82d7210c3ed8ba5036e21a44238b5902d60d3c1a88b6f1706505caeb84a503323bbc4898dc12271098e42180631d8e30520b5c16b174906de42184571706211c5ac835102d714d45e887352689013648f87db108618dc0b38bd1009a2d043ce924482cf1ff40b3404d908605ac0268bde82d71f6c5be404d846205ac2bc8843123e115c5c183510ba610ac3d1804d176628444a383731896247c31b884308ae2e0c1a8842b0fb6428c1bc8b27019619c4a458ffc809b00c44218b830f0a08c43ad8351150e2154324893901f228447db89672022278c4a389c113e21b3c026875320fa428c1bc95871be23fdc06882df0c9e103c0db8812809b00c412786cf0f0a0d3c1d88231199a25044c48a11193a250c4a2892512aa251c6fd8d75050a38f41b98377009a0b940c788ba849b1e74933416b9086363c39a873717a22f5c0b3c78f0fb6499c18d40e9a8ea53b41a7917280ef03a403b83e90f2a1ff48348e910696163c41d40e980ee21143ca87fd1d220d2c78a80dd8e0e183c41d40a9a4da2ed2053c9a90b6d029678a824080ef1e54748884301061654422837101421e542a180770b4e02946a88245014e273405480ab99823eca054c0a901562c645c58df9171902ae1a785a7111e110c0498955144e34144c4924110b502a65b28b1516ce035c3678d0e814f05ec8058ea9014e2e5c5b88b29049a2ed2053c28f12aa38f45b094a51629029603b856d0ade195c01f85951086020c3ca87fd1aa2098c6078cf5014a2734379816b2ac2131c61187af0d6d02964218c0f19ea165c3fe8299108a169c1b880a11c9a029405381671eda3cb49b240a78e0e0cc406480e900f6066c31e81d3106611f43e58859145628c44db88b723e25332052c84506e2210c9b681cb0192032c6ad8ea919bd01de2a185950106195c3ca83ed1e121ff43bb824504c6477403b94ff27f619cc1e1810d0cc2072c0e280c902a603741498f6d25be4e3a03bc843014201dc0528b8b17122e3c29a86c5137d02961b880a512aa270404982f718a902961b88a27259502164cf89cd1a81020e3ca880f0b05020650f8c0d0f8501765da90351e8626fa02dc84516a10166025804f910a220425f880b157d00960188025215e013a018cb05014a00c40108af480630a1c0188af106c22c1405380ab00b22be44c8870f13ba26dc6d5837080b30204041805b010a016402e80a51fe600c45788b0500962c3436780a90cea)) (q (ReplayFast.packedGroup 6 0x2e343cd92ed04820d2c0a3863f0a1a143c4db84ab0856515c515885f0f964d02041ccf1163e35ac8088bc11a5e2ee44498d3d014233c458f8f09173a14d45d5863f136626dc4f48a2b17ea390c7ac8ac501061ae45c34d3d99e22c7c7848b9d0a6a34bc5dc9011178229dc9768673175618fc25089b304961012697ccf123ba2c7a678ccf106e1344e9cc887699ff1fe443b4cf186c6047c4218bc119be33c4215843902f6372c515907b07d233fc25585091dd6108a67fc3e917824e5c42c8beb0f961e6c1a592670a0e12a440f4cf190862f0466f836319fe0ecc6d084d119e133fe4218bc119be035c8268a2b208213441b1834f19e3217442f87cd21fa41ec9cb4cdf81ae2e348268a2b259602840258ebd1771334e0f18e2c845b08b445f4ac582f63acc5628880946b12ec441861f203e41840e781cb1469099e44182670f81330e04f809b026d138e747915f095652c430b861b1b0d096646684e304b132de0f89337029932861dc8c2a993f2a343e2876f23cd32669c4803e98971f944344c47856a0acc5764c3f926a233213dc09d013615cc00f827a986f04548f44c259c2e1f2260ec24f185645d423e8c1d0141308e4648f8c983f10bc2084c1590221f22378c6f11695302e2b7871c8de32d1c3788b4e873f0e7c0644c0991b6230a1f8c3f109d1301e69c9257270200fa5f9c611106d2fb693184f897d7005c42c4a93874e0e941228a9297ab11a45084bc397922ecca8b86bb04022efa5dbcfd515d9221e5a0888716dd2ea64ef853e9733069c0b042c3858601fa1b0c88d13ba0d82053c06b014d2e1e5dd8da717392df645288f896f71cd45d74a9388fa2a4a56ec9cf145628e4345868915a62b725b9c899117d2db629a8c610ea20ba456c4b2d8c0628da586c8c9117d2c2641f834f169e2d445a68b2d26ae1b3c3c38e70960b577c4c64a93aaa64b3a0dbcb43111a2cea01bc037036d00c60188a928d9b00dc01886cc8c0700dc018860295f300dc0188e0295eb00dc01891da95e300dc0188bf295df00c401b8cc295db00c401b93be95d300c401b9016867300dc19c4975806e00c44ba4ae7806e00c46034405806e1012250c03109412b9601b91d6885f00c4217408b806200dc04546fd806200dc37e4289806e00c414447bb806200dc3dd4ae3806e00c48a149c7806200dc4e34135806e00c409a4ae1806e00c48a3433f806e00c419f4add8062350a1f8c03700620fc256cc0312801204e0188812927f00dc49f4237806e08da56bc031006e49624b7c03112dd166601b80310b312b5601b8dec8db700c401b86da95a300dc0189084959b00c401b95be959300c401b9608958300dc0188fc4957b00dc8b04ab9806e00c48e04ab5806200dc98e4ab180623d3a556c03127692a9601b80311b252a8601b80311f69189601b862480eb00dc018807494db00dc0188a6c805f00c401b802e953b00dc01890f6953300c401b911694e300c485f4a4f806244b24fbc037200d233e0188037119d267e01880371ff1264601880371f9525ee01b803120ed25e601b8f7092b700dc0188fac841f00dc1074919806e00c47d548a9806e22a2006c0370019229601b88a4913b00dc44e4913806200dc7ee48a1806e228244cc0371131234601b803117d5233601b803111a123260188037119922b601b80311159231e01b8031118d023601b8031011922ae01888aa918b00c4464406b806201aa461c0311189230601888c2917f00c446048bb80623faa444c037006236423d7c031188d1d560188c3e8de334bc58946c3971e22fc5c546b3a3ba463408c4693806200dc68f86cf208a21e477891c316ea22b44d486931a1e192c4df89c10a5e450a349c031006e1cd4367875d0aa659bc2db93110d121f5c4a28a2f2109195e5a78b3717162ed413f8b648c9b2d345d38b35171209fc5b1462d96aa2cf464f8bd28c1307c433c815310a620940e787308b874a5473c8f430ea9169e41c95070699163e33b8e768b172d045ee8bd71b9a2f446ed948e8927124c5e8432f905a0cba2c3c3a7204e0e8a2c1c6cf15cd15c65b48b61112613fe4218b7089a7211ca90449397062e545a08e7f16dd11a6ab68b8287eb2f7c5c18bd114e22dba143c1fb0ce20a1c6a943e383de04340a743c5894e1092083d4d7020d08f6571823c872b01fc0718e36871b08041ee8451196612ac1c68f330a0e07bc1a4817d21d2037c71b438d88a232da1c3c6c500be0e343274361806e470c74186f085bf1f2c2d587c4850f18ec8dc8ee31f7d098e9038387227d04be0fd92b4820f222401f40719d8600f692b93ea806f00dc564403b8f2e00e62b3867125dd00de038803713d23c9201bc037155a26cc1318ac1020e2ac44228aa11b562a641f59074806f01c455a803b007200dc5528287157a2114550834f075e0e544ad8943007200f432989a70d8a04ba143c037154a01c40258ad1050e00ec049895b12863c9201bc4d104c62b040838ab1006e165408c4037957a0dc44918a251366098c560803b006e16544218a9d159a124c31f874b15dd041e0388ab5006e00f40838a990a6a0b7c55e90cf138a266c2c3878923ba2a7216fc53500e22ad401c803d0c7e26cc4f4864d06de0b7c097cef715a1041e09783ad0af2047c02a807104c62b044228aa1077a0efc1d98aad153a) (ReplayFast.packedGroup 6 0x1ae427e83991a663e147d484fd07321ae469980a10d86016442a83f9036e02643f590c31bbd06de35c8d331f0a016442280652506008204cc6c30d7213f41cc8d3301423e140db82f7108a02641d7802107f201646a8899d048a2a3471e8af712aa1f2c9ac44b5809e05ec1b88351096913f627e87a300b24fa227ec6b91f0a13f4027817a89fb1ae47c284b3108a01641fc932f096b1e8c63780171b864ca2259cc491fb222121cccbc717621b1435d80a10402020a0dbc4b5036e016435c820101061aec3c687991a662ebc5cd91cb011d06de35c81b7009e27347c241b78d7206dc7c2878d073106de361817b0f1a2f1421980590d7234cc3cc8bc7173e2fc484b405990aa1ae45e181b70d86165c4498d3300b22f1c0bd8433096633ac39e88452b0a005c6b144b390aa31bc2cb41b7978612cc7c28021036e13ce03b826c836f21545e184b31f0a02844468845293206dc279918d139a2c840bd9585077e57d48e744f390aa2f0c2598f8509e6008427e82f707a6214c33f8ec324ae4e043ba803f0c1e18546148833264206649f744fd978612cc050888d10aa06dc7c2884529320ec44e6817b17e22a54700894e89e72f0c25984b59f0a1e3401044a189422212259c6b9110a1ae4250c4b3096a312401f40dd86961e4406e877488b7304c4f88389129107ae25a86f4823b014479d815103d604721f2c79d0c6e16a2169c56505a506fe0df81c702a50dce61f855682db1e7447641298f1e20140b4940281070dcc13f804b1772020c59c8843178221145a88129171a224c0b68f591b4505b60418b39108a2d440948b8d077608c44218bc104fe012c5dc87ff1a66220c0b6817b1d664dac25d861116ce500c1a78e290f1a251c5dd8c03183905b61dd8d34825321145a88843178209fc268816d163e0f945d5845b177a43f457587ff02f6220c094847d2445116e4228b5101062ce40b68b1f077e08c44218bc104fe0dcc39b962d13c627b4631838f18d205ec5628973016628d45dd87eb1c222d9a1f2c01504fd05b68c68b9d04fe14d40418b39108a2d4411883731bce1cd40b683f317750dce041827f16721e043c28741177509fe02d8bb9175209fc0bd80a101062ce48088bc106e62e344228b5104620d441dd8b0e86e70dc402d8bb906e631dc5dd437384fe05ec8088bc108720d440418b390462134402d8bb901421cd41b98b6707a6453ca818b9c84ff016c5dc80a101062ce48088bc1189e21145a8845b09422e3413f888f1752368c3e583e5097212dc40f803f0c6a281c2d343e589422e3402d8bb920222f04050888f108a2d440418b391752368c3e5827f08b62b1c62784f319be13f403f82c5223e30441f28dc1100644e227ed011178202842508b8d111e313c0418b3900b62ee44228b511752368c3e5845b04fe13cc66f8bbb15561f543eb8119173a0eec1188a770306065c46095c323ea09d41d183d9163e012454e897f1b7623442a58535162d13ce17c8ab708f6065c8fa44a188b611549e1805b17721344215884516a2313c8088bc10142020c59c84a109e613f430492b31ede1e345dd8373068609d49de8b6686e71cd4118834f07620dcc514886f1a0a1f5c19c46098106453c02b8b9d1672207c3048bf489e71f7431c8ba901062ce45a882311072337c41e881f0f3207cc723850d07d6336a250d3c30fba12a425384f3103e254a22dc84516a240445e0805b177202840418b3912ee2d9c13f84a10f9620b423e845b17761e3440d8e55289d20b60509011178221145a8897704fe016c5dc8c4f09423cb40fc95c7010649cc2858331105a33946a88bba894302848088bc1108a2d444bb827f189e33c425084a71e1533c60509011178221145a8897704fe016c5dc8c4f103e1ff425481f31776142c1988ce48943020c42280a120222f045a8897704fe016c5dc8953066233945dd878d09420c82672c84516a2020c59c897716ce0ec41a7805b17722ea41188735049e0a144c4892492a720e431a863912a600fa4bbc05b17722ea40418b39108a2d446279011178202842fe8b8d111e368c3e58977097212dc40f803f0c6a28642d349779dde108421182c5059625dc66f82750756071c40f8ce5007d337e3c687fd106917f61e98c73094a17f4a0b4c4f86e240447ac8bbd1782016c5dc80a101062ce45d4962d186628b466f8c4f1719337e8088bc101062ce402d8bb9175258b44f18c63014231dc5dd8e811baa2d9c12283d3277931de0418b3910361e345ce8e5517eb00cc58f4ba981062ce43c48785173a206c5dd4b87911a46ea13fcb8d01062ce413f8b6680b740445c38bab0e0a3e145e080a100b62d9c0418b39108a2d4413f9145171a2c7c202918d1d6a18fa5c3c05b01422f044468bc101422d9c0418b39108a0dc41a78231076209fc63b8b8d089212845dd87350bd3262419c44a1810645743c6927928c5016e38280831672016c8088bc10dfe2c7c1b8803319be2e741e9906480b70e145d585e9173a404429a80a114ee2f04250805a8bd302845d587051f0a020c422837110862f04446806502f62e1c1e98c7301d60dbc4e08c93144e45cc2f48640970f22343828083167229dc5c6932515de4b2c33d8781145628bc0a3c9b71a362ea2041c05b19e22c7c7848b9d0a6a34bc8088bc107da0d8c69e80a10106))) (q (q (ReplayFast.packedGroup 6 0x481a2e1cbad001e28ca25ac43d1321101eb268b1a840b1cd4a6c419b8336081202ec84300b90e86a548b3484ff0d7c203889d10fa1b5446840ab8b6616b41598b7281332284499405d81322f8402e83a1108a170c13f86b3103645742ca84f3015509fe2e18b9701320e844228b5b17c2534425a827f0b2a01dc41644b58742017404c86b920d651ba13fc05d096a2ca433d85c301322f84a688bcb172e0e844228b5b0eb61e6432e8bb525ae2e144e686c304fd197625a8b290b8602645f094d1172e0e844228b5b00ba45c432e882d9cf24dbc5b846c38af20edc0a390452386480c6959039026912d62e1809917c253445e58b97108a2d6c25a908722a1170e04c83a1108a2d6c02e8799231a2ca48ae80d7176a0eec5e5946f0d862d0ca9883bf228a2dc41e9882d107e0d445c289cd18e6170c07589c11e8120b61bb894713d2284432592711cf11b0e02e83a122ba02641dd946f176a4634594884516b616548a28b708777440c40d43a180ba1e645e9873507421acc31d8675165221141b880d707764e4424f89cb168654c45b8854318cd0eee1d0805d06e2211433a879910a61acc594863b013200845e9873517c22e5c08c83d716e233041a787471f6626242168955170a322c0758d3b0cc233d435c803f142e4ddcae994be874342741d08bb5004202645e5908704fe2f4c39a805d0f322f841b186c3168654c43c28de70a5e20b48c68b9729a24dbc1db83bb16e23d0402f83d921f120b65458b29299e035c8aa89b31a1e318c4f485552556271a361c3a1176a00845e5809904fe2f4c39a805d17c21b0c2cb8f091652533c6fc915513662dc41a889e9170a3d04075935a8d8709f41d08bb5004202645e5908704fe2f4c39a805d0f3215e45f083b707763d0402f80eb0d862dc49b78dfb27651b0e23e8ce88743008404c8bcb210e2f4c39a805d17c219bc1b883a1105a4e445cb915126de1b0c59443a186e20174337809917a61cd43cc859724f2214c59483d307424552416cb4306e20d8c01080991796421c5e9873500ba2f84817882d127245547e98a3916522f6443c918d19820f64617482d86e208c45e98785004202645e5908704fe2f84545882d136626e46418c63130a30cc56d88790d16422c0d9852f138d20b604c94cf069e1b0e37f8b708b8734147db837b170a10ac2fe44f389e600821ddca3d13be28e402e81470e1a19ec0908b28876f270468d8c93147218fc320852f15c5051e51c814714790e861a78b7086cb05cc21140bd946e261c51c89b70c82061c34540a996ea470c46840a58c7e26cc64189e9130a2dd48e192070d1602f4409405d80ba02941ec836500ae02a4339810f1fca2f8c7f683a728d64d82054c3b707423d0c5d3809917c22ed40548a33137e2f4c2a18c7a86cb01742ca8bd3014a0e8402e8ba7013247745e5908714661bfc5da40a5813201747a18ba717c22a2c5948055108a2d6c760803301ae190c4d989b9137a318c61988b70b2a2f4c4168f190e6a1e0c1a98355044608cc1b48365077609144a487670a8e1fe4052889d05122e5c49e81d7091e43d21ddc3d724310ede4228ba7076e2d0c3c48e791d5e2d6a1dbc05d0b2a01741eb8e7901320e8413f8ba717c22f4ca5f878327762ed41db8673021e3fb435c8a92876f2e9c5e9878301322f84a5f884516b601741eb8f431652015406b8643136626e43cd8c6318664b3c9048f18874301745d389cd02f621145ad835106622d0ca9887890b862e9c04c805d06622d0c3c488452a6227340bd8b5b06a200847a18be107422e5ca9c83bb085a29e492a894d12ce30cc2079015055a1f2c57b43a180420e843c6805d0662211472a8ec08743008404c805d066221144e6817b1d8201942cb878d0ffa35444ce93811d8609bc6e7803e86630084941826c80bb21145b8805d139a05ec1ab802106620edc3398ba707422d0c3c495310b861ff43c683c396f23a449a887c880bb0cc41db8679013219cca378bb5174e0e845a1878916e20174519854317a621143c68b5b2a623a441a785c2876f2e9c5b883a116862ca477d8370874302641d0805507860edc1208e4c876f13cc1db43c3876e0e841988f430cd60f0c2798bc087872ca45b88bb501ea02645f092071382324c4229564876f0e845948b711e860eda1d0c331174e026433c8673176a51bc1d08a3317a50e867a18b71108a2d6c1a780771cf24d12198c3a10d860cc41e18b4286631b0c5b88f43174e1e2484e834f046221bc5cb85c30f1a354412283308b872f6473c90d90b850cc611883b1069e02645f0917512aa25644f289891252405473c82850f960cc466f486f8d860e841f5878d10a51b0e5b8909d17a64bac5d343a19e862dc459483a1076f427406b834f10590e8684e8ba716e22ca477d8b430f2a0d3c06b86c3172e0edc04c8be11e86190c4d98c0314220e848ba46c38d862e9a416cbd30e6a438a361d391108a2d0c77d8b5a8d772ae445f467f92d6308a30ac06b1361183e0e88d1087430e8473c44b5972e02645f089cd29e205ea1ccc3231ead013e0258a35009d026663280598f1a1d02007c00f00b2026443593e91f09026605086b900b2003c25a8398801f1ae404c8f371f0a016400789cd02f62114304c07700c913f629a8c9b206d0bde49888d0836f034406c8b728133) (ReplayFast.packedGroup 6 0xb476a90c717162e445358ab0805b06fc00a80e90142008404186bf0af222340168a2b144a28bc641898513be21d443c91c30d121a2cae4860503661cd44688939198a03040b08067030a19fc387402d837e013c00a808101d21e64050802101061afc446885510ba00b433d824b028e211432b424b814221e4ae4824106e100b600a80a1037e013c01688450de106fe0748021002a02043cc80a101061afc44684d1108a4634032817b037e21d443c87eb08fa3a2c1a4834306722174215824a86731afc8e18a2b145e26dc4ef931528ea32ec80287351e3a0a6649f88cc84972c1c3e588330c6e18cc03f8c3d007d06fe35f888d147228dc05e89b7144e32ec3208b0710ba2e1c55680d70c05047638681e30c05031e64189852369013e00a808101d204740278b3d16d62c8c1b883b90462532a027c015010203a408e88450e6a19bc00a808101d2028401080830d7e15e4446804f09a241a41b883ad018e298c5979475162a1e1494289b3192626dcb378c8313b63a0c80291c315a9031e39a888d069e262499491550fae2c441188338809f223402780c6823b028401080830d7e223442a918d108a18b4713811d0ff21fdc0df802714d6298c2e38a5e837f1cd444686bf1c4e06fc43c8593048221745158939069e2cbc5b0878515dd090639a844308922d84599834f076208c42f441bf8d7e223451b8a27130e2c1c42e8b870d160bac21581570312108c27c88c1099a069c468411d8d7e223420f8875085628dc4c3868b02ae108c27c8ebb099903a63c98299001e03a43c98081002a02844468845231a01940bd89cd01060474748801717d642045158a25136e346c6419475297a21d41c38b00823b150c2b28561023a1f2c00b91771aa21ff4139821f26e104764468e67210103a68ae8793010215e400a800f0eb602844468855108a195c71389cd01060edc78b89a70a8622cc748801717d64c442398d9f145603448848f9e81030054050888d10aa1e7c1b88363048227340418081049603a4016867b07da014403b925317d60b4c512803f190626140df946b236a447c5ed8d5b023a11ea125c24b01d300540508241139a020c35f837106c61e7c44688550696463474587eb10ea28e451b89b701d1092e0408015014209044e680830d7e0dc41b1879f111a00b433d83ed00a2092caec8bea8497092c00f859b059a4bd451b857709e24e7a125d1312752303450f8b04810300541b8866f0496020451c8a37144e3af49c88b9116c20c2e39a8f5a8103092c3378015014209044e680830d7e0dc4446830b0b36028444686bf0cde0c2c43a87eb10f20d8c3cf93912b921cd402783ed00a20204898404f809e2c645798b6086174e44a9d424b8cde1e7c47a424186e20054050888d02f60a3c51b824104961afc02d915d0041092e33780a1272233e2120c01506e2028453f8a2b136e0a3c51b89db13820d8c3cf888d001e2b4ca3a8c9716c9031e35f8b13168e4a3c5a5404f86c64b2c524920e805b0d8c0508015001e4d3475e957d241e28941258b1c802b0054016866f0f320dc447a8bc50e6a013c59080c716d20d3c3a38a110886251c5c78f071b9230c20eac8990615031e00a802d018e1e6433788f5178a0dc453d885524ba214c59d83d30f0a2e3c2cb8aee818f19bc983901f1d45013e3cc866f11ea2f141b8918d171e013c0ea8b68809f110c39a890f25da2cea016c0150f32003c0168bc5018e2f3442283710e6a013c33d918d1e12214c5c78b3b07b2110c4878b68809f2f1439a8b21266236ac5b48c9d009e52bc0bd40c7805a2f14007801510aa21141b88735048246340638b8f29a21fac9794241801e2eb459093311b562da44d989b713d22844515864f2b0a4b2c07593cd171d031e0168bc50e6a0dc44358bad0042020c007801514f621548c68b8f29a2431c22191f325964dbc20f817b08fa123c2468a2b16d2237c3fb910912720f647be88cd06aa0e94b0c8511114100b600a8799005a1d045e6402d805a2e3c063800f175a2154a68884516a64a9c32e402d818e020c0078bad002a46344228c45266219045b489b322da27a40508f17005a481a063c00f175a005442a8201139a0284422817b16a60a3c4e08a37018e193c325802d81d6150c01640c7971e165c833402da31a2c846fd8b6907a63da41d284af24ad00560638241002a00b401089cd0f1a05ec1b88e9124f20a3c2a18bad001e2704325402d805a031c1208b9f075e3fc493c837116d21e341a7964d17890ebe5f88015173e2eb400783af0f1a49c44df402d802a031c5cf8f730ffe0fcc1d74015802a2e7c01683af8b862f12016c0c7178e2fc45cf884506e21cdc1e693450f120d3cac28b3b005a2da200acbc70482031c3398845272249e45a98b3b00ae412c3c68b69002a2f14b1480a084830dc4063805516422e7c12094e2818f21545c7884516a6031c5908c45075e165c95243af877a110c90a92a7208205ec1a785710dee12ec6688a34818f21145a980c7075e2e7c2e1805917890ebe02c867325da2dfc11f817b1d360a3c4aa40c7823e215405085970d8619cc06386ff16d1031e4228b53171e0d3c1d78c17161e1d2406346c3908a2d4c5c78bad001e19744e6817b051e4c3232ec44314f6020c95291f30c06107c068848f091612344e090391026)) (q (ReplayFast.packedGroup 6 0x96007915d009606fc33a879910a60eb41b886b3108a15e40508705023209f40668b9116c229ac58c834f0e6a035c3a38a111312112422589b3128e239c4aa8645293a46dc29b8a6d11820094076890703d204aa066c88f2596110c5158a31144e26dc4a588b7030a32ec58a910901ae45a40668645246629b429781d4837f19d43cc885324ba0f4c08c4185869e122c9be411d87a612942fe83a5074611546e095c323ea09d2059c3d3094a17f41d283a308a611546e08429064638ea007c845001d01664498cdc805b2614345400f86e2003c02c811d005a06140df80b2847f3acca6b91c5152106fe11f8ea8830b08040418dc31ee634cc3ff86b9238a205c18d8883064a56b43e587c910be16ac87340b3805a24e4515823f02f610e442f87cb002e00563ff831a801f02cc08e8059030a003c5b28b4f16f62e2c1a78a11231a26cc6168b9a801f0614059811d00b2003c0168201010600541b881bf146621545b58b91069e30b429a89b3136e4d144c28a2b1b861a243ff8aeb0b5632ac3e041bf837e2e848c68b90837f06fc784918d16662d84535802e837f2d8c5378b89005e2cd43cd834b03d612847a58abe805f0ec40174185823a016400a818506e200544498059001e00b410080831d7a110c9528f11145628945178e2d136e346c4c289df03b618fc344868b26563fbc2ed8601049618a4b0889ab11e6013a0c2cb65169e2dec1a78d611d7902ce1b88185023a0164007802d0402020c00a80d71b5626cc4de89b718c627a44c288f114564e743458ebd20e606fc5e79215121605ec059914d0fd63b3c0d382771bf6343c7318225165e154c45d8785259d09de5b2834f22aa1cf496e41bf805a061400a8dab136627a4007811d136e28ac75e907307d201649ce873522aa3aa41a584a1016612ac7898ece830b047402c800f005a005458a8b2316260d3c0c284070e6a1e7c4c48939138228ac75e907306960fa46af84a1261e3c4c09b4185963a016408e800f002a2c545918a5716262c445e7802f869e1cfc39a91a704622624488884114224d142aa8925138227c4619838f136614dc36392ad20da00ba0a3d4370ccd047608e805980b200b208ec11d109e061208ec02d028e047455d81bf097605ec42283712b5a0d441758a2b04ed0bae4db89390e6a4c520dfc02d028e06fa08ec185005a0f6433d82eb023a10ac1988b890962142409d8cbe866321142218b4c823b061433d82eb14de051c5cd8ba1023e003c01682010106005408e817b0e6a0cc44e0864b0aa60ce45158a25209a24e44c28de320fe0d447ea82370fc50ce642f885d002e224c3ff8f7917110cc6513827685d7051c0168c2d136e28ac08e817b24f609de42f87cb002e09b669987ff04cd092e5bd864b197608947d741bf910a4a049c54185828e00b40c284b107a635ec68c8277158622120c2c02d023a05ec422885506e206143cc8853075a0f641eb8c011a020064880418582f60d44ad6818529c230b49769466830b26cc4db8a1114561cd4675885c828f051c0168371030a19bc7e794e11b8626cc5088351023a05ea0c2c02d030a06fc98c865e837f00b40d4d01f2389061633086f90df63f649d14147805a0f64339810f1fda3f941d386f921a9047651a86f6810328e451b8a3d136e277c65d811c805b00b41c28015014222341b8808102f6273404186bf030a092c0d4878d028e26cc4ec94cd185a1bfc5c48b8b0cf606fa0a3cc83130a21e40a3887484971afc44692cb0886289420f8c83130a470c5ba86890d1618144688cc5009e4a920d4c0a102f6273404186bf06e20e145c881a913662764a668c2d0dfe2e245c5867b0f3206fe1db853e83531afc641898510f2470c56d868b036625d20c2c17b139a020c1c284d10bfa10ac42e841f144a320c4c28879028f470c344868b036618144ba40e98f123aba040c371005a0054050888d051e29fc51b8a2506e20d4442280a100ca3c6c50885950662370c04187a30d7e1cd4552405b969a035c58d404f8172061c0b0402d805a0054050888d009e016c04186bf010203a45318b6316d6051c39a808f0f0626cc4db8e831cfa1f543eb8c83130a230443c91c30d1606cc46840e9802a028435f84d1111a03a451c8a37136e289c4c38b0710ba1a2434585d903120bac6168a6f1742231439a897112723e9c1a7844c81d3005405086bf111a21d43f580e9136626dc4c28a2b0d122c1c6d48bea81d3028400a888d0d7e21d43f580e9030a273c51586891b522c1a0c2c0150142223478e86bf238630b45378ba10e6a2b6c14c40e9985a2132040c0150142016c04186bf005a22343ad8845010228ac51289b71906261434485ab01d2005c0a38f1d1fc2470c55286050f5a233449c8d2915c9051e6168b6281d31e3403b87fd1d2235443e087dd1f9a35dc1398c5b27ad02063c6888d160e2fac3e580770ffa354441993cf1f4209cc10f87c480b7211400a80a1111a130c1368015014222344e6817b0c120082027c01501422234016804f00b627340bd8021108a18249f4404f809e028444686bf010230b44d98c93136e26144ed8a2b0d161c34583885d03520bac43c91c309aa29ac312408196c64b0c5c4404f8142223451b8a2710ba28e44db8c2d1712110c1b8402d802a028444680e90042020c35f804f037e) (q (ReplayFast.packedGroup 6 0x12a462883990eed04ae007804b01421dd48b2877b0fd6087c43e847d09810086007804b01420094422811d00ee005c01089cd0f1a05ec1b888531caa127c1478439075a270409e8775100e459400f8017032a07cc371932d0e5a1a5c095413d8872150c072812b0d72192c62a8b9b166e3bec58e412b8d46055c42f8a2b144a252c6468ed91565047603b800f0cd6047401086dd0256197c3c6856d0b12214a08ec371001e0094422866b00ee005c42a811d037e1e3472a849f03aa51941a78a1113c626cc4a383a1027a06120eac02500ee1cdc5928b3f00662e8a0dfc3e90f2a214a08ec8451e2a370c4228d6d003b00746be811d069e51941a880b302f504768aa820480b71b3c73a89c1138a324c4fa864100b606fc08e8d0916a904762a6811c837f2d5c06b8b24823b3784509878716122cba066c8a1134901de4228077001e012c0508085111e009442a80cd1ada047433c8371003a2e245998b9110da1cd41188b8b18c2278c508834f1dda3a8200ec6790042015c1f591a503f6054c12581cf03d2007453a411d86e2003c02580a1004a01dc04280cd1afa223c39a81bf16362e2459a83bf0462047466c8e12823b008408e41bf8e6a008429a81bf16322c44118908b13c6284408ec351023906fe29a87350042035c0198a9b16664d1408ec17b069e0474a3240cd819a01dc012800f009602843fe878d1aa21dd44298543133a19e433580e518b22a344e6808328921b3c68789bf0a6a016a072c0e51f0d03360ea83d300ee009400787fd0f1a35449598775073203349c78c58819b1ff43c683d31aa20e643e18f2d03f21f7c4e6950f019a213c0df41d580ee003c02580a1010a223c0128b89166607541ec942083ab1e343fe8775256635441f78679133a01fc0fb83990f86316497385232a1e3b5c0dfc6dd0e5901de03b8845001e012c0508085111e00940df83d707d22d845a58b8925d62e420dfc845001e012c0508085111e009442a8f150f362e245c8885310da19ac74a40ed9a6e44fa042c845010902c603e8ef8810b009442a800f00960dc4058867901da015c0df81e903aa1e3442983ad07b2021419087770eea090c3e5824506520c8c76b84c10a46216c3e48a2b226a252c4ab8fc7084240fc0bd932f07222aca042c00f009606fc058867903aa1e3442983d9004a03b402b81e901421fac3fe8085002e34da121c7770eea09cc00f8ed683ab003c01280b101da015c0df81e90cf20dc442a804b014200840ea83d9048609dc13c881f013e18d41548f2d03ee05540d1873285531f0c6de883884f3090c381803f049607dc4018f2d294642b43e142779ada005c5f582a9145614d4a43424b82aa1cb439888bd03465882121c1f10216054a0f4c6791caa07ec1f5815303d2090ca3581cf0a1a20c48dc424387d607ec64c89ac83d319e40fd83eb02a6469404e8635135a46e439986170c3615040d18525161658620dfc00f004a03b402b80b106e2012c05089f3037e07a408781d507d6469400e8241807e18d437295da803b07ec0878343290a143484981a104f20c94110801d191d07a60df800f016227cc01280ed00ae19e41b8804b014219843728ddd1ab207566b688550c5a193439a853504824d3c8c741bf801e02c44f9802501da015c33c837110aa1e3469c92571caa214c97d89e1007e1ddc1d691831aee4f3c330871f0f9605340658d5b15fe05ea095c6e5143503b600791dd016302c4076812b1b3e0dc4012800f037e28ac4db894b206219143a78f1522d22e220dfc01700ee0dc4012800f10ba32540df85351e2a2e220dfcf1517122e443c187351bce0da4b26412b81da02c41b88025001e329432289b71456325478a8b1881db02c41b8802500b6035c29a80ed10b228ac27d87370e6a2c9403b8b2281db009402d853506e2034406b80d9004e02c400780170fae1f5403b88bf16463c5455e878316324d3c28b40b186e20094007804b014202c404180d3139e28ac79091071c8621645f587cb0faa04ac5e79465069e3e6452b8b11117e08c4479819f01a242cc55e85ab1bee03b20cfc377128e253c5088c9d20dd034e4f389b7129632ec1d08231030a035c1df864500260dec95680d308922b820c2c23119762c6c6528789202a1914630852b033d02c61b88025139a05ec1a88439016228ac4f3894b030a295c58d8b11194a1e24118901518c214ac1bc819f8fae1f5439d81b6830b02c40c28a2a816327340bd802106e202c43e580170f1a2bf20c2c37101ae27340bd843906a200944db894b21463f42095c025001e012c0508e43259621740bd842b0bfa4f9208cc5350f1232a2076cf2128ca0d3c49c8a111222210451c89e3136627d44ae91bd074235b46be84e1133e3842066c7fd07850096007867500960284095817b0d661e644298371051e2704066811907ae3d8c01284f30106090c8f98d17163903363cc863b0d66440c9a580ed00a61b9437480cd205104ae0078855004a04aa09ec2311e0d04ae4e686750d6618ec42280ed02561ca43989113117a58dc0cf81c323b104ae33a86b30f32214c0958845139a012c381844f038a2b1c30992d8825718ec04e91131e9639947c040ed8f3218ec1dd934b1396186c8c94025801e19d4359863b0f3226040128dc92696014c374912f019b04f401f85f11a89) (ReplayFast.packedGroup 6 0x129e3d98c470f61128e6b98f6a89431b2473e449fa5321892241c15d08250bde17b82b889030c3c576447b859645dc9738aca88e714542eb85f8884b0e64a20842488bb31043274453834a11ea054cf2900fd01766b780a8801f003c02e444b86a2057449c94e48893076c24784e8888716ac29385f4814302845ef44398b6616b45b94435abbe1f1c3e1898d0c320512203c34706050e7e21593c109de174c0f088be850b2304949422d8e12192c2fd8af082e71234968870d200a1374464822d0509050e0878fed0cce15b47668fe5075613240a1839f02e641221f9d2171fb2043c37c90c487df03342da43ed86aa22821f5d24b23890fa61e788b887b3492c63c93c687af115c255914d11063b3c0e58c2087a72ae45fb4107820e42248e24107a49a041a1e6c01725450f0e31d866922250eee46491a115910ec631d8128875f0d5c2198eb91efe103c1228f5c8743208441187e5000a247c3588fbc870f3cbca0a406380c61f021bdc37b123e1abc31c87e50e5e140441c437b812a0dec002882f1e190dee31c838b282a20c4a744095920621a4787800480c70b2c1628063007e16fc8cf809486ef129c74f437186960f6c28343698faa230219ccdeb286e436a041c083177d0cc67df91ae86430d2ca4242eb891223420c7c18f12dd06fe25d880b1d9e05fc0e581be85cf1404281838285bf1ff441b428f811a128a13cc6b9110109461288b6e84ef1cd44a4831704b1094600784fe841f27745158a391d061c2442c885d041e1774556424b944e261c72d4205802a08145eb84e317a2006c39a820117ba2efc00a94b1040a2f5c98984b1178620542558b8308d22dbc23e82431082250449c8969128a28ac207868910be0ab416f4243977e2ecc5e18bc9150e10f421c843b131225044e08c9d128a3944344868b02be190431f80db0bae3022102c0152962535c1218201177e2ecc00a84b1178612ac5c1846916de52c42fb847d17922a1c4c48841128224e474b93451382251448985130c9e1b1c0428fd5111203ec10288d911ba232444c88ab04a20b9c47e4205802a12c45b78bb304022efc5e184ab08d22e0c4c489c10c9e03ec4a089451faa3274320847d150e24e44898a9710d6134410280db148a10e444a42438f46411a102cbbf17662f0c5438989128224e454b89c1193a2514489864f0c8202147ea80fb115610d406d41e99272244a0c2d01324910056a6a95211792005411f8bc3030a11f425d84bf097a00fc102884704022efc5eb8b6f172a2d6475b834f03d231bc30d904713124d144aa8e09072209146404205847e090a0f4cbd117662a1c39e8a13156a24e474b89db09be121c24489cf0a9a155438588c9010a3e320c2c01529aa334411f8bc307f2548444188850ffe202c767817f034e072c22e8185037f50e495883aa830b2d645e888830ffe2f5c39e8201177e2ecc5ca8b6f1d6e0d3c0f489391d2e135c24389cf0aaa4104468868b198a013a00ad4d52a422e545c181bf040a134c5ac842d049600545eb8277030a1cf45e840158fb600520c2d4d5037e134c5ca8b8316b210b45b7847f08d208045df8bc9150e2f5c5ea8841127226cc4b4818484ef2f5c5c18b9516de11fc2348201177e2a1c63786b90df6244c9d5826d936e413a125c24b04022efc5c1846912722f0c5d98b9516de11fc5438eb716b210b455a8bd112263dac5eb424ba08e090e3ed826c840b2e0c5ca81bf16de11fc23494d52a42211c75b81e999a22f447918b6f150e2214441942f238a1ffc5d98bd70e7a2ad20dfd4d5203e06fca6b8ea2837f5354a9081bf0afa31bc66881d5208e3f645a0861102522e940748f2a83ab31bc4028cd10ef2186c7ec41bf97060754a6a8201177e2ecc5e19521172a2f245e88a330e6a08144e786890b5606fc5eb87db0ffe1f020dfc9cf0d1227740f48085090616c40df4205a8aa54820f4c735150e273c5008913010a1a2c344888906be0d740ae85b10b662b0401887d10fe21eca0ead521172a10b479541bf89be1204611870a830b1044207891302b605740af82b3056a0adc35e895a82f70f8479d8f030ce203ac4d38bb2827b095c2438390820b18d431c8f5327a601840e181f91a22041208ec669023904ae0fd83cb08a21294284411d8ace1e3c6f49301022a198a069d02516921a0a059c21d187102162d6868880ef0f9c7a6405b878e18e431a92c71fad012e31d89031aa500961a5951a80430784716401d96ea35bc464400f803a003c02580a1010a223c0108845169601dc5c980251712005c599811913d632746198a2d0f1214d439b8ea70c8a0dac42f4021801e012c0508085111e009400e8b890a6a01dc5c98737002e21148ee8b4b2cca26e44db8c3314561d5c42f8369268900760078025003a211478a401d801e007433c8025108a012c050811d0042212c1b88077002e512406989cf145628e442f842b087205ec4e6808300b61b3c345812b02ae04f2010c371001e007433c8077002e00940598083139a0082059c371001e007433c8077002e009434380b3004305ec21c885f01a628aa00ec077002e003c0128855108a00840c28dc31ada0074af341858042020c08e800f009602840128077002e1e341b88e55093e491c36780d3139e28ac51c868b10be055c2158439025605ec09ec423084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388c42e40af801e00240508081150e1a4a053c0631a49002600787a30402020c3ff81e704ce090c268952102f602bc0bc8009150e2f245ee8bd117662f0c0538a330042094c29382af0c7d029e007820109a254840418a8717922f745e88bb31786094c0108a33174a1e74157863f0a5e0f944ee89db1a36289c4c38c8510c2029c27943e5801e2a1c3848e150c462c9c301805113822a142d142af9366324c4db89e913b628ac642870910c20a12004c00f04021344a9080830f462a1c5e48bdd17a22ecc5e182af1682094c39a802114661e145779631117e230c93088f31342236c5c08dd9016a00244d98c9318c627a44ed891b0a2d00260078bc31792190431f80db0a5e38547f1800886371a2434781b521050abe00787c10b9216ac00f84d12a422f7427984a3128a018c94e8a2f233909b63aa8487072d0086223802084a71f549b3931113b64242114c64f017e08944a089450d1507160078bd082f3003c10081e704ce2f745e48179015e090c041823f1706016451589b7209e003c5ee84d12a42003c2bc8bc91706016451789df145626dc5128bd10e6a2a1c2688bd504062c9c3608f950c7e19040f18e150a5e035406782a70e261af44d5828511922264157835d0452094c46a41798ffe05e40e291ad001e079c5e4800f038a1ffc0f38267048602bc44586b904da0c6c90b84d12a422f745c1852b164d0c6e0078b59001e1344a9084e12b5e28ac4a58e73170509b60078bdd001e2f245c18b412492429402c41c582f205eca5141798ffe471444040af82f61ffc100826d1bb245dc0578c3b238a4fec18d91ef24864b02057c00f02f61ffc1368dd900c645dc0bc85ab04ce079c12184d12a4202bc07290dd0f224b0413988b108562f7427988b510b902be007817b04da45dc3ff8dd902f2090c268826703ce080491a80af0f1e3da47d88561253a14849c7836511164b7c56385e109de36940e2829305220f9434080df1e050396072877484db05ec0bc85ab0ffe1f0c13381e7048608041368a8d0646087c03e938f1d221e4413984930947003c268952117ba2e0c27988b519b9124e8e291ff111509b6007826703ce090c2689521015e09b45ee417b848613440f3817b094605ec13381e70486124c25f847b001e1344a908bdd17062c9c5e1852b8866334a25fc00f03ce099c12187cb02f6124c25f838509a2548408f8a8717922f745c18bd117662f0c42c84330e6a4d9c7168a2b144a24e46f189c103b60d7c325864f01fe154c45288e4897f003c2689521001e2f745e884690e6a4ca2249c00f02f61f2c13381e704861344a908bdd17a2216439a8a251f9e2f5223dc00f179111ce00780e1109105ee00783f91e5a060c3e5826703ce090c26895210402020c3d18bc917ba21645158a25145e346c4c289df02f61cd439c8bd1047e2ecc5e184f30d1611cc3c78ba5044a3f9c2fc4473801e1ffc0f38bc324de2eca18dc47b1a7200fa0bdc23f0ffe3904007826717ba1f2c0f3824309a25484100932901062f2442c8a25130a2f0c34580c102ae13cc5d98a2f13be28ac68d89b713ce0fe479681830fba1e8c5b78e51069e2c9c5ac80e324c6108c25f817b17a24eac827417b801e2ecc5e48b6f1ca22c9c5e18da7174a0c6c3c28b41228205ea18dc4730ea1090e007826703ce1ffc1008b9517ba3de4083849317a21cd418d87cb15d6090a28dc7851999090e0078b6f08d22e0c5ea8a250486217a18dc31b001e2bac5ca431b801e2e542498bd10e6a041c3ff8f7903ce11a44a089451a1613ca133c7db03ce1ffc440831b04cd145e14287088927041c0f387ff18de146c9ec813683cf1ffc0f38882864b3e4c2c8911083cf164400781e70ffe3e4c6ff8c6d17a2080474781d11c3e344419292c11596148c9b841e7801e11f47c987ff29ee37fc3ad9197253a44440f3863b16de11a45d98b9517061cd44c4849312aa2a7c59385138f3a014433b926a83cf53dc3d181e688b7056c45f41e7801e08040418513023e1c1422d8251150e11a45d98ba5172a2e0c5ee878308661cd466b83571312284449c825704aa03f407d897d13c6259c299840f0822056c28b8905117e079c16c84e48a2f24bc44c820b0a55116e0078b6f001e11a45d98ba50a9a1e0c39a898908b5144e2898515801e2dbc5058b948a270944007873508d22ecc93b8b268a07003c5b78bb30cfa2e0a27fc00f1b322e9227dc00f17662e942ba8b5889e7003c100808317861a22136cb83086621741368a2a851f0a3c72086f71d6613ca1bec00f10910a3e14784bb19a10a3e00784bb074a0eac1478f0104c210ac1be8b4116b208c42c5428f89f612ec1d5828f04e913ee00784bb074a0eac191842106fa2122279c1cf1c3e209a147c4bb074a0f249ad83ab04c213cc14882970b220a3ca1c91c5037e2fcc09b44f3a26a3c9c8a9428f801e4d6c2c884bb074a0f541e483ab04d20eb41fc838523de1fac405803f034e1384aa2800f2a420804041886b17ba2f5c6e68bd1172a2f24593885b1c92078c516840114060c443f7828e89df25cc55b883689c7270c51544e1801e2f72031c0630f85137ea2e94e689ab07440e686a3216e0322269cee90f791326406803e8987003c5438b8317ae057c0ad843886af0d5c8fb44c1801e37ec5d943eb87d60f6225ec2010105) (ReplayFast.packedGroup 6 0x1cdc324853f02e61fac40688051016071401f81a7045a27044f880110c9608a464281790aa61e1445d8766845b12f407c81731926261c4c486950c8218fc3458b8101762b9c0ab8207141d0046406880b007e11ec25e80f909461f4439b86490a7e05cc4e089db045200443a5863f268a26cc4c286890d16055c11683d7141e00540b18207215610e2116cb8106ba130a008c805038a12f423d86490a7e270432585530c9e03ac64289f1101a202c01f87eb0e6e05cc423876717fe09143d782511fb20044a12801502c645440534205897a192429f89c10c96154c642873708f608a44f887d102e600bca298251040a1fac7678767034e22ea102c9db1382192429f847b02e6220c7bc8205045a058a34dcc6f19a2201466181d1007e171c30880b3106603a43c881788d2b261c8ea86948d2f154c29789be8d2b261c4c4868b06ba2b02067c0cf0bb51a1e5ff88470d0d1a4e4da8e148d0f00242514685873209cc3e187c9003e1f8430b85ce881b27fc4c3883f0f6a103434741a9835212ca341cd6110b90ed612883b502f11a061288b810a2e335a33ec351264519ee3c788188cf309bc40c46758f2209a460546738b5a00fa194cdb10652485a0fbc1f70c121caa20dc605007e18d439781f7000a21a432b83a50836132a003c769062e09640038812876f1b3c1db42d58f0a0b52337cce3253506f60eb81bc80c73764031466b8796362a1ebc10707ad198e34386b48cbb1a1c874417d8d0e05f22e7c6870b9d020e35080828caf1a7c041464daac2020a073c0e7010505be0b780828c6f1ab404146318d2a020a0b8c171010505de0bb80828b831704041462d8d56020a314c6f30105189637180828c271b7c041460f8dba020a304c6a90105181635380828bfb1a9404145cb8b96020a2fdc6ef010516f62de80828b9b173404145c58b8a020a2fcc4ab26b60eac214821f064609d4510915f051d029636780a485ab002c16a402b80561eea2f4cb8715ad12d621d84b48bbf12c497f41bd8da206f2038c78f00e106960d293e688931f3474c41b791221122013c027036d05ae2ef816a809b4ba4026458f8b1e167a000c00115f105b61e5816c8bc31e7461345dda76e258a061c7970185176e0158ae0805300a456c45d98cee18c22ebc4ad24bd0f5e2c883d685a71e3c16945c9878e588a2e3c8071c7d0bee03682fa8b870f6c7e045bf8cda1c022d6c6691301166e00480a089eb070c27a4597a74e183c2bd45958d36020a2c9c69d0105162e3518082875309841d4458989720e922bed1af1f7e09942bdc10f07aa0e9a2bbc42d1ffd003e0078c88840b003c1024015801e00520c2c00f0309034e00780d28aeb003c75b4571801e221a29fc00f178514ae0078bd488d3003c2344521801e31d2018c00f00610fd600783f48a2f003c82344ef801e4c2226fc00f24e91356007923887bf003c1ef44d3801e3d9a25fc00f1c11128e0078dcc8927003c9244453801e556a1fbc00f29a90f9e0078c8687cb003ca4843af801e526a171c00f29e90afe0079304855f003ca1d4267801e51ea12fc00f2039094e00794828487003c865421d801e363a0c0c00f07ed05e60078b4082e7003c5434163801e2e52089c00f0d0103e60078bd68167003c5d240af801e2eca056c00f0d09029e0078b268103003c3d04059854a0f9c02a4021801e02bc5e48bdd00120284268949b00421ae435f808300b21fac40f930904be05dc23e86a30d3e02b42e287bf26420b8caa24059801e0024a4d84d117922f74057802101421afc04186cb0d921ae402c8a2b144a28c44db894b12ae323445b808117064c242428433014e03e40ab8cd50d461a7c05985c5264201fc0c1811311a20c143fc830d062600fc5e884e7081e0eb423481171a19044e66281630172190207cc00f17061044209835f06ba0c4c31f852f006102ce00780a1170612145ee84d12936335435188a70d3e1714990807f01c203e46078c8f022a00fc5b78515098e0eba053c00f17ba2e0c2198009014212145e486bf01061ae42688b592aae53d46d588cf02ae2c9c75b86a3114e0afc941811504065752040c0b3022630e405380812642114c21141139bb23dbc1668a1902e2109c03691e2810330e4053932108a60202059c0b3043a4c8405386a30b8a59649318080814f05c426f80e68103335427c88a709aa00fa02cc00f1792002405086bf01061ae40578bdd150e526c75e805910ba2d645c08445016608749908b87159a0c14269803f04be05dc08984d48043002405087a3218e2e0404092d110ea21e48e1859b0fd611f4053808d040228343fd80210ba605cc21593b104a6020a0b9c85d145628bc4db89df0bb618fa010c00f1a562dbc43c847d23864b440108a87117e111442e8e2d145628bc0f184d9124e277c5938709021e4e9c90b867f07562d045ac8787048a05ca053d00513b6289c42c885d0f96029a057c00f17922f7400480a1150e526c5d98bc30042431c5c080af0106079c222817900f6174c2e288bf03022f4468f8ab104034b448e188c883cf21747168a2b144a078c0ed89b71a36320c67686410c9e41fc695817ba386204a0bcc00f150e1344aa284452cb211f443c8d27147228f44db89df0c7e176c384857b0bf60a12057c00901421e8c04092d110f202bc5528a2513b2)) (q (ReplayFast.packedGroup 6 0x11ec07c8b81038a003c35386c90d961b1429f86b90e6e26244f889391402056423e86b502c6122c24688d1119a24c449a86bd057208440058cfb1baa1e0c2ab46bd91a2262c39b8c4d1b72002c28c8de119f61e1412c46b581f202840e2800f02b2211c22b80a323122ffc21186370c5a287c8aa817700fe0cec0538349058247ec46b956f01ce347404046a78e6e05649bb8fd308fa0054423845701462ffc21186370c5a455403f80a70692141cab783d102f215deb14825082b311ec35f93771fa624e423e8015139e115c8d9868a8173024407c801102b211ec39b90e101421afc3e887cf0e6e05cc3208939139e1a2c0c388ab11f202e20d9c627014e035cad440b99272273c51c86890d161e9405c8161036621f20acc0f90022028425187d10f9e1cdc23d81730f960564057853f1d2e24e4508854313ba28e44d98577002a058c76890ab0d7621d22bbc84717fe41b431f8dab1a0e12fc2ed80a70f1e3da42e3820700e21dec40480c304e505662518091170200443e588470aee11f40ac8d4f0d3e114c22b80a32312086421186370c5a287c1cc817700fe0cecae5925728511a7e0a1810f2a920de20acc7cb108e2ffc053869f02c60564229469f908e2ffc22b86a70166086401981788aef128c0488b810022028407c87d10f9e1cdc23d87cb0aee25fc51c869f002a1ab20acc6b306f205644748c931a0a1832359d253096e09c40c083a28d5b058c5ff817310ee33cc35587eb0fea076c45f83e52c751aae96986a9957221da34fcbff08ae1a7c35380b3097e08640bc8d9520011a9e82b85c724ae0ddc352c17708451a7e05186370c5a01fc1a48457044608c419d817906f208645bb8f3f1ace495a306c0d7077a3ce221bc14307fb0de44049380848f12fc804421988ae2ddc9ed8869100e4e1a0acc47b014e148407591a8812303e400880a109461f443e7873708f61a3410c86b90a7e1afc36586c9108e2ffc048824712722ffc07c817312ce28040ac840f0d4a10dc35d415997fe0fe407c8173056a0adc46888c10306036421b82e302ae056432b858b006218b4288807f0ba251f4306956907ca4102123c49507fa0942048cbff0a7e11ec05080f90e6e05cc00782470d3e259c50086a7092a21c4128809100c91a9e36486cb0d7e1ae435282b511a2230450889b320d91a9620b87b702ae16ac2c5469f81f215de39b89388a9f02b432f4247802a058c7d18e5c843303e425180110d1a086412395a889334ff49fa879104d24d5408b82170e22506408a43798c5217ec01f42c7a47a3852123c24701421f443e7873702e60b1c1bc87f30fea12640578939295e259c64e894320da193c460899111a206c420b44998fd61cdc3e584990aee1a845bb817904621df44f1854e8aef1cdc90e454fa0ae153a1bcc2c7048e02843e887cf06f21264352454fa00202ca24cc7d10e6e05cc24b849907fa1a6c053854f1b562bb47c4454f8aee273c7ea43fd890a058c23e809102f24034053803301661e3c6038629022e14821bcc0a10e6e05cc05788a3127252bc9bb8a01193a3134836860113210b1e12380a10fa21f3c39b8173056e1a9c23e848507fa058c16392a9015e05e44518231295e210464e838f20da0de44c8854f004d0b1e242816308fa02440bc8231201a029c34f82c68d4f1e9c352c0a10d471cdc9bb46a188f600540b1874514f2029c99981788d3f253c64e87371b561a76053869ba666189c0bc80e9016515de06c89b7129619143a7907c848f02843e887cf0e6e1f2c1288495108e091c3d39376848f091c5ff8251092a1cdc0b982490aee21f43f587f30fea2ddc0bc857104621a6c21b8c9120f91a6e46088d1127221044b3895d205a105a2bbca39146e1d0c4b28a731132103c21b88be8493094424a83f9002a058c2bb8cf8848f2ffc1288737056e08ac24a88411f4e4ddc47e80150fd6091c5bb8178843303e425180110d1a0284007821904a21cdc9bc4219894605cc07c87370fa2004405087cf0d1a003c34d81c5108e2ffc34e94af108216744889377193a250c1c789e313ea11f41248219012205e43c2823121164b3c83e82450bb650c495683bf014d092623d8173015e398c836899084331cdc15b822b043205e43c28249216a23f44fc4219856e0d2c048887d147228dc10c896513fe09143db85ab0d3d02461e7834b08fa0244286807b274e0e9408b81fe8d3f0f3c20b840f02ae10ac041857b14f91a765ff80a1001e005450a469b92724ddc4e7849709322edc344468d86a256a220ac415081e056c4c84611882a1eac34844c588d24de20f0c01502c6385423d41db83c2076c58643e597fe0f94121915b02f108b62078417085e08b225dc7f30fea1e94346848382ba09e60ad8b0c845b057446842058f4e120c55c4011897a03e425187d10f9e1cdc0b982050fd62034402880b0022071401f80af0df606a4083823f110a09440b18b8108d211f44c49345108224e4b2689f10e9614bc4b489cf148e3bd46f78ac1183e263a102c27908f612f43e887cf0e6e05cc3e58205015e06a4083881711064ffc00a8b81098a1a54a8389db1fd1081623d84bd0fa21f3c39b81730f961924441888127fe330c01f861110661e044238bff0d36071451980b30f3a05e4017820504a21a5425d8b80802312f407c87d10f9e) (ReplayFast.packedGroup 6 0x3e42858dd30a1e12949638bff07a22e0420a80a7038a035c39e859d25c5105e2fe860900fd034e008841701a5119e91d803e81a7034c17480110f96128c22b8467123e0e1c5c08bff0c7207cc0fd84f50e52029c1bd866901ae495c0598a9b0389034e17480110f96034c31a84ad07ce1cbc251963d09ea140448f87d906f6550430c85f4895b004420bd4a7094510560088635100e240c25140d38a2e034a205c1f324ad034e0698bff08ce128a069c0d31702115c25140d380de4b1c17480110f960d442ce8947094610ac48f86390d5e1cbc39481fb01a6029c851817885d3004403780f902e61f2c251851719c61f3c3e880a1108e2ffc256842b08ae2e041a894af108224e44a28969082e0ba401f8ec32502029c1d680d70cf90ba635c85f70c261054174840b0c2112b64348ec90e321c5c48183490c3e4b1c2854417908e2ffc25683432436029c06b842b08ae247c5c08639082e57b433e45518c6a187c41945238b7a165220bc343065620e2184c1770c4a195a0d5c6350c261cba037c1ab061201bc00887cb0946181405141ab81f20c2425e825100221f2c0b184530d1a2ffc2ba834f0946145c30287cf0fa221a421581ab19b240820d5c34f0e0a05cc4608907127a24e44c48a1112fe25544a3839103560e4a1efc30505710c26291816300de005c27080f904a2004438281730b22211c28b80a108a62ffc2ba87cf0fa20d3c4c48a1112aa25f44a38093191640844608907127a0f7c21581ab8e4e06ac18443df8b2209444238bff02c60d3c4c4895512822514508894713c615d405083f902e61f2c4348ec9066e105c0bc83df1fbe088c50f80b318c2410c3c0883487bf05cc128816317fe15d41a7898912aa28444a38941128a105c0bc8093048a26cc1ef84e5897e18fa20bc7cf0fa20d3c81088bf11e608c49dc819f255a105a19bc2ef067a2632184c90f09ca0c2419b452380de005c270825100221f2c22b884710d2145c5ff8ec90d5e0f5c1a78349014228444d989470a4607ec7bb80a68a470d3c4c489552b8e142c94b803f12a611f462892cd0fd64ddc1e986cf015d11fe22b88691d920d241c5883d1e9220a439295c7007d105e21c90b280df01bc2514411a7a618e4aed43b38766029a1e9c65f0cce19b407580a707660e4a115c52320a501be115801108d22e0412880f90f96145c1e9806f097a18140508869085621044b4840f1db21e9c0ab93770d72195a037c06f07a711f424a940f014101be49c8a39108225a43e887cf10aa134438281730f9601bc20b840f0312057421588bf1182290c44b841107a60282208c8691d920d24511930f200501be420895d122227d442a84d10e0a1f2c3d384110142211c083841d17fe02bc0e294c300de02cc053863b0cee348a208c7a712724ddc51c86d50da61e9c15a8bf71192290444b42e992ce28e4208422b9702058c3468bff085a15d4128847f08d203e417485170f9e1f44337855104560adc6488e248cdf2ffc33e8b808aa32e045ff842d08fe05cc06c8027117e1d0c479896706ae423417142e99702058c3468bff085a15d4128847f08d203e40b9866f038a1cf4509852b089619f449c8cd713e2251c06c896704ae0954712840f05d21e9c3e7874d004e22fc3b28551119119be3558b8102c61a345ff842d04a211fc234801101f205cc33780a10a2e3edc2ce8939146e251c4b38e2505d21f3c20846ab8d1a2ffc349c1791702058c21682510a2e243a346c84709451046208840f02ba056c3d382b5117e21f436988c88c6340ec32b45af8a7e02cca6380ae8abb1a247f1870c87fb162c32b85e50ab90dae01f871123920daa04bcd7f07fa360202cc34b00b2025a2b4c32708410c4629f8fd285ef0c4417b44378d2618fa214c6370c610db607380c886d7039c214433b815e27744ec8d1b190633b490181b6837f12cc0df8e40836f02bc29f817b0c9d059635f820e81731a345c040918d7e3e0c43a402d805a26ca008c47b0f96128c00880a101222e0405c8165108e115c0518bff069e094451084a502ae0664210819107a2029c7758dab0a1626cc177898500fe18b435f868a8323129421093bd1e0a141c7808ace82cb02e40488b8101f2004405084a30fa21f3c39b847b02e600540b1833b0d6a0d3c1a9835504a2059451c8a37147e26dc68d8e0713fe22dc320836b06da0d9c06c80d7004e06dc27384e91156231445f85db014e2ae4472893724aa03fc62e878106de1edc05785b30b5e146421b81db038a36cc67d416586c6058c0b9920d10ee4b4c67988790d5615a40e287f503b61afc45f8cc50d5a03642208165032225f235ad5a909451a9e35c85208ad321dc3fa85688c6318b403f4569a5a633cc468433b814203e4ad48163002a11ec0b9835306aa123c246833b03b6232446388bf11f241b406c8441192626dc46589db02ca1afc855433b8fe61b2443a8a39146e26dc4ff906d118a22fc49b8899057216bc626429b908e115c0519189084618dc3168a1f02ee18c403f833b2b960d2401f80e70a0e142c2b481ff0272199a0acc34b0536235a05cc011014202e400781c5094602445c080f90fa21cdc23d81730f9624e44c48a11147227c44d986a70d7214fc36586c902b2483400a88470d6a4d143208bff094a1d2c29780d104a21d5496741598142))) (q (q (ReplayFast.packedGroup 6 0xece12883b317fd03f607e80fb00610d1639a81c4819b03346024301868a0c04a8d407788d601da1eac34b24ce3d24264439b8b961f02072c0e5149a105c2ca437f8b96184c2ca434d8b8a1652195c91f08d6115c00294a70c7251e4a839369070d0c7604d809f13c10bf61bf879d06960cac1ce880701850be63ce834b013e18cc9a9839c857b07bc92b429f82e2020a14ac6cf04090a4e9e0842283db22844d741c782b600b431f41bd8c0a16520d0c3c1077e058c92d8bfe829b56ec23341498a86152c32f8669016504ee073865680fb1dac442406f81f205340e2873d00fa025403780110f96128c67188690142003c0d0809f0276184c30f86e50aa2070c0578781277602ca09dc635013e027467180a10e5e1ca49fc813b02920b9433b841b015e02cc3c193ba8343128c423814d0f96004404a84a300fa21a40de806f19c620740d081c38c7620e441982f90f3a0d320d0c14d00de00442518ce3037a207401f80a1001e1f2c03e80f910d2071404a8163016612fc3c181c3038e068431c8471106612e414f82950745068617c842b0e7a4f0403f82fd073607b40d080a705220a4c89e41c78f96004404a814d094601f443481c501661e0c5ff806f19c606f440e80a1001e03e4215873d02c620e431c93c117020bf41a880a706620c720dec14d00de00442518ce30142003c3e5807d10d2071404a80f9027212fc0e18847068209943e58139016606f404d886908561cf40b18bff057a0e6c9e08461028218e414b81c707461ae41ea8e71221e1964057439b97fe1cf45c0835105fa029c2bd831dab3202ba17ecbff01ae0ef433742bd84ca02cc0de842b107a20d431c832d27822e041a88e85015e4e9c0538055115e0a944a682232895070e0e2816302f2020405893c108de2e046988bfe827318eca8381c31fbe20e41958138838718eca838341063a04e631d884707560e8c0c08139264d06f63c2878302f202cc1a08fde829b0534251419d807e495c6db414d80fa1f2c008886900de1d6c04a814d08be0bf423682f917022ffc28b819702f2097c7ef879105460a941ea8054832f487c0b1414d8f9601f4008809510d2036c07c806f0856058c0de863b0c7202cc03f93c108de065c0ce81a117022ffc1a8814d038605e412190de83872ffc0e18edb042e456a0e1c351073602ca0a6cbff06a2058c31d80b3029a070c1d382bd07370f5405380d71f2e22ba15ec3ad17fe096605990df02f1070e5ff875b04be09a41cd8ffb0066029a0a6c3ab074a09c41348181007e015c0a6871b03a506f63e5807d002201bc0de8839107a495c3b787b90e5e074484741bd8f96004404a807d10d2036c03781bd068200fc0e181d1039e442a0e1c72f0382070c88541bd8f9602540bc901b0f1e145c0de80b2838f1cbc39493f90292528206dc09f0c6a201c41c883305f21e441a6407d80221f2c06d863509463b2403e88070b8e20e428b80b3068e05e40dec0e92b5101f63e5801100de036c25181c501f21cf40e3807d0142181404a81631d921abc00782590d9e02bc0de82bd170202cc42382e517fe029c06b8a9a857b02cc3578ec90c6a4f04423854105ca2ffc3c180a700663ab40bc8223068e101c41c82c10c32187433385250229096639e82d70bee05cc20a820517024f044238bff06aa0d4c12c887d08fa1234247842300620bdc0ab85b3189a2814345425985ae05cc51b89870d1202f421c4205890a21f451b8987010a1a520e3c0f9038a1cf403e80a1001e004425186051d920b5c06d809502c61f2c35c92cd05de0be43e781c7146e21f423e848508422e020e3c173130e1a543458b8102ae109a0dec09d1a76043c1e140db802206f438b86b9012a058c07c81730f96036c30786e71f7e1ba405084a31d920b5c19e88390fd6495c0e2873d082a1f3c0e38b81090a1a549ba407d80de338c008407980fa01e433141bd84b2036e057809502c601bc00880f902e6128c28b8ce30c0a3b243e787d101421b3c20a81c71702121434a835106be0d7451b887d0f4e1fd43f984bb139e274c4db896901b6104c102845a81b710c421788c30bb6234446d8645037a036a0e3c0f90fa21f3c04a816300de05cc0a0845f108e447c2108bff02ae0b0415e835506a61a2c01f89cf13a2071c4db894b0a220e9401383ad22de1bf220ac939139e1a2c34481570f4a4ddc23e8485223e2e0212cc09500de00443e584a319c60284174800f1d92145c12c87a9285a1c84334883310720d1c0404259a35e07140b1803f078602cc3c1964d1d5a088c1068259097e386212cc1c501661e0c764833d060a338c05086af0c0a0e143b292cf123a150c32f87212a0e20e441e832701020c0c13e93ed08564f0412c8bff1702123c22542e99d92047405984bf235e0ba4053803f24ae18fc19e89b9107220d44cd86230f021e4480c817885d3045c08e80b3235e1ea433380a70e42150c31f89b9133609d40bc83471a9509d63c48fa4833f15b429240d38d9e223c20f409581a61f2c04a88690945025606982e9002201bc07c84a30c0a3b243588349082a07cc0fd8725014e025492b84ad0a0e0eb41e783c702f22ffc06b8231033e0d445c08a21231219740be82bd04ea56544d144ad83e6495c0e2873d03f6029c2528b810a7656a220ac01109463b241a4806f01a6) (ReplayFast.packedGroup 6 0x1e7402a40238ae215d402383b302460bcc10b80230a7e098c25e80a1015e15c42ba834b07660944059805f0fd607bc3fe881f038a0aac2a6827b147107be02f87eb05e6085c011853f04c612f405085710aea0d2c02383b301f2025414481c50f22495c1558a3713fe1ec42d581ef069620f49a08cc90bd607440e48592855721f423e86f485131d6c230405f808e15c42ba805f16ee118213dcd1b1c0e0af4329405f808e15c42ba82890046098c25e857500360ebc27080b305e6085c29f847b014202bc5ff8173008e0ecc12885710a9a11b43c084a304f627745158a391d06441c155805e84f7346c703827a85e7011c2b885750e6a0874144cb770389008e13184bd04a22ffc1a78047076615c42ba83ad03f640941908b4908560cac2708023082e182417984bf0c7e4d144db8a2b10be01bc10e8c10804715d41d6857107660c840fd8263097a2d2419584e117fe0a249e18b81004627c44e08997008e409405987050142085c057811f04a209f417f8b7724ce07143c0854d12921cd418b8389123a0eec36c865285ff15d41d6857107660c840fd8263097a2d2419584e117fe0a249e18b81004628dca3c847d01421fac196887d007e1ae40e48656857b0e243b642898bfa515c0d5837684c715c42ba834b008e0ecc1d6826309c2048c14481fb06422d2448f86ed06550a2610b857504c60a241288bff069e0bfc10b853f0aea15c4023826309c20a241288bff069e2ddc10c87eb100a2e049bc80a08513138400d851684c7085c2b8857504a22ffc1a780470766047c26881eb01420a245c082bd06c211ec42a83af015e1b3c0b9830b1a361b1c1318a37147a289c9b389df1e42441c3ea902a86c3011c1d985710aea0eb41908b4908320ddc9bf8516857b0a245c085750ae20ecc023825117fe0d3c10b81eb01420d2c08f84d1075a24e415e81c50f220c2c5a4895f06ed0c2e51c80af0d9e215423d83af1e3a0d8215ec75b17fe09441a78217127228e451585750ae20ecc02381eb014221541a58173075a0af4028879d204a0e74962847b075e0c1416b8f21170e2b6c23742bd815e1b3c27d4289842e02bc2ba85710766011c1288bff069e07ac05086cf004627044f88a37092a425443e847b0fd600d45bb9267016607143c0854d04f71cd43b483890ca907ae1a5800903d60f543ce87910a2e07142d78a23261e2d2210bc575020e116c2b88575069609445ff834f008e0ecc1d680a1057a006c270841b038a0c2c1908b49085611f410b88390c7218d49e18b810046255413d84c90c1e15cc1e9427b81661e0c39a8bff170211f4324834f023e09eca608bff1702008c4f8891d12aa05cc171960b02ba0ab414487c50ff2173c466851111c61d54080934884f7057c66342178cda2d24190834b103e200410b86e909520f8c33295db28ae329c13d882505450c2e1d685750ae20ecc023845b057a106c0e2801b09c20284059834b17fe05cc128847b075e10c423687810e6a1284251830b095a12ec26a8f1d11a2230488387d704663a3226ac047099215d400d84e108b62ffc1d98a39146e26dc0118b811bb2323c07380c9019612fc32344c98b9a1f0225dc49b0ff2095c68944ad9e42289464184ad093633fa256cf21144a320c78e87351456279c0c184a111a2318449887a304160c745c0849517f50c2e39a84e1069e05cc1858d611e410c2e35f8735094612841858a2b1472441c78e91c31619128e5c38be90a6511be46088d11f463c72236c34b08da20da218c01b075e11ec27087eb103e200421881ef021a2e041bb8505085611bc0e981770d7e1352237c3af0d721352236c01b09c20d2c5ff8fa1268201ec317846d170210c43f58f6c88db0d2c1bb8f6d0dea207a20dc34b0f2211bc17cce9125be3f3416f42bd8142116c02383b30ae215d41d6809508da11bc23d82bd0432138417c84a30fd6495c4048fe1021a12a41bc841a894715d42b8846d057a1e44a7f849d06ee4e1473089d0893b15bc3ba42f983de0be215ec5750ae20ecc023846d16ee0af412880a1170212541d685750ae20ecc023846d08de11ec3c880f908b60d2c5ff834f16ee20f49a08cc90fd6495c7d085eb03a207242c986bf0d4511be3c8834b1692499c4af9257042e1ba48c0446d88b61182233c32b169111862ba80f9038a1cf404a80b304a22ffc1a78413897e104a22dc5710aea011c09183b28863008c9af42899dea1d9c3b2825705110c063368300885f18942ca441b82ee074a20ad2570ee90e6e408839a880f1e447a442f98f22178a061c0c3013a0be218ec7c11432171403f43019f7e1d8217ec177103e018a091c2fd0499011e02380090a2e101c12884f717fd011e023847b080e15d42b883b300ee13843e581228557126c24e897a82474cf40504047880e09445ff834f008e3cb428b9344808f0ecc1d685750ae209445ff834f080e0d2c155807716925214180831d0cda02bc03681fb09c202cc89a845502462e04011899713821054397862310564b147428047038a3bf42c244158d721c6c6d3883b0f22071218ec34b290a01b41808b4903f60aac05980770f9643c439687330fd24f0c0e8882b1f26133c18e81c50e6a104e3c18ea4880f0eb42b883b30aea0d2c15584be80ef0d2c03b800485ff16bc0e242ab80a21e7496282ff0555)) (q (ReplayFast.packedGroup 6 0x3e4037825108a6058c0b9875b009a2e042348093015e06f44c48a11108224e44aa894712d228044238bff004610b481194eb0616426c253815f0fe62462049c469170209444c48a11108225044aa894712d22514116884717fe008c2168c8b0126408c53c94eb081e084c84682b504b623da116c469170205cc3678211010a1fcc3fa88890459013628b80a101f201bc128845302c605cc4238bff00460d3c1f180af009a05f44c48a1112722aa44aa89e3128e280425f917520421d5c12282330eee1fac92b87b10f66069c24043e3908e2ffc1a7851700de05f44c4895522ea09143bb87eb24ae4ddc367839c837b211c302860f037a195c1f6822b07c6197a1f6c47118950f8e333866d21fd07f63c78aa8809b1814307839d0cae38840b880e7009a18e4394872f0cda07f21eac7db0c0a21a43188b8087a71f6c30282c120a90aa63fe87db22ee28647648869278218e4959879105510ed63ce863b0c0a0e7450b83b30c2600fc1a087d910764f042b443b38e521cbcb1c8656873b1814184438b8c1e46ba198d3a7096e0cc21c4c6d30c021a221b9c60f0cbd0d8627692d509d10cf64ab846904a224e4a21873b0e7203f218fc31f015d03be05786cf1472346c4a589b7014e481c05e80d71b6a03bc91985da8673184c01f4337814e035c1de89ba865712dc0a088110ade0ce47a843278c4a00fa0dec60f03790c7e95580a684130824062911a862f1fac2a18778861f0d4c1f6430b82ba395a181cc6f100a0c0c3c88d15238a3d541a08706860733446378ee11ee90bfe0578251069e3a5a179c1db0e2502360468fc285df16042bf8ca88583171417e8082809b01fc9e082c1009a108430784f10ba21652175ca89182901361608a53009a1972174c3231e4d098670a80a6847308e41308cfd074e0a840e6831f09950b961da8162837706ec93e42bf84de161a15cc48705d50a56204868a81571e8c03781730f6202ac3d942898f4601bc0b989111272280c4e788890f65084612884c51701081604c827f1e6203a635c9634816b121443e8205146e0acc4ff913a81331e8c0378099038a02d43c8878f051205e205ac7a30a2e03a405a8b81013207143028ec90fce01bc0b982950e2e18ec31a8211097e05e41748347015e20d436787eb15424d0a14ac7a30a2e03a405a8b810132071476487e705ae181441e883306921fac4038163052a0cf47df82e8852b05cc14a80ae842318ec15140e9816a02640e286051d9256a423487a30a2e28444a38939140209445c0806f02e60d8c0be8023204603a43f59257034e129a074c7e7106a0e2c1a38692816b02640e286051d921f9c35886af10d61e8c03793c1108e145c5ff80e9004609441a789391312273c5008955016a1fac0be883508fe0cda0bec7810f2233340bc40b590d61e8c03787b10f6616c42d982ad009a109c210815702fa197423e868b016a0e4436a8211061e00c2074c84717fe3b243f386af2782071415c80e902f2097c1a38791080e20f40a0871705d22a0c21140e98166145c074418d85ca05040c642b98f1e18ec2e3883d05de051204ccec90fce0b5c15f863b18a605e417980b90f0a1fb439e87a300de05cc1fc884717fe0d4c1aa8d2d13c6318c4fe95871bc21ec489d82b90a320262179c2bf1d921f9c31d8c5302f21cf43d1806f1422278c4238d2d17fd0b363c18f5e857f02cc3d1806f1b31012e0e2804b01660afc05387a300de1cf43c18dbf2b510aae1a88b8084ff02cc3c187a300de1cf40d0c4bf1d49012e0e282bf014e134442a87050fda1e8c037873d165618ec0bc827f034200141d081f91e1e012c3c286b90cd202bc737855505563f4c4c48897138227c452092ab2b0e2322155c7a300de0afc05381a1000a07e41d0804b0cd218ec787846b165605e43f680b92b8e211c227803f17fe184c69682ab13c610844fe849083432cac0bc925b10d2028c0d08bff085646545c0427f838a0afc595805302f218ec3f6886b0f4601bc39e81730c0a3b24a5389030d620b5c1a487e7285a20f43c082cd0e460bcc40e8305065a0c9c181822318be278c6418c6313fa28446f090b50f6244ec3f7851904fe46245c042f38fda1e8c037873d02e617dc30e85a10a4e35e46548ea50a2205f44f18c8318c627f4ac38e81216a44ec128827f14422e02166c63b0f4601bc0b9850b08fa541c01f8e4b0cd202bc15586cf170221f49bb835f06ba28dc05e843908190afe3f6873d059a247c0128179057e02cc097863b1d920bcc1a487e71b590afe39e82cd123e00940bc81fb0fda1e1c1798869057e20bc31a884719de15dc5ff42f383f632c41e883dd04a2383c5ff42bf8e5e0afc39942cd83f61f9431c86af21e20e1c92d9383014619b435c8bff01662e04a6480ae857f1ae43368e71015d0af62e58594855702bc053847d094a0ddc25582bf04a20284228806101ea05e490383b9139225741cb8245049e4ebc0e2411b894a09bc1d183ab07a2046a151c06f01f20a2605984bf04f7365408c41938c6a3dbc62d82cd0326115430b91230e5d007e00f8f6f18b601ec2e74263814e09441d994cb17fd085e03780f9014207140078ef10e7a524c6f08be70f6244ec365830f0a320dca0bac5fd082e4f4c1a487df02ea143a0f7c21d0f85017e3da87b30fe616d2023c2a10546) (q (ReplayFast.packedGroup 6 0x2c6050825120f2009a052c6370c5a18fc320807f05ae033a049c47b02e602bc29f831115be4f2c68f80bf147228dc4db8d1b13fe3e54325913b0f62154c10a83ee80bf024c28b80f900320044050847b02c60fdc02f884717fe04040588a3720ce21e45c0847d014902c64f28c931a0a2624882808501de41b41aa84bf0bb6029c0d983bd2465017e3ad80a1003211ec0b183f7015e211c5ff810126de017c4e08a3724060dbc325887510f2470c2a187eb0fe611f446383e50ef202c44728179023e03fc09a80b7246d017e057816308f648fc9b7817313ca324c68289ff131244140428f9506aa14bc29a8a6d0bb60c3c00688a9113222743a989a513f624843c5805f04860cd415886fd04ba035c8df833b0506166467689228127006429f86b90a2e03e4050847b02c60fdc4238bff0202024c5c084850b3a251c350410197fe02840b1845304a2008c1a78989142225f451b89b3128e0b847ca86ac81df353c99980b301d304640bc40db8aa6293c45082b50fe226946dc40b5930e1904027868a81630dbc32580eb0a860e943bc8180814b024c34f86b306f1024e0a185210d66045c92b803f20ae15bc2a7404d8c5a0d32015c47b015e45441db81350a6a0292013c45310ed006602681630142009c4238bff0056071439a809317020d4421680b1003221040bc838f0afa22bc05340b1908e2ffc5c0842d06a212140e287350fb602bc49c896714723edc00c840f138205e415680e9040a0f52049c0a1004e00ac3ed804d2bae02c40498869278218e409c8fbf235e08ac39793f909ea1ee40e08297074a0a4441e40b1804e1f6c12d4093815e1f6caeb83d3005607144238bff02c621a421593c10c72024c0e187eb103e069c058867716b902c639a80a726c6029c06b83bd015e1b3c0b9835506a603bc43e848d149e343a049c6cf146602ca015c84717fe058c3fe82a907ca2e0424283510125009e05080f9013201bc0b18027170200ac0e2800f016202d435c86cf015e58d427f40b581f21cf40378173016902c607c800f013201bc4238bff06a2071439e84851272259c500937729d61ec435c81570b56164a015c027170203e402680b12b52036c08e80b302c610b41a8802b0a6a05e4999833681b7028402680af0d9e0d440508163090a1cdc01588a326ee0c5c0bc40b19702028407c8099108e0fb428b884717fe01340de819702f100ae39b8196804f028407c809900de058c02688470a2e2ffc01381c5001e00ac058813901661e0c6df9159014e150c90240b1908e2ffc28b80f9013201bc0b980af0d9e4cfc059863b016221a421593c101b627044f88a371e2e481c642904510fa154c075847d091e123426d83a507562334122830f1baa28a43c0817905221f6206dc9ff010a110c3d840b1815e1b3c4238bff0a2e001443281830162270451b920710fa03ac23e83ab0842087c17440b180de02bc99f80b30d9e03e40b989e513fe284c88280851a5a44ec3f783550a4e14bc2ed8179055a0ac444e879d028a108446885d908fa31fc18f402b838a082c080822d073a02cc434863904564cfc057860f06624fe43974027908e2ffc28b80a101f202640378163009a0e1406d8087015e067401586cf02f221a4121823108564f04058878115f624944e08f17004e481a043c75b023a02cc0c680a7006636fc0bc825f0f02057c8b58140810b27946498989288e1d5a015c8650fce036c4238bff0a2e03e404c806f02c60e14057819d0d9e05e4121802b124a270478b92070a86009c3c08de90eea3b2c4038144804f150c118875b02e61d4c4f189fd130a2844042835506a6009c0598f9f21e63da2013c545006648dc45288a9004e2394490922701fe021c12e402b8462279468281190ea61d5c0598781005618ec27580d71aee00fc053844f2219096e7648867058a10d212bc52f11422b04366868a827319a43d4863b0b5a00fc25b82570e6604e400288651dcd095e764886728fd08b6302810120a908ae04080b0841718140808869278218e41ce83b30c2604e401f41bd8c0a1e44134915b0ef6495c115842e833b456c0ce84b924ad06763c8915b04d2494c92b877b0756348454187b91b4a447c76484de82bf1e441348a81180d036e4238605073a495c8ad810110d2117c9e080db212618e4058957b033a169c3b894b3055e17042fa4101873a1814002886502e213e419c8656809b0284229804d04a2211c5ff834f00461f6c3d181630126071439a81bd170210b40c28179045a52bc49c884128b20d5c3a3844b1286259c51c838f04ae0b8c20780e91d26057c080820b18d62392116cb8104a2211c5ff834f0fb624e44b3840f07aa0ab4102c6251d7d06f639a884717fe0d3c3ed83d32bae24e44208989142228e41c7895d138226cc615839302f203ac07480af1f7e340c33080b30cda1e0c753860d014d03a636792b910fa02cc3f5863b0f3a20ca049c84717fe1f6c0b187fd05521f0c5c082ad16f210b420787810f1e1e444b384bf240205e2026c0f904a202840b18517009a07140078093170211a407480af142628dc10240e988d22e0404c8251253e084413f80a70d7218ec23c4093838a028404c825108a6211c5ff834f012602bc13f80e926ed024e12880a1108e2ffcb148179069e114c13f93770d9e0ed2026c5170142) (ReplayFast.packedGroup 6 0x35a209ac059007600446e18bff0166025405381c50f0636fa058c135016104e60838010816302c405041378022115c0c8413580760164025c011009603e2094c1f3095e143202cc01b002100ee094879100220d2c02c803b0ace1f6448f813524ae20ec17a856a826b359c528852082072ffc28b813480b300441a58791025a008c094810307d62ffc05084bf012a145c128834f026e01dc10c8b81092a016209bc01106961e44096813584a20d3c8aa80a6825300441a58791165604b40818517025104b61e7933300aa3622094c0230252094202cc7911222335c61982450eae088c02c412980220fac050810301f202643c8834b24a634e47df803f03e61cbc1c386390742219494b877716be2e04122847d19ad040e00887fd0fb62dda058c01117fe0fac19291df19ce071403780f90046094423e930f01620d3c166895501660e4c0758d3a820300441e78457094a28848c28cfd23123baca2682d081f700441ec924b097a203c9ff86852b9a00fa07bd3131c3647149e340d987ba07d4071815480cf4014384870d0cfe019c4bc40cfa58e053205ec0bd017f4b1c6b840bd9c2e4dfc17592f6816f004425291888157032c2e140698b9a162a032c9f70ea10136367920721f221f2015c0fb240d006615d87b2802300ac23d801502c600644238bff097a02ac004801101f202dc4aa89db00ca008c0264065805611ec00a8163003212f405b89db0d82270400480f9002202ac0e2873502e6211c5ff8385035202bc29f81bf22a2321411489a71702204c1a8842d00ca0c640f4404d838a366439a817304a20d3c09e8911108201a49a28a03071e14dc3f7804d050a0bca05bc019001203e405581c50056211c5ff80b1035206fc1558a1281630714128834f142502ae00c884717fe02ac011824303aa05e2055c019005611ec00a800919a2201463793ff0d7202ac4aa89db0e12188c05881d502f204a415140b18032002407c8cd108fa145c40293ff005600446378163108e2ffc128834f016208fc8e28b81060605a42168258816309441a781370c360e440be86e08157324c61693ab016501a606c8441208100ae00c8ce3005501961a88173127228444b38a0113660c2c83684a6805700640048019097a03e428b806f108e2ffc128834f0046058c0b9802b038a284c5088941122225544d98947128a280c09e906d1f2a1fbc02688bf11822a6446482b9036203dc0dc83910d22095421c404d846610fc712402b908e008c00c84bd02c62ffc65e887f08fa2e04216943d170203e428b8251069e05cc0578681224226245088911089619f44aa89c11366251c50180d91f2a3a4c10980ab04663c7c81c8b0c803300641fb802b009a02dc423816301422ffc23d81730f4602fc0348b8100ca29641a89283146e0d144c440698d7e0fe40348a37147a02c405e406987f21afc5ba91c310f202f44be89db200a1c34384820109ba19fc0348f951366031c26c839e817b324c68380bc817f1afc61689b31372324c6418c3313b62dd48e190050e1a3f9c55281db0e6a1e0c1198c60817b324c31f852f220a2df404240b7809a00ac3ed8019108e0fdc0b1847b014209445ff92c30d7e28dc9b78987043a342c344404d805600641fb8163009a211c5ff80bd017e2e041a880a1090a02dc0e288790e6a3e8a05ec01908f602840b1802b009a02fc5c0848507ee211c5ff8745014e1ae429f8fed0ce202cc05f8b8106a202dcb2681c4816f02fc0808b80809b02840b1802b0fb61e8c00c83f708a609444238bff00460d3c02680b7170210b443c8249147228dc51f82ad1296259445b81ef1c4a40841708ed914e60c1a05bc02b0fb6033c01587db05fa02f414994a319ed0136128884717fe0d3c01184530142006423d816300560fdc35c853f0d96013405b81c50e6a02f45c08185085a24e44b3897f1472103c2738e5d06260b6457491e4817b1f6c17e93c1025a02f205bc02b0fb600641fb87fd016e45c43e187c117023e84032879124a6398441b8347059d013635c804c82034a0c5fe40bf8fb60bf405f80cf8c5a0b0205fd1f52782108c21384b9058a00fc03f85cb0c6e0a7a05ec04d0cae18dc03f40b780561f6c3fe87c10b8a132417e91771bb20c749e0842319ee18dc09d40b590a200da058c9df0d81021664980b480bf24ec1b0402b803211ec02f80a101f2145c008816307ee00ac04240a588f6058c0f182c703c210dc2ae80cb13b6149c25f85ab130e067c3c785670d1637a40ab8f44810b1afc07c8173038a003ca628fd31b32024451c8a37147a02f406089b713fe277c7ca863f0fde44ec36087090a5e0a1410a82b1006100ae00c83f708f602141c280a10d7e058c0b9875b108e2ffc8a880a70d3602bc1db864b045200ac51c8a37136e44244c38c2d1c6500ae23d86bf25a621d48e187f30055021605086bf02c605cc229825110f23e9c51c8a37147a26dc49f898713be190447b868b0d82013a02fc0a100be003c0e2851701f20064008847b02c60fdc0498649108e2ffc0588385010a029c05286b90bf63bc451c89e70b2e34b40bc40a5821e3fb433386710a8645640594085a2aa021497c8ef0810b1b2c36486b9077a078c1a98085091a48344a88983147216ac22089b7014a1652042c35306aa233401888e30a5e040c04288e92351))))) (q (q (q (ReplayFast.packedGroup 6 0x182479641e78cd21ea41b9803b103e158c2af9555022906b60d6833e83c300cc02d83c70252076e3e59481002d076601986690f5216341b941d582ea04d20e5c5cb0c41070e305830d0db507061b1803281f703ec16583c4837f03ac35341bd858a105a0dcc30906fe00fa0d9cec3103d06a62af8563258e594a0d2c1fb0c7619dc097963d1a4601b43758e1f261e46620cfc7c1130a16ac344419d822e16220cbd63d03f6571c7df419583e618ec37486690e6100462548010831b19b497d91830075061631d8512826b183c1bf8595257e173433381172b4a045204cc1590131026e92983790269025e69c809706ee0dac04d8629026b34e41bb803f02ee162c32b81a50bca04d20c1c591170102a650c80a8813f027c400895283032ae479e88c8811302240ec82850e1d05fe7968b7681f7505c212877f1ea250649fd837706c901e61a5879101f50016002807882fb00143314021800a00820b8c00508e505a6002828e82bf00142774159800a0eba0aac00508ed050e0028266827b00141294139800a44d209bc00509c104d600286b6824700143f4411b8fae0da2089c077084613e41bb83790b96162a05cc81f106620d431a80b882070d0441a41018b9a1f2207dc7cb05f2005a07bc9e919061b3c8228ced2406470c04640dd8f221f2c00b87fd24cd035eb318fbe81a31ff431d878f113d02e61a1803e816f18ec3c788328147155c3b64099800a028423d84e10a7e079c0574095900a0372043c7f9062901de0b88f2d05f901663079634809f19a431d96350e660bc47df404b9d2e4af49a2403b8c1e1982019c00506f9008e38880e68037183c86440138ffa1e3c31d8ee5256626741a1807f082e07e478781ab064d00460bb8309223e105a002c8470022006c28b80f900de2ffc00981790046004401980a1013200141df80a7025e02cc3c48f5f06ce226a019c01302f2008c0088ce3083a094428d81c4800b03e4037801302f20044011804b013200cc5c0845701460e8400281f92b8e00ec1288ccd02fa1e243ba8777016615941bb92728077004422b800503f2571c1d0806f094a288405b808706f6072c08d8f26806708c41a8859d13c6251c8008e13016604bc053402f86ee00fc0f985088047211c011402d806603e2011cbff08f6004c0bc802d04a205cc0088023007603ec07b81c5015e14fc017403b97fe00b4128834f002605e403780f90a2e33343c0878502720714057853f100a3bf445140238022006c0508bff005a09441a7801302f2008c03780f90a2e58a40e2803b1702125402780af0a7e3a5c9bb817d1dfd013e66682310f021e240598d4f0ace029c3bd8f07048a32d201dc02d04a22ffc009817901f258a40e2851700de08c41a7847b02e6008c027803b015e14fc74b817d12722104666854314020e3c3c491650eea4ab410387eb1f3e1ec201dcbff005a09441a78023002200ec23e84a906ee495c2b7877f048a26246f9404f87f209445ff801302f258a40e28231069e098c35f8aa3268a2504059852f193a250c4a286410d121a2c2d88d4f015e0bfc3638559009e23ec4c9403b8022115c14d842302e20012016c847005900ce0e2800f0e7a0a22016c011002605e400d8bff012a145c01680a1035212c46ae80af19a200ec0e289e31a5900b6008847b00661afc02c8077170228848fd8157014e00b46d540778022006c04a801302f20d4405c91550d3901660198011003611ec0578059170228840ab813707a2328c0538dcb139d016601980af08f61afc008801b01f20e141a88fb70b3a52bc4e089b3128a0a24320915506de1fd43f980d11946057440940338022006c04a801302f201dc5c080590172030c0598033014e043c76183d1201a0e9c96385fb27e5030e275878f0ace065404b8de90c5219341fe40b986a2218c0e240778022115c2528a21026e05c40bb83d1000a07fc051850b069210a202cc011015e14fc00981790462006c07c809506a2167445189e30a8634b408c87570ea6071405985270f0201c402981130b4900ee25888830c3e19242ef817f0b3a072c2fc8b808027211c03b801100762cac009805901420f5c20e932f012a03e405982cd038901de01d801319c6028201dc847002602e42cd803b0022028429f851717fe09441eb834f0a0601dc0f540b9802600ec008834b079e028400884b309623c4c2ef401390d6004400d8517017209440098b2b108e12fc5ff834f128232746da80a703f6119c012401381ae0714128803b015e004429f80130fd62ddc03b8847014e45145ff4013807614fc06b81c50022006c07c80950422211c00980770186086206bc03b015e004400d80f9012a21ac3ad87ed267e012c059853f0f3a08440ac884700ee004a05cc0110036145c1e780b917de071205cc011079e00ec057801b01f202541a5875b0fda4cfc02580b30a7e1e743ec891f1a9211f425280b926ed004e1288bff004602bc05380f5069e035c4c4884124ee00644e0838f0376125452e801306ea0b7417b40b18d9e117201dc8470272028401d80590162004403b81031b862ffc04a80f902020712081c5e10245040605984bf0f0632a44f18c631baa09142bd8e5304a102c601d8135027a370c0588bff014e040c8aa8101055504f6008834b0f3a1f6448f87db049a491440f8d6714a2) (ReplayFast.packedGroup 6 0xd744ad85ff036d040609b81c5014605e43c2847b02b2192408080f917d628ac5168a251c0e280c64193a5042d040614f8121039e4b1c40182e114b60c8c0808c36814704dc5c08159038a028c059808f00de06a4057853f146506a62eb81cf024320040e940a382e604dc23d815909a2071439a80a10086029c05180af0a7e2ac4107893910f204841fd8e2c814704dc2bc829f02b211ec0e28735014219240d485d706f2073c2fb8633039603e4037800f17d638bcaf98a2b0d9611f424b8e07155e36144568511048a264c05141bd8fd650120dcced11571064e0dc828f0379026e3c8809a813f28741448283013d007e0c9801e85d730143d8413b8f22183c118830917ca495c730813a81f70a240318dd901f505de14f814681cf05dc3c793af0e3a52b42b080e685d3046c468409f80c20d2c01781f91e5a027a06cd26501bd00ce06c803282eb05d40194239847200ca0e0c1c10d0d0b9e173803285c70dc40194105820a00ca170d6410065083e0e0820e80b7016c019412b825600ca16fc1c115b90b768c3803285b707045b642d9872a00ca088c11100650b5e1c6803285a7484401942d19fae00ca0b6c16d00650b3e659803281bf037c01942cd8bba00ca165d2170065010e0218032858f170c01942c58cd600ca084c109006500a60e08028858738e401942c18382498215ec699006501ce039803285774fd401942b9a7a600ca158d3fd00650abe93480328557070447f42a983822402001c003006501860308032853f0f1c019429b88ca00ca071c0e300650a5e5fc8032852707042264235838208d2148c38300650a3e22c803285131144019428588c600ca11dc23b00650a0e1ed803284ff0f24019426b879600ca134c3e10065099e1ee803284c70e0401941b9882e06e20dec077037a06e60dc8032802f1f2c0688016837301dc0dc4243848600ca0dec1bd084d090e3c7803d097239620c6c791031906e604181b90b8a2fb2118c60f0b29066601994ff0332037c1b6422380660d2c2288cb3095655ba089c03308a2044a0e8c4eb1fb235c20aac20110be10ac21d81d106be0d740aa85db2012273a0e8c033201e284411189b31f720e0a0aac43b06be0d7420184390d1d043e0878032824700cc3c8869904623cb412140e180661e44a7f8e6101be03840aa85ed1e6a0e0a070c79103a220ec419834701c2048a0e8c49d0c79066e019834b0f22010c5a4832127a618e42f6961724ae07441f3414f8066037c99b814e833304348c18414827f184c0cc410f9fca0ca49aa8ec5021e333c09f409d893200ca020c033042604e404e84af0b923f5c02085390ac229a20a3c033019e201c2b786e51bd6066c0a381150b763f5a096c79112560d2c09641f78d7207da003c9f5000d036e40f8f2d1071011e39a825f0dae1b6406689f1148e4b3c12280470446403c62f835f06ba278c4fe80da819b279461a80cc84bf1cd473785550aa603344e089f1146e193c9678edf10f903364f289ff13121d443d8835f06ba03320bec03327a63f5c0be92c701c64dfc70b838282ff00cc1a1834904b6105c0bf942707cd07fe019825d03de0d0c1a4825b082e01fc26f822b0a0200fc2de859303fe031471b425d8066016c0fd938904b61cbc2fe841727a60d24088425b8c260c9a12cc03327a63d4c0309479065a09aa126c03303de3d4c1268613258d08f60198b3100a619a40ca858d2442096400285ef27a605f411e890c84b300cc33481950b1a2cc402992212c6a0b6c7df92c714b63f5c29c8c3684ab00cc33681fb16920c8412a81d1099e4f4c31c8ee321e109560198411064102ae01985d7039e3efc59881ef04a617f4055903084a707bc291824d8066170c0628656849300cc0ba837e83a717ec0ccc5cb0b160af40cc8f6c839f00cca7e85c8839720040e541af809206bc85e8af4839b22fc4c886a88357289c860419b80660f1c1d38cad0cce12bc824417f80660f7408881fb06860d240d58509007e0734312814b07ce038cb104147a80e051a070c0331e5a1ff43c892531a723984a7f803f01c214f209fc033242e36c41378d1101be542a072c7fd0f220392064c7910ffa1dd4a7f92531cc24fec1bc8c0f0c9a19840e980c90cae04fc391819a82e300cc9e983dd0706037c07182c2817f00cc1e38069073602fa0a6c7fd0f22494c7308e9129fe4fec607864d019205c40bf406980660f1c1cd92c70b925904add814d233609bc01f8041039e01a2121c0330c7619dc1f080511c7216a42f88122846300cc31d878f0cee0f84028804522fa0b4c2b0823101be32da119c2df068e1ff494687c28463495c9f0803e83471e3c6a8826f007a3a442b08041045a189432680d10cae03240d18f2c845b00cc13483c90cf504e63c7925723623b9409c8343069201fc01f85f120b508ae0f9862509bd087e01980350816018210ccbeb042700cc3c783c70cf23a44275803d0ac201042e440c3a2e2030a105c63b0f3a19dc0228051241616a428f8e1f2a39081e1f98032840b0f0c33487a8840310f442f4153806607ec1ee866d02a507fe04e8613256e164a0f7c033078e01ec0fc86091fae06ac9634165838205920c7c1c110ba063c32041ed844e459c0f68a6083d700cc30781fb07ba19b40ba872c83ab00cc0ec83c703a9079e0f3805903d3)) (q (ReplayFast.packedGroup 6 0x5e43c287050e6a013c128806d014e13fc0938ead0c7e1f541ad8087137101b614480d7143a099caed8635005d013e14f82af033a3cb405c4037826e05cc0e281790f0a0a241fc87350c7606540cb866900a6013c07c806f001e01b41288e811c1a27c41ac89e513fe14b474e87b30a4e14bc2d080370ac624cc1ef803e80db0a7c11e404f8cd2065431d8289143a035c027803f0e6200142b181f900fe17bc9104025851202840e2809f004a0b8c037800f014e11f4252837704a213fc2d680af0d9e2c0c43e402d826e05cc039800d038a1cd40508b81010605e43c28089015e1b3c51980b3005a024403684690a56084449c89e30fee1fe44e7852d2c8a120c3454091814202bc36781c50f0a1cd40538697014639bc2aa80ab0122244405889f5216a0002055c4972aa6561a051c13702e6071405780a10d9e1a5c39a87f70ff2024449c8a1101624d144e789e301e614dc345852d04f10246367835f06ba0004018920702ba022e4e089870d1501b631d938300da58f2016c173026e07143c28735014203e4037802d001e2a841af835d13c628942968e9d0402176a036c1b3053e022c79682fb00da038c96382910c2e3092045c29f02fa17943e04089810605e40068b8100e6071439a80a1011209442348495049e262466b8955075a0ee49a480a701d60a1c02b8152811304dc0b981c502f21e143828735053e08f459880b3097e029c0938ead0c7e36641af89b90faa021e4cd81ec810705cc09b800d170201cc0e2873501420a0c1a58083015e1b3c51980870166078409480350fd6207c34b80f9005a2a841af835d136628944508f9510be080421d88c2810702840418469010e1ae40938035204a58d42f98258810f04dc0b9873508d224e44e78b8104221a2c3f587f70ff2056c0ae803511a202cc08d87831d4d020e09b834b0506078409485d70ce613fa039c13702e6003426880a108f6056403983f90512031c4d98a25160e2e1c3eb818e80e704dc0b98159001a11ec05086bf09a2071439a8b8107ea3e9c03b80b300e6047c04180af15620edc68f836f04523c6c0bd407382e604dc5c0847b0d7e1cd4053807302ca107c49c84030121020e69f82d280ef04dc0b98c2d136e0592039c173026e2e0435f87f70ff201dc3eb87d500e6020c43c8a37147a289c4ef849f10b9020e0b98137132212d40ef8e2c80ef04dc35f873510b24d9c5128a37130a21e414a8a1080e704dc0b987d70faa01cc51b8a3d144e277c860808905d101ce09b81730faa1f5c78d88790cfe17a44c88a2f03be42c200cc137014203e40078e2e801b04dc0b981c50e6a028403b8019032603e4037800f008e094403981790f0a3a044f889f513ca27fc5398a3b291e3a743d887b3044e14bc156800d05ba26a423e938d10f901ce0c9800f00de03e414481c505060d2c030802505c63c140fc837704b601cc057933f01661e748128d65041216542fe82c680e704dc0e287350b5a02cc25f80550f063a744f18c6313fa37543d882450b5601cc20b8230808f064c144829f0321006603b81c50e6a02845c0804704a211a424a801902f21e141278083015e26247068cd713e2003c1d683b90ed205d4053854d025e02ca041c1c5049e1e1424a808301f201bc0078e81188627c41d683b913ca029c08c82870165020e3c284950e6a07ac0538ca112b227d470887eb010602cc25f828a810718ec0279655082d00660508b81008e094424a8469038a1cd413e808301f201bc0078087015e24e45008a390a5600649bb87b113c60acc15b82b50dae022c48a898b046a30143ab4087810601bc023846900ee071439a8087082602ca043c60f006a58d42fe825881070a0c023846904a201dc38281c50e6a02840ba8083015e24e451c852b131226544e089f1010e029c11580f5103e304c01a854d0165021e13e811f008602cc3c1886d0a9a15240438ed30775020e141817504aa183c11882490cae173487f8d96808f05cc09b8b8100ee071439a80a1053e097405180f900de003c02381790f0a020c057825f0db21b5c06689f1146e561c6ea91f9011622ec4c5835f12723a94500938d18ad020e09b81730f0a029c382873503b2183c05984bf22b204640a4854713c627ac63189fd050242d462b9019046e18aa023c173053e09745c0834b015602bc99f804701661e048128121049a179c09291792336020a092c29f069604a412e825b04a600fa090d025006a0a7c1a5812904ba016c0f785fd05f601b41638c5100c229546bc87230b3d02ae39a81d9016612fc3c18e870155028e14f825d00b607bc0ba8f2d03aa08ac06d834b03fd01de0b981370142071423d8159014601dc51b8ab1144e02bc0898bea80ef0a24090807702260a5c90980ae824304dc0e280f900de003c5f5920d145a11f450184910841028e0ac847b038a1cd40508b81014609442348127024a05e43c28120824f5934059412588f61cd42bc8043014e06a47d184951e362b6c43b87f90ebe22b446489b1036e28ac51789b712ae277c71e9349024a049c3238537054d06de09b8b87020106a639a81219f4604dc39a966f09763c6c56d88c91ac2040609b8173218242ec45f40a3826e05cc5c0815908f613440e2873501420e140518179250a0404057853f1562083c49c8d1f1e36470c4db8d1b06be) (ReplayFast.packedGroup 6 0x4f40b181c501420094007802902f22aac00c86d90dae01444684029838a0284006813d003a058c003802501f201bc00780af0052029c63e8d1f00a200b44684051826e347c03780f90e6a262c5f58a2b145a26dc50182eb0c7d00b609b848d005900a60e2800d02c6001c012806f003a02bc050800f267e02cc09e80f90052061433b861300e500a639a8092804b064c010401d826e05cc00383f9001a04f40b181c50e6a02843248025014e014401481790f0a568c55583c12cde016403d848b049e00dc46088bf11a200740788e0a80f705cc09b87350f0a0164b3783c11556568c03d8037118222fc46188d111e6268400e86d5147228dc49c8a27130e1a2c18d80c10556002c4f785b680f705cc09b95a30e6a123c56888d1119a28ac51888c1126a26dc7038939088e077406a88d32062030416a82aa80b335bc3fb8a39146e381c4c383890ec901160b98137091e2b444688a2b144a046c4db898501aa19140b58688805301440228025000e00340e2813702e609f4053813d02c61cd4050802900b2094428a845300f61b54369803701061fe4af988770fae1f5451c893f1185020e09b8173006e2334468811b0106216201bc137088e00da03dc1371a564c2c51c8a370fae26dc49c8a2714e60d6438a85db0c7d0166334827f0f5246143394029826e1cd405984bf09fe049c3c1863f1d5a1f5c3ea89b7041a28ac38a802880a304dc02287050c92001c006813d02c6071439a80a1032601ec07c806f08fa114c247848d26ce27c451b8ef10db6181c5f38cfb0f0a09140bc827f0745011609b800d02c60094053847b03c604f40e287350142008407c806f001e2fac00c93a52be64d9c51686cb091a276c51b8a030e261ec42ea867e804b04dc006813d02c607140508025008a05e43c295a31556014402c82511b5e1fac00787f7026e05cc39a966f01021b5446688d111821c54041c93f1455020609b8d2b049628da028c025000e003409e80a10716114c03d4045826e05cc012811f000e003409e8163038a028413e857d04a2114c03d80810daa1b4c02880450c0603e451b920c80a304dc39a80b3097e1e0c25d88cd11a2245c9438173026e1f5c08d8715088e28ac34189e706b208d4630404584d219b431d879d008a014415e85a90212157c796847501b20542040c173026e15f4128811f165a34aa03dc137038a064c07c806f005b34dc9064025826e003409e81630142071401281790f0a008407c800f003211246d786b9097e42e41284025826e003409e8163014207140128453004201bc00795f2804b04dc0b18203004202cc037808e800f04dc006816301422e0401680af151e00b40038179001a0092016c13702e601ec05380a1038a00340b1800702f2568c3c28b81090a10cc09e87352cde00b442e815f218e28c43fb86d5116e0cfa016c137038a00340b18b81005a001c0bc807b0c92029c1e080a1027a2aac38284850866057c04390c680f704dc0038179005a1c145c0800d027a058c050811f00f601640578a8f004b04dc0b980af038a1e1439a813d014259bc0b18aab170200943d1815f218e33743fb86d9145628b451288ad1272378c4d4835f149e00c42dc852f0a3901ee09b8163038a05e455584850866094417284931b5e25544ab87f712ca25fc1f88ed880b309ac2df4007970200340b181c50e6a028400380a70106094402c929f015d016609b800d000e020c28a825102c62e0401281c5014e0204016870501421214219813d0c9201ec02c80b30f0612ec0af808788021fdc0eb86da80b318ec02c879d0121020e09b81c5001a001c040802d02c62e04012813d010e020c35c8089097e54aa044c63b0f3a0224048c41702be1f7c1a38df4811309fc1bf85950cae17348cd8089007e09941d3408984fe07241d4864c8107020c09b408784fe001c0e2800d010200b4382816317020094050864903ce015411c80870112105c0af87df04760d1c3f587f70ff20a8426486db04ca2abc0d384ca8113079c3078231026a195c2e6816f1e59021e09b800d02c62e04041d0c70141020609b80a102c62e04219813d0e6a1a0c42e835f06ba057c8638a2b0fee1fe436a89b710a200c2003c13702e600b4050800d02c62e042428433027a071439a8081015e001c234852b07ea24e451286d90dae259c51c92a30e2a103c6a0811b06262342003c137023e09f439a838502da02cc3c1854d2cde347c04186d9000e0d7413b8087035627c2003c7351222001c609408782e61e0c39a82db199609da041c52920cd020609b802d001a058c5c08433027a071439a857d08d21a0a03dc13702c6431c5c040738c761e7402280510b52147c027c4751af2165201bc1dd080100b6006816317020084012c137014201bc0078dd6801b02840e2800d00e600b401281790f0a00dc05786cf00f603e40078081014e013c1288e811cda37ea040c1790512099c0fd812b0a12094423e95531d0101ee09b80af0d9e28cc05981790f0a1cd4027825100f6029c6fd80f5016227041ac835b13ca324c4c38a4b0a5a5914573864080f7287431d828904ce4e0cb1e802f000a187c30b801f1eda01ec16c404f85120a7c252812b2c5e505c28385091c2e03141734037801a0714039802d004a028401b804f00de13fa027c13702e6020425f80b3038a))) (q (q (ReplayFast.packedGroup 6 0x25544ac8abd1926266c4d5853114c1004e001879105060d2c08282c31076105c1159256802300a40538025015e00740068251097a028400180130a2e00b40bc8053077204e40088b8108d2125493b402d803a000c0098029004a087c01a9025050a495c6c1822a805304dc012801d001a000c133819b02f200a405980570f1205fc088828905360ae423486390bfa0f9c31281db01b6145c0d0402984ce18ecb1e812f1dc6096a012c01d001a000c0fe80b3097e00a40bc802501f201bc13d4025800607f4059802902f20094053802d0a863f6a016c0030ffa183c333877f21fe0e6432b81e90f8500a600181fd004a0154307879105060d2c08282c3107a20ec20b925703e647aa012c60f04ce07ec33695db0e5a18e420b82b90692521200ec13702e612f426880a108f6056400e84bf004a14fc31f89b7041d009609b801d005202b405380b3097e12f40ac800d04a20284012817907721e2422480f902262e04234849522e632ba014c13708f6007425f84bd001a094426880a1023e00a405784050c7d00a609b8267003a12fc05984bd02b2000c012817900ae1e2422480f90ffa00a43bf9419005a00e401981f50cb6052a01cc0030ffa3cb47b687c30b8a385c0b8402d80061ff4071826301be3db411085c502e100a600187fd04ce00341cc87c90f86171479687df0572038c71a8290804b04dc00e84bd02b200340018079029a145c04d84692651007609b817308f612f40ac800d04a21344050801d014e0094057853f1bf6346c1074025826e003400e80a700061e3c25e815904a202848b88beb145628944ab8c83004a05e41dc8029012e2e02014c00315a606fc1ff4025826e12f40ac800d0142000c8b88beb144a320c12885670f1e026c5c08c1b17ed00760b9813700061e3c23d84bd02b2094426880a1023e099c0218039015e14fc10784051a36190432580cb0a86006414482910ef6086c8b24019826e09445c08469197245cc51b400d80060a7c006804703de051c02d825d28260afc0ff817900a604a406d80410545003609b84bd0142000c23d8159001a02cc25f801900aa0fa40bc8789089203e403487cb2679006609b800d097e02cc25e8159053e000ca0981790f12112407c80bf1e5a02f4071829b0521003609b847b097a0564001821900e228ac51780a713be0034057853f25110036001812d0185001e001827f17dd000e0b98007097a0064057800d0006058c0e2800901f21cf403784ff003a082c053802504a2145407a802906b60d640168a2b136e255c68d893f0c7e37ec9148c850d9a14bc136402d82e604dc0b1885910be111422384d70872176c31f89b313fa300c4f48c570ec60e5a014c137015e058c49c932924ee28ac26b885e804b001c0068019001201bc0e284ff000602bc00e879d0c763ac470f807c803b05cc25e8163038a03e439e806f02f21e1400e8b8102d20944172824f004a28ac4f389571c0e24e4654942b18e21da41ad83590a5e03f45278489072d009609b8163038a216442f8445088e135c484835b06b2176c6ca8e9c803b04dc0b987850e7a10cc42f8a2b145a28944f38e0712720bb44c28de31952371ca29835f04ad006609b800302c6001c006823f170210cc37381c5001203e439e806f10be28942959433040a13fa007c53f04c211ea006c13702e6001c25e847b000600540e2800901f21cf40378859145628b451789b71406277c3f7808f001e094400680af1f2a4cac49f8fc8801b001c004806f0006005407c800f047e0032007c137000e002403781c508f6000c00a808f0166058c07c873d02d22e040078207015e14fc160400f826e05cc003800900de071423d8003002a023c25e80f910b228b450187ef145e277c51589b702c61cf405381e30bfe3e5436082a7094e26ac3f888c8801b04dc0e28859144a1cf42954003838a001c00480f90e7a01bc00680af00064edc12884ff034a299c053817901ea093c1dc859104a22e0423491251c9d000e00680af038a001c00480f90e7a12f429f801902f21e14001816905ae0b3c12880a702ae022c6fd4003826e05cc29f80af00de03e425e8b81001e0a7c001815501d6138a00cc007001a002403781c509fe14fc07c873d0446010c1668502801f12f423d80af00de11a449c900f139e08bc1138ca3098613ca006c107000d002e09b826703f6054c075810d269209044aa8343144e39142874007826e05cc05081c50e6a00340b1813d000e0fe400e80af001e1b3c00c87a3004a05e43c295a3155659bc02c800b147228dc68d8a27130e216438a868b0d12046c03588d1135206c42db85530ca9002e09b8173015e1b3c0e28d2b1da244fc02e88cd15a2262c5158a25127226143458689018216dc00582aa804b04dc0b9800d02c604f400e80af0142003c36780190042071451980b30c76001c1fc87350f3a009406990451c6210ac2228447147228dc3e587d51156346c49c898727c623e434581570182108c0b081a7063e05b42664025826e003409e801d015e028400786cf00321e8c00383f902c6071439a87eb0fee1fe401280a718fa0edc34b88c7115a3c5c47c89a90eba0214b378a370b6e44fc98887d70089009600e80af0142003c36781c5146602cc0068163027a00640108007030a0af479680a8801f00740578007001a) (ReplayFast.packedGroup 6 0x4dc42c8a25190628ac68d829f0006006c0578f17009a150c3f58f6880370a7c00184eb019d0046001821309c9001e14f800300021f2c03781c10ffa4a0c10980a1097e001c0a1814700b602bc41990ed0d9e18fc4df89b30a8627a44c28deb0efe481c34480eb0b5631cc64f4007826e000c0378213097e070405087cd00021d6c003800d815e18fc07b89b2800f04dc0b9800300de084c25f80b3250605e40e080a10ffa1f543eb87cd0f960a7c26880010eb605dc06780fb08f617dc5c08c2d0d7e26cc4dc8c93136e071c5388c83130a266c4ed811b13222684504887b0d121c344838ce10b6e079428c8274800312f4050800d02c604f4008801d014e006c057800104a2114c00384bf007202cc0578705097a02840c9803b005a05e2003c173003602bc00e80a70002094407a800d0a2a12f42298163027a02840018c7d00221e3c00380231702064c07c851724ee0d6c1ac8025008600cc55c88991472254428c90ea804b114c128813d014228ac51289571a36320c1cb8651037a009a011c1372576569a003c137002218ec001878f001a1f2c0378017032608ca000c00702f20094151813702e6009407c801d014e00340b1801b000e05e41e084bd027a02840578c7d007a14dc00080231456289451889b7190622dc0c5887725421aea011c137097a02840068163027a000c00e801b015e029c63e8011000e05e41e0802500522e0431d878f007a149c2c7856502821584037885f0856108c352802280030034008801d0036001c31d80030f1e00f4293858f0a8614bc012851700de03e405784bd014e04f40b180a1091a00dc5158a2d144a346c49c8a0319da192c3288873000208543d9403d826e05cc25e80a1001a058c09e801d003602bc0538c7d000e05e41e080250052145c03780f9070a00f401f8043145628c44db88b703163e5495088be808704dc0b995ff0e2a1f4c45f403f957221dc51c89e7136e24e43ab86430176089c154403da38e00de09b817308fa12f4050800d02c604f4001801d003602bc0538c7d000e05e41e0802500522e0403780f92bfe217c3e98ad1085617dc0a284230d4a385c0738271007d00a609b817300de03e41e684851bae28ac5168a2514621fcc4db82ed190622dc0c58f950399009600e80a7001a058c0088003097a04f40d184bf005202ca00dc003003a029c0088705097a003409e81630142192400d80b3097e00dc12884530a2a00f40bc8789004a03e4037811913c627ac4f68c8311de24b401381af1a55009609b817904a2000c00d80b30c92029c3828193170210cc0128042807b04dc006801d006e145425e845304a20044001801b00aa19240538705027a058c0508791007a03e40378043170204ec20b8beb2be608ec1a38a2b144a1fd4152895719062bd412289d6808704dc25e80a1286a44ac9ae8dd7036a070a01ec4bd0006064c26380c8806f04dc0b980110006006c25f80b3003a029c38284bd001a04f40b180a1005203e40378517006e05e41e080490f120464b3789eb186623bc1408a2d20ba2984aff8614806f000c15d82b1013a045c33a8140805304dc0b98705097a02840019283032605e45c083c10f1210cc242802525461dcc5158a25146208bc4db8c83116e14c467981ac804b04dc0b9878907821f5442e80371456046c4cc8a64803b04dc00884bd001a04f40b180a100061d6c00e80af004a00a41288453007a1e8c3fe819300762e040bc82e500860ab43e187cb286a4d746eb81b50dae0c4c0464043826e058c5c0843308d209444b0840f0666259c4b2833d146e33ca01ec45304a204f40b180a1007301bc01c403b826e094425e80af0142000c3ad87a303262e04234843300761f2ca1a92a326ba375c0da8a250dae02346468313081d00ee00187fd0f220394081825a805300740128011001a00a400382a302f100a6001826b097a1ff49418193027e015c6b88167021607c41628ffb074e3cb413784c901bd009609b801d015e12f4008800d027a058c05080030246005c012825108a600a401cc13702e6145c07c8beb2be64c2c51587f50fe61b6414c4033827a058c05081b9004d00a609b8003024619dc31d8163097a02840c980d117023cb40fb935c804b04dc001878f0cee09ac1218679007a2e040f8814f1bae158460d401d826e004425e800d027a000c6a7838b031a19b405984bf02f20dcc01d87890ade15b40869183191e0c043b8801d01f201bc6548c33145a2faa00ec00324ae12f40c995550592131c1974011826e12f4006813d02c6000c23d802101f201bc5f58a2b144a28bc4f388eb1906277c0098011014e078c70a87130d721484075801d01660464177817902620eb45f78514803b04dc23d8003097a00340b1813d00422fac5128c83145e277c0098011014e078c38986230142385436486b9253228c445b80f90f1e159c00e80531b02013c2d1401d827a058c050800304fa08b41288453004e14540c087f500bd004e23d80a1015e14fc9ea8098802304dc0068163004212f409e8beb144a320c51589e700de03e405080031a9e03bc05984bf004e046422487eb02f21e04730826903320382006c4bd0142003400e8705004a02bc01480a7002202cc25f8055002605e40168193054500b60b98251077201247358789170211a424a95a724ee)) (q (ReplayFast.packedGroup 5 0x13441288001014205640768077076e4d9c0dd849b1bf6276c51b8066801b000c006841d026e0004001800d03fa12fc31f89b91866002c05989b71456217c215800f02f21e243a88739043a1d64117811901f226f4478899b13662614601864909a2001c128875b0142004c05383b9009209d4099854307121dfc2ad8245131e38f44b682928027000c0fe800f00ae099ca4281fb02a601b41a18509021a133a007c0030f220a0c1a5832100c201540f9810524ae20ea006c1370016000c00680b3185a26e44db8c33145621640ac8009012a03a407c400d826e11ec005800704a200040019171020e03e428b80a102b227bc99486bf1fc228941ad835926221fd43f98c830b663c74018400b89a2000400187cb00de00243fe80a1001a02dc25f800b015e1b3c31f819f1365002e09b81730016215c001806f0ffa1f2c268800d016e12fc06e8007001202843ea87d704a2000407d8b8108d218fc9a289b30e721cec6468ac11db1002e0b98137000601bc3fe87cb09a2003405b84bf0012028400382510002002c05786cf0c7e26dc16f400b82e604dc001806f0ffa1f2c268800d016e02cc06e81790f1212fc003800901421f54128800101f62e04234800b014e0ee4024863f268a45cc4db8749124a255451b8a2b05be0a348db8bf715d20402005c13700de000c268800d01ba1ff43e580fb170202dc02b80090142001c1288153001604341228f512aaa3712006c13702e6001c037800901421f543eb87cd04a20004001875b08f6056435f807705be02cc4db9171015e006407b83f9144a063a003c137000e058c006800f016612fc008863f136e28ac42f88590866060c09e4011826e0054744400f801a001c0008003045a0044007813d07620052007c137015e000c116878f02c621645158a25145e26dc68d8c8313be18fc293800f0c760ec42c78d9d0141003e001800f002609ac0e84011800e000c116878f0002189c08e8567014e00546f480a50d7214846c08114801b04dc00381630002000c3ad806f0f9a07049418021014204f40bc8017016612fc00d80110019006e09b81730f1201bc01087050faa029c1e080490c7e30644dc811b13362992008c26b05960cac08740078006007409b8173000e000401180b3002228ac42f89cf097e006c14f83850006050c0a380af28261b3c0bc89bf0d161a2431f87890a8a06244d989b913d230cc4cd9207044a1d640d8806500ea23842ea901901fd008e00d829f00061e3c038916d0cf2056402089d500a5006e09b80070002000c42c8a2b002202cc00d801da2da0282008c9b7002203e44f3800700060464a0981788037) (q (ReplayFast.packedGroup 4 0x944000875b0f9601bc3e687d70faa1ff48b88081097e1b4c36a863f136626dc6418c03130a28ac43b8cdd10ba1c540468b81085622fc182806311e61f0421185ab09e20c6c18085151e3d002e09b8173000a058c00382510002000c3ad847b00420054037851710b200449648a2b144a028468d8985001602bc29f932909e608a414e864a801704dc000800502c60084037800704a211ec96480a1002202cc8f68002800b000c0098005083a0282002c1370026001c00680af0016094400086cf000a02cc25f863f137e26cc4db854513d2261451584c10c9e00ac345885f014e03ac215818904ce07ec00794851ff605e41a480cb01c61e2427e807f0ba601d2002c1730002003405786cf0026001c1288003002e145c00280a70a0637ec07a8a9705122704058821f1926261c53980530c8202d43458139030e23dc5cc4005802e145c009863b00061e3c000800d015e1b3c0038267025e19dc0028ee30096360c23485c7051200ba00bc0030f1e000400680af0d9e004c00382510ffa00d477281790686005c0538dfb0b0627045c08987003e1a2c1398157275e0ddc14b401780061ff43c792b304ce58f455382d08027001c00680030a7e004c402800912e6145c5c0846909a64d142a18f69097d004e09b800d0a7e11ec00380af0016) (ReplayFast.packedGroup 2 0x26e001c002816300160004004859100de145c5c084692669000609b8173000a058c00382510002028409e8453000602bc5a291d3146e03d43014003826e00140038453027a0284001800d10b257cc51587eb20ae091a006c13702e6000c002800708a604f4050800b02c6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457643 : (runProg 6 (evenMask 217) (s2457643,get4 s2457643 0) p2457643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h41 h42 h44 h46 h50 h58 h59 h60 h61 h120 h122 h128 h188
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457643 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2835 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,Z3805,Z789,Z789⟩,Z1433,(R u7 Z1971 7)⟩,⟨⟨(R u7 Z285 7),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z958,Z3928,Z958,Z958⟩,Z1536,(R Z2272 u106 106)⟩,⟨⟨Z496,Z3458,Z496,Z496⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1627,Z2433⟩,⟨⟨(R Z631 u69 69),Z3617,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u122 Z1315 122),Z4085,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1818,Z2647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2888 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z840 u89 89) u113 113),Z3866,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1476 u89 89) u125 125),Z2005⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3321,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3947,Z998,Z998⟩,Z1559,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z528,Z3505,Z528,Z528⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1673 65),Z2472⟩,⟨⟨(R u70 Z676 70),Z3661,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,Z4107,Z1365,Z1365⟩,Z1847,(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z896 u114 114),Z3887,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1493,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u1 Z385 1),Z3372,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z3967,Z1035,Z1035⟩,Z1578,Z2386⟩,⟨⟨Z567,Z3553,Z567,Z567⟩,⟨(R u120 Z1196 120),(R Z4045 u60 60),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1745 u106 106) u114 114),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3718,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1392,Z4138,Z1392,Z1392⟩,Z1883,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3184 u46 46) u58 58),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z926,Z3908,Z926,Z926⟩,Z1517,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z453,Z3424,Z453,Z453⟩,⟨(R u6 Z1069 6),Z3985,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1601,Z2411⟩,⟨⟨(R Z601 u5 5),Z3582,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1237,Z4064,Z1237,Z1237⟩,Z1775,Z2607⟩,⟨⟨Z755,Z3763,Z755,Z755⟩,⟨Z1415,Z4167,Z1415,Z1415⟩,(R u70 Z1935 70),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2839 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3818,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1440,(R u7 Z1977 7)⟩,⟨⟨(R u7 Z296 7),(R (R Z3262 u123 123) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,(R Z3934 u60 60),Z975,Z975⟩,Z1540,(R (R (R Z2297 u41 41) u46 46) u61 61)⟩,⟨⟨Z504,Z3472,Z504,Z504⟩,⟨(R u7 Z1116 7),Z4011,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1636 u128 128),(R (R Z2456 u44 44) u46 46)⟩,⟨⟨(R u6 Z641 6),Z3623,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1330,Z4090,Z1330,Z1330⟩,(R Z1824 u44 44),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2895 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u50 Z852 50),Z3875,(R u50 Z852 50),(R u50 Z852 50)⟩,(R (R Z1480 u89 89) u125 125),(R Z2034 u56 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3325,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3951,Z1002,Z1002⟩,Z1563,Z2359⟩,⟨⟨Z539,Z3512,Z539,Z539⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u42 Z1695 42),(R Z2482 u128 128)⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),Z4112,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1851,Z2706⟩⟩,⟨⟨⟨Z161,(R u122 (R (R Z2998 u106 106) u114 114) 122),Z161,Z161⟩,⟨Z902,Z3896,Z902,Z902⟩,Z1499,Z2170⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3378,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1043,(R Z3973 u60 60),Z1043,Z1043⟩,Z1583,Z2390⟩,⟨⟨Z572,Z3564,Z572,Z572⟩,⟨(R u120 Z1204 120),Z4049,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1751,(R u50 Z2548 50)⟩,⟨⟨(R u71 Z726 71),Z3724,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1403,(R Z4144 u60 60),Z1403,Z1403⟩,Z1890,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3208 u125 125) u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z3912,Z933,Z933⟩,Z1522,Z2254⟩,⟨⟨(R Z473 u106 106),Z3433,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u6 Z1076 6),Z3989,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1610,Z2415⟩,⟨⟨Z609,Z3596,Z609,Z609⟩,⟨Z1274,Z4069,Z1274,Z1274⟩,Z1783,(R Z2618 u59 59)⟩,⟨⟨Z763,Z3780,Z763,Z763⟩,Z1419,(R u70 Z1944 70),(R Z2804 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2844,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1451 u61 61),(R u71 Z1993 71)⟩,⟨⟨(R u71 Z302 71),Z3274,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3938,Z982,Z982⟩,Z1545,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z512,Z3486,Z512,Z512⟩,⟨(R u7 Z1124 7),Z4015,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1640,(R Z2460 u44 44)⟩,⟨⟨(R Z656 u46 46),Z3645,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1344 u59 59),Z4096,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1832,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2904 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u50 Z860 50),Z3879,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1484,Z2042⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1008,Z3955,Z1008,Z1008⟩,Z1567,Z2371⟩,⟨⟨(R Z552 u44 44),Z3519,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,(R u42 Z1704 42),(R Z2486 u128 128)⟩,⟨⟨(R u7 Z697 7),Z3696,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,Z4127,Z1377,Z1377⟩,Z1866,(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z187,Z3098,Z187,Z187⟩,⟨Z909,Z3900,Z909,Z909⟩,Z1508,(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,⟨⟨(R u42 Z431 42),Z3385,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R Z1053 u69 69),Z3977,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1587,Z2395⟩,⟨⟨Z577,Z3570,Z577,Z577⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1758,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3739,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1407,(R Z4155 u60 60),Z1407,Z1407⟩,(R Z1901 u69 69),(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3221,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z3916,Z942,Z942⟩,Z1528,Z2258⟩,⟨⟨Z480,Z3439,Z480,Z480⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1614,Z2420⟩,⟨⟨Z616,Z3603,Z616,Z616⟩,⟨Z1290,Z4075,Z1290,Z1290⟩,Z1794,Z2630⟩,⟨⟨Z772,Z3786,Z772,Z772⟩,Z1423,(R u70 Z1950 70),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z3840,Z814,Z814⟩,Z1456,(R u71 Z2000 71)⟩,⟨⟨(R u71 Z310 71),Z3317,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3943,Z988,Z988⟩,Z1550,Z2317⟩,⟨⟨Z521,Z3495,Z521,Z521⟩,⟨(R u7 Z1130 7),Z4019,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1653 1),Z2465⟩,⟨⟨(R u70 Z668 70),Z3654,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1348 u59 59),Z4101,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1839,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u120 Z2909 120) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3883,Z873,Z873⟩,Z1488,(R u120 Z2051 120)⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z3961,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1572,Z2382⟩,⟨⟨Z559,Z3531,Z559,Z559⟩,⟨(R Z1187 u56 56),Z4039,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1720,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 Z704 7),Z3712,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1383,Z4132,Z1383,Z1383⟩,(R Z1876 u5 5),Z2729⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3179 u46 46) u58 58) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,Z3904,Z919,Z919⟩,Z1512,Z2203⟩,⟨⟨(R u42 Z440 42),Z3412,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u6 Z1060 6),Z3981,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1593,Z2401⟩,⟨⟨Z586,Z3577,Z586,Z586⟩,⟨(R u57 Z1231 57),(R Z4060 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1769,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z746,Z3758,Z746,Z746⟩,⟨Z1411,Z4160,Z1411,Z1411⟩,(R u6 Z1915 6),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3234 u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z3922,Z949,Z949⟩,Z1532,Z2268⟩,⟨⟨Z487,Z3446,Z487,Z487⟩,⟨(R u70 Z1097 70),Z3999,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1619,Z2425⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4080,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1799,(R Z2643 u113 113)⟩,⟨⟨Z781,Z3792,Z781,Z781⟩,Z1428,(R u7 Z1962 7),Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2836 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,Z3806,Z790,Z790⟩,Z1434,(R u7 Z1973 7)⟩,⟨⟨(R u7 Z286 7),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3929,Z972,Z972⟩,Z1537,(R Z2273 u106 106)⟩,⟨⟨Z500,Z3467,Z500,Z500⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,Z1630,Z2434⟩,⟨⟨Z633,Z3619,Z633,Z633⟩,⟨(R Z1316 u89 89),(R Z4087 u60 60),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1820 u44 44),(R u50 Z2650 50)⟩⟩,⟨⟨⟨Z35,(R u120 Z2889 120),Z35,Z35⟩,⟨Z845,Z3868,Z845,Z845⟩,(R (R Z1477 u89 89) u125 125),Z2011⟩,⟨⟨Z315,Z3322,Z315,Z315⟩,⟨Z999,Z3948,Z999,Z999⟩,Z1560,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z529,Z3508,Z529,Z529⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1679 65),Z2474⟩,⟨⟨(R u70 Z677 70),Z3663,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4108,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1848,Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 (R u121 Z2973 121) 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z897 u114 114),Z3888,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1494,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3968,Z1037,Z1037⟩,Z1579,Z2387⟩,⟨⟨Z569,Z3555,Z569,Z569⟩,⟨(R u120 Z1198 120),Z4046,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3719,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1398 u60 60),Z4139,(R Z1398 u60 60),(R Z1398 u60 60)⟩,Z1884,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u122 Z3201 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z928,Z3909,Z928,Z928⟩,Z1518,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u6 Z1071 6),Z3986,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1603,Z2412⟩,⟨⟨(R Z602 u5 5),Z3589,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4065,Z1269,Z1269⟩,Z1777,Z2613⟩,⟨⟨Z758,Z3775,Z758,Z758⟩,Z1416,(R u70 Z1938 70),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2840 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3823,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1442,(R u7 Z1978 7)⟩,⟨⟨(R u7 Z297 7),(R (R Z3263 u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z976,Z3935,Z976,Z976⟩,Z1541,(R (R (R Z2299 u41 41) u46 46) u61 61)⟩,⟨⟨Z506,Z3473,Z506,Z506⟩,⟨(R u7 Z1118 7),Z4012,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1637 u128 128),(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u6 Z644 6),Z3625,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1333,Z4092,Z1333,Z1333⟩,(R Z1825 u44 44),(R (R Z2672 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2897 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u50 Z854 50),Z3876,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1481,(R Z2035 u56 56)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3327,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3952,Z1003,Z1003⟩,Z1564,Z2363⟩,⟨⟨Z548,Z3514,Z548,Z548⟩,⟨(R u71 Z1155 71),Z4031,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u50 Z1696 50),Z2483⟩,⟨⟨(R u7 Z691 7),Z3689,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4123,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1852,Z2710⟩⟩,⟨⟨⟨Z162,(R u122 Z3092 122),Z162,Z162⟩,⟨Z903,Z3897,Z903,Z903⟩,Z1500,(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨Z1045,(R Z3974 u60 60),Z1045,Z1045⟩,Z1584,Z2392⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨(R u120 Z1207 120),Z4050,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1752,(R u50 Z2553 50)⟩,⟨⟨(R u71 Z727 71),Z3733,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1404,Z4145,Z1404,Z1404⟩,Z1892,Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3211,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3913,Z935,Z935⟩,Z1523,Z2255⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨(R u6 Z1077 6),Z3990,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1611,Z2416⟩,⟨⟨Z610,Z3598,Z610,Z610⟩,⟨Z1275,Z4071,Z1275,Z1275⟩,Z1784,(R Z2619 u59 59)⟩,⟨⟨Z766,Z3782,Z766,Z766⟩,Z1420,(R u70 Z1946 70),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z806 1),Z3835,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1452 u61 61),(R u71 Z1994 71)⟩,⟨⟨(R u71 Z303 71),Z3280,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z983,Z3940,Z983,Z983⟩,Z1546,Z2304⟩,⟨⟨Z513,Z3488,Z513,Z513⟩,⟨(R u7 Z1126 7),Z4016,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1644 1),(R (R Z2461 u44 44) u46 46)⟩,⟨⟨(R u70 Z661 70),Z3651,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4097,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1833,Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u120 Z2906 120) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u50 Z863 50),Z3880,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1485,(R u120 Z2043 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1013,Z3956,Z1013,Z1013⟩,Z1569,(R Z2377 u106 106)⟩,⟨⟨(R Z553 u44 44),Z3521,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1168,Z4035,Z1168,Z1168⟩,(R u50 Z1705 50),(R Z2487 u128 128)⟩,⟨⟨(R u7 Z700 7),Z3707,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1378,(R Z4129 u60 60),Z1378,Z1378⟩,Z1869,(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z188,(R (R Z3103 u123 123) u128 128),Z188,Z188⟩,⟨Z911,Z3901,Z911,Z911⟩,Z1509,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z433,Z3386,Z433,Z433⟩,⟨(R Z1054 u69 69),Z3978,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1589,Z2396⟩,⟨⟨Z578,Z3572,Z578,Z578⟩,⟨(R u57 Z1225 57),Z4055,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1760,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z735,Z3741,Z735,Z735⟩,⟨Z1408,Z4156,Z1408,Z1408⟩,Z1905,Z2761⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3231,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z3919,Z945,Z945⟩,Z1529,Z2259⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,⟨(R u70 Z1091 70),Z3996,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1615,Z2421⟩,⟨⟨Z618,Z3606,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4076,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1795,Z2639⟩,⟨⟨Z775,Z3787,Z775,Z775⟩,Z1424,(R u70 Z1951 70),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3841,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1457,(R u71 Z2002 71)⟩,⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z3944,Z992,Z992⟩,Z1552,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z522,Z3500,Z522,Z522⟩,⟨(R u71 Z1139 71),Z4020,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1659 1),Z2466⟩,⟨⟨(R u70 Z670 70),Z3656,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z4103,Z1353,Z1353⟩,Z1841,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u120 Z2910 120) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3884,Z882,Z882⟩,Z1490,(R u120 Z2054 120)⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z3962,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1573,Z2383⟩,⟨⟨Z560,Z3545,Z560,Z560⟩,⟨Z1191,Z4040,Z1191,Z1191⟩,(R Z1742 u114 114),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z706 7),Z3713,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1386,Z4134,Z1386,Z1386⟩,Z1879,Z2730⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3180 u58 58) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3905,Z921,Z921⟩,Z1513,Z2205⟩,⟨⟨Z442,Z3415,Z442,Z442⟩,⟨(R u6 Z1063 6),Z3982,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1594,Z2404⟩,⟨⟨Z590,Z3578,Z590,Z590⟩,⟨(R u57 Z1232 57),Z4061,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1772,Z2594⟩,⟨⟨Z749,Z3759,Z749,Z749⟩,⟨Z1412,Z4161,Z1412,Z1412⟩,(R u6 Z1918 6),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3236 u59 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3923,Z950,Z950⟩,Z1533,Z2269⟩,⟨⟨Z490,Z3449,Z490,Z490⟩,⟨(R u70 Z1099 70),Z4000,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1621,Z2427⟩,⟨⟨(R Z627 u69 69),Z3614,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4081,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1800,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z784,Z3800,Z784,Z784⟩,Z1429,(R u7 Z1965 7),(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2837 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z791,Z3808,Z791,Z791⟩,Z1436,(R u7 Z1974 7)⟩,⟨⟨(R u7 Z287 7),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3930,Z973,Z973⟩,Z1538,(R Z2275 u106 106)⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨Z1110,(R Z4009 u60 60),Z1110,Z1110⟩,Z1634,Z2435⟩,⟨⟨(R u6 Z635 6),Z3620,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z4088,Z1322,Z1322⟩,(R Z1821 u44 44),(R u50 Z2651 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2891 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3873,Z847,Z847⟩,(R Z1478 u125 125),Z2016⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3949,Z1000,Z1000⟩,Z1561,Z2357⟩,⟨⟨Z530,Z3509,Z530,Z530⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1687 u105 105) u113 113),Z2476⟩,⟨⟨(R u70 Z679 70),Z3665,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4110 u60 60),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1849,Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 (R u121 Z2976 121) 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3890,Z898,Z898⟩,Z1496,(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3969,Z1039,Z1039⟩,Z1581,Z2388⟩,⟨⟨Z570,Z3557,Z570,Z570⟩,⟨Z1200,Z4047,Z1200,Z1200⟩,Z1748,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3721,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1400 u60 60),Z4141,(R Z1400 u60 60),(R Z1400 u60 60)⟩,Z1886,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 Z3202 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z3910,Z929,Z929⟩,Z1519,(R Z2221 u123 123)⟩,⟨⟨(R Z469 u106 106),Z3427,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u6 Z1073 6),Z3987,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1608,Z2413⟩,⟨⟨(R Z606 u5 5),Z3591,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1271,Z4067,Z1271,Z1271⟩,Z1778,(R Z2615 u59 59)⟩,⟨⟨Z760,Z3776,Z760,Z760⟩,Z1417,(R u70 Z1940 70),(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2841 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z800 1),Z3824,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1445,(R u71 Z1988 71)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3267,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3936,Z977,Z977⟩,Z1543,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z507,Z3477,Z507,Z507⟩,⟨(R u7 Z1120 7),Z4013,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1638 u128 128),(R (R Z2458 u44 44) u46 46)⟩,⟨⟨(R u6 Z647 6),Z3627,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1334,Z4093,Z1334,Z1334⟩,Z1828,(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2898 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,Z3877,Z856,Z856⟩,Z1482,Z2038⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3953,Z1004,Z1004⟩,Z1565,Z2365⟩,⟨⟨(R Z550 u44 44),Z3515,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u42 Z1698 42),(R Z2484 u128 128)⟩,⟨⟨(R u7 Z694 7),Z3690,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,Z1860,Z2712⟩⟩,⟨⟨⟨Z163,(R u122 Z3093 122),Z163,Z163⟩,⟨Z905,Z3898,Z905,Z905⟩,Z1502,(R (R Z2192 u41 41) u44 44)⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨Z1048,Z3975,Z1048,Z1048⟩,Z1585,Z2393⟩,⟨⟨Z575,Z3568,Z575,Z575⟩,⟨Z1210,Z4051,Z1210,Z1210⟩,Z1754,(R u50 Z2554 50)⟩,⟨⟨(R u71 Z729 71),Z3735,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1405,Z4146,Z1405,Z1405⟩,Z1895,(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3219,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z3914,Z937,Z937⟩,Z1525,Z2256⟩,⟨⟨Z477,Z3436,Z477,Z477⟩,⟨Z1079,Z3991,Z1079,Z1079⟩,Z1612,Z2418⟩,⟨⟨Z612,Z3599,Z612,Z612⟩,⟨Z1277,Z4072,Z1277,Z1277⟩,Z1786,(R Z2620 u59 59)⟩,⟨⟨Z769,Z3783,Z769,Z769⟩,Z1421,(R u70 Z1947 70),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z3837,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1453 u61 61),(R u71 Z1997 71)⟩,⟨⟨(R u71 Z308 71),(R (R Z3286 u56 56) u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z3941,Z984,Z984⟩,Z1547,Z2306⟩,⟨⟨Z516,Z3489,Z516,Z516⟩,⟨(R u7 Z1127 7),Z4017,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1647 1),Z2462⟩,⟨⟨(R u70 Z664 70),Z3652,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),(R Z4099 u60 60),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1836,Z2682⟩⟩,⟨⟨⟨Z88,(R (R u120 Z2907 120) u128 128),Z88,Z88⟩,⟨Z866,Z3881,Z866,Z866⟩,Z1486,(R u120 Z2045 120)⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨Z1019,Z3959,Z1019,Z1019⟩,Z1570,(R Z2380 u106 106)⟩,⟨⟨Z554,Z3522,Z554,Z554⟩,⟨Z1174,Z4036,Z1174,Z1174⟩,(R u50 (R u42 Z1707 42) 50),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z701 7),Z3708,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1380,Z4130,Z1380,Z1380⟩,(R Z1874 u5 5),(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z189,Z3158,Z189,Z189⟩,⟨Z913,Z3902,Z913,Z913⟩,Z1510,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u42 Z434 42),Z3388,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R Z1055 u69 69),Z3979,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1590,Z2398⟩,⟨⟨Z579,Z3574,Z579,Z579⟩,⟨(R u57 Z1226 57),Z4057,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1763,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,⟨Z1409,Z4157,Z1409,Z1409⟩,(R u6 Z1909 6),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3232 u59 59) u61 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z947,Z3920,Z947,Z947⟩,Z1530,Z2266⟩,⟨⟨Z484,Z3443,Z484,Z484⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1616,Z2422⟩,⟨⟨Z619,Z3610,Z619,Z619⟩,⟨(R Z1292 u58 58),Z4077,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1797,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z777,Z3789,Z777,Z777⟩,Z1425,Z1952,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3854,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3945,Z994,Z994⟩,Z1553,(R Z2324 u105 105)⟩,⟨⟨Z526,Z3501,Z526,Z526⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1661 u41 41),Z2468⟩,⟨⟨(R u70 Z673 70),Z3658,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z4104,Z1354,Z1354⟩,Z1842,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u120 Z2911 120) u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z894 u114 114),Z3885,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1491,Z2059⟩,⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z3963,Z1032,Z1032⟩,Z1575,Z2384⟩,⟨⟨Z561,Z3546,Z561,Z561⟩,⟨(R u120 Z1193 120),Z4042,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1743 u106 106) u114 114),(R u57 Z2499 57)⟩,⟨⟨Z709,Z3715,Z709,Z709⟩,⟨Z1387,Z4135,Z1387,Z1387⟩,Z1880,Z2736⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3181 u46 46) u58 58) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,Z3906,Z924,Z924⟩,Z1514,Z2214⟩,⟨⟨Z448,Z3417,Z448,Z448⟩,⟨(R u6 Z1065 6),Z3983,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1595,Z2409⟩,⟨⟨Z596,Z3579,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4062,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1773,Z2600⟩,⟨⟨Z751,Z3760,Z751,Z751⟩,⟨Z1413,(R Z4165 u60 60),Z1413,Z1413⟩,(R u6 Z1921 6),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3237 u59 59) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3924,Z951,Z951⟩,Z1534,(R Z2270 u106 106)⟩,⟨⟨Z493,Z3452,Z493,Z493⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1624,Z2430⟩,⟨⟨(R Z628 u69 69),Z3615,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u122 Z1308 122),Z4082,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1805,(R Z2645 u123 123)⟩,⟨⟨Z786,Z3801,Z786,Z786⟩,Z1430,(R u7 Z1967 7),(R u120 Z2833 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2838 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3817,Z792,Z792⟩,Z1439,(R u7 Z1976 7)⟩,⟨⟨(R u7 Z295 7),(R (R Z3261 u125 125) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,(R Z3933 u60 60),Z974,Z974⟩,Z1539,Z2276⟩,⟨⟨Z503,Z3470,Z503,Z503⟩,⟨(R u7 Z1113 7),(R Z4010 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1635 u128 128),Z2443⟩,⟨⟨(R u6 Z638 6),Z3621,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1328,Z4089,Z1328,Z1328⟩,(R Z1823 u44 44),Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2892 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 Z849 50),Z3874,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R Z1479 u89 89) u125 125),Z2022⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3324,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3950,Z1001,Z1001⟩,Z1562,Z2358⟩,⟨⟨Z533,Z3510,Z533,Z533⟩,⟨(R u71 Z1152 71),(R Z4029 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1693,Z2479⟩,⟨⟨Z686,Z3666,Z686,Z686⟩,⟨(R (R Z1372 u89 89) u123 123),Z4111,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1850,Z2704⟩⟩,⟨⟨⟨Z141,(R u122 (R u121 Z2979 121) 122),Z141,Z141⟩,⟨Z900,Z3895,Z900,Z900⟩,Z1497,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3970,Z1041,Z1041⟩,Z1582,Z2389⟩,⟨⟨Z571,Z3563,Z571,Z571⟩,⟨(R u120 Z1202 120),Z4048,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1749,(R u50 Z2547 50)⟩,⟨⟨(R u71 Z723 71),Z3722,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1402,Z4142,Z1402,Z1402⟩,Z1889,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 Z3203 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z3911,Z931,Z931⟩,Z1520,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R Z472 u106 106),Z3432,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u6 Z1074 6),Z3988,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1609,Z2414⟩,⟨⟨Z607,Z3593,Z607,Z607⟩,⟨Z1272,Z4068,Z1272,Z1272⟩,Z1780,(R Z2616 u59 59)⟩,⟨⟨Z761,Z3778,Z761,Z761⟩,Z1418,(R u70 Z1941 70),(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z802 1),Z3830,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1450 u61 61),(R u71 Z1991 71)⟩,⟨⟨(R u71 Z301 71),Z3268,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3937,Z978,Z978⟩,Z1544,(R (R (R Z2301 u41 41) u46 46) u61 61)⟩,⟨⟨Z510,Z3481,Z510,Z510⟩,⟨(R u7 Z1122 7),Z4014,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1639 u128 128),(R Z2459 u46 46)⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1336,Z4094,Z1336,Z1336⟩,Z1830,(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2901 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u50 Z858 50),Z3878,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1483,(R u120 Z2040 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1006,Z3954,Z1006,Z1006⟩,Z1566,Z2369⟩,⟨⟨(R Z551 u44 44),Z3517,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1158,Z4033,Z1158,Z1158⟩,(R u50 (R u42 Z1701 42) 50),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z695 7),Z3691,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,Z4126,Z1376,Z1376⟩,Z1864,Z2713⟩⟩,⟨⟨⟨Z164,(R u122 Z3094 122),Z164,Z164⟩,⟨Z907,Z3899,Z907,Z907⟩,Z1505,(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,⟨⟨(R u42 Z425 42),Z3384,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R Z1051 u69 69),Z3976,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1586,Z2394⟩,⟨⟨Z576,Z3569,Z576,Z576⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1757,(R u50 Z2560 50)⟩,⟨⟨(R u71 Z730 71),Z3737,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1406,Z4153,Z1406,Z1406⟩,(R Z1900 u69 69),(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3220,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z3915,Z939,Z939⟩,Z1526,Z2257⟩,⟨⟨Z478,Z3437,Z478,Z478⟩,⟨(R u70 Z1086 70),Z3992,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1613,Z2419⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨Z1281,(R Z4074 u60 60),Z1281,Z1281⟩,Z1789,Z2627⟩,⟨⟨Z771,Z3784,Z771,Z771⟩,Z1422,(R u70 Z1949 70),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3839,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1454 u61 61),(R u71 Z1999 71)⟩,⟨⟨(R u71 Z309 71),(R (R Z3290 u56 56) u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3942,Z986,Z986⟩,Z1549,Z2311⟩,⟨⟨Z519,Z3491,Z519,Z519⟩,⟨(R u7 Z1129 7),Z4018,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1650 1),Z2463⟩,⟨⟨(R u70 Z667 70),Z3653,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4100,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1837,Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2908 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3882,Z872,Z872⟩,Z1487,(R u120 Z2049 120)⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z3960,Z1022,Z1022⟩,Z1571,(R Z2381 u106 106)⟩,⟨⟨Z557,Z3524,Z557,Z557⟩,⟨(R Z1186 u56 56),Z4038,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u50 (R u42 Z1710 42) 50),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 Z703 7),Z3710,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1381,Z4131,Z1381,Z1381⟩,(R Z1875 u5 5),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z190,Z3173,Z190,Z190⟩,⟨Z916,Z3903,Z916,Z916⟩,Z1511,Z2201⟩,⟨⟨(R u42 Z437 42),Z3390,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,Z1591,Z2399⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨(R u57 Z1229 57),Z4058,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1768,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z745,Z3757,Z745,Z745⟩,⟨Z1410,(R Z4159 u60 60),Z1410,Z1410⟩,(R u6 Z1912 6),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3233 u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z948,Z3921,Z948,Z948⟩,Z1531,Z2267⟩,⟨⟨Z486,Z3445,Z486,Z486⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1618,Z2424⟩,⟨⟨Z622,Z3611,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4078,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1798,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z778,Z3791,Z778,Z778⟩,Z1427,Z1958,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2886 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3946,Z995,Z995⟩,Z1555,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z527,Z3503,Z527,Z527⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1670 65),Z2470⟩,⟨⟨(R u70 Z674 70),Z3660,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1356,Z4105,Z1356,Z1356⟩,Z1846,Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z895 u114 114),Z3886,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1492,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u1 Z382 1),Z3353,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z3964,Z1034,Z1034⟩,Z1576,Z2385⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,⟨Z1194,Z4043,Z1194,Z1194⟩,(R (R Z1744 u106 106) u114 114),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3716,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,(R Z4137 u60 60),Z1389,Z1389⟩,Z1881,Z2742⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z3907,Z925,Z925⟩,Z1516,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z450,Z3422,Z450,Z450⟩,⟨(R u6 Z1067 6),Z3984,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1597,Z2410⟩,⟨⟨Z599,Z3581,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4063,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1774,Z2601⟩,⟨⟨Z752,Z3762,Z752,Z752⟩,⟨Z1414,(R Z4166 u60 60),Z1414,Z1414⟩,(R u6 Z1924 6),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3257,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3927,Z952,Z952⟩,Z1535,(R Z2271 u106 106)⟩,⟨⟨Z495,Z3454,Z495,Z495⟩,⟨(R u70 Z1102 70),Z4004,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1625,Z2432⟩,⟨⟨(R Z630 u69 69),Z3616,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,Z4084,Z1312,Z1312⟩,Z1812,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z787,Z3803,Z787,Z787⟩,Z1431,(R u7 Z1968 7),(R u120 Z2834 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457643 ok2457643)
